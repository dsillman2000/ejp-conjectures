module

public import EJP.Lib.FinGraph.Cycle
public import EJP.Lib.FinGraph.DoubleBarbell
public import EJP.Lib.Probability.TimeInhomogeneous
public import EJP.Lib.Probability.TotalVariation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FinCases

open scoped BigOperators

open EJP.Lib.Probability

public section

namespace EJP.Lib.FinGraph.Cycle

/-!
# Small-`N` and `t = 0` conductance families on the cycle

Generic helpers for small cycle sizes `N ≥ 2` and `t = 0` separation:
* `tvDist_lawAt_zero_eq_one`: distinct starting points have total variation distance `1`
  at `t = 0`.
* `singleEdge`: the `N = 2` cycle conductance family with weight `heavyWeight t alpha` on
  the unique edge `{0, 1}`.
* `singleVertexHeavy`: for `N ≥ 3`, the conductance family with weight
  `(1 / 2) * heavyWeight t alpha` on the two edges incident to `0` and `1 / 2` elsewhere.
* `smallN_condFamily_exists`: packages the existence of a valid conductance family for
  every `N ≥ 2` and `0 ≤ alpha`.
-/

/-- At `t = 0`, any two distinct starting vertices have total variation distance `1`. -/
theorem tvDist_lawAt_zero_eq_one {N : ℕ} [NeZero N] (c : CondFamily N)
    {x y : ZMod N} (hxy : x ≠ y) :
    tvDist (lawAt c 0 x) (lawAt c 0 y) = 1 := by
  unfold tvDist lawAt timeInhomogLaw
  have hterm : ∀ z : ZMod N,
      |(if z = x then (1 : ℝ) else 0) - (if z = y then 1 else 0)| =
        (if z = x then (1 : ℝ) else 0) + (if z = y then 1 else 0) := by
    intro z
    by_cases hzx : z = x <;> by_cases hzy : z = y
    · exact absurd (hzx.symm.trans hzy) hxy
    · subst hzx; simp [hzy]
    · subst hzy; simp [hzx]
    · simp [hzx, hzy]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- On `ZMod N`, `0` and `1` are distinct for `2 ≤ N`. -/
private theorem zero_ne_one_zmod {N : ℕ} (hN : 2 ≤ N) : (0 : ZMod N) ≠ 1 := by
  let : NeZero N := ⟨by omega⟩
  intro h
  have h1 : ((1 : ℕ) : ZMod N).val = 1 := ZMod.val_natCast_of_lt (by omega)
  have h0 : ((1 : ℕ) : ZMod N).val = 0 := by
    rw [show ((1 : ℕ) : ZMod N) = 0 by simpa using h.symm, ZMod.val_zero]
  omega

/-- For `N = 2`, the single-edge conductance family putting `heavyWeight t alpha` on `{0, 1}`. -/
@[expose] noncomputable def singleEdge (alpha : ℝ) : CondFamily 2 :=
  fun t x y => if x = y then 0 else heavyWeight t alpha

theorem singleEdge_nonneg (alpha : ℝ) : Nonnegative (singleEdge alpha) := by
  intro t x y
  unfold singleEdge
  split_ifs
  · exact le_rfl
  · exact (heavyWeight_pos t alpha).le

theorem singleEdge_edgeLowerBound (alpha : ℝ) :
    EdgeLowerBound (singleEdge alpha) (1 / 2) := by
  intro t x y hadj
  unfold singleEdge
  split_ifs with hxy
  · exfalso
    subst hxy
    simp at hadj
  · linarith [one_le_heavyWeight t alpha]

theorem singleEdge_symmetric (alpha : ℝ) : Symmetric (singleEdge alpha) := by
  intro t x y
  unfold singleEdge
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

theorem singleEdge_edgeSupported (alpha : ℝ) : EdgeSupported (singleEdge alpha) := by
  intro t x y hne
  unfold singleEdge at hne
  have hxy : x ≠ y := by
    intro h
    simp [h] at hne
  fin_cases x <;> fin_cases y
  · exact absurd rfl hxy
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact absurd rfl hxy

theorem singleEdge_nondecreasing {alpha : ℝ} (halpha : 0 ≤ alpha) :
    Nondecreasing (singleEdge alpha) := by
  intro t x y
  unfold singleEdge
  split_ifs
  · exact le_rfl
  · exact heavyWeight_mono halpha (Nat.le_succ t)

theorem singleEdge_growth {t : ℕ} (ht : 1 ≤ t) {alpha : ℝ} (halpha : 0 ≤ alpha) :
    (∀ x, mass (singleEdge alpha) t x ≤ (t : ℝ) ^ alpha) ∧
      ∃ x, mass (singleEdge alpha) t x = (t : ℝ) ^ alpha := by
  have hmass : ∀ x : ZMod 2, mass (singleEdge alpha) t x = (t : ℝ) ^ alpha := by
    intro x
    unfold mass singleEdge
    rw [heavyWeight_eq_rpow ht halpha]
    have hsub : ∀ y : ZMod 2,
        (if x = y then (0 : ℝ) else (t : ℝ) ^ alpha) =
          (t : ℝ) ^ alpha - (if y = x then (t : ℝ) ^ alpha else 0) := by
      intro y
      by_cases h : x = y <;> simp [h, eq_comm]
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      Finset.sum_ite_eq', Finset.mem_univ]
    simp
    ring
  exact ⟨fun x => (hmass x).le, ⟨0, hmass 0⟩⟩

/-- For `N ≥ 3`, the conductance family putting `(1 / 2) * heavyWeight t alpha` on the
two edges incident to `0` and `1 / 2` on all other edges. -/
@[expose] noncomputable def singleVertexHeavy (N : ℕ) (alpha : ℝ) : CondFamily N := by
  classical
  exact fun t x y =>
    if y - x = 1 ∨ x - y = 1 then
      if x = 0 ∨ y = 0 then (1 / 2) * heavyWeight t alpha else 1 / 2
    else 0

theorem singleVertexHeavy_nonneg (N : ℕ) (alpha : ℝ) :
    Nonnegative (singleVertexHeavy N alpha) := by
  intro t x y
  unfold singleVertexHeavy
  split_ifs
  · exact mul_nonneg (by norm_num) (heavyWeight_pos t alpha).le
  · norm_num
  · exact le_rfl

theorem singleVertexHeavy_edgeLowerBound (N : ℕ) (alpha : ℝ) :
    EdgeLowerBound (singleVertexHeavy N alpha) (1 / 2) := by
  intro t x y hadj
  unfold singleVertexHeavy
  simp only [hadj, ↓reduceIte]
  split_ifs
  · linarith [one_le_heavyWeight t alpha]
  · exact le_rfl

theorem singleVertexHeavy_symmetric (N : ℕ) (alpha : ℝ) :
    Symmetric (singleVertexHeavy N alpha) := by
  intro t x y
  unfold singleVertexHeavy
  have hadj : (y - x = 1 ∨ x - y = 1) ↔ (x - y = 1 ∨ y - x = 1) := or_comm
  have hzero : (x = 0 ∨ y = 0) ↔ (y = 0 ∨ x = 0) := or_comm
  simp_rw [hadj, hzero]

theorem singleVertexHeavy_edgeSupported (N : ℕ) (alpha : ℝ) :
    EdgeSupported (singleVertexHeavy N alpha) := by
  intro t x y hne
  unfold singleVertexHeavy at hne
  by_contra hnot
  simp [hnot] at hne

theorem singleVertexHeavy_nondecreasing (N : ℕ) {alpha : ℝ} (halpha : 0 ≤ alpha) :
    Nondecreasing (singleVertexHeavy N alpha) := by
  intro t x y
  unfold singleVertexHeavy
  split_ifs
  · exact mul_le_mul_of_nonneg_left (heavyWeight_mono halpha (Nat.le_succ t)) (by norm_num)
  · exact le_rfl
  · exact le_rfl

private theorem svh_zmod_sub_one_ne_add_one {N : ℕ} (hN : 3 ≤ N) (x : ZMod N) :
    x - 1 ≠ x + 1 := by
  intro h
  have h2 : (2 : ZMod N) = 0 := by
    have : (x + 1) - (x - 1) = 0 := sub_eq_zero.mpr h.symm
    have h2' : (x + 1) - (x - 1) = (2 : ZMod N) := by ring
    rw [h2'] at this
    exact this
  have hval : ((2 : ℕ) : ZMod N).val = 2 := ZMod.val_natCast_of_lt (by omega)
  have hzero : ((2 : ℕ) : ZMod N).val = 0 := by
    rw [show ((2 : ℕ) : ZMod N) = 0 by simpa using h2, ZMod.val_zero]
  omega

private theorem svh_mass_eq_two {N : ℕ} [NeZero N] (c : CondFamily N) (t : ℕ) (x : ZMod N)
    (hsupp : ∀ y, y ≠ x + 1 → y ≠ x - 1 → c t x y = 0) (hne : x - 1 ≠ x + 1) :
    mass c t x = c t x (x + 1) + c t x (x - 1) := by
  unfold mass
  have hsub : ({x + 1, x - 1} : Finset (ZMod N)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_pair hne.symm
  · intro y _ hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact hsupp y hy.1 hy.2

theorem singleVertexHeavy_growth {N : ℕ} [NeZero N] (hN : 3 ≤ N) {t : ℕ} (ht : 1 ≤ t)
    {alpha : ℝ} (halpha : 0 ≤ alpha) :
    (∀ x, mass (singleVertexHeavy N alpha) t x ≤ (t : ℝ) ^ alpha) ∧
      ∃ x, mass (singleVertexHeavy N alpha) t x = (t : ℝ) ^ alpha := by
  have hne : ∀ x : ZMod N, x - 1 ≠ x + 1 := svh_zmod_sub_one_ne_add_one hN
  have hw : heavyWeight t alpha = (t : ℝ) ^ alpha := heavyWeight_eq_rpow ht halpha
  have hw1 : 1 ≤ (t : ℝ) ^ alpha := hw ▸ one_le_heavyWeight t alpha
  have hsupp : ∀ x y : ZMod N, y ≠ x + 1 → y ≠ x - 1 → singleVertexHeavy N alpha t x y = 0 := by
    intro x y h1 h2
    unfold singleVertexHeavy
    have hnot : ¬ (y - x = 1 ∨ x - y = 1) := by
      rintro (h | h)
      · exact h1 (by linear_combination h)
      · exact h2 (by linear_combination -h)
    simp [hnot]
  have hle : ∀ x y : ZMod N, singleVertexHeavy N alpha t x y ≤ (1 / 2) * (t : ℝ) ^ alpha := by
    intro x y
    unfold singleVertexHeavy
    split_ifs
    · rw [hw]
    · linarith
    · linarith
  refine ⟨fun x => ?_, ⟨(0 : ZMod N), ?_⟩⟩
  · rw [svh_mass_eq_two (singleVertexHeavy N alpha) t x (hsupp x) (hne x)]
    linarith [hle x (x + 1), hle x (x - 1)]
  · rw [svh_mass_eq_two (singleVertexHeavy N alpha) t 0 (hsupp 0) (hne 0)]
    have hadj1 : ((0 : ZMod N) + 1) - 0 = 1 ∨ (0 : ZMod N) - (0 + 1) = 1 := Or.inl (by ring)
    have hadj2 : ((0 : ZMod N) - 1) - 0 = 1 ∨ (0 : ZMod N) - (0 - 1) = 1 := Or.inr (by ring)
    have h1 : singleVertexHeavy N alpha t 0 (0 + 1) = (1 / 2) * (t : ℝ) ^ alpha := by
      unfold singleVertexHeavy
      simp [hw]
    have h2 : singleVertexHeavy N alpha t 0 (0 - 1) = (1 / 2) * (t : ℝ) ^ alpha := by
      unfold singleVertexHeavy
      simp [hw]
    rw [h1, h2]
    ring

/-- For every `N ≥ 2` and `alpha ≥ 0`, there is a conductance family on `ZMod N`
satisfying all structural and growth hypotheses. -/
theorem smallN_condFamily_exists {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {alpha : ℝ} (halpha : 0 ≤ alpha) :
    ∃ c : CondFamily N,
      Nonnegative c ∧ EdgeLowerBound c (1 / 2) ∧ Symmetric c ∧
        EdgeSupported c ∧ Nondecreasing c ∧
        ∀ t : ℕ, 1 ≤ t → (∀ x, mass c t x ≤ (t : ℝ) ^ alpha) ∧
          ∃ x, mass c t x = (t : ℝ) ^ alpha := by
  by_cases hN2 : N = 2
  · subst hN2
    exact ⟨singleEdge alpha, singleEdge_nonneg alpha, singleEdge_edgeLowerBound alpha,
      singleEdge_symmetric alpha, singleEdge_edgeSupported alpha,
      singleEdge_nondecreasing halpha, fun t ht => singleEdge_growth ht halpha⟩
  · have hN3 : 3 ≤ N := by omega
    exact ⟨singleVertexHeavy N alpha, singleVertexHeavy_nonneg N alpha,
      singleVertexHeavy_edgeLowerBound N alpha, singleVertexHeavy_symmetric N alpha,
      singleVertexHeavy_edgeSupported N alpha, singleVertexHeavy_nondecreasing N halpha,
      fun t ht => singleVertexHeavy_growth hN3 ht halpha⟩

/-- Whenever a time threshold `B` satisfies `B ≤ 1`, any cycle of size `N ≥ 2` fails to
merge at level `1 / 4` below `B` using starting points `0` and `1` (since only `t = 0`
lies in the window). -/
theorem smallN_not_merges_of_le_one {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (c : CondFamily N) {B : ℝ} (hB : B ≤ 1) :
    ∀ t : ℕ, (t : ℝ) < B → 1 / 4 < tvDist (lawAt c t 0) (lawAt c t 1) := by
  intro t ht
  have ht1 : (t : ℝ) < 1 := lt_of_lt_of_le ht hB
  have ht0 : t = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    linarith
  subst ht0
  rw [tvDist_lawAt_zero_eq_one c (zero_ne_one_zmod hN)]
  norm_num

end EJP.Lib.FinGraph.Cycle
