module

public import EJP.Lib.FinGraph.Cycle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

open EJP.Lib.FinGraph.Cycle

public section

namespace EJP.Lib.FinGraph.Cycle

/-!
# The double-barbell family (attack scaffolding for Question 2.4)

Neon's proposed extremal family for Moumeni's Question 2.4: two antipodal heavy
arcs at conductance `(1/2) t^alpha`, joined by two light bridges at `1/2`. Interior
vertices of an arc have mass exactly `t^alpha`, while bridge vertices have
`(1/2) t^alpha + 1/2 <= t^alpha`, so `phi(t) = t^alpha` as the question requires.

For `N < 12` every vertex is declared heavy, which keeps the growth condition true
on degenerate cycles; those sizes are absorbed by the constant `b`, since
`b * N^(2/(1-alpha)) <= 1` empties the time window apart from `t = 0`.

This file proves the structural hypotheses only. The excursion lower bound that
would close Question 2.4 is not formalized here.
-/

/-- The conductance weight on a heavy edge at time `t`: `max 1 (t^alpha)`, so the
uniform lower bound `1/2` holds at every time while the growth is `t^alpha` for
`t >= 1`. -/
@[expose] noncomputable def heavyWeight (t : ℕ) (alpha : ℝ) : ℝ := max 1 ((t : ℝ) ^ alpha)

theorem one_le_heavyWeight (t : ℕ) (alpha : ℝ) : 1 ≤ heavyWeight t alpha :=
  le_max_left _ _

theorem heavyWeight_pos (t : ℕ) (alpha : ℝ) : 0 < heavyWeight t alpha :=
  lt_of_lt_of_le one_pos (one_le_heavyWeight t alpha)

theorem heavyWeight_eq_rpow {t : ℕ} (ht : 1 ≤ t) {alpha : ℝ} (halpha : 0 ≤ alpha) :
    heavyWeight t alpha = (t : ℝ) ^ alpha := by
  refine max_eq_right ?_
  calc (1 : ℝ) = (1 : ℝ) ^ alpha := (Real.one_rpow alpha).symm
    _ ≤ (t : ℝ) ^ alpha := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast ht) halpha

theorem heavyWeight_mono {alpha : ℝ} (halpha : 0 ≤ alpha) :
    Monotone fun t : ℕ => heavyWeight t alpha := by
  intro a b hab
  simp only [heavyWeight]
  exact max_le_max le_rfl (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hab) halpha)

/-- A vertex is heavy when it lies in one of the two antipodal arcs, or when the
cycle is too small for the arc picture to be non-degenerate. -/
@[expose] def heavyVertex (N : ℕ) (x : ZMod N) : Prop :=
  N < 12 ∨ x.val < N / 4 ∨ (N / 2 ≤ x.val ∧ x.val < 3 * (N / 4))

/-- The double-barbell conductance family on the cycle. -/
@[expose] noncomputable def doubleBarbell (N : ℕ) (alpha : ℝ) : CondFamily N := by
  classical
  exact fun t x y =>
    if y - x = 1 ∨ x - y = 1 then
      if heavyVertex N x ∧ heavyVertex N y then (1 / 2) * heavyWeight t alpha else 1 / 2
    else 0

theorem doubleBarbell_nonnegative (N : ℕ) (alpha : ℝ) :
    Nonnegative (doubleBarbell N alpha) := by
  change ∀ t x y, 0 ≤ doubleBarbell N alpha t x y
  intro t x y
  unfold doubleBarbell
  split_ifs
  · exact mul_nonneg (by norm_num) (le_of_lt (heavyWeight_pos t alpha))
  · norm_num
  · norm_num

theorem doubleBarbell_symmetric (N : ℕ) (alpha : ℝ) :
    Symmetric (doubleBarbell N alpha) := by
  change ∀ t x y, doubleBarbell N alpha t x y = doubleBarbell N alpha t y x
  intro t x y
  unfold doubleBarbell
  by_cases h : y - x = 1 ∨ x - y = 1
  · have h' : x - y = 1 ∨ y - x = 1 := h.symm
    simp only [h, h', ite_true]
    by_cases hh : heavyVertex N x ∧ heavyVertex N y
    · simp only [hh]
    · have hh' : ¬ (heavyVertex N y ∧ heavyVertex N x) := fun hc => hh (and_comm.mp hc)
      simp only [hh, hh', ite_false]
  · have h' : ¬ (x - y = 1 ∨ y - x = 1) := fun hc => h hc.symm
    simp only [h, h', ite_false]

theorem doubleBarbell_edgeSupported (N : ℕ) (alpha : ℝ) :
    EdgeSupported (doubleBarbell N alpha) := by
  change ∀ t x y, doubleBarbell N alpha t x y ≠ 0 → y - x = 1 ∨ x - y = 1
  intro t x y hne
  by_contra h
  unfold doubleBarbell at hne
  simp only [h, ite_false] at hne
  exact hne rfl

theorem doubleBarbell_edgeLowerBound (N : ℕ) (alpha : ℝ) :
    EdgeLowerBound (doubleBarbell N alpha) (1 / 2) := by
  change ∀ t x y, y - x = 1 ∨ x - y = 1 → (1 / 2 : ℝ) ≤ doubleBarbell N alpha t x y
  intro t x y hadj
  unfold doubleBarbell
  simp only [hadj, ite_true]
  split_ifs with hheavy
  · have hw := one_le_heavyWeight t alpha
    nlinarith
  · norm_num

theorem doubleBarbell_nondecreasing (N : ℕ) (alpha : ℝ) (halpha : 0 ≤ alpha) :
    Nondecreasing (doubleBarbell N alpha) := by
  change ∀ t x y, doubleBarbell N alpha t x y ≤ doubleBarbell N alpha (t + 1) x y
  intro t x y
  unfold doubleBarbell
  by_cases hadj : y - x = 1 ∨ x - y = 1
  · simp only [hadj, ite_true]
    split_ifs with hheavy
    · exact mul_le_mul_of_nonneg_left (heavyWeight_mono halpha (Nat.le_succ t)) (by norm_num)
    · exact le_rfl
  · simp only [hadj, ite_false]
    exact le_rfl

/-- If every conductance at `(t, x, ·)` vanishes off the two neighbours of `x`, then
the mass at `x` is the sum over those two neighbours. -/
theorem mass_eq_two {N : ℕ} [NeZero N] (c : CondFamily N) (t : ℕ) (x : ZMod N)
    (hzero : ∀ y, y ≠ x + 1 → y ≠ x - 1 → c t x y = 0) (hne : x - 1 ≠ x + 1) :
    mass c t x = c t x (x + 1) + c t x (x - 1) := by
  classical
  unfold mass
  have h1 : x + 1 ∈ (Finset.univ : Finset (ZMod N)) := Finset.mem_univ _
  rw [← Finset.sum_erase_add _ _ h1]
  have h2 : ∑ y ∈ Finset.univ.erase (x + 1), c t x y = c t x (x - 1) := by
    refine Finset.sum_eq_single (x - 1) ?_ ?_
    · intro b hb hne'
      exact hzero b (Finset.mem_erase.mp hb).1 hne'
    · intro hnot
      exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) hnot
  rw [h2]
  ring

private theorem zmod_sub_one_ne_add_one {N : ℕ} (hN : 3 ≤ N) (x : ZMod N) :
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

private theorem doubleBarbell_eq_zero_of_ne {N : ℕ} (t : ℕ) (alpha : ℝ) (x y : ZMod N)
    (h1 : y ≠ x + 1) (h2 : y ≠ x - 1) :
    doubleBarbell N alpha t x y = 0 := by
  unfold doubleBarbell
  have hnot : ¬ (y - x = 1 ∨ x - y = 1) := by
    rintro (h | h)
    · exact h1 (by linear_combination h)
    · exact h2 (by linear_combination -h)
  simp [hnot]

private theorem doubleBarbell_le_half_rpow {N : ℕ} {t : ℕ} (ht : 1 ≤ t)
    {alpha : ℝ} (halpha : 0 ≤ alpha) (x y : ZMod N) :
    doubleBarbell N alpha t x y ≤ (1 / 2) * (t : ℝ) ^ alpha := by
  have hw : heavyWeight t alpha = (t : ℝ) ^ alpha := heavyWeight_eq_rpow ht halpha
  have hw1 : 1 ≤ (t : ℝ) ^ alpha := hw ▸ one_le_heavyWeight t alpha
  unfold doubleBarbell
  split_ifs
  · rw [hw]
  · linarith
  · linarith

private theorem heavyVertex_val_lt {N : ℕ} (hN : 12 ≤ N) {k : ℕ} (hk : k < 3) :
    heavyVertex N (k : ZMod N) := by
  right; left
  have hkN : k < N := by omega
  rw [ZMod.val_natCast_of_lt hkN]
  omega

/-- Growth condition for `doubleBarbell`: for `N ≥ 12`, `1 ≤ t`, `0 ≤ alpha`, every vertex
has mass at most `t^alpha`, and the interior arc vertex `1` attains `t^alpha`. -/
theorem doubleBarbell_growth {N : ℕ} [NeZero N] (hN : 12 ≤ N) {t : ℕ} (ht : 1 ≤ t)
    {alpha : ℝ} (halpha : 0 ≤ alpha) :
    (∀ x, mass (doubleBarbell N alpha) t x ≤ (t : ℝ) ^ alpha) ∧
      ∃ x, mass (doubleBarbell N alpha) t x = (t : ℝ) ^ alpha := by
  have hne : ∀ x : ZMod N, x - 1 ≠ x + 1 := zmod_sub_one_ne_add_one (by omega)
  refine ⟨fun x => ?_, ⟨(1 : ZMod N), ?_⟩⟩
  · rw [mass_eq_two (doubleBarbell N alpha) t x
      (fun y h1 h2 => doubleBarbell_eq_zero_of_ne t alpha x y h1 h2) (hne x)]
    have ha := doubleBarbell_le_half_rpow ht halpha x (x + 1)
    have hb := doubleBarbell_le_half_rpow ht halpha x (x - 1)
    linarith
  · rw [mass_eq_two (doubleBarbell N alpha) t 1
      (fun y h1 h2 => doubleBarbell_eq_zero_of_ne t alpha 1 y h1 h2) (hne 1)]
    have h0 : heavyVertex N (0 : ZMod N) := by simpa using heavyVertex_val_lt hN (k := 0) (by omega)
    have h1 : heavyVertex N (1 : ZMod N) := by simpa using heavyVertex_val_lt hN (k := 1) (by omega)
    have h2 : heavyVertex N (2 : ZMod N) := by simpa using heavyVertex_val_lt hN (k := 2) (by omega)
    have hadj1 : ((1 : ZMod N) + 1) - 1 = 1 ∨ (1 : ZMod N) - (1 + 1) = 1 := Or.inl (by ring)
    have hadj2 : ((1 : ZMod N) - 1) - 1 = 1 ∨ (1 : ZMod N) - (1 - 1) = 1 := Or.inr (by ring)
    have hleft : doubleBarbell N alpha t 1 (1 + 1) = (1 / 2) * (t : ℝ) ^ alpha := by
      unfold doubleBarbell
      have h12 : (1 : ZMod N) + 1 = (2 : ZMod N) := by ring
      simp only [hadj1, ite_true]
      simp only [h1, h12, h2, and_self, ite_true, heavyWeight_eq_rpow ht halpha]
    have hright : doubleBarbell N alpha t 1 (1 - 1) = (1 / 2) * (t : ℝ) ^ alpha := by
      unfold doubleBarbell
      have h10 : (1 : ZMod N) - 1 = (0 : ZMod N) := by ring
      simp only [hadj2, ite_true]
      simp only [h1, h10, h0, and_self, ite_true, heavyWeight_eq_rpow ht halpha]
    rw [hleft, hright]
    ring

end EJP.Lib.FinGraph.Cycle
