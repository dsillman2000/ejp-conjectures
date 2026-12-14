module

public import EJP.P25_EJP1460.TBRWLyapunov
public import EJP.P25_EJP1460.BranchingProcess

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-!
# The type-truncated branching process (Step 4A-3)

This module develops the type-truncated branching process `Z^{(K)}` used in Step 4A-3
of the proof of Question 1.5 (Blanc-Renaudie–Cazaux–Conchon-Kerjan–Lions–Singh,
EJP 31 (2026), article 23; following the Step 4A-3 plan).

The truncation parameter is `K = ⌈C₀ log d⌉`: particles of type `> K` are killed.
The main objects are:

- `offspringPMF_weighted_sq_le`: the 4A-2 stopping-time second moment restated for a
  single particle's offspring list,
  `E_i[(∑_{y ∈ offspringList} t^y)^2] ≤ ofReal (2 max 1 (κ^2) a^2 ρ^i)`;
- `offspringPMFTrunc`: the offspring law killing particles of type `> K` and filtering
  children of type `> K`;
- `offspringPMFTrunc_length_sq_le`: since `t ≥ 1`, the squared number of surviving
  children is at most `(∑ t^y)^2`, so the truncated children's second moment obeys the
  same `ρ^i` bound;
- `offspringPMFTrunc_count_expectation`: `E_i[N_i^{(K)}(k)] = urnMatrixTrunc i k`;
- `bpStepPMFTrunc` / `bpTrajectoryTrunc`: the truncated branching process;
- `bpTrajectoryTrunc_count_expectation`: `E_i[Z_n^{(K)}(k)] = urnMatrixPowTrunc n i k`;
- `bpTrajectoryTrunc_length`: `E_i[|Z_n^{(K)}|] = ∑_k urnMatrixPowTrunc n i k`.
-/

/-- Sum of a function over `offspringList x i` as a Finset sum over the colour range. -/
theorem offspringList_map_sum (x : ℕ → UrnState × ℕ) (i : ℕ) (f : ℕ → ℝ) :
    ((offspringList x i).map f).sum =
      ∑ ℓ ∈ Finset.Icc 1 (urnColorsAtZeroTime x i), f (urnDrawCountAtZeroTime x i ℓ) := by
  unfold offspringList
  rw [List.map_map]
  have h : ∀ N : ℕ,
      ((List.range N).map (fun m => f (urnDrawCountAtZeroTime x i (m + 1)))).sum =
        ∑ ℓ ∈ Finset.Icc 1 N, f (urnDrawCountAtZeroTime x i ℓ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
      simp
  simpa [Function.comp_def] using h (urnColorsAtZeroTime x i)

/-- `∑_{y ∈ offspringList} t^y` is the weighted first-moment statistic `urnWeightedA`
with unit weights. -/
theorem offspringList_map_sum_pow (x : ℕ → UrnState × ℕ) (t : ℝ) (i : ℕ) :
    ((offspringList x i).map fun y => t ^ y).sum = urnWeightedA (fun _ => 1) t x i := by
  rw [offspringList_map_sum]
  unfold urnWeightedA
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  ring

/-- `x ^ n` for `x ≥ 1` is at least `1`. -/
private lemma one_le_pow_of_one_le (t : ℝ) (ht : 1 ≤ t) : ∀ n : ℕ, 1 ≤ t ^ n
  | 0 => by simp
  | n + 1 => by
      have h := one_le_pow_of_one_le t ht n
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ t ^ n * t := by gcongr
        _ = t ^ (n + 1) := by ring

/-- For `t ≥ 1`, the length of a list is at most the sum of `t ^ y` over its entries. -/
private lemma list_length_le_sum_pow (t : ℝ) (ht : 1 ≤ t) (cs : List ℕ) :
    (cs.length : ℝ) ≤ (cs.map fun y => t ^ y).sum := by
  induction cs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ t ^ a := one_le_pow_of_one_le t ht a
    linarith

/-- Pushing a `PMF` forward and summing: `∑_b (p.map f) b * G b = ∑_a p a * G (f a)`. -/
theorem tsum_pmf_map_mul {α β : Type*} (p : PMF α) (f : α → β) (G : β → ℝ≥0∞) :
    (∑' b : β, (p.map f) b * G b) = ∑' a : α, p a * G (f a) := by
  classical
  calc (∑' b : β, (p.map f) b * G b)
      = ∑' b : β, ∑' a : α, (if b = f a then p a else 0) * G b := by
        refine tsum_congr fun b => ?_
        rw [PMF.map_apply, ENNReal.tsum_mul_right]
    _ = ∑' b : β, ∑' a : α, if b = f a then p a * G b else 0 := by
        refine tsum_congr fun b => tsum_congr fun a => ?_
        by_cases h : b = f a <;> simp [h]
    _ = ∑' a : α, ∑' b : β, if b = f a then p a * G b else 0 := tsum_comm
    _ = ∑' a : α, p a * G (f a) := by
        refine tsum_congr fun a => ?_
        rw [tsum_eq_single (f a)]
        · simp
        · intro b hb
          exact ite_eq_right_iff.mpr fun h => absurd h hb

/-- **Offspring weighted second moment.** 4A-2 applied to the trajectory starting from
the initial urn: for a type-`i` particle,
`E_i[(∑_{ℓ=1}^{N_i} t^{Y_i^ℓ})²] ≤ 2 max 1 (κ²) a² ρ^i`. -/
theorem lintegral_offspring_weighted_sq_le {m m₂ t ρ κ k1 a : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (i : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((((offspringList x i).map fun y => t ^ y).sum) ^ 2)
        ∂(urnTrajectory ρ hρpos ν)
      ≤ ENNReal.ofReal (2 * max 1 (κ ^ 2) * a ^ 2 * ρ ^ i) := by
  have hcongr : ∫⁻ x, ENNReal.ofReal ((((offspringList x i).map fun y => t ^ y).sum) ^ 2)
        ∂(urnTrajectory ρ hρpos ν)
      = ∫⁻ x, ENNReal.ofReal ((urnWeightedA (fun _ => 1) t x i) ^ 2)
        ∂(urnTrajectory ρ hρpos ν) := by
    refine lintegral_congr fun x => ?_
    rw [offspringList_map_sum_pow]
  rw [hcongr]
  have h := lintegral_urnWeightedA_sq_le (ν := ν) (m := m) (m₂ := m₂) (t := t) (ρ := ρ)
    (κ := κ) (k1 := k1) (a := a) hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond hmean_top
    hsecond_top hconst ha initialUrn 0 (fun _ => 1) (fun i _ => rfl) i
  refine h.trans (le_of_eq ?_)
  rw [lyapunovPhi_initialUrn]
  congr 1
  ring

/-- **Offspring weighted second moment in PMF form.** -/
theorem offspringPMF_weighted_sq_le {m m₂ t ρ κ k1 a : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (i : ℕ) :
    (∑' cs : List ℕ, offspringPMF ρ hρpos ν i cs *
        ENNReal.ofReal (((cs.map fun y => t ^ y).sum) ^ 2))
      ≤ ENNReal.ofReal (2 * max 1 (κ ^ 2) * a ^ 2 * ρ ^ i) := by
  have hm_map : IsProbabilityMeasure
      ((urnTrajectory ρ hρpos ν).map (fun x => offspringList x i)) :=
    ⟨by
      rw [Measure.map_apply (measurable_offspringList i) MeasurableSet.univ]
      unfold urnTrajectory urnTrajectoryFrom
      simp⟩
  have hpush : (∑' cs : List ℕ, offspringPMF ρ hρpos ν i cs *
        ENNReal.ofReal (((cs.map fun y => t ^ y).sum) ^ 2))
      = ∫⁻ x, ENNReal.ofReal ((((offspringList x i).map fun y => t ^ y).sum) ^ 2)
          ∂(urnTrajectory ρ hρpos ν) := by
    have := hm_map
    calc (∑' cs : List ℕ, offspringPMF ρ hρpos ν i cs *
          ENNReal.ofReal (((cs.map fun y => t ^ y).sum) ^ 2))
        = ∫⁻ cs, ENNReal.ofReal (((cs.map fun y => t ^ y).sum) ^ 2)
            ∂((urnTrajectory ρ hρpos ν).map (fun x => offspringList x i)) := by
          rw [lintegral_countable']
          refine tsum_congr fun cs => ?_
          unfold offspringPMF
          rw [Measure.toPMF_apply _ cs, mul_comm]
      _ = ∫⁻ x, ENNReal.ofReal ((((offspringList x i).map fun y => t ^ y).sum) ^ 2)
            ∂(urnTrajectory ρ hρpos ν) :=
          lintegral_map Measurable.of_discrete (measurable_offspringList i)
  rw [hpush]
  exact lintegral_offspring_weighted_sq_le ν hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond
    hmean_top hsecond_top hconst ha i

/-- The type-truncated offspring law: a particle of type `> K` is killed (produces no
offspring), while a particle of type `≤ K` keeps only its children of type `≤ K`. -/
@[expose] noncomputable def offspringPMFTrunc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K i : ℕ) : PMF (List ℕ) :=
  if i ≤ K then (offspringPMF ρ hρ ν i).map (List.filter fun y => decide (y ≤ K))
  else PMF.pure []

/-- **Truncated offspring second moment.**  For `t ≥ 1`, the truncated offspring count
is at most `∑ t^y`, so `E_i[(N_i^{(K)})²] ≤ 2 max 1 (κ²) a² ρ^i`. -/
theorem offspringPMFTrunc_length_sq_le {m m₂ t ρ κ k1 a : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (K i : ℕ) :
    (∑' cs : List ℕ, offspringPMFTrunc ρ hρpos ν K i cs *
        ((cs.length : ℕ) : ℝ≥0∞) ^ 2)
      ≤ ENNReal.ofReal (2 * max 1 (κ ^ 2) * a ^ 2 * ρ ^ i) := by
  unfold offspringPMFTrunc
  by_cases hi : i ≤ K
  · rw [ite_eq_left hi, tsum_pmf_map_mul]
    have hstep : ∀ cs : List ℕ,
        offspringPMF ρ hρpos ν i cs * ((cs.filter fun y => decide (y ≤ K)).length : ℝ≥0∞) ^ 2
          ≤ offspringPMF ρ hρpos ν i cs *
              ENNReal.ofReal (((cs.map fun y => t ^ y).sum) ^ 2) := by
      intro cs
      refine mul_le_mul' le_rfl ?_
      have hlen : (((cs.filter fun y => decide (y ≤ K)).length : ℕ) : ℝ) ≤
          (cs.length : ℝ) := by
        exact_mod_cast List.length_filter_le (fun y => decide (y ≤ K)) cs
      have hsum := list_length_le_sum_pow t ht cs
      have hnonneg : (0 : ℝ) ≤ ((cs.filter fun y => decide (y ≤ K)).length : ℕ) := by positivity
      have hsq : (((cs.filter fun y => decide (y ≤ K)).length : ℕ) : ℝ) ^ 2 ≤
          ((cs.map fun y => t ^ y).sum) ^ 2 := by
        have h := mul_self_le_mul_self hnonneg (hlen.trans hsum)
        simpa [sq] using h
      calc ((cs.filter fun y => decide (y ≤ K)).length : ℝ≥0∞) ^ 2
          = (ENNReal.ofReal (((cs.filter fun y => decide (y ≤ K)).length : ℕ) : ℝ)) ^ 2 := by
            simp
        _ = ENNReal.ofReal ((((cs.filter fun y => decide (y ≤ K)).length : ℕ) : ℝ) ^ 2) := by
            rw [← ENNReal.ofReal_pow]
            positivity
        _ ≤ ENNReal.ofReal (((cs.map fun y => t ^ y).sum) ^ 2) := ENNReal.ofReal_le_ofReal hsq
    refine (tsum_le_tsum fun cs => hstep cs).trans ?_
    exact offspringPMF_weighted_sq_le ν hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond
      hmean_top hsecond_top hconst ha i
  · rw [ite_eq_right hi]
    have hzero : (∑' cs : List ℕ, (PMF.pure ([] : List ℕ)) cs *
        ((cs.length : ℕ) : ℝ≥0∞) ^ 2) = 0 := by
      rw [tsum_eq_single []]
      · simp
      · intro cs hcs
        simp [PMF.pure_apply, hcs]
    rw [hzero]
    exact zero_le

/-- Counting elements `≤ K` in a filtered list when `k ≤ K`. -/
private lemma count_filter_of_le {K k : ℕ} (hk : k ≤ K) (cs : List ℕ) :
    (cs.filter fun y => decide (y ≤ K)).count k = cs.count k := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.filter_cons]
    by_cases ha : a ≤ K
    · rw [ite_eq_left (decide_eq_true ha), List.count_cons, List.count_cons, ih]
    · rw [ite_eq_right (by simp [ha]), List.count_cons, ih]
      have hne : a ≠ k := by omega
      simp [hne]

/-- No element `k > K` survives the truncating filter. -/
private lemma count_filter_of_gt {K k : ℕ} (hk : K < k) (cs : List ℕ) :
    (cs.filter fun y => decide (y ≤ K)).count k = 0 := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.filter_cons]
    by_cases ha : a ≤ K
    · rw [ite_eq_left (decide_eq_true ha), List.count_cons, ih]
      have hne : a ≠ k := by omega
      simp [hne]
    · rw [ite_eq_right (by simp [ha]), ih]

/-- Truncated offspring mean: `E_i[N_i^{(K)}(k)] = urnMatrixTrunc i k`. -/
theorem offspringPMFTrunc_count_expectation (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K i k : ℕ) :
    ∑' cs : List ℕ, offspringPMFTrunc ρ hρ ν K i cs * (cs.count k : ℝ≥0∞) =
      urnMatrixTrunc ρ hρ ν K i k := by
  unfold offspringPMFTrunc urnMatrixTrunc
  by_cases hi : i ≤ K
  · rw [ite_eq_left hi]
    by_cases hk : k ≤ K
    · rw [ite_eq_left ⟨hi, hk⟩, tsum_pmf_map_mul]
      simp_rw [count_filter_of_le hk]
      exact offspringPMF_count_expectation ρ hρ ν i k
    · rw [ite_eq_right (by simp [hk]), tsum_pmf_map_mul]
      have hcount : ∀ cs : List ℕ,
          (cs.filter fun y => decide (y ≤ K)).count k = 0 := fun cs =>
        count_filter_of_gt (by omega) cs
      simp_rw [hcount]
      simp
  · rw [ite_eq_right (by simp [hi])]
    rw [ite_eq_right (by simp [hi])]
    have hzero : (∑' cs : List ℕ, (PMF.pure ([] : List ℕ)) cs * (cs.count k : ℝ≥0∞)) = 0 := by
      rw [tsum_eq_single []]
      · simp
      · intro cs hcs
        simp [PMF.pure_apply, hcs]
    rw [hzero]

/-- One-generation transition of the type-truncated branching process. -/
@[expose] noncomputable def bpStepPMFTrunc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ) :
    List ℕ → PMF (List ℕ)
  | [] => PMF.pure []
  | i :: rest => (offspringPMFTrunc ρ hρ ν K i).bind fun cs =>
      (bpStepPMFTrunc ρ hρ ν K rest).map fun rs => cs ++ rs

/-- One-step expected count of type `k` in the truncated process. -/
theorem bpStepPMFTrunc_count_expectation (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (s : List ℕ) (k : ℕ) :
    ∑' s' : List ℕ, bpStepPMFTrunc ρ hρ ν K s s' * (s'.count k : ℝ≥0∞) =
      (s.map fun i => urnMatrixTrunc ρ hρ ν K i k).sum := by
  induction s with
  | nil =>
    simp only [bpStepPMFTrunc, List.map_nil, List.sum_nil]
    rw [tsum_eq_single []]
    · simp
    · intro s' hs'
      simp [PMF.pure_apply, hs']
  | cons i rest ih =>
    simp only [bpStepPMFTrunc, List.map_cons, List.sum_cons]
    have hbind : ∀ s' : List ℕ,
        ((offspringPMFTrunc ρ hρ ν K i).bind fun cs =>
            (bpStepPMFTrunc ρ hρ ν K rest).map fun rs => cs ++ rs) s' *
              (s'.count k : ℝ≥0∞) =
          ∑' cs : List ℕ, offspringPMFTrunc ρ hρ ν K i cs *
            ∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K rest rs *
              (if cs ++ rs = s' then (s'.count k : ℝ≥0∞) else 0) := by
      intro s'
      rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun cs => ?_
      rw [mul_assoc]
      refine congrArg (offspringPMFTrunc ρ hρ ν K i cs * ·) ?_
      rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun rs => ?_
      by_cases h : cs ++ rs = s'
      · subst h; simp
      · have h' : s' ≠ cs ++ rs := Ne.symm h
        simp [h, h']
    simp_rw [hbind]
    rw [tsum_comm]
    have hswap1 : (∑' cs : List ℕ, ∑' s' : List ℕ, offspringPMFTrunc ρ hρ ν K i cs *
          ∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K rest rs *
            (if cs ++ rs = s' then (s'.count k : ℝ≥0∞) else 0)) =
        ∑' cs : List ℕ, offspringPMFTrunc ρ hρ ν K i cs *
          ∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K rest rs *
            ((cs ++ rs).count k : ℝ≥0∞) := by
      refine tsum_congr fun cs => ?_
      calc (∑' s' : List ℕ, offspringPMFTrunc ρ hρ ν K i cs *
              ∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K rest rs *
                (if cs ++ rs = s' then (s'.count k : ℝ≥0∞) else 0))
          = offspringPMFTrunc ρ hρ ν K i cs *
              ∑' s' : List ℕ, ∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K rest rs *
                (if cs ++ rs = s' then (s'.count k : ℝ≥0∞) else 0) := by
            rw [ENNReal.tsum_mul_left]
        _ = offspringPMFTrunc ρ hρ ν K i cs *
              ∑' rs : List ℕ, ∑' s' : List ℕ, bpStepPMFTrunc ρ hρ ν K rest rs *
                (if cs ++ rs = s' then (s'.count k : ℝ≥0∞) else 0) := by
            rw [tsum_comm]
        _ = offspringPMFTrunc ρ hρ ν K i cs *
              ∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K rest rs * ((cs ++ rs).count k : ℝ≥0∞) := by
            refine congrArg (offspringPMFTrunc ρ hρ ν K i cs * ·) (tsum_congr fun rs => ?_)
            rw [ENNReal.tsum_mul_left]
            refine congrArg (bpStepPMFTrunc ρ hρ ν K rest rs * ·) ?_
            rw [tsum_eq_single (cs ++ rs)]
            · simp
            · intro s' hs'
              exact ite_eq_right_iff.mpr fun h => absurd h.symm hs'
    rw [hswap1]
    have hsplit : ∀ cs : List ℕ,
        offspringPMFTrunc ρ hρ ν K i cs *
            ∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K rest rs * ((cs ++ rs).count k : ℝ≥0∞) =
          offspringPMFTrunc ρ hρ ν K i cs * (cs.count k : ℝ≥0∞) +
            offspringPMFTrunc ρ hρ ν K i cs *
              ∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K rest rs * (rs.count k : ℝ≥0∞) := by
      intro cs
      have hadd : ∀ rs : List ℕ,
          bpStepPMFTrunc ρ hρ ν K rest rs * ((cs ++ rs).count k : ℝ≥0∞) =
            bpStepPMFTrunc ρ hρ ν K rest rs * (cs.count k : ℝ≥0∞) +
              bpStepPMFTrunc ρ hρ ν K rest rs * (rs.count k : ℝ≥0∞) := by
        intro rs
        rw [List.count_append, Nat.cast_add, left_distrib]
      simp_rw [hadd, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
        ENNReal.tsum_mul_right, (bpStepPMFTrunc ρ hρ ν K rest).tsum_coe, one_mul, left_distrib]
    simp_rw [hsplit, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
      ENNReal.tsum_mul_right, (offspringPMFTrunc ρ hρ ν K i).tsum_coe, one_mul,
      offspringPMFTrunc_count_expectation, ih]

/-- Trajectory law of the type-truncated branching process starting from a single
type-`i` particle. -/
@[expose] noncomputable def bpTrajectoryTrunc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K i : ℕ) :
    Measure (ℕ → List ℕ) :=
  trajFrom (bpStepPMFTrunc ρ hρ ν K) [i]

private lemma list_map_sum_eq_tsum_count (s : List ℕ) (f : ℕ → ℝ≥0∞) :
    (s.map f).sum = ∑' k : ℕ, (s.count k : ℝ≥0∞) * f k := by
  induction s with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hterm : ∀ k : ℕ,
        (((a :: rest).count k : ℝ≥0∞) * f k) =
          (if k = a then f a else 0) + (rest.count k : ℝ≥0∞) * f k := by
      intro k
      rw [List.count_cons, Nat.cast_add, right_distrib, add_comm]
      congr 1
      by_cases h : a = k
      · subst h; simp
      · have h' : k ≠ a := Ne.symm h
        simp [h, h']
    simp_rw [hterm, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    congr 1
    rw [tsum_eq_single a]
    · simp
    · intro k hk
      exact ite_eq_right_iff.mpr fun h => absurd h hk

private lemma urnMatrixPowTrunc_succ_left (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (n i k : ℕ) :
    urnMatrixPowTrunc ρ hρ ν K (n + 1) i k =
      ∑' j : ℕ, urnMatrixTrunc ρ hρ ν K i j * urnMatrixPowTrunc ρ hρ ν K n j k := by
  induction n generalizing i k with
  | zero =>
    simp only [urnMatrixPowTrunc_succ, urnMatrixPowTrunc_zero]
    have hL : (∑' j : ℕ, (if i = j then 1 else 0) * urnMatrixTrunc ρ hρ ν K j k) =
        urnMatrixTrunc ρ hρ ν K i k := by
      rw [tsum_eq_single i]
      · simp
      · intro j hj
        simp [Ne.symm hj]
    have hR : (∑' j : ℕ, urnMatrixTrunc ρ hρ ν K i j * (if j = k then 1 else 0)) =
        urnMatrixTrunc ρ hρ ν K i k := by
      rw [tsum_eq_single k]
      · simp
      · intro j hj
        exact mul_eq_zero.mpr (Or.inr (ite_eq_right_iff.mpr fun h => absurd h hj))
    rw [hL, hR]
  | succ n ih =>
    rw [urnMatrixPowTrunc_succ]
    have h1 : ∀ j : ℕ,
        urnMatrixPowTrunc ρ hρ ν K (n + 1) i j * urnMatrixTrunc ρ hρ ν K j k =
          ∑' m : ℕ, urnMatrixTrunc ρ hρ ν K i m *
            (urnMatrixPowTrunc ρ hρ ν K n m j * urnMatrixTrunc ρ hρ ν K j k) := by
      intro j
      rw [ih i j, ← ENNReal.tsum_mul_right]
      congr 1
      ext m
      ring
    simp_rw [h1]
    rw [tsum_comm]
    refine tsum_congr fun m => ?_
    rw [urnMatrixPowTrunc_succ, ENNReal.tsum_mul_left]

/-- Generation-`n` expected count of type `k` in the truncated process starting from
any state `s : List ℕ`. -/
theorem trajFrom_bpTrunc_count_expectation (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (n : ℕ) (s : List ℕ) (k : ℕ) :
    ∫⁻ Z, ((Z n).count k : ℝ≥0∞) ∂(trajFrom (bpStepPMFTrunc ρ hρ ν K) s) =
      (s.map fun i => urnMatrixPowTrunc ρ hρ ν K n i k).sum := by
  induction n generalizing s with
  | zero =>
    have hae : ∀ᵐ Z ∂(trajFrom (bpStepPMFTrunc ρ hρ ν K) s),
        ((Z 0).count k : ℝ≥0∞) = (s.count k : ℝ≥0∞) := by
      filter_upwards [trajFrom_ae_zero (bpStepPMFTrunc ρ hρ ν K) s] with Z hZ0
      rw [hZ0]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
    clear hae
    induction s with
    | nil => simp
    | cons a rest ih' =>
      simp only [List.map_cons, List.sum_cons, urnMatrixPowTrunc_zero, List.count_cons,
        Nat.cast_add, ih']
      by_cases h : a = k
      · subst h; simp [add_comm]
      · simp [h]
  | succ n ih =>
    have hm_succ : Measurable fun Z : ℕ → List ℕ => ((Z (n + 1)).count k : ℝ≥0∞) :=
      (Measurable.of_discrete (f := fun L : List ℕ => (L.count k : ℝ≥0∞))).comp
        (measurable_pi_apply (n + 1))
    rw [lintegral_trajFrom (bpStepPMFTrunc ρ hρ ν K) s hm_succ]
    have hinner : ∀ s₁ : List ℕ,
        (∫⁻ Y, (((mcCons s Y) (n + 1)).count k : ℝ≥0∞)
            ∂(trajFrom (bpStepPMFTrunc ρ hρ ν K) s₁)) =
          (s₁.map fun j => urnMatrixPowTrunc ρ hρ ν K n j k).sum := by
      intro s₁
      exact ih s₁
    simp_rw [hinner, list_map_sum_eq_tsum_count _ (fun j => urnMatrixPowTrunc ρ hρ ν K n j k),
      ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    have hswap : ∀ j : ℕ,
        (∑' s₁ : List ℕ, bpStepPMFTrunc ρ hρ ν K s s₁ *
            ((s₁.count j : ℝ≥0∞) * urnMatrixPowTrunc ρ hρ ν K n j k)) =
          (s.map fun i => urnMatrixTrunc ρ hρ ν K i j * urnMatrixPowTrunc ρ hρ ν K n j k).sum := by
      intro j
      have hmul : ∀ s₁ : List ℕ,
          bpStepPMFTrunc ρ hρ ν K s s₁ * ((s₁.count j : ℝ≥0∞) * urnMatrixPowTrunc ρ hρ ν K n j k) =
            (bpStepPMFTrunc ρ hρ ν K s s₁ * (s₁.count j : ℝ≥0∞)) *
              urnMatrixPowTrunc ρ hρ ν K n j k := by
        intro s₁; ring
      simp_rw [hmul, ENNReal.tsum_mul_right, bpStepPMFTrunc_count_expectation]
      clear hm_succ hinner hmul
      induction s with
      | nil => simp
      | cons a rest ihr =>
        simp only [List.map_cons, List.sum_cons, right_distrib, ihr]
    simp_rw [hswap]
    clear hswap hinner
    induction s with
    | nil => simp
    | cons a rest ihr =>
      simp only [List.map_cons, List.sum_cons,
        Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, ihr]
      congr 1
      exact (urnMatrixPowTrunc_succ_left ρ hρ ν K n a k).symm

/-- Generation-`n` expected count of type `k` from a single type-`i` particle in the
truncated process: `E_i[Z_n^{(K)}(k)] = urnMatrixPowTrunc n i k`. -/
theorem bpTrajectoryTrunc_count_expectation (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (n i k : ℕ) :
    ∫⁻ Z, ((Z n).count k : ℝ≥0∞) ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      urnMatrixPowTrunc ρ hρ ν K n i k := by
  unfold bpTrajectoryTrunc
  simpa using trajFrom_bpTrunc_count_expectation ρ hρ ν K n [i] k

/-- The length of a list is the sum of its type counts. -/
theorem list_length_eq_tsum_count_trunc (L : List ℕ) :
    (L.length : ℝ≥0∞) = ∑' k : ℕ, (L.count k : ℝ≥0∞) := by
  simpa using list_map_sum_eq_tsum_count L (fun _ => (1 : ℝ≥0∞))

/-- Generation-`n` expected population of the truncated process:
`E_i[|Z_n^{(K)}|] = ∑_k urnMatrixPowTrunc n i k`. -/
theorem bpTrajectoryTrunc_length (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ) (i n : ℕ) :
    ∫⁻ Z, ((Z n).length : ℝ≥0∞) ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      ∑' k : ℕ, urnMatrixPowTrunc ρ hρ ν K n i k := by
  have hcongr : ∫⁻ Z, ((Z n).length : ℝ≥0∞) ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      ∫⁻ Z, (∑' k : ℕ, ((Z n).count k : ℝ≥0∞)) ∂(bpTrajectoryTrunc ρ hρ ν K i) :=
    lintegral_congr fun Z => list_length_eq_tsum_count_trunc (Z n)
  rw [hcongr, lintegral_tsum]
  · exact tsum_congr fun k => bpTrajectoryTrunc_count_expectation ρ hρ ν K n i k
  · intro k
    exact (((Measurable.of_discrete (f := fun L : List ℕ => (L.count k : ℝ≥0∞))).comp
      (measurable_pi_apply n))).aemeasurable

end EJP.P25_EJP1460
