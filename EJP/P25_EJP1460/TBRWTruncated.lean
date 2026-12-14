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
- `offspringPMFTrunc`: the offspring law with types `> K` filtered out;
- `offspringPMFTrunc_length_sq_le`: since `t ≥ 1`, the squared number of surviving
  children is at most `(∑ t^y)^2`, so the truncated children's second moment obeys the
  same `ρ^i` bound.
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

/-- The type-truncated offspring law: children of type `> K` are killed. -/
@[expose] noncomputable def offspringPMFTrunc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K i : ℕ) : PMF (List ℕ) :=
  (offspringPMF ρ hρ ν i).map (List.filter fun y => decide (y ≤ K))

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
  rw [offspringPMFTrunc, tsum_pmf_map_mul]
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

end EJP.P25_EJP1460
