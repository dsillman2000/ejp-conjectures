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
- `bpTrajectoryTrunc_length`: `E_i[|Z_n^{(K)}|] = ∑_k urnMatrixPowTrunc n i k`;
- `bpStepFunc`: the one-step quadratic functional
  `Q_f(s) = ∑_{s'} step s s' * (∑_{y ∈ s'} f y)^2`;
- `bpStepFunc_cons`: the branching decomposition
  `Q_f(i :: rest) = Q_f [i] + 2 (M f i) (M f rest) + Q_f rest` where
  `M f s = ∑_{y ∈ s} E[# y children] f y`;
- `bpStepFunc_le`: iterating the decomposition gives
  `Q_f(s) ≤ (M f s)^2 + ∑_{i ∈ s} Q_f [i]`,
  the list-level quadratic bound behind the telescoping second moment;
- `bpRowMass`: the generation mean `A_r(i) = ∑_k urnMatrixPowTrunc r i k`;
- `bpIncrement`: the one-gen quadratic increment `P_r(i) = E_i[(∑ A_r)^2]`;
- `bpSecondBound`: the recursive second-moment envelope `B_0 = 1`,
  `B_{r+1}(i) = ∑_k urnMatrixTrunc i k B_r(k) + P_r(i)`;
- `lintegral_bpTrajectoryTrunc_length_sq_le`: for every state list `s`,
  `∫⁻ |Z_r^{(K)}|² ≤ ∑_{i ∈ s} B_r(i) + (∑_{i ∈ s} A_r(i))²`, proved by
  induction on `r` using the one-step decomposition above;
- `offspringPMFTrunc_weighted_sq_le`: the `t^y`-weighted offspring second moment;
- `bpIncrement_le`: `P_r(i) ≤ ofReal (C² C₂ ρ^i)` using `A_r(y) ≤ C t^y` and the
  weighted offspring second moment;
- `tsum_ofReal_piK_mul_urnMatrixTrunc_le`: the partial left-eigenvector bound
  `∑'_i π_K(i) urnMatrixTrunc i k ≤ π_K(k)`;
- `piKWeightedBound`, `piKWeightedIncrement`: the `π_K`-weighted sums of `B_r` and `P_r`;
- `piKWeightedBound_succ_le`: telescoping recurrence
  `S_{r+1} ≤ S_r + I_r` via the partial eigenvector bound;
- `piKWeightedBound_le`: `S_r ≤ 1 + r · (ofReal (C² C₂) · (K+1))` for all `r`;
- `piKWeightedRowsSq_le` (`piKWeightedRowMassSq_le`): the singleton extra term
  `∑_i π_K(i) A_r(i)² ≤ ofReal (C² / (1 - t²/ρ)) = O(1)`;
- `piKWeightedSecondMoment_le` and `piKWeightedSecondMoment_le_dlogd`:
  combining the trajectory second-moment bound at `s = [i]` gives
  `E_{π_K}[|Z_d^{(K)}|²] ≤ 1 + d · (ofReal (C² C₂) · (K+1)) + O(1)`,
  i.e. `O(d log d)` for `K = ⌈C₀ log d⌉`;
- `bpTrajectoryTruncPiK`: the mixture trajectory law with initial type drawn from
  `π_K`, `Measure.sum (fun i => ofReal (π_K i) • bpTrajectoryTrunc i)`;
- `lintegral_bpTrajectoryTruncPiK`, `integral_length_bpTrajectoryTruncPiK`,
  `integral_length_sq_bpTrajectoryTruncPiK`: its lintegrals/integrals are the
  `π_K`-weighted sums, yielding real Bochner moment formulas;
- `lintegral_ofReal_length_sq_bpTrajectoryTruncPiK` and
  `integrable_length_sq_bpTrajectoryTruncPiK`: the squared population is
  integrable once `piKWeightedSecondMoment < ⊤`, ready for Paley–Zygmund;
- `paleyZygmund_bpLength_piK`: for `c ≥ 0`, if the first moment of the mixture
  population is at least `c`, then
  `c² ≤ P_{π_K}(Z_d^{(K)} ≠ []) · (E_{π_K}[|Z_d^{(K)}|²])`;
- `piKWeightedSecondMoment_lt_top`: the weighted second moment is finite;
- `bpFullRowMass`, `bpFullRowMass_succ_left`: the full-matrix generation mean
  `u_d(i) = ∑_k M^d_{i,k}` and its left-step recurrence;
- `tsum_ofReal_piK_mul_urnMatrixEntry_le`: the partial left-eigenvector bound
  `∑_i π_K(i) M_{i,j} ≤ Z_K⁻¹ ρ^{-j}`;
- `piKFullFirstMoment_le`: the subtraction-free `ℝ≥0∞` induction showing, for
  every `w ≤ π_K`,
  `∑_i w_i u_d(i) ≤ ∑_i w_i v_d(i) + d · ofReal (C (t/ρ)^{K+1}/(1-t/ρ))`,
  where `v_d` is the truncated row mass;
- `ofReal_piKFirstMoment_le_fullWeighted`: `piKFirstMoment` is below the full
  weighted row sum, so combining the two gives the killed first moment;
- `tendsto_d_mul_pow_ceil_log_zero` and `eventually_d_mul_loss_le_quarter`:
  for `c · log(ρ/t) > 1`, the `d`-fold loss `d · ofReal (C (t/ρ)^{K+1}/(1-t/ρ))`
  is eventually at most `1/4` for `K = ⌈c log d⌉`;
- `piKWeightedFirstMoment_ge_quarter`: eventually the killed first moment is
  at least `1/4`, combining `piKFirstMoment_ge_half`, `piKFullFirstMoment_le`,
  and `ofReal_piKFirstMoment_le_fullWeighted`;
- `piKWeightedFirstMoment_lt_top`: the weighted first moment is finite;
- `eventually_quarter_le_integral_length`: eventually the real first moment on
  `bpTrajectoryTruncPiK` is at least `1/4`;
- `eventually_paleyZygmund_survival`: eventually
  `1/16 ≤ P_{π_K}(Z_d^{(K)} ≠ []) · E_{π_K}[|Z_d^{(K)}|²]` for `K = ⌈c log d⌉`
  and `c · log(ρ/t) > 1`;
- `eventually_secondMoment_toReal_le`: the real weighted second moment is
  eventually at most `M · d log d` with `M = 3 (1 + E + D (c+2))`;
- `eventually_survival_mul_dlogd_ge`: eventually
  `1/(16 M) ≤ P_{π_K}(Z_d^{(K)} ≠ []) · (d log d)`, the explicit
  `c'/(d log d)` survival lower bound for the truncated process;
- `stepFull_sublist_sum`, `stepMix_sublist_sum`: one-step kernel domination
  under `List.Sublist` (full-vs-full and truncated-vs-full), by induction on
  the sublist relation;
- `survTruncE`, `survFullE`: survival probabilities as lintegrals of the
  generation-`d` non-emptiness indicator, with one-step Markov recursions;
- `surv_trunc_dom_full`: simultaneous induction giving
  `survTruncE K d s₁ ≤ survFullE d s₂` whenever `s₁ <+ s₂`;
- `piInf`, `bpTrajectoryPi`: the normalised full left-eigenvector mixture
  with weights `(1 - ρ⁻¹) ρ^{-i}` and its mixture trajectory law;
- `measure_bpTrajectoryTruncPiK_length_ne_zero`,
  `measure_bpTrajectoryPi_length_ne_zero`: event measures as weighted sums of
  survival probabilities;
- `eventual_factor_ge_half`, `measureReal_trunc_le_two_mul_pi`: for
  `K = ⌈c log d⌉` eventually `P_{π_K}(trunc) ≤ 2 P_π(full)`;
- `eventually_full_survival_mul_dlogd_ge` and
  `eventually_full_survival_nonempty_mul_dlogd_ge`: the full-process survival
  bound `c'/(d log d)` for `P_π(Z_d ≠ [])`, closing Milestone 4A-3.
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

theorem list_map_sum_eq_tsum_count (s : List ℕ) (f : ℕ → ℝ≥0∞) :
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

theorem urnMatrixPowTrunc_succ_left (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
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

theorem tsum_pmf_bind_mul {α β : Type*} (p : PMF α) (q : α → PMF β) (G : β → ℝ≥0∞) :
    (∑' b : β, (p.bind q) b * G b) = ∑' a : α, p a * ∑' b : β, q a b * G b := by
  calc (∑' b : β, (p.bind q) b * G b)
      = ∑' b : β, (∑' a : α, p a * q a b) * G b := by
        refine tsum_congr fun b => ?_
        rw [PMF.bind_apply]
    _ = ∑' b : β, ∑' a : α, p a * q a b * G b := by
        refine tsum_congr fun b => ?_
        rw [ENNReal.tsum_mul_right]
    _ = ∑' a : α, ∑' b : β, p a * q a b * G b := tsum_comm
    _ = ∑' a : α, p a * ∑' b : β, q a b * G b := by
        refine tsum_congr fun a => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun b => ?_
        ring

theorem bpStepPMFTrunc_singleton (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K i : ℕ) :
    bpStepPMFTrunc ρ hρ ν K [i] = offspringPMFTrunc ρ hρ ν K i := by
  have h : bpStepPMFTrunc ρ hρ ν K [i] =
      (offspringPMFTrunc ρ hρ ν K i).bind
        (fun cs => PMF.map (fun rs => cs ++ rs) (PMF.pure [])) := rfl
  rw [h]
  simp [PMF.pure_map]

private lemma list_map_sum_tsum (s : List ℕ) (M : ℕ → ℕ → ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    (s.map fun i => ∑' k : ℕ, M i k * f k).sum
      = ∑' k : ℕ, (s.map fun i => M i k).sum * f k := by
  induction s with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← tsum_add]
    refine tsum_congr fun k => ?_
    rw [add_mul]

theorem tsum_step_map_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (s : List ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' s₁ : List ℕ, bpStepPMFTrunc ρ hρ ν K s s₁ * (s₁.map f).sum)
      = (s.map fun i => ∑' k : ℕ, urnMatrixTrunc ρ hρ ν K i k * f k).sum := by
  have hlist : ∀ s₁ : List ℕ, (s₁.map f).sum = ∑' k : ℕ, (s₁.count k : ℝ≥0∞) * f k :=
    fun s₁ => list_map_sum_eq_tsum_count s₁ f
  simp_rw [hlist]
  calc (∑' s₁ : List ℕ, bpStepPMFTrunc ρ hρ ν K s s₁ *
        ∑' k : ℕ, (s₁.count k : ℝ≥0∞) * f k)
      = ∑' s₁ : List ℕ, ∑' k : ℕ,
          bpStepPMFTrunc ρ hρ ν K s s₁ * ((s₁.count k : ℝ≥0∞) * f k) := by
        refine tsum_congr fun s₁ => ?_
        rw [ENNReal.tsum_mul_left]
    _ = ∑' k : ℕ, ∑' s₁ : List ℕ,
          bpStepPMFTrunc ρ hρ ν K s s₁ * ((s₁.count k : ℝ≥0∞) * f k) := tsum_comm
    _ = ∑' k : ℕ, (∑' s₁ : List ℕ,
          bpStepPMFTrunc ρ hρ ν K s s₁ * (s₁.count k : ℝ≥0∞)) * f k := by
        refine tsum_congr fun k => ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun s₁ => ?_
        ring
    _ = ∑' k : ℕ, (s.map fun i => urnMatrixTrunc ρ hρ ν K i k).sum * f k := by
        simp_rw [bpStepPMFTrunc_count_expectation]
    _ = (s.map fun i => ∑' k : ℕ, urnMatrixTrunc ρ hρ ν K i k * f k).sum :=
        (list_map_sum_tsum s (fun i k => urnMatrixTrunc ρ hρ ν K i k) f).symm

@[expose] noncomputable def bpStepFunc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (f : ℕ → ℝ≥0∞) (s : List ℕ) : ℝ≥0∞ :=
  ∑' s₁ : List ℕ, bpStepPMFTrunc ρ hρ ν K s s₁ * ((s₁.map f).sum) ^ 2

theorem bpStepFunc_singleton (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (f : ℕ → ℝ≥0∞) (i : ℕ) :
    bpStepFunc ρ hρ ν K f [i] =
      ∑' cs : List ℕ, offspringPMFTrunc ρ hρ ν K i cs * ((cs.map f).sum) ^ 2 := by
  unfold bpStepFunc
  rw [bpStepPMFTrunc_singleton]

private lemma sum_step_shift (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (f : ℕ → ℝ≥0∞) (i : ℕ) :
    (∑' s₁ : List ℕ, bpStepPMFTrunc ρ hρ ν K [i] s₁ * (s₁.map f).sum)
      = ∑' k : ℕ, urnMatrixTrunc ρ hρ ν K i k * f k := by
  have h := tsum_step_map_sum ρ hρ ν K [i] f
  simpa using h

theorem bpStepFunc_cons (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (f : ℕ → ℝ≥0∞) (i : ℕ) (rest : List ℕ) :
    bpStepFunc ρ hρ ν K f (i :: rest) =
      bpStepFunc ρ hρ ν K f [i]
        + 2 * (∑' k : ℕ, urnMatrixTrunc ρ hρ ν K i k * f k)
            * (∑' s₁ : List ℕ, bpStepPMFTrunc ρ hρ ν K rest s₁ * (s₁.map f).sum)
        + bpStepFunc ρ hρ ν K f rest := by
  set p := offspringPMFTrunc ρ hρ ν K i with hp_def
  set step := bpStepPMFTrunc ρ hρ ν K with hstep_def
  set X : List ℕ → ℝ≥0∞ := fun s₁ => (s₁.map f).sum with hX_def
  have hstep : step (i :: rest) = p.bind (fun cs => (step rest).map (fun rs => cs ++ rs)) := rfl
  have hQ : bpStepFunc ρ hρ ν K f (i :: rest)
      = ∑' cs : List ℕ, p cs * ∑' rs : List ℕ, step rest rs * (X cs + X rs) ^ 2 := by
    unfold bpStepFunc
    change (∑' s₁ : List ℕ, step (i :: rest) s₁ * X s₁ ^ 2) = _
    rw [hstep, tsum_pmf_bind_mul]
    refine tsum_congr fun cs => ?_
    refine congrArg (p cs * ·) ?_
    rw [tsum_pmf_map_mul]
    refine tsum_congr fun rs => ?_
    congr 2
    simp only [hX_def]
    rw [List.map_append, List.sum_append]
  have hinner : ∀ cs : List ℕ,
      (∑' rs : List ℕ, step rest rs * (X cs + X rs) ^ 2)
        = (X cs) ^ 2 + 2 * X cs * (∑' rs : List ℕ, step rest rs * X rs)
            + bpStepFunc ρ hρ ν K f rest := by
    intro cs
    have hexp : ∀ rs : List ℕ,
        step rest rs * (X cs + X rs) ^ 2
          = step rest rs * (X cs) ^ 2 + step rest rs * (2 * X cs * X rs)
              + step rest rs * (X rs) ^ 2 := by
      intro rs
      ring
    simp_rw [hexp]
    rw [tsum_add, tsum_add]
    have h1 : (∑' rs : List ℕ, step rest rs * (X cs) ^ 2) = (X cs) ^ 2 := by
      rw [ENNReal.tsum_mul_right, (step rest).tsum_coe, one_mul]
    have h2 : (∑' rs : List ℕ, step rest rs * (2 * X cs * X rs))
        = 2 * X cs * (∑' rs : List ℕ, step rest rs * X rs) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun rs => ?_
      ring
    have h3 : (∑' rs : List ℕ, step rest rs * (X rs) ^ 2) = bpStepFunc ρ hρ ν K f rest := by
      rfl
    rw [h1, h2, h3]
  rw [hQ]
  simp_rw [hinner]
  set Mi := ∑' cs : List ℕ, p cs * X cs with hMi_def
  set Mrest := ∑' rs : List ℕ, step rest rs * X rs with hMrest_def
  set Qrest := bpStepFunc ρ hρ ν K f rest with hQrest_def
  have hdist : ∀ cs : List ℕ,
      p cs * (X cs ^ 2 + 2 * X cs * Mrest + Qrest)
        = p cs * (X cs) ^ 2 + p cs * (2 * X cs * Mrest) + p cs * Qrest := by
    intro cs; ring
  simp_rw [hdist]
  rw [tsum_add, tsum_add]
  have h0 : (∑' cs : List ℕ, p cs * (X cs) ^ 2) = bpStepFunc ρ hρ ν K f [i] := by
    rw [bpStepFunc_singleton]
  have h1 : (∑' cs : List ℕ, p cs * (2 * X cs * Mrest)) = 2 * Mi * Mrest := by
    simp_rw [show ∀ cs : List ℕ, p cs * (2 * X cs * Mrest) = (p cs * (2 * X cs)) * Mrest
      from fun cs => by ring]
    rw [ENNReal.tsum_mul_right]
    congr 1
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun cs => ?_
    ring
  have h2 : (∑' cs : List ℕ, p cs * Qrest) = Qrest := by
    rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  rw [h0, h1, h2]
  have hMi : Mi = ∑' k : ℕ, urnMatrixTrunc ρ hρ ν K i k * f k := by
    rw [hMi_def, hp_def]
    change (∑' s₁ : List ℕ, offspringPMFTrunc ρ hρ ν K i s₁ * (s₁.map f).sum) =
      ∑' k : ℕ, urnMatrixTrunc ρ hρ ν K i k * f k
    rw [← bpStepPMFTrunc_singleton ρ hρ ν K i]
    exact sum_step_shift ρ hρ ν K f i
  rw [hMi]

theorem bpStepFunc_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (f : ℕ → ℝ≥0∞) (s : List ℕ) :
    bpStepFunc ρ hρ ν K f s ≤
      ((s.map fun i => ∑' k : ℕ, urnMatrixTrunc ρ hρ ν K i k * f k).sum) ^ 2
        + (s.map fun i => bpStepFunc ρ hρ ν K f [i]).sum := by
  induction s with
  | nil =>
      have h : bpStepFunc ρ hρ ν K f [] = 0 := by
        unfold bpStepFunc
        rw [show bpStepPMFTrunc ρ hρ ν K [] = PMF.pure [] from rfl]
        rw [tsum_eq_single []]
        · simp
        · intro s₁ hs₁
          simp [PMF.pure_apply, hs₁]
      rw [h]
      simp
  | cons i rest ih =>
      rw [bpStepFunc_cons, tsum_step_map_sum ρ hρ ν K rest f]
      simp only [List.map_cons, List.sum_cons]
      set Mi := ∑' k : ℕ, urnMatrixTrunc ρ hρ ν K i k * f k with hMi_def
      set Mrest := (rest.map fun j => ∑' k : ℕ, urnMatrixTrunc ρ hρ ν K j k * f k).sum
      set Qi := bpStepFunc ρ hρ ν K f [i]
      set Prest := (rest.map fun j => bpStepFunc ρ hρ ν K f [j]).sum
      have hsq : (Mi + Mrest) ^ 2 = Mi ^ 2 + 2 * Mi * Mrest + Mrest ^ 2 := by ring
      rw [hsq]
      calc Qi + 2 * Mi * Mrest + bpStepFunc ρ hρ ν K f rest
          ≤ Qi + 2 * Mi * Mrest + (Mrest ^ 2 + Prest) := by
            gcongr
        _ ≤ (Mi ^ 2 + Qi) + 2 * Mi * Mrest + Mrest ^ 2 + Prest := by
            have hle : Qi ≤ Mi ^ 2 + Qi := le_add_self
            calc Qi + 2 * Mi * Mrest + (Mrest ^ 2 + Prest)
                = Qi + (2 * Mi * Mrest + (Mrest ^ 2 + Prest)) := by ring
              _ ≤ (Mi ^ 2 + Qi) + (2 * Mi * Mrest + (Mrest ^ 2 + Prest)) :=
                  add_le_add_left hle _
              _ = (Mi ^ 2 + Qi) + 2 * Mi * Mrest + Mrest ^ 2 + Prest := by ring
        _ = (Mi ^ 2 + 2 * Mi * Mrest + Mrest ^ 2) + (Qi + Prest) := by ring

@[expose] noncomputable def bpRowMass (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ) (r i : ℕ) :
    ℝ≥0∞ :=
  ∑' k : ℕ, urnMatrixPowTrunc ρ hρ ν K r i k

@[expose] noncomputable def bpIncrement (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ) (r i : ℕ) :
    ℝ≥0∞ :=
  ∑' cs : List ℕ, offspringPMFTrunc ρ hρ ν K i cs *
    ((cs.map fun k => bpRowMass ρ hρ ν K r k).sum) ^ 2

@[expose] noncomputable def bpSecondBound (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ) :
    ℕ → ℕ → ℝ≥0∞
  | 0, _ => 1
  | r + 1, i =>
      (∑' k : ℕ, urnMatrixTrunc ρ hρ ν K i k * bpSecondBound ρ hρ ν K r k)
        + bpIncrement ρ hρ ν K r i

theorem bpRowMass_succ (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K r i : ℕ) :
    bpRowMass ρ hρ ν K (r + 1) i =
      ∑' k : ℕ, urnMatrixTrunc ρ hρ ν K i k * bpRowMass ρ hρ ν K r k := by
  unfold bpRowMass
  simp_rw [urnMatrixPowTrunc_succ_left]
  rw [tsum_comm]
  refine tsum_congr fun j => ?_
  rw [ENNReal.tsum_mul_left]

theorem bpStepFunc_rowMass_singleton (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K r i : ℕ) :
    bpStepFunc ρ hρ ν K (fun k => bpRowMass ρ hρ ν K r k) [i] =
      bpIncrement ρ hρ ν K r i := by
  rw [bpStepFunc_singleton]
  rfl

theorem bpStepFunc_rowMass_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K r : ℕ) (s : List ℕ) :
    bpStepFunc ρ hρ ν K (fun k => bpRowMass ρ hρ ν K r k) s ≤
      ((s.map fun i => bpRowMass ρ hρ ν K (r + 1) i).sum) ^ 2
        + (s.map fun i => bpIncrement ρ hρ ν K r i).sum := by
  have h := bpStepFunc_le ρ hρ ν K (fun k => bpRowMass ρ hρ ν K r k) s
  refine h.trans (le_of_eq ?_)
  have h1 : ∀ i, (∑' k : ℕ, urnMatrixTrunc ρ hρ ν K i k * bpRowMass ρ hρ ν K r k)
      = bpRowMass ρ hρ ν K (r + 1) i := fun i => (bpRowMass_succ ρ hρ ν K r i).symm
  have h2 : ∀ i, bpStepFunc ρ hρ ν K (fun k => bpRowMass ρ hρ ν K r k) [i]
      = bpIncrement ρ hρ ν K r i := fun i =>
    bpStepFunc_rowMass_singleton ρ hρ ν K r i
  simp only [h1, h2]

private lemma list_sum_map_one (s : List ℕ) :
    (s.map fun _ => (1 : ℝ≥0∞)).sum = (s.length : ℝ≥0∞) := by
  induction s with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact add_comm _ _

theorem lintegral_bpTrajectoryTrunc_length_sq_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ) :
    ∀ (r : ℕ) (s : List ℕ),
      ∫⁻ Z, ((Z r).length : ℝ≥0∞) ^ 2 ∂(trajFrom (bpStepPMFTrunc ρ hρ ν K) s)
        ≤ (s.map fun i => bpSecondBound ρ hρ ν K r i).sum
            + ((s.map fun i => bpRowMass ρ hρ ν K r i).sum) ^ 2 := by
  intro r
  induction r with
  | zero =>
    intro s
    have hae : ∀ᵐ Z ∂(trajFrom (bpStepPMFTrunc ρ hρ ν K) s),
        ((Z 0).length : ℝ≥0∞) ^ 2 = ((s.length : ℕ) : ℝ≥0∞) ^ 2 := by
      filter_upwards [trajFrom_ae_zero (bpStepPMFTrunc ρ hρ ν K) s] with Z hZ
      rw [hZ]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
    have hB0 : ∀ i, bpSecondBound ρ hρ ν K 0 i = 1 := fun i => rfl
    have hA0 : ∀ i, bpRowMass ρ hρ ν K 0 i = 1 := by
      intro i
      unfold bpRowMass
      have hfun : (fun k : ℕ => urnMatrixPowTrunc ρ hρ ν K 0 i k) =
          fun k => if i = k then 1 else 0 := by
        funext k
        rfl
      rw [hfun, tsum_eq_single i]
      · simp
      · intro k hk
        have hki : ¬ (i = k) := fun h => hk h.symm
        simp [hki]
    simp only [hB0, hA0]
    rw [list_sum_map_one s]
    exact (le_add_self : (((s.length : ℕ) : ℝ≥0∞) ^ 2) ≤
      ((s.length : ℕ) : ℝ≥0∞) + (((s.length : ℕ) : ℝ≥0∞) ^ 2))
  | succ r ih =>
    intro s
    have hm : Measurable fun Z : ℕ → List ℕ => ((Z (r + 1)).length : ℝ≥0∞) ^ 2 :=
      (Measurable.of_discrete (f := fun L : List ℕ => ((L.length : ℕ) : ℝ≥0∞) ^ 2)).comp
        (measurable_pi_apply (r + 1))
    rw [lintegral_trajFrom (bpStepPMFTrunc ρ hρ ν K) s hm]
    have hg : ∀ s₁ : List ℕ,
        (∫⁻ y, (((mcCons s y) (r + 1)).length : ℝ≥0∞) ^ 2
            ∂(trajFrom (bpStepPMFTrunc ρ hρ ν K) s₁))
          = ∫⁻ y, ((y r).length : ℝ≥0∞) ^ 2
            ∂(trajFrom (bpStepPMFTrunc ρ hρ ν K) s₁) := by
      intro s₁
      rfl
    simp_rw [hg]
    calc (∑' s₁ : List ℕ, bpStepPMFTrunc ρ hρ ν K s s₁ *
          ∫⁻ y, ((y r).length : ℝ≥0∞) ^ 2 ∂(trajFrom (bpStepPMFTrunc ρ hρ ν K) s₁))
        ≤ ∑' s₁ : List ℕ, bpStepPMFTrunc ρ hρ ν K s s₁ *
            ((s₁.map fun i => bpSecondBound ρ hρ ν K r i).sum
              + ((s₁.map fun i => bpRowMass ρ hρ ν K r i).sum) ^ 2) := by
          refine tsum_le_tsum fun s₁ => ?_
          exact mul_le_mul' le_rfl (ih s₁)
      _ = (∑' s₁ : List ℕ, bpStepPMFTrunc ρ hρ ν K s s₁ *
              (s₁.map fun i => bpSecondBound ρ hρ ν K r i).sum)
            + (∑' s₁ : List ℕ, bpStepPMFTrunc ρ hρ ν K s s₁ *
              ((s₁.map fun i => bpRowMass ρ hρ ν K r i).sum) ^ 2) := by
          rw [← tsum_add]
          refine tsum_congr fun s₁ => ?_
          rw [mul_add]
      _ = (s.map fun i => ∑' k : ℕ,
              urnMatrixTrunc ρ hρ ν K i k * bpSecondBound ρ hρ ν K r k).sum
            + bpStepFunc ρ hρ ν K (fun k => bpRowMass ρ hρ ν K r k) s := by
          rw [tsum_step_map_sum ρ hρ ν K s (fun k => bpSecondBound ρ hρ ν K r k)]
          rfl
      _ ≤ (s.map fun i => ∑' k : ℕ,
              urnMatrixTrunc ρ hρ ν K i k * bpSecondBound ρ hρ ν K r k).sum
            + (((s.map fun i => bpRowMass ρ hρ ν K (r + 1) i).sum) ^ 2
              + (s.map fun i => bpIncrement ρ hρ ν K r i).sum) := by
          gcongr
          exact bpStepFunc_rowMass_le ρ hρ ν K r s
      _ = (s.map fun i => bpSecondBound ρ hρ ν K (r + 1) i).sum
            + ((s.map fun i => bpRowMass ρ hρ ν K (r + 1) i).sum) ^ 2 := by
          have hsplit : (s.map fun i => bpSecondBound ρ hρ ν K (r + 1) i).sum
              = (s.map fun i => ∑' k : ℕ,
                    urnMatrixTrunc ρ hρ ν K i k * bpSecondBound ρ hρ ν K r k).sum
                  + (s.map fun i => bpIncrement ρ hρ ν K r i).sum := by
            rw [← List.sum_map_add]
            rfl
          rw [hsplit]
          ring

private lemma list_sum_map_nonneg (s : List ℕ) {g : ℕ → ℝ} (hg : ∀ y, 0 ≤ g y) :
    0 ≤ (s.map g).sum := by
  induction s with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hg a) ih

private lemma list_sum_pow_filter_le (t : ℝ) (ht : 0 ≤ t) (p : ℕ → Bool) (cs : List ℕ) :
    ((cs.filter p).map fun y => t ^ y).sum ≤ (cs.map fun y => t ^ y).sum := by
  induction cs with
  | nil => simp
  | cons a rest ih =>
    rw [List.filter_cons]
    by_cases ha : p a = true
    · rw [ite_eq_left ha]
      simp only [List.map_cons, List.sum_cons]
      linarith [ih]
    · rw [ite_eq_right (by simp [ha])]
      simp only [List.map_cons, List.sum_cons]
      have h0 : 0 ≤ t ^ a := pow_nonneg ht a
      linarith [ih]

private lemma list_sum_map_ofReal (s : List ℕ) (g : ℕ → ℝ) (hg : ∀ y, 0 ≤ g y) :
    (s.map fun y => ENNReal.ofReal (g y)).sum = ENNReal.ofReal ((s.map g).sum) := by
  induction s with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [ENNReal.ofReal_add (hg a) (list_sum_map_nonneg rest hg)]

private lemma list_sum_map_mono {f g : ℕ → ℝ≥0∞} (h : ∀ y, f y ≤ g y) (cs : List ℕ) :
    (cs.map f).sum ≤ (cs.map g).sum := by
  induction cs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a) ih

theorem offspringPMFTrunc_weighted_sq_le {m m₂ t ρ κ k1 a : ℝ} (ν : PMF ℕ)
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
        ENNReal.ofReal (((cs.map fun y => t ^ y).sum) ^ 2))
      ≤ ENNReal.ofReal (2 * max 1 (κ ^ 2) * a ^ 2 * ρ ^ i) := by
  unfold offspringPMFTrunc
  by_cases hi : i ≤ K
  · rw [ite_eq_left hi, tsum_pmf_map_mul]
    have hstep : ∀ cs : List ℕ,
        offspringPMF ρ hρpos ν i cs *
          ENNReal.ofReal ((((cs.filter fun y => decide (y ≤ K)).map fun y => t ^ y).sum) ^ 2)
        ≤ offspringPMF ρ hρpos ν i cs *
          ENNReal.ofReal (((cs.map fun y => t ^ y).sum) ^ 2) := by
      intro cs
      refine mul_le_mul' le_rfl ?_
      have hle := list_sum_pow_filter_le t (by linarith) (fun y => decide (y ≤ K)) cs
      have h0 : 0 ≤ ((cs.filter fun y => decide (y ≤ K)).map fun y => t ^ y).sum :=
        list_sum_map_nonneg _ (fun y => pow_nonneg (by linarith : (0 : ℝ) ≤ t) y)
      refine ENNReal.ofReal_le_ofReal ?_
      have h := mul_self_le_mul_self h0 hle
      simpa [sq] using h
    refine (tsum_le_tsum fun cs => hstep cs).trans ?_
    exact offspringPMF_weighted_sq_le ν hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond
      hmean_top hsecond_top hconst ha i
  · rw [ite_eq_right hi]
    have hzero : (∑' cs : List ℕ, (PMF.pure ([] : List ℕ)) cs *
        ENNReal.ofReal (((cs.map fun y => t ^ y).sum) ^ 2)) = 0 := by
      rw [tsum_eq_single []]
      · simp
      · intro cs hcs
        simp [PMF.pure_apply, hcs]
    rw [hzero]
    exact zero_le

theorem bpIncrement_le {m m₂ t ρ κ k1 a C : ℝ} (ν : PMF ℕ) (K : ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (r i : ℕ) :
    bpIncrement ρ hρpos ν K r i ≤
      ENNReal.ofReal (C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) * ρ ^ i) := by
  have ht0 : 0 ≤ t := by linarith
  have hA : ∀ y : ℕ, bpRowMass ρ hρpos ν K r y ≤ ENNReal.ofReal (C * t ^ y) := by
    intro y
    unfold bpRowMass
    exact tsum_urnMatrixPowTrunc_le_rowBound hρpos ν K hC r y
  have hsumle : ∀ cs : List ℕ,
      (cs.map fun k => bpRowMass ρ hρpos ν K r k).sum
        ≤ ENNReal.ofReal (C * (cs.map fun y => t ^ y).sum) := by
    intro cs
    refine (list_sum_map_mono hA cs).trans (le_of_eq ?_)
    rw [list_sum_map_ofReal cs (fun y => C * t ^ y)
      (fun y => mul_nonneg hC0 (pow_nonneg ht0 y))]
    congr 1
    rw [List.sum_map_mul_left]
  have hsq : ∀ cs : List ℕ,
      ((cs.map fun k => bpRowMass ρ hρpos ν K r k).sum) ^ 2
        ≤ ENNReal.ofReal (C ^ 2) *
            ENNReal.ofReal (((cs.map fun y => t ^ y).sum) ^ 2) := by
    intro cs
    have hS : 0 ≤ (cs.map fun y => t ^ y).sum :=
      list_sum_map_nonneg cs (fun y => pow_nonneg ht0 y)
    have hCS : 0 ≤ C * (cs.map fun y => t ^ y).sum := mul_nonneg hC0 hS
    have h0 : (0 : ℝ≥0∞) ≤ (cs.map fun k => bpRowMass ρ hρpos ν K r k).sum := zero_le
    calc ((cs.map fun k => bpRowMass ρ hρpos ν K r k).sum) ^ 2
        ≤ (ENNReal.ofReal (C * (cs.map fun y => t ^ y).sum)) ^ 2 := by
            have h := mul_self_le_mul_self h0 (hsumle cs)
            simpa [sq] using h
      _ = ENNReal.ofReal ((C * (cs.map fun y => t ^ y).sum) ^ 2) :=
            (ENNReal.ofReal_pow hCS 2).symm
      _ = ENNReal.ofReal (C ^ 2 * ((cs.map fun y => t ^ y).sum) ^ 2) := by
            rw [mul_pow]
      _ = ENNReal.ofReal (C ^ 2) *
            ENNReal.ofReal (((cs.map fun y => t ^ y).sum) ^ 2) :=
            ENNReal.ofReal_mul (sq_nonneg C)
  have hInc : bpIncrement ρ hρpos ν K r i
      ≤ ENNReal.ofReal (C ^ 2) *
          (∑' cs : List ℕ, offspringPMFTrunc ρ hρpos ν K i cs *
            ENNReal.ofReal (((cs.map fun y => t ^ y).sum) ^ 2)) := by
    unfold bpIncrement
    calc (∑' cs : List ℕ, offspringPMFTrunc ρ hρpos ν K i cs *
          ((cs.map fun k => bpRowMass ρ hρpos ν K r k).sum) ^ 2)
        ≤ ∑' cs : List ℕ, offspringPMFTrunc ρ hρpos ν K i cs *
            (ENNReal.ofReal (C ^ 2) *
              ENNReal.ofReal (((cs.map fun y => t ^ y).sum) ^ 2)) := by
            refine tsum_le_tsum fun cs => ?_
            exact mul_le_mul' le_rfl (hsq cs)
      _ = ENNReal.ofReal (C ^ 2) *
            ∑' cs : List ℕ, offspringPMFTrunc ρ hρpos ν K i cs *
              ENNReal.ofReal (((cs.map fun y => t ^ y).sum) ^ 2) := by
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun cs => ?_
            ring
  refine hInc.trans ?_
  have hP := offspringPMFTrunc_weighted_sq_le ν (K := K) hm hρ hρpos ht1 ht ht2 hκ hk1
    hmean hsecond hmean_top hsecond_top hconst ha i
  have hmul : ENNReal.ofReal (C ^ 2) *
      (∑' cs : List ℕ, offspringPMFTrunc ρ hρpos ν K i cs *
        ENNReal.ofReal (((cs.map fun y => t ^ y).sum) ^ 2))
      ≤ ENNReal.ofReal (C ^ 2) *
        ENNReal.ofReal (2 * max 1 (κ ^ 2) * a ^ 2 * ρ ^ i) :=
    mul_le_mul' le_rfl hP
  refine hmul.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg C)]
  congr 1
  ring

theorem ofReal_piK_eq {ρ : ℝ} (hρ : 0 < ρ) (K i : ℕ) :
    ENNReal.ofReal (piK ρ K i) =
      if i ≤ K then
        ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j)⁻¹) *
          ENNReal.ofReal (ρ⁻¹ ^ i)
      else 0 := by
  by_cases hi : i ≤ K
  · rw [ite_eq_left hi, piK_of_le hi]
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hρ.le) i), mul_comm]
  · rw [ite_eq_right hi, piK_of_gt (by omega)]
    simp

theorem tsum_ofReal_piK_mul_urnMatrixTrunc_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) (K k : ℕ) :
    (∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * urnMatrixTrunc ρ hρ ν K i k)
      ≤ ENNReal.ofReal (piK ρ K k) := by
  set Z := ∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j with hZdef
  have hZpos : 0 < Z := by rw [hZdef]; exact piK_denom_pos hρ K
  have hZpow : ∀ i : ℕ, 0 ≤ ρ⁻¹ ^ i := fun i =>
    pow_nonneg (inv_nonneg.mpr hρ.le) i
  by_cases hk : k ≤ K
  · have hterm : ∀ i : ℕ, ENNReal.ofReal (piK ρ K i) * urnMatrixTrunc ρ hρ ν K i k =
        ENNReal.ofReal (Z⁻¹) *
          (if i ≤ K then ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i k else 0) := by
      intro i
      by_cases hi : i ≤ K
      · rw [piK_of_le hi, ite_eq_left hi]
        unfold urnMatrixTrunc
        rw [ite_eq_left (show i ≤ K ∧ k ≤ K from ⟨hi, hk⟩)]
        have hZeq : (∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j) = Z := hZdef.symm
        rw [hZeq, div_eq_mul_inv, ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hρ.le) i)]
        ring
      · rw [piK_of_gt (by omega), ite_eq_right hi]
        unfold urnMatrixTrunc
        rw [ite_eq_right (show ¬ (i ≤ K ∧ k ≤ K) from fun h => hi h.1)]
        simp
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left]
    have hfin : (∑' i : ℕ,
          if i ≤ K then ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i k else 0)
        = ∑ i ∈ Finset.range (K + 1),
            ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i k := by
      rw [tsum_eq_sum (s := Finset.range (K + 1))]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hiK : i ≤ K := by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact this
        rw [ite_eq_left hiK]
      · intro i hi
        have hgt : K < i := by
          have := Finset.mem_range.not.mp hi
          omega
        have hnot : ¬ i ≤ K := by omega
        rw [ite_eq_right hnot]
    rw [hfin]
    have hle : (∑ i ∈ Finset.range (K + 1),
          ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i k)
        ≤ ENNReal.ofReal (ρ⁻¹ ^ k) := by
      have h1 := sum_le_tsum (Finset.range (K + 1))
        (f := fun i : ℕ => ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i k)
      have heig : (∑' i : ℕ, ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i k)
          = ENNReal.ofReal (ρ⁻¹ ^ k) := by
        have h := tsum_ofReal_mul_urnMatrixPow_eq hρ hν_summ hρν hm_pos hcrit 1 k
        simpa [urnMatrixPow_one] using h
      rw [heig] at h1
      exact h1
    calc ENNReal.ofReal (Z⁻¹) *
          (∑ i ∈ Finset.range (K + 1),
            ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i k)
        ≤ ENNReal.ofReal (Z⁻¹) * ENNReal.ofReal (ρ⁻¹ ^ k) :=
          mul_le_mul' le_rfl hle
      _ = ENNReal.ofReal (piK ρ K k) := by
          rw [piK_of_le hk, div_eq_mul_inv, ENNReal.ofReal_mul (hZpow k), mul_comm]
  · have hzero : ∀ i : ℕ, urnMatrixTrunc ρ hρ ν K i k = 0 := by
      intro i
      unfold urnMatrixTrunc
      rw [ite_eq_right (show ¬ (i ≤ K ∧ k ≤ K) from fun h => hk h.2)]
    simp_rw [hzero, mul_zero, tsum_zero]
    rw [piK_of_gt (by omega), ENNReal.ofReal_zero]


@[expose] noncomputable def piKWeightedBound (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (r : ℕ) : ℝ≥0∞ :=
  ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * bpSecondBound ρ hρ ν K r i

@[expose] noncomputable def piKWeightedIncrement (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (r : ℕ) : ℝ≥0∞ :=
  ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * bpIncrement ρ hρ ν K r i

theorem piKWeightedBound_succ_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (K r : ℕ) :
    piKWeightedBound ρ hρ ν K (r + 1) ≤
      piKWeightedBound ρ hρ ν K r + piKWeightedIncrement ρ hρ ν K r := by
  unfold piKWeightedBound piKWeightedIncrement
  have hstep : ∀ i : ℕ, bpSecondBound ρ hρ ν K (r + 1) i =
      (∑' k : ℕ, urnMatrixTrunc ρ hρ ν K i k * bpSecondBound ρ hρ ν K r k)
        + bpIncrement ρ hρ ν K r i := fun i => rfl
  simp_rw [hstep]
  have hdist : ∀ i : ℕ, ENNReal.ofReal (piK ρ K i) *
      ((∑' k : ℕ, urnMatrixTrunc ρ hρ ν K i k * bpSecondBound ρ hρ ν K r k)
        + bpIncrement ρ hρ ν K r i)
      = ENNReal.ofReal (piK ρ K i) *
          (∑' k : ℕ, urnMatrixTrunc ρ hρ ν K i k * bpSecondBound ρ hρ ν K r k)
        + ENNReal.ofReal (piK ρ K i) * bpIncrement ρ hρ ν K r i := fun i => mul_add _ _ _
  simp_rw [hdist]
  rw [tsum_add]
  refine add_le_add ?_ le_rfl
  calc (∑' i : ℕ, ENNReal.ofReal (piK ρ K i) *
        ∑' k : ℕ, urnMatrixTrunc ρ hρ ν K i k * bpSecondBound ρ hρ ν K r k)
      = ∑' i : ℕ, ∑' k : ℕ,
          ENNReal.ofReal (piK ρ K i) *
            (urnMatrixTrunc ρ hρ ν K i k * bpSecondBound ρ hρ ν K r k) := by
        refine tsum_congr fun i => ?_
        rw [ENNReal.tsum_mul_left]
    _ = ∑' k : ℕ, ∑' i : ℕ,
          ENNReal.ofReal (piK ρ K i) *
            (urnMatrixTrunc ρ hρ ν K i k * bpSecondBound ρ hρ ν K r k) := tsum_comm
    _ = ∑' k : ℕ, (∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * urnMatrixTrunc ρ hρ ν K i k)
          * bpSecondBound ρ hρ ν K r k := by
        refine tsum_congr fun k => ?_
        have hrw : ∀ i : ℕ,
            ENNReal.ofReal (piK ρ K i) *
              (urnMatrixTrunc ρ hρ ν K i k * bpSecondBound ρ hρ ν K r k)
            = (ENNReal.ofReal (piK ρ K i) * urnMatrixTrunc ρ hρ ν K i k)
              * bpSecondBound ρ hρ ν K r k := fun i => by ring
        simp_rw [hrw]
        rw [ENNReal.tsum_mul_right]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (piK ρ K k) * bpSecondBound ρ hρ ν K r k := by
        refine tsum_le_tsum fun k => ?_
        exact mul_le_mul' (tsum_ofReal_piK_mul_urnMatrixTrunc_le hρ hν_summ hρν hm_pos hcrit K k)
          le_rfl
    _ = piKWeightedBound ρ hρ ν K r := rfl


theorem tsum_ofReal_piK {ρ : ℝ} (hρ : 0 < ρ) (K : ℕ) :
    (∑' i : ℕ, ENNReal.ofReal (piK ρ K i)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => piK_nonneg hρ K i) (piK_summable ρ K),
    piK_tsum hρ K]
  simp

theorem piKWeightedBound_zero (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ) :
    piKWeightedBound ρ hρ ν K 0 = 1 := by
  unfold piKWeightedBound
  change (∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * 1) = 1
  simp_rw [mul_one]
  exact tsum_ofReal_piK hρ K

theorem piKWeightedIncrement_le {m m₂ t ρ κ k1 a C : ℝ} (ν : PMF ℕ) (K : ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (r : ℕ) :
    piKWeightedIncrement ρ hρpos ν K r ≤
      ENNReal.ofReal (C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2)) * ((K + 1 : ℕ) : ℝ≥0∞) := by
  unfold piKWeightedIncrement
  set D := C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) with hD
  have hD0 : 0 ≤ D := by
    rw [hD]
    have hmax : 0 ≤ max 1 (κ ^ 2) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hstep : ∀ i : ℕ, ENNReal.ofReal (piK ρ K i) * bpIncrement ρ hρpos ν K r i ≤
      ENNReal.ofReal (piK ρ K i) * ENNReal.ofReal (D * ρ ^ i) := by
    intro i
    refine mul_le_mul' le_rfl ?_
    have h := bpIncrement_le (ρ := ρ) ν K hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond
      hmean_top hsecond_top hconst ha hC0 hC r i
    simpa [hD] using h
  refine (tsum_le_tsum hstep).trans ?_
  set Z := ∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j with hZdef
  have hZpos : 0 < Z := by rw [hZdef]; exact piK_denom_pos hρpos K
  have hZ1 : 1 ≤ Z := by rw [hZdef]; exact one_le_piK_denom hρpos K
  have hterm : ∀ i : ℕ, ENNReal.ofReal (piK ρ K i) * ENNReal.ofReal (D * ρ ^ i) =
      if i ≤ K then ENNReal.ofReal (D * Z⁻¹) else 0 := by
    intro i
    by_cases hi : i ≤ K
    · rw [ite_eq_left hi, ← ENNReal.ofReal_mul (piK_nonneg hρpos K i)]
      congr 1
      rw [piK_of_le hi]
      have hZeq : (∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j) = Z := hZdef.symm
      rw [hZeq, div_eq_mul_inv]
      have hcancel : (1 / ρ : ℝ) ^ i * ρ ^ i = 1 := by
        rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero i hρpos.ne')]
      field_simp [hZpos.ne', pow_ne_zero i hρpos.ne']
      rw [hD]
      calc (1 / ρ : ℝ) ^ i * (C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2)) * ρ ^ i
          = (C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2)) * ((1 / ρ : ℝ) ^ i * ρ ^ i) := by ring
        _ = C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) := by rw [hcancel, mul_one]
    · rw [ite_eq_right hi, piK_of_gt (by omega), ENNReal.ofReal_zero, zero_mul]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (K + 1))]
  · have hsum_eq : (∑ b ∈ Finset.range (K + 1),
        if b ≤ K then ENNReal.ofReal (D * Z⁻¹) else 0)
        = ∑ _b ∈ Finset.range (K + 1), ENNReal.ofReal (D * Z⁻¹) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbK : b ≤ K := by
        have := Finset.mem_range.mp hb
        omega
      rw [ite_eq_left hbK]
    rw [hsum_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ((K + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (D * Z⁻¹)
        ≤ ((K + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal D := by
          refine mul_le_mul' le_rfl ?_
          apply ENNReal.ofReal_le_ofReal
          have hZi : Z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ1
          calc D * Z⁻¹ ≤ D * 1 := mul_le_mul_of_nonneg_left hZi hD0
            _ = D := mul_one D
      _ = ENNReal.ofReal D * ((K + 1 : ℕ) : ℝ≥0∞) := by rw [mul_comm]
  · intro i hi
    have hnot : ¬ i ≤ K := by
      have := Finset.mem_range.not.mp hi
      omega
    rw [ite_eq_right hnot]

theorem piKWeightedBound_le {m m₂ t ρ κ k1 a C : ℝ} (ν : PMF ℕ) (K : ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (r : ℕ) :
    piKWeightedBound ρ hρpos ν K r ≤
      1 + ((r : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal (C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2)) * ((K + 1 : ℕ) : ℝ≥0∞)) := by
  set M := ENNReal.ofReal (C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2)) * ((K + 1 : ℕ) : ℝ≥0∞)
  induction r with
  | zero =>
      rw [piKWeightedBound_zero]
      simp
  | succ r ih =>
      have hstep := piKWeightedBound_succ_le hρpos hν_summ hρν hm_pos hcrit K r
      have hI := piKWeightedIncrement_le ν K hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond
        hmean_top hsecond_top hconst ha hC0 hC r
      refine hstep.trans ?_
      change piKWeightedBound ρ hρpos ν K r + piKWeightedIncrement ρ hρpos ν K r ≤
        1 + ((r + 1 : ℕ) : ℝ≥0∞) * M
      calc piKWeightedBound ρ hρpos ν K r + piKWeightedIncrement ρ hρpos ν K r
          ≤ (1 + ((r : ℕ) : ℝ≥0∞) * M) + M := add_le_add ih hI
        _ = 1 + ((r + 1 : ℕ) : ℝ≥0∞) * M := by
            push_cast
            ring

private lemma piK_mul_sq_eq {ρ C t : ℝ} {K i : ℕ} (hi : i ≤ K) :
    piK ρ K i * (C * t ^ i) ^ 2 =
      (C ^ 2 * ((∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j)⁻¹)) * (t ^ 2 / ρ) ^ i := by
  rw [piK_of_le hi, div_eq_mul_inv, mul_pow,
    show (t ^ i) ^ 2 = (t ^ 2) ^ i by
      rw [sq, ← pow_add, show i + i = 2 * i by ring, pow_mul],
    div_pow, div_eq_mul_inv, inv_pow, ← inv_pow]
  ring

@[expose] noncomputable def piKWeightedRowMassSq (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (r : ℕ) : ℝ≥0∞ :=
  ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * (bpRowMass ρ hρ ν K r i) ^ 2

theorem piKWeightedRowMassSq_le {ρ t C : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (K r : ℕ)
    (ht0 : 0 ≤ t) (hC0 : 0 ≤ C) (htρ : t ^ 2 < ρ)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤
      ENNReal.ofReal (C * t ^ i)) :
    piKWeightedRowMassSq ρ hρ ν K r ≤ ENNReal.ofReal (C ^ 2 / (1 - t ^ 2 / ρ)) := by
  unfold piKWeightedRowMassSq
  set Z := ∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j with hZdef
  have hZpos : 0 < Z := by rw [hZdef]; exact piK_denom_pos hρ K
  have hZ1 : 1 ≤ Z := by rw [hZdef]; exact one_le_piK_denom hρ K
  have hZinv : 0 ≤ Z⁻¹ := inv_nonneg.mpr hZpos.le
  have hq0 : 0 ≤ t ^ 2 / ρ := div_nonneg (sq_nonneg t) hρ.le
  have hq1 : t ^ 2 / ρ < 1 := by rw [div_lt_one hρ]; exact htρ
  have hpow : ∀ i : ℕ, 0 ≤ t ^ i := fun i => pow_nonneg ht0 i
  -- pointwise bound
  have hterm : ∀ i : ℕ, ENNReal.ofReal (piK ρ K i) * (bpRowMass ρ hρ ν K r i) ^ 2 ≤
      if i ≤ K then ENNReal.ofReal ((C ^ 2 * Z⁻¹) * (t ^ 2 / ρ) ^ i) else 0 := by
    intro i
    by_cases hi : i ≤ K
    · rw [ite_eq_left hi]
      have hA := tsum_urnMatrixPowTrunc_le_rowBound hρ ν K hC r i
      have hA2 : (bpRowMass ρ hρ ν K r i) ^ 2 ≤
          ENNReal.ofReal ((C * t ^ i) ^ 2) := by
        unfold bpRowMass
        calc (∑' k : ℕ, urnMatrixPowTrunc ρ hρ ν K r i k) ^ 2
            ≤ (ENNReal.ofReal (C * t ^ i)) ^ 2 := by
              have h0 : (0 : ℝ≥0∞) ≤ ∑' k : ℕ, urnMatrixPowTrunc ρ hρ ν K r i k := zero_le
              have h := mul_self_le_mul_self h0 hA
              simpa [sq] using h
          _ = ENNReal.ofReal ((C * t ^ i) ^ 2) :=
              (ENNReal.ofReal_pow (mul_nonneg hC0 (hpow i)) 2).symm
      have hZeq : (∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j) = Z := hZdef.symm
      calc ENNReal.ofReal (piK ρ K i) * (bpRowMass ρ hρ ν K r i) ^ 2
          ≤ ENNReal.ofReal (piK ρ K i) * ENNReal.ofReal ((C * t ^ i) ^ 2) :=
            mul_le_mul' le_rfl hA2
        _ = ENNReal.ofReal (piK ρ K i * (C * t ^ i) ^ 2) :=
            (ENNReal.ofReal_mul (piK_nonneg hρ K i)).symm
        _ = ENNReal.ofReal ((C ^ 2 * Z⁻¹) * (t ^ 2 / ρ) ^ i) := by
            rw [piK_mul_sq_eq hi, hZeq]
    · rw [ite_eq_right hi, piK_of_gt (by omega)]
      simp
  refine (tsum_le_tsum hterm).trans ?_
  rw [tsum_eq_sum (s := Finset.range (K + 1))]
  · have hsum_eq : (∑ b ∈ Finset.range (K + 1),
        if b ≤ K then ENNReal.ofReal ((C ^ 2 * Z⁻¹) * (t ^ 2 / ρ) ^ b) else 0)
        = ∑ b ∈ Finset.range (K + 1),
            ENNReal.ofReal ((C ^ 2 * Z⁻¹) * (t ^ 2 / ρ) ^ b) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbK : b ≤ K := by
        have := Finset.mem_range.mp hb
        omega
      rw [ite_eq_left hbK]
    rw [hsum_eq]
    -- bound each term by ofReal (C^2 * q^b)
    have hterm2 : ∀ b ∈ Finset.range (K + 1),
        ENNReal.ofReal ((C ^ 2 * Z⁻¹) * (t ^ 2 / ρ) ^ b) ≤
          ENNReal.ofReal (C ^ 2 * (t ^ 2 / ρ) ^ b) := by
      intro b _
      apply ENNReal.ofReal_le_ofReal
      have hZi : Z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ1
      have hqpow : 0 ≤ (t ^ 2 / ρ) ^ b := pow_nonneg hq0 b
      calc (C ^ 2 * Z⁻¹) * (t ^ 2 / ρ) ^ b
          ≤ (C ^ 2 * 1) * (t ^ 2 / ρ) ^ b := by
            refine mul_le_mul_of_nonneg_right ?_ hqpow
            exact mul_le_mul_of_nonneg_left hZi (sq_nonneg C)
        _ = C ^ 2 * (t ^ 2 / ρ) ^ b := by ring
    have hsumle : (∑ b ∈ Finset.range (K + 1),
          ENNReal.ofReal ((C ^ 2 * Z⁻¹) * (t ^ 2 / ρ) ^ b))
        ≤ ∑' b : ℕ, ENNReal.ofReal (C ^ 2 * (t ^ 2 / ρ) ^ b) :=
      (Finset.sum_le_sum hterm2).trans (sum_le_tsum (Finset.range (K + 1)))
    refine hsumle.trans (le_of_eq ?_)
    have hsumm : Summable fun b : ℕ => C ^ 2 * (t ^ 2 / ρ) ^ b :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left (C ^ 2)
    have hnn : ∀ b : ℕ, 0 ≤ C ^ 2 * (t ^ 2 / ρ) ^ b := fun b =>
      mul_nonneg (sq_nonneg C) (pow_nonneg hq0 b)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm]
    congr 1
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
    ring
  · intro i hi
    have hnot : ¬ i ≤ K := by
      have := Finset.mem_range.not.mp hi
      omega
    rw [ite_eq_right hnot]

@[expose] noncomputable def piKWeightedSecondMoment (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (d : ℕ) : ℝ≥0∞ :=
  ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) *
    ∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2 ∂(bpTrajectoryTrunc ρ hρ ν K i)

theorem piKWeightedSecondMoment_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K d : ℕ) :
    piKWeightedSecondMoment ρ hρ ν K d ≤
      piKWeightedBound ρ hρ ν K d + piKWeightedRowMassSq ρ hρ ν K d := by
  unfold piKWeightedSecondMoment piKWeightedBound piKWeightedRowMassSq
  calc (∑' i : ℕ, ENNReal.ofReal (piK ρ K i) *
        ∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2 ∂(bpTrajectoryTrunc ρ hρ ν K i))
      ≤ ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) *
          (bpSecondBound ρ hρ ν K d i + (bpRowMass ρ hρ ν K d i) ^ 2) := by
        refine tsum_le_tsum fun i => ?_
        refine mul_le_mul' le_rfl ?_
        have h := lintegral_bpTrajectoryTrunc_length_sq_le ρ hρ ν K d [i]
        change ∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2
            ∂(trajFrom (bpStepPMFTrunc ρ hρ ν K) [i]) ≤
          bpSecondBound ρ hρ ν K d i + (bpRowMass ρ hρ ν K d i) ^ 2
        simpa using h
    _ = (∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * bpSecondBound ρ hρ ν K d i)
          + (∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * (bpRowMass ρ hρ ν K d i) ^ 2) := by
        simp_rw [mul_add]
        rw [tsum_add]


theorem piKWeightedSecondMoment_le_dlogd {m m₂ t ρ κ k1 a C : ℝ} (ν : PMF ℕ) (K : ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (d : ℕ) :
    piKWeightedSecondMoment ρ hρpos ν K d ≤
      1 + ((d : ℕ) : ℝ≥0∞) *
          (ENNReal.ofReal (C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2)) * ((K + 1 : ℕ) : ℝ≥0∞))
        + ENNReal.ofReal (C ^ 2 / (1 - t ^ 2 / ρ)) := by
  have hB := piKWeightedBound_le ν K hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond hmean_top
    hsecond_top hconst ha hC0 hC hν_summ hρν hm_pos hcrit d
  have hT := piKWeightedRowMassSq_le (ρ := ρ) (t := t) (C := C) hρpos ν K d
    (by linarith) hC0 ht2 hC
  exact (piKWeightedSecondMoment_le ρ hρpos ν K d).trans (add_le_add hB hT)

@[expose] noncomputable def bpTrajectoryTruncPiK (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K : ℕ) : Measure (ℕ → List ℕ) :=
  Measure.sum fun i : ℕ => ENNReal.ofReal (piK ρ K i) • bpTrajectoryTrunc ρ hρ ν K i

instance (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ) :
    IsProbabilityMeasure (bpTrajectoryTruncPiK ρ hρ ν K) := by
  constructor
  unfold bpTrajectoryTruncPiK
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have huniv : ∀ i : ℕ, bpTrajectoryTrunc ρ hρ ν K i Set.univ = 1 := by
    intro i
    unfold bpTrajectoryTrunc
    exact measure_univ
  have h : ∀ i : ℕ,
      (ENNReal.ofReal (piK ρ K i) • bpTrajectoryTrunc ρ hρ ν K i) Set.univ
        = ENNReal.ofReal (piK ρ K i) := by
    intro i
    rw [smul_apply, smul_eq_mul, huniv i, mul_one]
  simp_rw [h]
  exact tsum_ofReal_piK hρ K

theorem lintegral_bpTrajectoryTruncPiK (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (f : (ℕ → List ℕ) → ℝ≥0∞) :
    ∫⁻ Z, f Z ∂(bpTrajectoryTruncPiK ρ hρ ν K) =
      ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) *
        ∫⁻ Z, f Z ∂(bpTrajectoryTrunc ρ hρ ν K i) := by
  unfold bpTrajectoryTruncPiK
  rw [lintegral_sum_measure]
  refine tsum_congr fun i => ?_
  rw [lintegral_smul_measure, smul_eq_mul]

theorem measurable_bpLengthReal (d : ℕ) :
    Measurable fun Z : ℕ → List ℕ => ((Z d).length : ℝ) :=
  (Measurable.of_discrete (f := fun L : List ℕ => ((L.length : ℕ) : ℝ))).comp
    (measurable_pi_apply d)

theorem measurable_bpLengthReal_sq (d : ℕ) :
    Measurable fun Z : ℕ → List ℕ => ((Z d).length : ℝ) ^ 2 :=
  (measurable_bpLengthReal d).pow_const 2

/-- The π_K-weighted expected population of the truncated process in `ℝ≥0∞`. -/
@[expose] noncomputable def piKWeightedFirstMoment (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (d : ℕ) : ℝ≥0∞ :=
  ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * bpRowMass ρ hρ ν K d i

theorem integral_length_bpTrajectoryTruncPiK (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K d : ℕ) :
    ∫ Z, ((Z d).length : ℝ) ∂(bpTrajectoryTruncPiK ρ hρ ν K) =
      (piKWeightedFirstMoment ρ hρ ν K d).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun Z : ℕ → List ℕ => (Nat.cast_nonneg (Z d).length : (0 : ℝ) ≤ _))
    (measurable_bpLengthReal d).aestronglyMeasurable]
  congr 1
  unfold piKWeightedFirstMoment
  rw [lintegral_bpTrajectoryTruncPiK]
  refine tsum_congr fun i => ?_
  congr 1
  have hl : (∫⁻ Z, ENNReal.ofReal (((Z d).length : ℕ) : ℝ)
      ∂(bpTrajectoryTrunc ρ hρ ν K i)) =
      ∫⁻ Z, ((Z d).length : ℝ≥0∞) ∂(bpTrajectoryTrunc ρ hρ ν K i) :=
    lintegral_congr fun Z => ENNReal.ofReal_natCast _
  rw [hl, bpTrajectoryTrunc_length]
  rfl

theorem integral_length_sq_bpTrajectoryTruncPiK (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K d : ℕ) :
    ∫ Z, ((Z d).length : ℝ) ^ 2 ∂(bpTrajectoryTruncPiK ρ hρ ν K) =
      (piKWeightedSecondMoment ρ hρ ν K d).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun Z : ℕ → List ℕ => sq_nonneg ((Z d).length : ℝ))
    (measurable_bpLengthReal_sq d).aestronglyMeasurable]
  congr 1
  unfold piKWeightedSecondMoment
  rw [lintegral_bpTrajectoryTruncPiK]
  refine tsum_congr fun i => ?_
  congr 1
  refine lintegral_congr fun Z => ?_
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg (Z d).length), ENNReal.ofReal_natCast]


theorem lintegral_ofReal_length_sq_bpTrajectoryTruncPiK (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K d : ℕ) :
    ∫⁻ Z, ENNReal.ofReal (((Z d).length : ℝ) ^ 2) ∂(bpTrajectoryTruncPiK ρ hρ ν K) =
      piKWeightedSecondMoment ρ hρ ν K d := by
  unfold piKWeightedSecondMoment
  rw [lintegral_bpTrajectoryTruncPiK]
  refine tsum_congr fun i => ?_
  congr 1
  refine lintegral_congr fun Z => ?_
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg (Z d).length), ENNReal.ofReal_natCast]

theorem integrable_length_sq_bpTrajectoryTruncPiK (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K d : ℕ) (hfin : piKWeightedSecondMoment ρ hρ ν K d < ⊤) :
    Integrable (fun Z : ℕ → List ℕ => ((Z d).length : ℝ) ^ 2)
      (bpTrajectoryTruncPiK ρ hρ ν K) := by
  refine ⟨(measurable_bpLengthReal_sq d).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z : ℕ → List ℕ =>
    sq_nonneg ((Z d).length : ℝ))]
  rw [lintegral_ofReal_length_sq_bpTrajectoryTruncPiK]
  exact hfin

theorem paleyZygmund_bpLength_piK {c : ℝ} (hc : 0 ≤ c)
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K d : ℕ)
    (hfirst : c ≤ ∫ Z, ((Z d).length : ℝ) ∂(bpTrajectoryTruncPiK ρ hρ ν K))
    (hfin : piKWeightedSecondMoment ρ hρ ν K d < ⊤) :
    c ^ 2 ≤ (bpTrajectoryTruncPiK ρ hρ ν K).real {Z : ℕ → List ℕ | (Z d).length ≠ 0}
      * (piKWeightedSecondMoment ρ hρ ν K d).toReal := by
  have hPZ := sq_integral_le_meas_mul_sq_integral
    (μ := bpTrajectoryTruncPiK ρ hρ ν K)
    (X := fun Z : ℕ → List ℕ => ((Z d).length : ℝ))
    (measurable_bpLengthReal d)
    (fun Z : ℕ → List ℕ => Nat.cast_nonneg (Z d).length)
    (integrable_length_sq_bpTrajectoryTruncPiK ρ hρ ν K d hfin)
  rw [integral_length_sq_bpTrajectoryTruncPiK] at hPZ
  have hset : {Z : ℕ → List ℕ | 0 < ((Z d).length : ℝ)} = {Z : ℕ → List ℕ | (Z d).length ≠ 0} := by
    ext Z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h hzero
      rw [hzero] at h
      norm_num at h
    · intro hne
      exact_mod_cast Nat.pos_of_ne_zero hne
  rw [hset] at hPZ
  have hsq : c ^ 2 ≤ (∫ Z, ((Z d).length : ℝ) ∂(bpTrajectoryTruncPiK ρ hρ ν K)) ^ 2 := by
    have h := mul_self_le_mul_self hc hfirst
    simpa [sq] using h
  exact hsq.trans hPZ

theorem piKWeightedSecondMoment_lt_top {m m₂ t ρ κ k1 a C : ℝ} (ν : PMF ℕ) (K : ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (d : ℕ) :
    piKWeightedSecondMoment ρ hρpos ν K d < ⊤ := by
  have h := piKWeightedSecondMoment_le_dlogd ν K hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond
    hmean_top hsecond_top hconst ha hC0 hC hν_summ hρν hm_pos hcrit d
  refine lt_of_le_of_lt h ?_
  refine ENNReal.add_lt_top.mpr ⟨?_, ENNReal.ofReal_lt_top⟩
  refine ENNReal.add_lt_top.mpr ⟨by simp, ?_⟩
  exact ENNReal.mul_lt_top (by simp)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp))

@[expose] noncomputable def bpFullRowMass (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, urnMatrixPow ρ hρ ν d i k

theorem bpFullRowMass_succ_left (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) :
    bpFullRowMass ρ hρ ν (d + 1) i =
      ∑' j : ℕ, urnMatrixEntry ρ hρ ν i j * bpFullRowMass ρ hρ ν d j := by
  unfold bpFullRowMass
  simp_rw [urnMatrixPow_left_step]
  rw [tsum_comm]
  refine tsum_congr fun j => ?_
  rw [ENNReal.tsum_mul_left]

theorem tsum_ofReal_piK_mul_urnMatrixEntry_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) (K j : ℕ) :
    (∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * urnMatrixEntry ρ hρ ν i j)
      ≤ ENNReal.ofReal (((∑ l ∈ Finset.range (K + 1), ρ⁻¹ ^ l)⁻¹) * ρ⁻¹ ^ j) := by
  set Z := ∑ l ∈ Finset.range (K + 1), ρ⁻¹ ^ l with hZdef
  have hZpos : 0 < Z := by rw [hZdef]; exact piK_denom_pos hρ K
  have hZpow : ∀ i : ℕ, 0 ≤ ρ⁻¹ ^ i := fun i =>
    pow_nonneg (inv_nonneg.mpr hρ.le) i
  have hterm : ∀ i : ℕ, ENNReal.ofReal (piK ρ K i) * urnMatrixEntry ρ hρ ν i j =
      ENNReal.ofReal (Z⁻¹) *
        (if i ≤ K then ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i j else 0) := by
    intro i
    by_cases hi : i ≤ K
    · rw [piK_of_le hi, ite_eq_left hi]
      have hZeq : (∑ l ∈ Finset.range (K + 1), ρ⁻¹ ^ l) = Z := hZdef.symm
      rw [hZeq, div_eq_mul_inv, ENNReal.ofReal_mul (hZpow i)]
      ring
    · rw [piK_of_gt (by omega), ite_eq_right hi]
      simp
  simp_rw [hterm, ENNReal.tsum_mul_left]
  have hfin : (∑' i : ℕ,
        if i ≤ K then ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i j else 0)
      = ∑ i ∈ Finset.range (K + 1),
          ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i j := by
    rw [tsum_eq_sum (s := Finset.range (K + 1))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hiK : i ≤ K := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact this
      rw [ite_eq_left hiK]
    · intro i hi
      have hnot : ¬ i ≤ K := by
        have := Finset.mem_range.not.mp hi
        omega
      rw [ite_eq_right hnot]
  rw [hfin]
  have hle : (∑ i ∈ Finset.range (K + 1),
        ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i j)
      ≤ ENNReal.ofReal (ρ⁻¹ ^ j) := by
    have h1 := sum_le_tsum (Finset.range (K + 1))
      (f := fun i : ℕ => ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i j)
    have heig : (∑' i : ℕ, ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i j)
        = ENNReal.ofReal (ρ⁻¹ ^ j) := by
      have h := tsum_ofReal_mul_urnMatrixPow_eq hρ hν_summ hρν hm_pos hcrit 1 j
      simpa [urnMatrixPow_one] using h
    rw [heig] at h1
    exact h1
  calc ENNReal.ofReal (Z⁻¹) *
        (∑ i ∈ Finset.range (K + 1),
          ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i j)
      ≤ ENNReal.ofReal (Z⁻¹) * ENNReal.ofReal (ρ⁻¹ ^ j) := mul_le_mul' le_rfl hle
    _ = ENNReal.ofReal (Z⁻¹ * ρ⁻¹ ^ j) :=
        (ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le)).symm


private lemma tsum_tail_geometric_le {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hC0 : 0 ≤ C) (K : ℕ) :
    (∑' j : ℕ, if j ≤ K then (0 : ℝ≥0∞) else ENNReal.ofReal (C * r ^ j))
      ≤ ENNReal.ofReal (C * (r ^ (K + 1) / (1 - r))) := by
  let f : ℕ → ℝ := fun j => if j ≤ K then 0 else C * r ^ j
  have hfnn : ∀ j : ℕ, 0 ≤ f j := by
    intro j
    by_cases h : j ≤ K
    · simp [f, h]
    · simp only [f, ite_eq_right h]
      exact mul_nonneg hC0 (pow_nonneg hr0 j)
  have hsumm : Summable f := by
    have hgeo : Summable fun j : ℕ => C * r ^ j :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left C
    refine Summable.of_nonneg_of_le hfnn (fun j => ?_) hgeo
    by_cases h : j ≤ K
    · simp [f, h, mul_nonneg hC0 (pow_nonneg hr0 j)]
    · simp [f, h]
  have hpoint : ∀ j : ℕ,
      (if j ≤ K then (0 : ℝ≥0∞) else ENNReal.ofReal (C * r ^ j)) = ENNReal.ofReal (f j) := by
    intro j
    by_cases h : j ≤ K
    · simp [f, h]
    · simp [f, h]
  simp_rw [hpoint]
  rw [← ENNReal.ofReal_tsum_of_nonneg hfnn hsumm]
  apply ENNReal.ofReal_le_ofReal
  have hdecomp := hsumm.sum_add_tsum_nat_add (K + 1)
  have hprefix : (∑ i ∈ Finset.range (K + 1), f i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [f, hiK]
  have hshift : (∑' i : ℕ, f (i + (K + 1))) = C * (∑' i : ℕ, r ^ (i + K + 1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    have hnot : ¬ (i + K + 1 ≤ K) := by omega
    have heq : i + (K + 1) = i + K + 1 := by omega
    rw [heq]
    simp [f, hnot]
  rw [← hdecomp, hprefix, zero_add, hshift, tsum_pow_shift_geometric hr0 hr1 K]

theorem piKFullFirstMoment_le {ρ t C : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (ht0 : 0 ≤ t) (hC0 : 0 ≤ C) (htρ : t < ρ)
    (hC : ∀ (d i : ℕ), bpFullRowMass ρ hρ ν d i ≤ ENNReal.ofReal (C * t ^ i))
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (d : ℕ) :
    ∀ w : ℕ → ℝ≥0∞, (∀ i, w i ≤ ENNReal.ofReal (piK ρ K i)) →
      (∑' i : ℕ, w i * bpFullRowMass ρ hρ ν d i) ≤
        (∑' i : ℕ, w i * bpRowMass ρ hρ ν K d i)
          + ((d : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal (C * ((t / ρ) ^ (K + 1) / (1 - t / ρ))) := by
  induction d with
  | zero =>
    intro w hw
    have hu0 : ∀ i : ℕ, bpFullRowMass ρ hρ ν 0 i = 1 := by
      intro i
      unfold bpFullRowMass
      have hfun : (fun k : ℕ => urnMatrixPow ρ hρ ν 0 i k) =
          fun k => if i = k then 1 else 0 := rfl
      rw [hfun, tsum_eq_single i]
      · simp
      · intro k hk
        simp [Ne.symm hk]
    have hv0 : ∀ i : ℕ, bpRowMass ρ hρ ν K 0 i = 1 := by
      intro i
      unfold bpRowMass
      have hfun : (fun k : ℕ => urnMatrixPowTrunc ρ hρ ν K 0 i k) =
          fun k => if i = k then 1 else 0 := rfl
      rw [hfun, tsum_eq_single i]
      · simp
      · intro k hk
        simp [Ne.symm hk]
    simp only [hu0, hv0, mul_one, Nat.cast_zero, zero_mul, add_zero]
    exact le_rfl
  | succ d ih =>
    intro w hw
    set w' : ℕ → ℝ≥0∞ := fun j => ∑' i : ℕ, w i * urnMatrixTrunc ρ hρ ν K i j with hw'def
    have hwzero : ∀ i : ℕ, ¬ i ≤ K → w i = 0 := by
      intro i hi
      have hle := hw i
      have hp : ENNReal.ofReal (piK ρ K i) = 0 := by
        rw [piK_of_gt (by omega), ENNReal.ofReal_zero]
      rw [hp] at hle
      exact le_antisymm hle zero_le
    have hw' : ∀ j : ℕ, w' j ≤ ENNReal.ofReal (piK ρ K j) := by
      intro j
      calc w' j = ∑' i : ℕ, w i * urnMatrixTrunc ρ hρ ν K i j := rfl
        _ ≤ ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * urnMatrixTrunc ρ hρ ν K i j := by
            refine tsum_le_tsum fun i => ?_
            exact mul_le_mul' (hw i) le_rfl
        _ ≤ ENNReal.ofReal (piK ρ K j) :=
            tsum_ofReal_piK_mul_urnMatrixTrunc_le hρ hν_summ hρν hm_pos hcrit K j
    set A : ℕ → ℝ≥0∞ := fun j => ∑' i : ℕ, w i * urnMatrixEntry ρ hρ ν i j with hAdef
    have hAsplit : ∀ j : ℕ, A j = w' j + (if j ≤ K then 0 else A j) := by
      intro j
      by_cases hj : j ≤ K
      · rw [ite_eq_left hj, add_zero]
        simp only [hAdef, hw'def]
        refine tsum_congr fun i => ?_
        by_cases hi : i ≤ K
        · unfold urnMatrixTrunc
          rw [ite_eq_left ⟨hi, hj⟩]
        · rw [hwzero i hi, zero_mul, zero_mul]
      · have hw'j0 : w' j = 0 := by
          simp only [hw'def]
          have hzero : ∀ i : ℕ, urnMatrixTrunc ρ hρ ν K i j = 0 := by
            intro i
            unfold urnMatrixTrunc
            rw [ite_eq_right (by simp [hj])]
          simp_rw [hzero, mul_zero]
          simp
        rw [ite_eq_right hj, hw'j0, zero_add]
    have hL : (∑' i : ℕ, w i * bpFullRowMass ρ hρ ν (d + 1) i)
        = ∑' j : ℕ, A j * bpFullRowMass ρ hρ ν d j := by
      calc (∑' i : ℕ, w i * bpFullRowMass ρ hρ ν (d + 1) i)
          = ∑' i : ℕ, ∑' j : ℕ,
              w i * (urnMatrixEntry ρ hρ ν i j * bpFullRowMass ρ hρ ν d j) := by
              refine tsum_congr fun i => ?_
              rw [bpFullRowMass_succ_left, ENNReal.tsum_mul_left]
        _ = ∑' j : ℕ, ∑' i : ℕ,
              w i * (urnMatrixEntry ρ hρ ν i j * bpFullRowMass ρ hρ ν d j) := tsum_comm
        _ = ∑' j : ℕ, A j * bpFullRowMass ρ hρ ν d j := by
              refine tsum_congr fun j => ?_
              simp only [hAdef]
              simp_rw [show ∀ i : ℕ,
                  w i * (urnMatrixEntry ρ hρ ν i j * bpFullRowMass ρ hρ ν d j)
                    = (w i * urnMatrixEntry ρ hρ ν i j) * bpFullRowMass ρ hρ ν d j
                  from fun i => by ring]
              rw [ENNReal.tsum_mul_right]
    rw [hL]
    have hsplit : (∑' j : ℕ, A j * bpFullRowMass ρ hρ ν d j)
        = (∑' j : ℕ, w' j * bpFullRowMass ρ hρ ν d j)
          + ∑' j : ℕ, (if j ≤ K then (0 : ℝ≥0∞) else A j) *
              bpFullRowMass ρ hρ ν d j := by
      have hAsum : (∑' j : ℕ, A j * bpFullRowMass ρ hρ ν d j)
          = ∑' j : ℕ, (w' j + (if j ≤ K then (0 : ℝ≥0∞) else A j)) *
              bpFullRowMass ρ hρ ν d j := by
        refine tsum_congr fun j => ?_
        exact congrArg (fun x : ℝ≥0∞ => x * bpFullRowMass ρ hρ ν d j) (hAsplit j)
      rw [hAsum, ← tsum_add]
      refine tsum_congr fun j => ?_
      rw [add_mul]
    rw [hsplit]
    have hterm1 : (∑' j : ℕ, w' j * bpRowMass ρ hρ ν K d j)
        = ∑' i : ℕ, w i * bpRowMass ρ hρ ν K (d + 1) i := by
      calc (∑' j : ℕ, (∑' i : ℕ, w i * urnMatrixTrunc ρ hρ ν K i j) *
            bpRowMass ρ hρ ν K d j)
          = ∑' j : ℕ, ∑' i : ℕ,
              w i * (urnMatrixTrunc ρ hρ ν K i j * bpRowMass ρ hρ ν K d j) := by
              refine tsum_congr fun j => ?_
              rw [← ENNReal.tsum_mul_right]
              refine tsum_congr fun i => ?_
              ring
        _ = ∑' i : ℕ, ∑' j : ℕ,
              w i * (urnMatrixTrunc ρ hρ ν K i j * bpRowMass ρ hρ ν K d j) := tsum_comm
        _ = ∑' i : ℕ, w i * bpRowMass ρ hρ ν K (d + 1) i := by
              refine tsum_congr fun i => ?_
              rw [bpRowMass_succ, ENNReal.tsum_mul_left]
    have hIH := ih w' hw'
    have htail : (∑' j : ℕ, (if j ≤ K then (0 : ℝ≥0∞) else A j) *
        bpFullRowMass ρ hρ ν d j)
        ≤ ENNReal.ofReal (C * ((t / ρ) ^ (K + 1) / (1 - t / ρ))) := by
      have hAj : ∀ j : ℕ, A j ≤ ENNReal.ofReal
          (((∑ l ∈ Finset.range (K + 1), ρ⁻¹ ^ l)⁻¹) * ρ⁻¹ ^ j) := by
        intro j
        calc A j = ∑' i : ℕ, w i * urnMatrixEntry ρ hρ ν i j := rfl
          _ ≤ ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * urnMatrixEntry ρ hρ ν i j := by
              refine tsum_le_tsum fun i => ?_
              exact mul_le_mul' (hw i) le_rfl
          _ ≤ _ := tsum_ofReal_piK_mul_urnMatrixEntry_le hρ hν_summ hρν hm_pos hcrit K j
      have hbound : ∀ j : ℕ,
          (if j ≤ K then (0 : ℝ≥0∞) else A j) * bpFullRowMass ρ hρ ν d j
            ≤ if j ≤ K then 0 else ENNReal.ofReal (C * (t / ρ) ^ j) := by
        intro j
        by_cases hj : j ≤ K
        · simp [hj]
        · simp only [ite_eq_right hj]
          have hZ1 : 1 ≤ ∑ l ∈ Finset.range (K + 1), ρ⁻¹ ^ l :=
            one_le_piK_denom hρ K
          have hZinv1 : (∑ l ∈ Finset.range (K + 1), ρ⁻¹ ^ l)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ hZ1
          have hZinv0 : 0 ≤ (∑ l ∈ Finset.range (K + 1), ρ⁻¹ ^ l)⁻¹ :=
            inv_nonneg.mpr (piK_denom_pos hρ K).le
          have hpowρ : 0 ≤ ρ⁻¹ ^ j := pow_nonneg (inv_nonneg.mpr hρ.le) j
          have hpowt : 0 ≤ t ^ j := pow_nonneg ht0 j
          have hrpow : 0 ≤ (t / ρ) ^ j :=
            pow_nonneg (div_nonneg ht0 hρ.le) j
          have hpowinv : ρ⁻¹ ^ j * t ^ j = (t / ρ) ^ j := by
            rw [← mul_pow, div_eq_mul_inv, mul_comm ρ⁻¹ t]
          calc A j * bpFullRowMass ρ hρ ν d j
              ≤ ENNReal.ofReal
                    (((∑ l ∈ Finset.range (K + 1), ρ⁻¹ ^ l)⁻¹) * ρ⁻¹ ^ j) *
                  ENNReal.ofReal (C * t ^ j) := mul_le_mul' (hAj j) (hC d j)
            _ = ENNReal.ofReal
                    ((((∑ l ∈ Finset.range (K + 1), ρ⁻¹ ^ l)⁻¹) * ρ⁻¹ ^ j)
                      * (C * t ^ j)) :=
                (ENNReal.ofReal_mul (mul_nonneg hZinv0 hpowρ)).symm
            _ ≤ ENNReal.ofReal (C * (t / ρ) ^ j) := by
                apply ENNReal.ofReal_le_ofReal
                have halg : (((∑ l ∈ Finset.range (K + 1), ρ⁻¹ ^ l)⁻¹) * ρ⁻¹ ^ j)
                    * (C * t ^ j)
                    = ((∑ l ∈ Finset.range (K + 1), ρ⁻¹ ^ l)⁻¹)
                        * C * (t / ρ) ^ j := by
                  rw [← hpowinv]
                  ring
                rw [halg]
                calc ((∑ l ∈ Finset.range (K + 1), ρ⁻¹ ^ l)⁻¹) * C * (t / ρ) ^ j
                    ≤ 1 * C * (t / ρ) ^ j := by
                      refine mul_le_mul_of_nonneg_right ?_ hrpow
                      exact mul_le_mul_of_nonneg_right hZinv1 hC0
                  _ = C * (t / ρ) ^ j := by ring
      refine (tsum_le_tsum hbound).trans ?_
      exact tsum_tail_geometric_le (div_nonneg ht0 hρ.le)
        (by rw [div_lt_one hρ]; exact htρ) hC0 K
    calc (∑' j : ℕ, w' j * bpFullRowMass ρ hρ ν d j)
          + (∑' j : ℕ, (if j ≤ K then (0 : ℝ≥0∞) else A j) *
              bpFullRowMass ρ hρ ν d j)
        ≤ ((∑' j : ℕ, w' j * bpRowMass ρ hρ ν K d j) +
              ((d : ℕ) : ℝ≥0∞) *
                ENNReal.ofReal (C * ((t / ρ) ^ (K + 1) / (1 - t / ρ))))
            + ENNReal.ofReal (C * ((t / ρ) ^ (K + 1) / (1 - t / ρ))) := by
          exact add_le_add hIH htail
      _ = (∑' i : ℕ, w i * bpRowMass ρ hρ ν K (d + 1) i)
            + ((d + 1 : ℕ) : ℝ≥0∞) *
                ENNReal.ofReal (C * ((t / ρ) ^ (K + 1) / (1 - t / ρ))) := by
          rw [hterm1]
          push_cast
          ring


theorem ofReal_piKFirstMoment_le_fullWeighted {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (K d : ℕ)
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤) :
    ENNReal.ofReal (piKFirstMoment ρ hρ ν d K) ≤
      ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * bpFullRowMass ρ hρ ν d i := by
  set Z : ℝ := ∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j with hZdef
  have hZpos : 0 < Z := by rw [hZdef]; exact piK_denom_pos hρ K
  have hZinv : 0 ≤ Z⁻¹ := inv_nonneg.mpr hZpos.le
  have hpow0 : ∀ i : ℕ, 0 ≤ ρ⁻¹ ^ i := fun i =>
    pow_nonneg (inv_nonneg.mpr hρ.le) i
  have hterm : ∀ k i : ℕ, k ∈ Finset.range (K + 1) → i ∈ Finset.range (K + 1) →
      ENNReal.ofReal (Z⁻¹) * ENNReal.ofReal (ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal)
        = ENNReal.ofReal (piK ρ K i) * urnMatrixPow ρ hρ ν d i k := by
    intro k i hk hi
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← ENNReal.ofReal_mul hZinv]
    have hmul : Z⁻¹ * (ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal)
        = piK ρ K i * (urnMatrixPow ρ hρ ν d i k).toReal := by
      rw [piK_of_le hiK]
      have hZeq : (∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j) = Z := hZdef.symm
      rw [hZeq, div_eq_mul_inv]
      ring
    rw [hmul, ENNReal.ofReal_mul (piK_nonneg hρ K i),
      ENNReal.ofReal_toReal (hfin d i k)]
  have hrewrite : ENNReal.ofReal (piKFirstMoment ρ hρ ν d K) =
      ∑ k ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (K + 1),
        ENNReal.ofReal (piK ρ K i) * urnMatrixPow ρ hρ ν d i k := by
    unfold piKFirstMoment
    rw [ENNReal.ofReal_mul hZinv]
    have hsum2 : ENNReal.ofReal (∑ k ∈ Finset.range (K + 1),
        ∑ i ∈ Finset.range (K + 1), ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal)
        = ∑ k ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (K + 1),
            ENNReal.ofReal (ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Finset.sum_nonneg fun i _ =>
        mul_nonneg (hpow0 i) ENNReal.toReal_nonneg)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hpow0 i) ENNReal.toReal_nonneg)]
    rw [hsum2]
    calc ENNReal.ofReal (Z⁻¹) *
          (∑ k ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (K + 1),
            ENNReal.ofReal (ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal))
        = ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (Z⁻¹) *
            (∑ i ∈ Finset.range (K + 1),
              ENNReal.ofReal (ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal)) := by
          rw [Finset.mul_sum]
      _ = ∑ k ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (K + 1),
            ENNReal.ofReal (Z⁻¹) *
              ENNReal.ofReal (ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ k ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (K + 1),
            ENNReal.ofReal (piK ρ K i) * urnMatrixPow ρ hρ ν d i k := by
          refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i hi => ?_
          exact hterm k i hk hi
  rw [hrewrite]
  calc (∑ k ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (K + 1),
        ENNReal.ofReal (piK ρ K i) * urnMatrixPow ρ hρ ν d i k)
      = ∑ i ∈ Finset.range (K + 1), ∑ k ∈ Finset.range (K + 1),
          ENNReal.ofReal (piK ρ K i) * urnMatrixPow ρ hρ ν d i k := Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range (K + 1),
          ENNReal.ofReal (piK ρ K i) * bpFullRowMass ρ hρ ν d i := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc (∑ k ∈ Finset.range (K + 1),
              ENNReal.ofReal (piK ρ K i) * urnMatrixPow ρ hρ ν d i k)
            = ENNReal.ofReal (piK ρ K i) *
                ∑ k ∈ Finset.range (K + 1), urnMatrixPow ρ hρ ν d i k := by
              rw [Finset.mul_sum]
          _ ≤ ENNReal.ofReal (piK ρ K i) * bpFullRowMass ρ hρ ν d i := by
              refine mul_le_mul' le_rfl ?_
              exact sum_le_tsum (Finset.range (K + 1))
                (f := fun k : ℕ => urnMatrixPow ρ hρ ν d i k)
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * bpFullRowMass ρ hρ ν d i :=
        sum_le_tsum (Finset.range (K + 1))
          (f := fun i : ℕ => ENNReal.ofReal (piK ρ K i) * bpFullRowMass ρ hρ ν d i)

private lemma tendsto_d_mul_pow_ceil_log_zero {r c C : ℝ} (hrpos : 0 < r) (hr1 : r < 1)
    (hc : 1 < c * Real.log (1 / r)) (hC0 : 0 ≤ C) :
    Tendsto (fun d : ℕ => (d : ℝ) * (C * (r ^ (⌈c * Real.log d⌉₊ + 1) / (1 - r))))
      atTop (𝓝 0) := by
  let δ := c * Real.log (1 / r) - 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlogr : Real.log r = - Real.log (1 / r) := by
    rw [one_div, Real.log_inv]
    simp
  have hden : 0 < 1 - r := by linarith
  have hbound : ∀ᶠ d : ℕ in atTop,
      (d : ℝ) * (C * (r ^ (⌈c * Real.log d⌉₊ + 1) / (1 - r)))
        ≤ C / (1 - r) * Real.exp (-(δ) * Real.log d) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hK : c * Real.log d ≤ ((⌈c * Real.log d⌉₊ + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil (c * Real.log d)
      push_cast
      linarith
    have hpow : r ^ (⌈c * Real.log d⌉₊ + 1) ≤ r ^ (c * Real.log d) := by
      rw [← Real.rpow_natCast r (⌈c * Real.log d⌉₊ + 1)]
      exact Real.rpow_le_rpow_of_exponent_ge hrpos hr1.le hK
    have hrpow : r ^ (c * Real.log d) = Real.exp (-(c * Real.log (1 / r)) * Real.log d) := by
      rw [Real.rpow_def_of_pos hrpos, hlogr]
      congr 1
      ring
    have hfac0 : 0 ≤ (d : ℝ) * (C / (1 - r)) :=
      mul_nonneg (Nat.cast_nonneg d) (div_nonneg hC0 hden.le)
    calc (d : ℝ) * (C * (r ^ (⌈c * Real.log d⌉₊ + 1) / (1 - r)))
        = (d : ℝ) * (C / (1 - r)) * r ^ (⌈c * Real.log d⌉₊ + 1) := by ring
      _ ≤ (d : ℝ) * (C / (1 - r)) * r ^ (c * Real.log d) :=
          mul_le_mul_of_nonneg_left hpow hfac0
      _ = Real.exp (Real.log d) * (C / (1 - r)) *
            Real.exp (-(c * Real.log (1 / r)) * Real.log d) := by
          rw [Real.exp_log hdpos, hrpow]
      _ = (C / (1 - r)) * (Real.exp (Real.log d) *
            Real.exp (-(c * Real.log (1 / r)) * Real.log d)) := by ring
      _ = (C / (1 - r)) * Real.exp (Real.log d +
            -(c * Real.log (1 / r)) * Real.log d) := by
          rw [Real.exp_add]
      _ = C / (1 - r) * Real.exp (-(δ) * Real.log d) := by
          have hexp : Real.log d + -(c * Real.log (1 / r)) * Real.log d
              = -(δ) * Real.log d := by
            dsimp [δ]
            ring
          rw [hexp]
  have hzero : Tendsto (fun d : ℕ => C / (1 - r) * Real.exp (-(δ) * Real.log d))
      atTop (𝓝 0) := by
    have hneg : Tendsto (fun d : ℕ => -(δ) * Real.log d) atTop atBot :=
      Filter.Tendsto.neg_mul_atTop (by linarith : -(δ) < 0) tendsto_const_nhds
        tendsto_log_nat_atTop
    have h := Real.tendsto_exp_atBot.comp hneg
    simpa using h.const_mul (C / (1 - r))
  have hnonneg : ∀ᶠ d : ℕ in atTop,
      0 ≤ (d : ℝ) * (C * (r ^ (⌈c * Real.log d⌉₊ + 1) / (1 - r))) := by
    filter_upwards with d
    exact mul_nonneg (Nat.cast_nonneg d)
      (mul_nonneg hC0 (div_nonneg (pow_nonneg hrpos.le _) hden.le))
  exact squeeze_zero' hnonneg hbound hzero


theorem eventually_d_mul_loss_le_quarter {ρ t C c : ℝ} (hρ : 0 < ρ)
    (ht : 1 ≤ t) (htρ : t < ρ) (hC0 : 0 ≤ C) (hclog : 1 < c * Real.log (ρ / t)) :
    ∀ᶠ d : ℕ in atTop,
      ((d : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (C * ((t / ρ) ^ (⌈c * Real.log d⌉₊ + 1) / (1 - t / ρ)))
        ≤ ENNReal.ofReal (1 / 4) := by
  have hrpos : 0 < t / ρ := div_pos (by linarith) hρ
  have hr1 : t / ρ < 1 := by rw [div_lt_one hρ]; exact htρ
  have hlog_eq : Real.log (1 / (t / ρ)) = Real.log (ρ / t) := by
    congr 1
    field_simp
  have hclog' : 1 < c * Real.log (1 / (t / ρ)) := by rwa [hlog_eq]
  have hT := tendsto_d_mul_pow_ceil_log_zero (r := t / ρ) (c := c) (C := C)
    hrpos hr1 hclog' hC0
  filter_upwards [hT.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with d hd
  have hreal : (d : ℝ) * (C * ((t / ρ) ^ (⌈c * Real.log d⌉₊ + 1) / (1 - t / ρ))) ≤ 1 / 4 := hd
  have hcast : ((d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) := by simp
  rw [hcast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
  exact ENNReal.ofReal_le_ofReal hreal

theorem piKWeightedFirstMoment_ge_quarter {ρ t C c : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (ht : 1 ≤ t) (htρ : t < ρ) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal (1 / 4) ≤
        piKWeightedFirstMoment ρ hρ ν ⌈c * Real.log d⌉₊ d := by
  have hfullC : ∀ (d i : ℕ),
      bpFullRowMass ρ hρ ν d i ≤ ENNReal.ofReal (C * t ^ i) := fun d i => hC d i
  have hfirst := piKFirstMoment_ge_half (ρ := ρ) (t := t) (C := C) (c := c)
    hν_summ hρν hm_pos hcrit (by linarith) hC0 htρ hc hC hfin
  have hloss := eventually_d_mul_loss_le_quarter (ρ := ρ) (t := t) (C := C) (c := c)
    hρ ht htρ hC0 hclog
  filter_upwards [hfirst, hloss] with d hfd hld
  set K := ⌈c * Real.log d⌉₊ with hKdef
  have hInd := piKFullFirstMoment_le (ρ := ρ) (t := t) (C := C) hρ ν K
    (by linarith) hC0 htρ hfullC hν_summ hρν hm_pos hcrit d
    (fun i => ENNReal.ofReal (piK ρ K i)) (fun i => le_rfl)
  have hLow := ofReal_piKFirstMoment_le_fullWeighted hρ ν K d hfin
  have h1 : ENNReal.ofReal (1 / 2) ≤
      piKWeightedFirstMoment ρ hρ ν K d +
        ((d : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (C * ((t / ρ) ^ (K + 1) / (1 - t / ρ))) := by
    calc ENNReal.ofReal (1 / 2)
        ≤ ENNReal.ofReal (piKFirstMoment ρ hρ ν d K) := by
          apply ENNReal.ofReal_le_ofReal
          exact hfd
      _ ≤ ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * bpFullRowMass ρ hρ ν d i := hLow
      _ ≤ piKWeightedFirstMoment ρ hρ ν K d +
            ((d : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal (C * ((t / ρ) ^ (K + 1) / (1 - t / ρ))) := by
          simpa [piKWeightedFirstMoment] using hInd
  have h2 : piKWeightedFirstMoment ρ hρ ν K d +
        ((d : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (C * ((t / ρ) ^ (K + 1) / (1 - t / ρ)))
      ≤ piKWeightedFirstMoment ρ hρ ν K d + ENNReal.ofReal (1 / 4) := by
    gcongr
  have h3 : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) ≤
      piKWeightedFirstMoment ρ hρ ν K d + ENNReal.ofReal (1 / 4) := by
    have hhalf : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) =
        ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [hhalf]
    exact h1.trans h2
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h3

theorem piKWeightedFirstMoment_lt_top {ρ t C : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (K d : ℕ)
    (ht : 1 ≤ t) (hC0 : 0 ≤ C)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤
      ENNReal.ofReal (C * t ^ i)) :
    piKWeightedFirstMoment ρ hρ ν K d < ⊤ := by
  have hfullC : ∀ (d i : ℕ), bpFullRowMass ρ hρ ν d i ≤ ENNReal.ofReal (C * t ^ i) :=
    fun d i => hC d i
  calc piKWeightedFirstMoment ρ hρ ν K d
      ≤ ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * ENNReal.ofReal (C * t ^ K) := by
        refine tsum_le_tsum fun i => ?_
        by_cases hi : i ≤ K
        · refine mul_le_mul' le_rfl ?_
          have hrow := tsum_urnMatrixPowTrunc_le_rowBound hρ ν K hfullC d i
          calc bpRowMass ρ hρ ν K d i ≤ ENNReal.ofReal (C * t ^ i) := hrow
            _ ≤ ENNReal.ofReal (C * t ^ K) := by
                apply ENNReal.ofReal_le_ofReal
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hi) hC0
        · rw [piK_of_gt (by omega), ENNReal.ofReal_zero, zero_mul, zero_mul]
    _ = ENNReal.ofReal (C * t ^ K) := by
        rw [ENNReal.tsum_mul_right, tsum_ofReal_piK hρ K, one_mul]
    _ < ⊤ := ENNReal.ofReal_lt_top

theorem eventually_quarter_le_integral_length {ρ t C c : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (ht : 1 ≤ t) (htρ : t < ρ) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∀ᶠ d : ℕ in atTop,
      (1 / 4 : ℝ) ≤
        ∫ Z, ((Z d).length : ℝ) ∂(bpTrajectoryTruncPiK ρ hρ ν ⌈c * Real.log d⌉₊) := by
  filter_upwards [piKWeightedFirstMoment_ge_quarter (ρ := ρ) (t := t) (C := C) (c := c)
    hρ ν ht htρ hC0 hc hclog hC hfin hν_summ hρν hm_pos hcrit] with d hd
  rw [integral_length_bpTrajectoryTruncPiK]
  have htop := piKWeightedFirstMoment_lt_top hρ ν ⌈c * Real.log d⌉₊ d ht hC0 hC
  have h := ENNReal.toReal_mono (ne_of_lt htop) hd
  rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h


theorem eventually_paleyZygmund_survival {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (htρ : t < ρ) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρpos ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∀ᶠ d : ℕ in atTop,
      (1 / 16 : ℝ) ≤
        (bpTrajectoryTruncPiK ρ hρpos ν ⌈c * Real.log d⌉₊).real
            {Z : ℕ → List ℕ | (Z d).length ≠ 0}
          * (piKWeightedSecondMoment ρ hρpos ν ⌈c * Real.log d⌉₊ d).toReal := by
  filter_upwards [eventually_quarter_le_integral_length (ρ := ρ) (t := t) (C := C) (c := c)
    hρpos ν ht htρ hC0 hc hclog hC hfin hν_summ hρν hm_pos hcrit] with d hfirst
  have h2fin := piKWeightedSecondMoment_lt_top (ρ := ρ) (t := t) (C := C) ν
    ⌈c * Real.log d⌉₊ hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond hmean_top hsecond_top
    hconst ha hC0 hC hν_summ hρν hm_pos hcrit d
  have hPZ := paleyZygmund_bpLength_piK (c := 1 / 4) (by norm_num)
    ρ hρpos ν ⌈c * Real.log d⌉₊ d hfirst h2fin
  norm_num at hPZ ⊢
  exact hPZ

private lemma second_envelope_bound {d : ℕ} (hd1 : 1 ≤ d) (hlogd : 1 ≤ Real.log d)
    {D E c Kc : ℝ} (hD0 : 0 ≤ D) (hE0 : 0 ≤ E) (hc0 : 0 ≤ c)
    (hKc : Kc = 1 + E + D * (c + 2))
    (K : ℕ) (hK : ((K + 1 : ℕ) : ℝ) ≤ (c + 2) * Real.log d) :
    (1 + ((d : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal D * ((K + 1 : ℕ) : ℝ≥0∞))
        + ENNReal.ofReal E)
      ≤ ENNReal.ofReal (3 * (Kc * ((d : ℝ) * Real.log d))) := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hlogd0 : 0 ≤ Real.log d := by linarith
  have hdlog : 1 ≤ (d : ℝ) * Real.log d := by
    have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    nlinarith [mul_le_mul hd1' hlogd (by norm_num) hd0]
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]
    have hc2 : 0 ≤ c + 2 := by linarith
    have hprod : 0 ≤ D * (c + 2) := mul_nonneg hD0 hc2
    linarith
  have hKc1 : 1 ≤ Kc := by
    rw [hKc]
    have hc2 : 0 ≤ c + 2 := by linarith
    have hprod : 0 ≤ D * (c + 2) := mul_nonneg hD0 hc2
    linarith
  have hdlog0 : 0 ≤ (d : ℝ) * Real.log d := by linarith
  have hterm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Kc * ((d : ℝ) * Real.log d)) := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Kc * ((d : ℝ) * Real.log d) :=
          mul_le_mul hKc1 hdlog (by norm_num) hKc0
  have hterm2 : ((d : ℕ) : ℝ≥0∞) *
      (ENNReal.ofReal D * ((K + 1 : ℕ) : ℝ≥0∞))
      ≤ ENNReal.ofReal (Kc * ((d : ℝ) * Real.log d)) := by
    have hcastd : ((d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) := by
      exact (ENNReal.ofReal_natCast d).symm
    have hcastK : ((K + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((K + 1 : ℕ) : ℝ) := by
      exact (ENNReal.ofReal_natCast (K + 1)).symm
    rw [hcastd, hcastK, ← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul hd0]
    apply ENNReal.ofReal_le_ofReal
    have h1 : (d : ℝ) * (D * ((K + 1 : ℕ) : ℝ))
        ≤ (d : ℝ) * (D * ((c + 2) * Real.log d)) := by
      have hDle : D * ((K + 1 : ℕ) : ℝ) ≤ D * ((c + 2) * Real.log d) :=
        mul_le_mul_of_nonneg_left hK hD0
      exact mul_le_mul_of_nonneg_left hDle hd0
    calc (d : ℝ) * (D * ((K + 1 : ℕ) : ℝ))
        ≤ (d : ℝ) * (D * ((c + 2) * Real.log d)) := h1
      _ = (D * (c + 2)) * ((d : ℝ) * Real.log d) := by ring
      _ ≤ Kc * ((d : ℝ) * Real.log d) := by
          refine mul_le_mul_of_nonneg_right ?_ hdlog0
          rw [hKc]
          have hE1 : 0 ≤ 1 + E := by linarith
          linarith
  have hterm3 : ENNReal.ofReal E ≤ ENNReal.ofReal (Kc * ((d : ℝ) * Real.log d)) := by
    apply ENNReal.ofReal_le_ofReal
    calc E ≤ Kc := by
          rw [hKc]
          have hc2 : 0 ≤ c + 2 := by linarith
          have hprod : 0 ≤ D * (c + 2) := mul_nonneg hD0 hc2
          linarith
      _ = Kc * 1 := by ring
      _ ≤ Kc * ((d : ℝ) * Real.log d) := mul_le_mul_of_nonneg_left hdlog hKc0
  have hsum := add_le_add (add_le_add hterm1 hterm2) hterm3
  refine hsum.trans (le_of_eq ?_)
  have hX : 0 ≤ Kc * ((d : ℝ) * Real.log d) := mul_nonneg hKc0 hdlog0
  rw [← ENNReal.ofReal_add hX hX]
  rw [← ENNReal.ofReal_add (by linarith [hX]) hX]
  congr 1
  ring

theorem eventually_secondMoment_toReal_le {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∀ᶠ d : ℕ in atTop,
      (piKWeightedSecondMoment ρ hρpos ν ⌈c * Real.log d⌉₊ d).toReal
        ≤ (3 * (1 + C ^ 2 / (1 - t ^ 2 / ρ)
            + C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) * (c + 2)))
          * ((d : ℝ) * Real.log d) := by
  set D : ℝ := C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) with hD
  set E : ℝ := C ^ 2 / (1 - t ^ 2 / ρ) with hE
  set Kc : ℝ := 1 + E + D * (c + 2) with hKc
  have hD0 : 0 ≤ D := by
    rw [hD]
    have hmax : 0 ≤ max 1 (κ ^ 2) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hE0 : 0 ≤ E := by
    rw [hE]
    have hratio : t ^ 2 / ρ < 1 := (div_lt_one hρpos).mpr ht2
    exact div_nonneg (sq_nonneg C) (by linarith)
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]
    have hc2 : 0 ≤ c + 2 := by linarith
    have hprod : 0 ≤ D * (c + 2) := mul_nonneg hD0 hc2
    linarith
  have hlog1 : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log d :=
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [hlog1, eventually_ge_atTop (1 : ℕ)] with d hlogd hd1
  set K := ⌈c * Real.log d⌉₊ with hKdef
  have hlogd0 : 0 ≤ Real.log d := by linarith
  have hKle : ((K + 1 : ℕ) : ℝ) ≤ (c + 2) * Real.log d := by
    have hceil : ((K : ℕ) : ℝ) < c * Real.log d + 1 := by
      rw [hKdef]
      exact Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hc) hlogd0)
    have hcs : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rw [hcs]
    have hc0 : 0 ≤ c := le_of_lt hc
    have hdiff : (c + 2) * Real.log d - (c * Real.log d + 1 + 1)
        = 2 * (Real.log d - 1) := by ring
    have hnn : 0 ≤ 2 * (Real.log d - 1) := by
      have : 0 ≤ Real.log d - 1 := by linarith
      positivity
    linarith
  have hmon := piKWeightedSecondMoment_le_dlogd (ρ := ρ) (t := t) (C := C) ν K
    hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0
    hC hν_summ hρν hm_pos hcrit d
  have hEnv := second_envelope_bound (d := d) hd1 hlogd hD0 hE0 (le_of_lt hc)
    (K := K) (hKc := hKc) hKle
  have hRle' : piKWeightedSecondMoment ρ hρpos ν K d
      ≤ ENNReal.ofReal (3 * (Kc * ((d : ℝ) * Real.log d))) := hmon.trans hEnv
  have hlogd0' : 0 ≤ Real.log d := by linarith
  have hA0 : 0 ≤ 3 * (Kc * ((d : ℝ) * Real.log d)) :=
    mul_nonneg (by norm_num)
      (mul_nonneg hKc0 (mul_nonneg (Nat.cast_nonneg d) hlogd0'))
  calc (piKWeightedSecondMoment ρ hρpos ν K d).toReal
      ≤ (ENNReal.ofReal (3 * (Kc * ((d : ℝ) * Real.log d)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hRle'
    _ = 3 * (Kc * ((d : ℝ) * Real.log d)) := ENNReal.toReal_ofReal hA0
    _ = (3 * (1 + C ^ 2 / (1 - t ^ 2 / ρ)
          + C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) * (c + 2)))
          * ((d : ℝ) * Real.log d) := by
        rw [hKc, hE, hD]
        ring


theorem eventually_survival_mul_dlogd_ge {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (htρ : t < ρ) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρpos ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∀ᶠ d : ℕ in atTop,
      (1 / (16 * (3 * (1 + C ^ 2 / (1 - t ^ 2 / ρ)
          + C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) * (c + 2))))) ≤
        (bpTrajectoryTruncPiK ρ hρpos ν ⌈c * Real.log d⌉₊).real
            {Z : ℕ → List ℕ | (Z d).length ≠ 0}
          * ((d : ℝ) * Real.log d) := by
  set M : ℝ := 3 * (1 + C ^ 2 / (1 - t ^ 2 / ρ)
      + C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) * (c + 2)) with hM
  have hmax : 0 ≤ max 1 (κ ^ 2) := le_trans zero_le_one (le_max_left _ _)
  have hden : 0 ≤ 1 - t ^ 2 / ρ := by
    have hratio : t ^ 2 / ρ < 1 := (div_lt_one hρpos).mpr ht2
    linarith
  have hbracket : 1 ≤ 1 + C ^ 2 / (1 - t ^ 2 / ρ)
      + C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) * (c + 2) := by
    have h1 : 0 ≤ C ^ 2 / (1 - t ^ 2 / ρ) :=
      div_nonneg (sq_nonneg C) hden
    have h2 : 0 ≤ C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) * (c + 2) := by
      have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      have hc2 : 0 ≤ c + 2 := by linarith
      positivity
    linarith
  have hMpos : 0 < M := by
    rw [hM]
    have : 0 < 1 + C ^ 2 / (1 - t ^ 2 / ρ)
        + C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) * (c + 2) := by linarith
    linarith
  filter_upwards [eventually_paleyZygmund_survival (ρ := ρ) (t := t) (C := C) (c := c)
      ν hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0
      htρ hc hclog hC hfin hν_summ hρν hm_pos hcrit,
    eventually_secondMoment_toReal_le (ρ := ρ) (t := t) (C := C) (c := c)
      ν hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0
      hc hC hν_summ hρν hm_pos hcrit] with d hPZ hS
  set K := ⌈c * Real.log d⌉₊ with hKdef
  have hP0 : 0 ≤ (bpTrajectoryTruncPiK ρ hρpos ν K).real
      {Z : ℕ → List ℕ | (Z d).length ≠ 0} := measureReal_nonneg
  have h2 := mul_le_mul_of_nonneg_left hS hP0
  have hcomb : (1 / 16 : ℝ) ≤
      (bpTrajectoryTruncPiK ρ hρpos ν K).real {Z : ℕ → List ℕ | (Z d).length ≠ 0}
        * (M * ((d : ℝ) * Real.log d)) := hPZ.trans h2
  have htarget : (1 / 16 : ℝ) ≤
      M * ((bpTrajectoryTruncPiK ρ hρpos ν K).real {Z : ℕ → List ℕ | (Z d).length ≠ 0}
        * ((d : ℝ) * Real.log d)) := by
    calc (1 / 16 : ℝ) ≤
        (bpTrajectoryTruncPiK ρ hρpos ν K).real {Z : ℕ → List ℕ | (Z d).length ≠ 0}
          * (M * ((d : ℝ) * Real.log d)) := hcomb
      _ = M * ((bpTrajectoryTruncPiK ρ hρpos ν K).real {Z : ℕ → List ℕ | (Z d).length ≠ 0}
          * ((d : ℝ) * Real.log d)) := by ring
  have hrew : (1 / (16 * M)) = (1 / 16) / M := by field_simp
  rw [show (1 / (16 * (3 * (1 + C ^ 2 / (1 - t ^ 2 / ρ)
        + C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) * (c + 2))))) = 1 / (16 * M) by rw [hM]]
  rw [hrew]
  exact (div_le_iff₀ hMpos).mpr (by rw [mul_comm]; exact htarget)

private def truncChildMap (K a : ℕ) (cs : List ℕ) : List ℕ :=
  if a ≤ K then cs.filter (fun y => decide (y ≤ K)) else []

private lemma truncChildMap_sublist (K a : ℕ) (cs : List ℕ) :
    (truncChildMap K a cs).Sublist cs := by
  unfold truncChildMap
  by_cases ha : a ≤ K
  · rw [ite_eq_left ha]
    exact List.filter_sublist
  · rw [ite_eq_right ha]
    exact List.nil_sublist cs

private lemma offspringPMFTrunc_eq_map (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K a : ℕ) :
    offspringPMFTrunc ρ hρ ν K a = (offspringPMF ρ hρ ν a).map (truncChildMap K a) := by
  unfold offspringPMFTrunc
  by_cases ha : a ≤ K
  · rw [ite_eq_left ha]
    exact congrArg (fun f => PMF.map f (offspringPMF ρ hρ ν a))
      (by funext cs; simp [truncChildMap, ha])
  · rw [ite_eq_right ha]
    have hfun : truncChildMap K a = Function.const (List ℕ) [] := by
      funext cs; simp [truncChildMap, ha]
    rw [hfun]
    exact (PMF.map_const (offspringPMF ρ hρ ν a) ([] : List ℕ)).symm

private lemma tsum_bpStepPMF_mul (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (a : ℕ) (rest : List ℕ) (H : List ℕ → ℝ≥0∞) :
    (∑' s' : List ℕ, bpStepPMF ρ hρ ν (a :: rest) s' * H s')
      = ∑' cs : List ℕ, offspringPMF ρ hρ ν a cs *
          ∑' rs : List ℕ, bpStepPMF ρ hρ ν rest rs * H (cs ++ rs) := by
  have hstep : bpStepPMF ρ hρ ν (a :: rest) =
      (offspringPMF ρ hρ ν a).bind (fun cs =>
        (bpStepPMF ρ hρ ν rest).map (fun rs => cs ++ rs)) := rfl
  rw [hstep, tsum_pmf_bind_mul]
  refine tsum_congr fun cs => ?_
  congr 1
  rw [tsum_pmf_map_mul]

private lemma tsum_bpStepPMFTrunc_mul (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (a : ℕ) (rest : List ℕ) (H : List ℕ → ℝ≥0∞) :
    (∑' s' : List ℕ, bpStepPMFTrunc ρ hρ ν K (a :: rest) s' * H s')
      = ∑' cs : List ℕ, offspringPMFTrunc ρ hρ ν K a cs *
          ∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K rest rs * H (cs ++ rs) := by
  have hstep : bpStepPMFTrunc ρ hρ ν K (a :: rest) =
      (offspringPMFTrunc ρ hρ ν K a).bind (fun cs =>
        (bpStepPMFTrunc ρ hρ ν K rest).map (fun rs => cs ++ rs)) := rfl
  rw [hstep, tsum_pmf_bind_mul]
  refine tsum_congr fun cs => ?_
  congr 1
  rw [tsum_pmf_map_mul]


private lemma stepFull_sublist_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {G : List ℕ → ℝ≥0∞}
    (hG : ∀ {s₁ s₂ : List ℕ}, s₁.Sublist s₂ → G s₁ ≤ G s₂) :
    ∀ (s₁ s₂ : List ℕ), s₁.Sublist s₂ → ∀ (p₁ p₂ : List ℕ), p₁.Sublist p₂ →
      (∑' rs : List ℕ, bpStepPMF ρ hρ ν s₁ rs * G (p₁ ++ rs))
        ≤ ∑' rs : List ℕ, bpStepPMF ρ hρ ν s₂ rs * G (p₂ ++ rs) := by
  intro s₁ s₂ hs
  refine List.Sublist.rec
    (motive := fun l₁ l₂ _ => ∀ (p₁ p₂ : List ℕ), p₁.Sublist p₂ →
      (∑' rs : List ℕ, bpStepPMF ρ hρ ν l₁ rs * G (p₁ ++ rs))
        ≤ ∑' rs : List ℕ, bpStepPMF ρ hρ ν l₂ rs * G (p₂ ++ rs)) ?_ ?_ ?_ hs
  · intro p₁ p₂ hp
    have hL : (∑' rs : List ℕ, bpStepPMF ρ hρ ν [] rs * G (p₁ ++ rs)) = G p₁ := by
      rw [show bpStepPMF ρ hρ ν [] = PMF.pure [] from rfl, tsum_eq_single []]
      · simp
      · intro rs hrs
        simp [PMF.pure_apply, hrs]
    have hR : (∑' rs : List ℕ, bpStepPMF ρ hρ ν [] rs * G (p₂ ++ rs)) = G p₂ := by
      rw [show bpStepPMF ρ hρ ν [] = PMF.pure [] from rfl, tsum_eq_single []]
      · simp
      · intro rs hrs
        simp [PMF.pure_apply, hrs]
    rw [hL, hR]
    exact hG hp
  · intro l₁ l₂ a h ih p₁ p₂ hp
    have hL_eq : (∑' cs : List ℕ, offspringPMF ρ hρ ν a cs *
        (∑' rs : List ℕ, bpStepPMF ρ hρ ν l₁ rs * G (p₁ ++ rs)))
        = ∑' rs : List ℕ, bpStepPMF ρ hρ ν l₁ rs * G (p₁ ++ rs) := by
      rw [ENNReal.tsum_mul_right, (offspringPMF ρ hρ ν a).tsum_coe, one_mul]
    calc (∑' rs : List ℕ, bpStepPMF ρ hρ ν l₁ rs * G (p₁ ++ rs))
        = ∑' cs : List ℕ, offspringPMF ρ hρ ν a cs *
            (∑' rs : List ℕ, bpStepPMF ρ hρ ν l₁ rs * G (p₁ ++ rs)) := hL_eq.symm
      _ ≤ ∑' cs : List ℕ, offspringPMF ρ hρ ν a cs *
            (∑' rs : List ℕ, bpStepPMF ρ hρ ν l₂ rs * G ((p₂ ++ cs) ++ rs)) := by
          refine tsum_le_tsum fun cs => mul_le_mul' le_rfl ?_
          simpa only [List.append_assoc] using
            ih p₁ (p₂ ++ cs) (hp.trans (List.sublist_append_left p₂ cs))
      _ = ∑' rs : List ℕ, bpStepPMF ρ hρ ν (a :: l₂) rs * G (p₂ ++ rs) := by
          rw [tsum_bpStepPMF_mul ρ hρ ν a l₂ (fun rs => G (p₂ ++ rs))]
          refine tsum_congr fun cs => congrArg (offspringPMF ρ hρ ν a cs * ·) ?_
          refine tsum_congr fun rs => ?_
          rw [List.append_assoc]
  · intro l₁ l₂ a h ih p₁ p₂ hp
    calc (∑' rs : List ℕ, bpStepPMF ρ hρ ν (a :: l₁) rs * G (p₁ ++ rs))
        = ∑' cs : List ℕ, offspringPMF ρ hρ ν a cs *
            (∑' rs : List ℕ, bpStepPMF ρ hρ ν l₁ rs * G ((p₁ ++ cs) ++ rs)) := by
          rw [tsum_bpStepPMF_mul ρ hρ ν a l₁ (fun rs => G (p₁ ++ rs))]
          refine tsum_congr fun cs => congrArg (offspringPMF ρ hρ ν a cs * ·) ?_
          refine tsum_congr fun rs => ?_
          rw [List.append_assoc]
      _ ≤ ∑' cs : List ℕ, offspringPMF ρ hρ ν a cs *
            (∑' rs : List ℕ, bpStepPMF ρ hρ ν l₂ rs * G ((p₂ ++ cs) ++ rs)) := by
          refine tsum_le_tsum fun cs => mul_le_mul' le_rfl ?_
          exact ih (p₁ ++ cs) (p₂ ++ cs) (hp.append_right cs)
      _ = ∑' rs : List ℕ, bpStepPMF ρ hρ ν (a :: l₂) rs * G (p₂ ++ rs) := by
          rw [tsum_bpStepPMF_mul ρ hρ ν a l₂ (fun rs => G (p₂ ++ rs))]
          refine tsum_congr fun cs => congrArg (offspringPMF ρ hρ ν a cs * ·) ?_
          refine tsum_congr fun rs => ?_
          rw [List.append_assoc]

private lemma stepMix_sublist_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    {G : List ℕ → ℝ≥0∞}
    (hG : ∀ {s₁ s₂ : List ℕ}, s₁.Sublist s₂ → G s₁ ≤ G s₂) :
    ∀ (s₁ s₂ : List ℕ), s₁.Sublist s₂ → ∀ (p₁ p₂ : List ℕ), p₁.Sublist p₂ →
      (∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K s₁ rs * G (p₁ ++ rs))
        ≤ ∑' rs : List ℕ, bpStepPMF ρ hρ ν s₂ rs * G (p₂ ++ rs) := by
  intro s₁ s₂ hs
  refine List.Sublist.rec
    (motive := fun l₁ l₂ _ => ∀ (p₁ p₂ : List ℕ), p₁.Sublist p₂ →
      (∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K l₁ rs * G (p₁ ++ rs))
        ≤ ∑' rs : List ℕ, bpStepPMF ρ hρ ν l₂ rs * G (p₂ ++ rs)) ?_ ?_ ?_ hs
  · intro p₁ p₂ hp
    have hL : (∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K [] rs * G (p₁ ++ rs)) = G p₁ := by
      rw [show bpStepPMFTrunc ρ hρ ν K [] = PMF.pure [] from rfl, tsum_eq_single []]
      · simp
      · intro rs hrs
        simp [PMF.pure_apply, hrs]
    have hR : (∑' rs : List ℕ, bpStepPMF ρ hρ ν [] rs * G (p₂ ++ rs)) = G p₂ := by
      rw [show bpStepPMF ρ hρ ν [] = PMF.pure [] from rfl, tsum_eq_single []]
      · simp
      · intro rs hrs
        simp [PMF.pure_apply, hrs]
    rw [hL, hR]
    exact hG hp
  · intro l₁ l₂ a h ih p₁ p₂ hp
    have hL_eq : (∑' cs : List ℕ, offspringPMF ρ hρ ν a cs *
        (∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K l₁ rs * G (p₁ ++ rs)))
        = ∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K l₁ rs * G (p₁ ++ rs) := by
      rw [ENNReal.tsum_mul_right, (offspringPMF ρ hρ ν a).tsum_coe, one_mul]
    calc (∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K l₁ rs * G (p₁ ++ rs))
        = ∑' cs : List ℕ, offspringPMF ρ hρ ν a cs *
            (∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K l₁ rs * G (p₁ ++ rs)) := hL_eq.symm
      _ ≤ ∑' cs : List ℕ, offspringPMF ρ hρ ν a cs *
            (∑' rs : List ℕ, bpStepPMF ρ hρ ν l₂ rs * G ((p₂ ++ cs) ++ rs)) := by
          refine tsum_le_tsum fun cs => mul_le_mul' le_rfl ?_
          simpa only [List.append_assoc] using
            ih p₁ (p₂ ++ cs) (hp.trans (List.sublist_append_left p₂ cs))
      _ = ∑' rs : List ℕ, bpStepPMF ρ hρ ν (a :: l₂) rs * G (p₂ ++ rs) := by
          rw [tsum_bpStepPMF_mul ρ hρ ν a l₂ (fun rs => G (p₂ ++ rs))]
          refine tsum_congr fun cs => congrArg (offspringPMF ρ hρ ν a cs * ·) ?_
          refine tsum_congr fun rs => ?_
          rw [List.append_assoc]
  · intro l₁ l₂ a h ih p₁ p₂ hp
    calc (∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K (a :: l₁) rs * G (p₁ ++ rs))
        = ∑' cs : List ℕ, offspringPMF ρ hρ ν a cs *
            (∑' rs : List ℕ, bpStepPMFTrunc ρ hρ ν K l₁ rs *
              G ((p₁ ++ truncChildMap K a cs) ++ rs)) := by
          rw [tsum_bpStepPMFTrunc_mul ρ hρ ν K a l₁ (fun rs => G (p₁ ++ rs))]
          simp_rw [offspringPMFTrunc_eq_map]
          rw [tsum_pmf_map_mul]
          refine tsum_congr fun cs => congrArg (offspringPMF ρ hρ ν a cs * ·) ?_
          refine tsum_congr fun rs => ?_
          rw [List.append_assoc]
      _ ≤ ∑' cs : List ℕ, offspringPMF ρ hρ ν a cs *
            (∑' rs : List ℕ, bpStepPMF ρ hρ ν l₂ rs * G ((p₂ ++ cs) ++ rs)) := by
          refine tsum_le_tsum fun cs => mul_le_mul' le_rfl ?_
          refine ih (p₁ ++ truncChildMap K a cs) (p₂ ++ cs) ?_
          exact hp.append (truncChildMap_sublist K a cs)
      _ = ∑' rs : List ℕ, bpStepPMF ρ hρ ν (a :: l₂) rs * G (p₂ ++ rs) := by
          rw [tsum_bpStepPMF_mul ρ hρ ν a l₂ (fun rs => G (p₂ ++ rs))]
          refine tsum_congr fun cs => congrArg (offspringPMF ρ hρ ν a cs * ·) ?_
          refine tsum_congr fun rs => ?_
          rw [List.append_assoc]


@[expose] noncomputable def indLength (d : ℕ) (Z : ℕ → List ℕ) : ℝ≥0∞ :=
  if (Z d).length ≠ 0 then 1 else 0

lemma measurable_indLength (d : ℕ) : Measurable (indLength d) := by
  have h : indLength d =
      (fun Z : ℕ → List ℕ => if (Z d).length ≠ 0 then (1 : ℝ≥0∞) else 0) := rfl
  rw [h]
  exact (Measurable.of_discrete
    (f := fun L : List ℕ => if L.length ≠ 0 then (1 : ℝ≥0∞) else 0)).comp (measurable_pi_apply d)

@[expose] noncomputable def survTruncE (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K d : ℕ)
    (s : List ℕ) : ℝ≥0∞ :=
  ∫⁻ Z, indLength d Z ∂(trajFrom (bpStepPMFTrunc ρ hρ ν K) s)

@[expose] noncomputable def survFullE (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ)
    (s : List ℕ) : ℝ≥0∞ :=
  ∫⁻ Z, indLength d Z ∂(trajFrom (bpStepPMF ρ hρ ν) s)

lemma survTruncE_zero (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ) (s : List ℕ) :
    survTruncE ρ hρ ν K 0 s = if s.length ≠ 0 then 1 else 0 := by
  unfold survTruncE
  have hae : ∀ᵐ Z ∂(trajFrom (bpStepPMFTrunc ρ hρ ν K) s),
      indLength 0 Z = (if s.length ≠ 0 then (1 : ℝ≥0∞) else 0) := by
    filter_upwards [trajFrom_ae_zero (bpStepPMFTrunc ρ hρ ν K) s] with Z hZ
    simp [indLength, hZ]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

lemma survFullE_zero (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (s : List ℕ) :
    survFullE ρ hρ ν 0 s = if s.length ≠ 0 then 1 else 0 := by
  unfold survFullE
  have hae : ∀ᵐ Z ∂(trajFrom (bpStepPMF ρ hρ ν) s),
      indLength 0 Z = (if s.length ≠ 0 then (1 : ℝ≥0∞) else 0) := by
    filter_upwards [trajFrom_ae_zero (bpStepPMF ρ hρ ν) s] with Z hZ
    simp [indLength, hZ]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

lemma survTruncE_succ (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K d : ℕ) (s : List ℕ) :
    survTruncE ρ hρ ν K (d + 1) s =
      ∑' s' : List ℕ, bpStepPMFTrunc ρ hρ ν K s s' * survTruncE ρ hρ ν K d s' := by
  unfold survTruncE
  rw [lintegral_trajFrom (bpStepPMFTrunc ρ hρ ν K) s (measurable_indLength (d + 1))]
  refine tsum_congr fun s' => ?_
  congr 1

lemma survFullE_succ (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (s : List ℕ) :
    survFullE ρ hρ ν (d + 1) s =
      ∑' s' : List ℕ, bpStepPMF ρ hρ ν s s' * survFullE ρ hρ ν d s' := by
  unfold survFullE
  rw [lintegral_trajFrom (bpStepPMF ρ hρ ν) s (measurable_indLength (d + 1))]
  refine tsum_congr fun s' => ?_
  congr 1

theorem surv_trunc_dom_full (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ) :
    ∀ d : ℕ,
      (∀ s₁ s₂ : List ℕ, s₁.Sublist s₂ →
        survFullE ρ hρ ν d s₁ ≤ survFullE ρ hρ ν d s₂)
      ∧ (∀ s₁ s₂ : List ℕ, s₁.Sublist s₂ →
        survTruncE ρ hρ ν K d s₁ ≤ survFullE ρ hρ ν d s₂) := by
  intro d
  induction d with
  | zero =>
      constructor
      · intro s₁ s₂ hs
        rw [survFullE_zero, survFullE_zero]
        by_cases h : s₁.length ≠ 0
        · have hlen : s₁.length ≤ s₂.length := hs.length_le
          have h₂ : s₂.length ≠ 0 := by omega
          simp [h, h₂]
        · simp [h]
      · intro s₁ s₂ hs
        rw [survTruncE_zero, survFullE_zero]
        by_cases h : s₁.length ≠ 0
        · have hlen : s₁.length ≤ s₂.length := hs.length_le
          have h₂ : s₂.length ≠ 0 := by omega
          simp [h, h₂]
        · simp [h]
  | succ d ih =>
      obtain ⟨ihFull, ihMix⟩ := ih
      constructor
      · intro s₁ s₂ hs
        rw [survFullE_succ, survFullE_succ]
        have h := stepFull_sublist_sum (ρ := ρ) (hρ := hρ) (ν := ν)
          (G := survFullE ρ hρ ν d) (fun {s₁ s₂} hs => ihFull s₁ s₂ hs) s₁ s₂ hs [] [] (List.Sublist.refl [])
        simpa using h
      · intro s₁ s₂ hs
        calc survTruncE ρ hρ ν K (d + 1) s₁
            = ∑' s' : List ℕ,
                bpStepPMFTrunc ρ hρ ν K s₁ s' * survTruncE ρ hρ ν K d s' :=
                survTruncE_succ ρ hρ ν K d s₁
          _ ≤ ∑' s' : List ℕ,
                bpStepPMFTrunc ρ hρ ν K s₁ s' * survFullE ρ hρ ν d s' := by
                refine tsum_le_tsum fun s' => mul_le_mul' le_rfl ?_
                exact ihMix s' s' (List.Sublist.refl s')
          _ ≤ ∑' s' : List ℕ,
                bpStepPMF ρ hρ ν s₂ s' * survFullE ρ hρ ν d s' := by
                have h := stepMix_sublist_sum (ρ := ρ) (hρ := hρ) (ν := ν) K
                  (G := survFullE ρ hρ ν d) (fun {s₁ s₂} hs => ihFull s₁ s₂ hs) s₁ s₂ hs [] [] (List.Sublist.refl [])
                simpa using h
          _ = survFullE ρ hρ ν (d + 1) s₂ := (survFullE_succ ρ hρ ν d s₂).symm

@[expose] noncomputable def piInf (ρ : ℝ) (i : ℕ) : ℝ :=
  (1 - ρ⁻¹) * ρ⁻¹ ^ i

theorem piInf_nonneg {ρ : ℝ} (hρ1 : 1 < ρ) (i : ℕ) : 0 ≤ piInf ρ i := by
  have hρpos : 0 < ρ := by linarith
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρpos.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  exact mul_nonneg (by linarith) (pow_nonneg hr0 i)

theorem tsum_piInf {ρ : ℝ} (hρ1 : 1 < ρ) : (∑' i : ℕ, piInf ρ i) = 1 := by
  have hρpos : 0 < ρ := by linarith
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρpos.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hne : (1 - ρ⁻¹) ≠ 0 := by linarith
  calc (∑' i : ℕ, piInf ρ i) = (1 - ρ⁻¹) * (∑' i : ℕ, ρ⁻¹ ^ i) := by
        unfold piInf
        rw [tsum_mul_left]
    _ = (1 - ρ⁻¹) * (1 - ρ⁻¹)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hr1]
    _ = 1 := mul_inv_cancel₀ hne

@[expose] noncomputable def bpTrajectoryPi (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    Measure (ℕ → List ℕ) :=
  Measure.sum fun i : ℕ => ENNReal.ofReal (piInf ρ i) • bpTrajectory ρ hρ ν i

theorem bpTrajectoryPi_univ {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) (ν : PMF ℕ) :
    (bpTrajectoryPi ρ hρ ν) Set.univ = 1 := by
  unfold bpTrajectoryPi
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have huniv : ∀ i : ℕ, bpTrajectory ρ hρ ν i Set.univ = 1 := by
    intro i
    unfold bpTrajectory
    exact measure_univ
  have h : ∀ i : ℕ, (ENNReal.ofReal (piInf ρ i) • bpTrajectory ρ hρ ν i) Set.univ
      = ENNReal.ofReal (piInf ρ i) := by
    intro i
    rw [smul_apply, smul_eq_mul, huniv i, mul_one]
  simp_rw [h]
  have hnn : ∀ i : ℕ, 0 ≤ piInf ρ i := fun i => piInf_nonneg hρ1 i
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hsumm : Summable fun i : ℕ => piInf ρ i := by
    simpa [piInf] using (summable_geometric_of_lt_one hr0 hr1).mul_left (1 - ρ⁻¹)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm, tsum_piInf hρ1]
  simp

lemma measurableSet_bpLength_ne_zero (d : ℕ) :
    MeasurableSet {Z : ℕ → List ℕ | (Z d).length ≠ 0} := by
  have hm : Measurable fun Z : ℕ → List ℕ => (Z d).length :=
    (Measurable.of_discrete (f := fun L : List ℕ => L.length)).comp
      (measurable_pi_apply d)
  have hset : {Z : ℕ → List ℕ | (Z d).length ≠ 0} =
      (fun Z : ℕ → List ℕ => (Z d).length) ⁻¹' ({n : ℕ | n ≠ 0}) := rfl
  rw [hset]
  apply hm
  rw [show ({n : ℕ | n ≠ 0} : Set ℕ) = ({0} : Set ℕ)ᶜ by ext n; simp]
  exact (measurableSet_singleton (0 : ℕ)).compl

lemma measure_set_length_ne_zero_eq_lint (μ : Measure (ℕ → List ℕ)) (d : ℕ) :
    μ {Z : ℕ → List ℕ | (Z d).length ≠ 0} = ∫⁻ Z, indLength d Z ∂μ := by
  have hind : indLength d =
      ({Z : ℕ → List ℕ | (Z d).length ≠ 0}).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext Z
    by_cases h : Z d = []
    · have hlen : indLength d Z = 0 := by simp [indLength, h]
      rw [hlen, Set.indicator_apply]
      simp [h]
    · have hlen : indLength d Z = 1 := by simp [indLength, h]
      rw [hlen, Set.indicator_apply]
      simp [h]
  rw [hind]
  exact (lintegral_indicator_one (measurableSet_bpLength_ne_zero d)).symm

theorem measure_bpTrajectoryTruncPiK_length_ne_zero (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K d : ℕ) :
    (bpTrajectoryTruncPiK ρ hρ ν K) {Z : ℕ → List ℕ | (Z d).length ≠ 0}
      = ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * survTruncE ρ hρ ν K d [i] := by
  unfold bpTrajectoryTruncPiK
  rw [Measure.sum_apply _ (measurableSet_bpLength_ne_zero d)]
  refine tsum_congr fun i => ?_
  rw [smul_apply, smul_eq_mul]
  congr 1
  rw [measure_set_length_ne_zero_eq_lint]
  rfl

theorem measure_bpTrajectoryPi_length_ne_zero (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) :
    (bpTrajectoryPi ρ hρ ν) {Z : ℕ → List ℕ | (Z d).length ≠ 0}
      = ∑' i : ℕ, ENNReal.ofReal (piInf ρ i) * survFullE ρ hρ ν d [i] := by
  unfold bpTrajectoryPi
  rw [Measure.sum_apply _ (measurableSet_bpLength_ne_zero d)]
  refine tsum_congr fun i => ?_
  rw [smul_apply, smul_eq_mul]
  congr 1
  rw [measure_set_length_ne_zero_eq_lint]
  rfl


theorem eventual_factor_ge_half {ρ c : ℝ} (hρ1 : 1 < ρ) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop,
      (1 / 2 : ℝ) ≤
        (1 - ρ⁻¹) * ∑ j ∈ Finset.range (⌈c * Real.log d⌉₊ + 1), ρ⁻¹ ^ j := by
  have hρpos : 0 < ρ := by linarith
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρpos.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hpowlim : Tendsto (fun n : ℕ => ρ⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hKlim : Tendsto (fun d : ℕ => ⌈c * Real.log d⌉₊ + 1) atTop atTop :=
    tendsto_atTop_mono (fun d : ℕ => Nat.le_succ _) (tendsto_ceil_const_mul_log_atTop hc)
  have hpowT := hpowlim.comp hKlim
  filter_upwards [hpowT.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with d hd
  have hd' : ρ⁻¹ ^ (⌈c * Real.log d⌉₊ + 1) ≤ 1 / 2 := hd
  have hgeom : (1 - ρ⁻¹) * ∑ j ∈ Finset.range (⌈c * Real.log d⌉₊ + 1), ρ⁻¹ ^ j
      = 1 - ρ⁻¹ ^ (⌈c * Real.log d⌉₊ + 1) := by
    have h := geom_sum_mul ρ⁻¹ (⌈c * Real.log d⌉₊ + 1)
    calc (1 - ρ⁻¹) * ∑ j ∈ Finset.range (⌈c * Real.log d⌉₊ + 1), ρ⁻¹ ^ j
        = -(∑ j ∈ Finset.range (⌈c * Real.log d⌉₊ + 1), ρ⁻¹ ^ j) * (ρ⁻¹ - 1) := by ring
      _ = -((∑ j ∈ Finset.range (⌈c * Real.log d⌉₊ + 1), ρ⁻¹ ^ j) * (ρ⁻¹ - 1)) := by ring
      _ = -(ρ⁻¹ ^ (⌈c * Real.log d⌉₊ + 1) - 1) := by rw [h]
      _ = 1 - ρ⁻¹ ^ (⌈c * Real.log d⌉₊ + 1) := by ring
  linarith

theorem measureReal_trunc_le_two_mul_pi {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) (ν : PMF ℕ)
    (K d : ℕ)
    (hcK : (1 / 2 : ℝ) ≤
      (1 - ρ⁻¹) * ∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j) :
    (bpTrajectoryTruncPiK ρ hρ ν K).real {Z : ℕ → List ℕ | (Z d).length ≠ 0}
      ≤ 2 * (bpTrajectoryPi ρ hρ ν).real {Z : ℕ → List ℕ | (Z d).length ≠ 0} := by
  set ZK : ℝ := ∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j with hZK
  have hZKpos : 0 < ZK := by rw [hZK]; exact piK_denom_pos hρ K
  set cK : ℝ := (1 - ρ⁻¹) * ZK with hcKdef
  have hcKpos : 0 < cK := lt_of_lt_of_le (by norm_num) hcK
  have hpi_le : ∀ i : ℕ, ENNReal.ofReal (piK ρ K i) ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal (piInf ρ i) := by
    intro i
    have hreal : piK ρ K i ≤ 2 * piInf ρ i := by
      by_cases hi : i ≤ K
      · have hpi_eq : piInf ρ i = cK * piK ρ K i := by
          unfold piInf
          rw [piK_of_le hi]
          dsimp [cK]
          rw [← hZK]
          field_simp [hZKpos.ne']
        calc piK ρ K i = 1 * piK ρ K i := (one_mul _).symm
          _ ≤ (2 * cK) * piK ρ K i := by
              refine mul_le_mul_of_nonneg_right ?_ (piK_nonneg hρ K i)
              linarith
          _ = 2 * (cK * piK ρ K i) := by ring
          _ = 2 * piInf ρ i := by rw [hpi_eq]
      · rw [piK_of_gt (by omega)]
        have hnn : 0 ≤ piInf ρ i := piInf_nonneg hρ1 i
        linarith
    calc ENNReal.ofReal (piK ρ K i)
        ≤ ENNReal.ofReal (2 * piInf ρ i) := ENNReal.ofReal_le_ofReal hreal
      _ = (2 : ℝ≥0∞) * ENNReal.ofReal (piInf ρ i) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hstep1 : (∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * survTruncE ρ hρ ν K d [i])
      ≤ ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * survFullE ρ hρ ν d [i] := by
    refine tsum_le_tsum fun i => mul_le_mul' le_rfl ?_
    exact (surv_trunc_dom_full ρ hρ ν K d).2 [i] [i] (List.Sublist.refl [i])
  have hTle2 : (bpTrajectoryTruncPiK ρ hρ ν K) {Z : ℕ → List ℕ | (Z d).length ≠ 0}
      ≤ 2 * (bpTrajectoryPi ρ hρ ν) {Z : ℕ → List ℕ | (Z d).length ≠ 0} := by
    rw [measure_bpTrajectoryTruncPiK_length_ne_zero,
      measure_bpTrajectoryPi_length_ne_zero]
    calc (∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * survTruncE ρ hρ ν K d [i])
        ≤ ∑' i : ℕ, ENNReal.ofReal (piK ρ K i) * survFullE ρ hρ ν d [i] := hstep1
      _ ≤ ∑' i : ℕ, ((2 : ℝ≥0∞) * ENNReal.ofReal (piInf ρ i)) *
            survFullE ρ hρ ν d [i] := by
          refine tsum_le_tsum fun i => ?_
          exact mul_le_mul' (hpi_le i) le_rfl
      _ = 2 * ∑' i : ℕ, ENNReal.ofReal (piInf ρ i) * survFullE ρ hρ ν d [i] := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun i => ?_
          rw [mul_assoc]
  have hFle1 : (bpTrajectoryPi ρ hρ ν) {Z : ℕ → List ℕ | (Z d).length ≠ 0} ≤ 1 := by
    have hsub : (bpTrajectoryPi ρ hρ ν) {Z : ℕ → List ℕ | (Z d).length ≠ 0}
        ≤ (bpTrajectoryPi ρ hρ ν) Set.univ := measure_mono (Set.subset_univ _)
    rw [bpTrajectoryPi_univ hρ hρ1 ν] at hsub
    exact hsub
  have h2Fne : (2 : ℝ≥0∞) * (bpTrajectoryPi ρ hρ ν) {Z : ℕ → List ℕ | (Z d).length ≠ 0}
      ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by norm_num)
      (ne_top_of_le_ne_top ENNReal.one_ne_top hFle1)
  have hreal := ENNReal.toReal_mono h2Fne hTle2
  rw [measureReal_def, measureReal_def]
  simpa [ENNReal.toReal_mul] using hreal


theorem eventually_full_survival_mul_dlogd_ge {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (htρ : t < ρ) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρpos ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∀ᶠ d : ℕ in atTop,
      (1 / (32 * (3 * (1 + C ^ 2 / (1 - t ^ 2 / ρ)
          + C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) * (c + 2))))) ≤
        (bpTrajectoryPi ρ hρpos ν).real {Z : ℕ → List ℕ | (Z d).length ≠ 0}
          * ((d : ℝ) * Real.log d) := by
  have hρ1 : 1 < ρ := by rw [hρ]; linarith
  set M : ℝ := 3 * (1 + C ^ 2 / (1 - t ^ 2 / ρ)
      + C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) * (c + 2)) with hM
  have hden : 0 ≤ 1 - t ^ 2 / ρ := by
    have hratio : t ^ 2 / ρ < 1 := (div_lt_one hρpos).mpr ht2
    linarith
  have hbracket : 1 ≤ 1 + C ^ 2 / (1 - t ^ 2 / ρ)
      + C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) * (c + 2) := by
    have h1 : 0 ≤ C ^ 2 / (1 - t ^ 2 / ρ) := div_nonneg (sq_nonneg C) hden
    have h2 : 0 ≤ C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) * (c + 2) := by
      have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      have hc2 : 0 ≤ c + 2 := by linarith
      positivity
    linarith
  have hMpos : 0 < M := by rw [hM]; linarith
  filter_upwards [eventually_survival_mul_dlogd_ge (ρ := ρ) (t := t) (C := C) (c := c)
      ν hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0
      htρ hc hclog hC hfin hν_summ hρν hm_pos hcrit,
    eventual_factor_ge_half (ρ := ρ) (c := c) hρ1 hc,
    eventually_ge_atTop (1 : ℕ)] with d hTrunc hFactor hd1
  set K := ⌈c * Real.log d⌉₊ with hKdef
  have hcomp : (bpTrajectoryTruncPiK ρ hρpos ν K).real
      {Z : ℕ → List ℕ | (Z d).length ≠ 0}
      ≤ 2 * (bpTrajectoryPi ρ hρpos ν).real {Z : ℕ → List ℕ | (Z d).length ≠ 0} :=
    measureReal_trunc_le_two_mul_pi hρpos hρ1 ν K d hFactor
  have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd1'
  have hdlog0 : 0 ≤ (d : ℝ) * Real.log d := mul_nonneg (Nat.cast_nonneg d) hlogd
  have hstep := mul_le_mul_of_nonneg_right hcomp hdlog0
  have h2 : (1 / (16 * M)) ≤
      2 * ((bpTrajectoryPi ρ hρpos ν).real {Z : ℕ → List ℕ | (Z d).length ≠ 0}
        * ((d : ℝ) * Real.log d)) := by
    calc (1 / (16 * M))
        ≤ (bpTrajectoryTruncPiK ρ hρpos ν K).real
            {Z : ℕ → List ℕ | (Z d).length ≠ 0} * ((d : ℝ) * Real.log d) := hTrunc
      _ ≤ (2 * (bpTrajectoryPi ρ hρpos ν).real
            {Z : ℕ → List ℕ | (Z d).length ≠ 0}) * ((d : ℝ) * Real.log d) := hstep
      _ = 2 * ((bpTrajectoryPi ρ hρpos ν).real
            {Z : ℕ → List ℕ | (Z d).length ≠ 0} * ((d : ℝ) * Real.log d)) := by ring
  have h3 : (1 / (16 * M)) / 2 ≤
      (bpTrajectoryPi ρ hρpos ν).real {Z : ℕ → List ℕ | (Z d).length ≠ 0}
        * ((d : ℝ) * Real.log d) :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  have heq : (1 / (16 * M)) / 2 = 1 / (32 * M) := by
    field_simp [hMpos.ne']
    ring
  rw [heq] at h3
  exact h3


theorem eventually_full_survival_nonempty_mul_dlogd_ge {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (htρ : t < ρ) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρpos ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∀ᶠ d : ℕ in atTop,
      (1 / (32 * (3 * (1 + C ^ 2 / (1 - t ^ 2 / ρ)
          + C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2) * (c + 2))))) ≤
        (bpTrajectoryPi ρ hρpos ν).real {Z : ℕ → List ℕ | Z d ≠ []}
          * ((d : ℝ) * Real.log d) := by
  filter_upwards [eventually_full_survival_mul_dlogd_ge (ρ := ρ) (t := t) (C := C) (c := c)
      ν hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0
      htρ hc hclog hC hfin hν_summ hρν hm_pos hcrit] with d hd
  have hset : {Z : ℕ → List ℕ | Z d ≠ []} =
      {Z : ℕ → List ℕ | (Z d).length ≠ 0} := by
    ext Z
    simp [List.length_eq_zero_iff]
  rwa [hset]

end EJP.P25_EJP1460
