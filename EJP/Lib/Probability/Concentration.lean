module

public import EJP.Lib.Probability.PMF
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

public section

namespace EJP.Lib.Probability

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-!
# Concentration inequalities

Generic probability inequalities extracted from the TBRW development:

- Paley–Zygmund for nonnegative real random variables;
- weighted second-moment / Chebyshev summation inequalities;
- Hoeffding's MGF bound for a bounded real random variable under a `PMF`, together
  with the truncated-increment MGF helpers used by exponential tail estimates.
-/

lemma finite_weighted_chebyshev_le (s : Finset ℕ) {a w A : ℕ → ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (hwmono : Monotone w) (hAanti : Antitone A) :
    (∑ j ∈ s, a j) * (∑ j ∈ s, a j * w j * A j)
      ≤ (∑ j ∈ s, a j * w j) * (∑ j ∈ s, a j * A j) := by
  have hDle : (∑ j ∈ s, ∑ k ∈ s, a j * a k * (w j - w k) * (A j - A k)) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun k _ => ?_
    have hprod : (w j - w k) * (A j - A k) ≤ 0 := by
      rcases le_total j k with hjk | hkj
      · exact mul_nonpos_of_nonpos_of_nonneg
          (by linarith [hwmono hjk]) (by linarith [hAanti hjk])
      · exact mul_nonpos_of_nonneg_of_nonpos
          (by linarith [hwmono hkj]) (by linarith [hAanti hkj])
    have hajk : 0 ≤ a j * a k := mul_nonneg (ha0 j) (ha0 k)
    calc a j * a k * (w j - w k) * (A j - A k)
        = (a j * a k) * ((w j - w k) * (A j - A k)) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hajk hprod
  have hT1 : (∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A j)
      = (∑ j ∈ s, a j) * (∑ j ∈ s, a j * w j * A j) := by
    rw [mul_comm (∑ j ∈ s, a j) (∑ j ∈ s, a j * w j * A j),
      Finset.sum_mul_sum s s (fun j => a j * w j * A j) (fun k => a k)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hT4 : (∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A k)
      = (∑ j ∈ s, a j) * (∑ j ∈ s, a j * w j * A j) := by
    rw [Finset.sum_mul_sum s s (fun j => a j) (fun k => a k * w k * A k)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hT2 : (∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A k)
      = (∑ j ∈ s, a j * w j) * (∑ j ∈ s, a j * A j) := by
    rw [Finset.sum_mul_sum s s (fun j => a j * w j) (fun k => a k * A k)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hT3 : (∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A j)
      = (∑ j ∈ s, a j * w j) * (∑ j ∈ s, a j * A j) := by
    rw [mul_comm (∑ j ∈ s, a j * w j) (∑ j ∈ s, a j * A j),
      Finset.sum_mul_sum s s (fun j => a j * A j) (fun k => a k * w k)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hsum_sub : ∀ (f g : ℕ → ℕ → ℝ),
      (∑ j ∈ s, ∑ k ∈ s, f j k) - (∑ j ∈ s, ∑ k ∈ s, g j k)
        = ∑ j ∈ s, ∑ k ∈ s, (f j k - g j k) := by
    intro f g
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
  have hDexpand : (∑ j ∈ s, ∑ k ∈ s, a j * a k * (w j - w k) * (A j - A k))
      = (∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A j)
        - (∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A k)
        - (∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A j)
        + (∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A k) := by
    symm
    rw [show (∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A j)
          - (∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A k)
          - (∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A j)
          + (∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A k)
        = ((∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A j)
            - (∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A k))
          - ((∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A j)
            - (∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A k)) by ring]
    rw [hsum_sub (fun j k => a j * a k * w j * A j)
          (fun j k => a j * a k * w j * A k),
        hsum_sub (fun j k => a j * a k * w k * A j)
          (fun j k => a j * a k * w k * A k),
        hsum_sub (fun j k => a j * a k * w j * A j - a j * a k * w j * A k)
          (fun j k => a j * a k * w k * A j - a j * a k * w k * A k)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hDeq : (∑ j ∈ s, ∑ k ∈ s, a j * a k * (w j - w k) * (A j - A k))
      = 2 * ((∑ j ∈ s, a j) * (∑ j ∈ s, a j * w j * A j)
          - (∑ j ∈ s, a j * w j) * (∑ j ∈ s, a j * A j)) := by
    rw [hDexpand, hT1, hT2, hT3, hT4]
    ring
  linarith

lemma weighted_chebyshev_le {a w A : ℕ → ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (ha_summ : Summable a) (ha_one : (∑' j : ℕ, a j) = 1)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (hwmono : Monotone w)
    (hA0 : ∀ j, 0 ≤ A j) (hA1 : ∀ j, A j ≤ 1) (hAanti : Antitone A) :
    (∑' j : ℕ, a j * w j * A j) ≤
      (∑' j : ℕ, a j * w j) * (∑' j : ℕ, a j * A j) := by
  have haw_summ : Summable fun j : ℕ => a j * w j := by
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg (ha0 j) (hw0 j)) (fun j => ?_) ha_summ
    calc a j * w j ≤ a j * 1 := mul_le_mul_of_nonneg_left (hw1 j) (ha0 j)
      _ = a j := mul_one _
  have hA_summ : Summable fun j : ℕ => a j * A j := by
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg (ha0 j) (hA0 j)) (fun j => ?_) ha_summ
    calc a j * A j ≤ a j * 1 := mul_le_mul_of_nonneg_left (hA1 j) (ha0 j)
      _ = a j := mul_one _
  have hwA_summ : Summable fun j : ℕ => a j * w j * A j := by
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg (mul_nonneg (ha0 j) (hw0 j)) (hA0 j)) (fun j => ?_) ha_summ
    have hwA_le : w j * A j ≤ 1 := by
      have h1 : w j * A j ≤ 1 * 1 :=
        mul_le_mul (hw1 j) (hA1 j) (hA0 j) zero_le_one
      simpa using h1
    calc a j * w j * A j = a j * (w j * A j) := by ring
      _ ≤ a j * 1 := mul_le_mul_of_nonneg_left hwA_le (ha0 j)
      _ = a j := mul_one _
  have htend1 : Filter.Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range n, a j) * (∑ j ∈ Finset.range n, a j * w j * A j))
      Filter.atTop (nhds ((∑' j : ℕ, a j) * (∑' j : ℕ, a j * w j * A j))) :=
    ha_summ.hasSum.tendsto_sum_nat.mul hwA_summ.hasSum.tendsto_sum_nat
  have htend2 : Filter.Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range n, a j * w j) * (∑ j ∈ Finset.range n, a j * A j))
      Filter.atTop (nhds ((∑' j : ℕ, a j * w j) * (∑' j : ℕ, a j * A j))) :=
    haw_summ.hasSum.tendsto_sum_nat.mul hA_summ.hasSum.tendsto_sum_nat
  have hlim := le_of_tendsto_of_tendsto htend1 htend2
    (Filter.Eventually.of_forall fun n =>
      finite_weighted_chebyshev_le (Finset.range n) ha0 hwmono hAanti)
  simpa [ha_one] using hlim

/-- **Paley-Zygmund inequality.** For a nonnegative real random variable with finite second
moment, `P(X > 0) * E[X²] ≥ (E[X])²`. -/
theorem sq_integral_le_meas_mul_sq_integral {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hXm : Measurable X) (hX : ∀ ω, 0 ≤ X ω)
    (hX2 : Integrable (fun ω => X ω ^ 2) μ) :
    (∫ ω, X ω ∂μ) ^ 2 ≤ μ.real {ω | 0 < X ω} * ∫ ω, X ω ^ 2 ∂μ := by
  classical
  set s : Set Ω := {ω | 0 < X ω} with hs
  have hsmeas : MeasurableSet s := by
    have hEq : X ⁻¹' Set.Ioi (0 : ℝ) = s := rfl
    rw [← hEq]
    exact hXm measurableSet_Ioi
  have hoff : ∀ ω ∈ sᶜ, X ω = 0 := by
    intro ω hω
    simp only [hs, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
    exact le_antisymm hω (hX ω)
  have hlinteg : MemLp X (ENNReal.ofReal 2) (μ.restrict s) := by
    simpa using (memLp_two_iff_integrable_sq hXm.aestronglyMeasurable.restrict).mpr hX2.restrict
  have hconst : MemLp (fun _ => (1 : ℝ)) (ENNReal.ofReal 2) (μ.restrict s) := by
    simpa using memLp_const (1 : ℝ)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict s)
    Real.HolderConjugate.two_two (f := X) (g := fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall hX) (Filter.Eventually.of_forall fun _ => zero_le_one)
    hlinteg hconst
  have hleft : ∫ ω in s, X ω * 1 ∂μ = ∫ ω in s, X ω ∂μ :=
    setIntegral_congr_fun hsmeas fun ω _ => by ring
  have hsq : ∫ ω in s, X ω ^ (2 : ℝ) ∂μ = ∫ ω in s, X ω ^ 2 ∂μ := by
    refine setIntegral_congr_fun hsmeas fun ω _ => ?_
    rw [Real.rpow_two]
  have hone : ∫ ω in s, (1 : ℝ) ^ (2 : ℝ) ∂μ = μ.real s := by
    simp [Measure.real]
  rw [hleft, hsq, hone] at hcs
  have hsum_nonneg : 0 ≤ ∫ ω in s, X ω ∂μ := integral_nonneg fun ω => hX ω
  have hsqint_nonneg : 0 ≤ ∫ ω in s, X ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hrhs_nonneg : 0 ≤ μ.real s := measureReal_nonneg
  have hsquared := mul_self_le_mul_self hsum_nonneg hcs
  have hsqR : ((∫ ω in s, X ω ^ 2 ∂μ) ^ (1/2:ℝ) * (μ.real s) ^ (1/2:ℝ)) *
      ((∫ ω in s, X ω ^ 2 ∂μ) ^ (1/2:ℝ) * (μ.real s) ^ (1/2:ℝ))
      = (∫ ω in s, X ω ^ 2 ∂μ) * μ.real s := by
    rw [mul_mul_mul_comm, ← sq, ← sq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt hsqint_nonneg, Real.sq_sqrt hrhs_nonneg]
  rw [hsqR] at hsquared
  rw [← sq] at hsquared
  have h1 : ∫ ω in s, X ω ∂μ = ∫ ω, X ω ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hoff
  have h2 : ∫ ω in s, X ω ^ 2 ∂μ = ∫ ω, X ω ^ 2 ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω => by rw [hoff ω hω]; ring
  rw [h1, h2] at hsquared
  rw [mul_comm]
  exact hsquared

@[expose] noncomputable def truncInc (B j : ℕ) : ℝ :=
  (min j B : ℕ)

lemma truncInc_nonneg (B j : ℕ) : 0 ≤ truncInc B j := by
  unfold truncInc
  exact Nat.cast_nonneg _

lemma truncInc_le_self (B j : ℕ) : truncInc B j ≤ (j : ℝ) := by
  unfold truncInc
  exact_mod_cast Nat.min_le_left j B

lemma truncInc_le_B (B j : ℕ) : truncInc B j ≤ (B : ℝ) := by
  unfold truncInc
  exact_mod_cast Nat.min_le_right j B

@[expose] noncomputable def pmfTruncMGF (ν : PMF ℕ) (B : ℕ) (θ : ℝ) : ℝ :=
  ∑' j : ℕ, (ν j).toReal * Real.exp (θ * truncInc B j)

lemma summable_pmfTruncMGF (ν : PMF ℕ) (B : ℕ) (θ : ℝ) :
    Summable fun j : ℕ => (ν j).toReal * Real.exp (θ * truncInc B j) := by
  let C : ℝ := Real.exp (|θ| * (B : ℝ))
  have hCpos : 0 < C := Real.exp_pos _
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) ?_
    ((summable_pmf_toReal ν).mul_right C)
  intro j
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Real.exp_le_exp.mpr ?_
  have hg0 : 0 ≤ truncInc B j := truncInc_nonneg B j
  have hgB : truncInc B j ≤ (B : ℝ) := truncInc_le_B B j
  have hθle : θ ≤ |θ| := le_abs_self θ
  have hB0 : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
  by_cases hθ : 0 ≤ θ
  · have h1 : θ * truncInc B j ≤ |θ| * truncInc B j :=
      mul_le_mul_of_nonneg_right (le_abs_self θ) hg0
    have h2 : |θ| * truncInc B j ≤ |θ| * (B : ℝ) :=
      mul_le_mul_of_nonneg_left hgB (abs_nonneg θ)
    linarith
  · have hθneg : θ ≤ 0 := le_of_not_ge hθ
    have h1 : θ * truncInc B j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθneg hg0
    have h2 : 0 ≤ |θ| * (B : ℝ) := mul_nonneg (abs_nonneg θ) hB0
    linarith

lemma pmfTruncMGF_nonneg (ν : PMF ℕ) (B : ℕ) (θ : ℝ) :
    0 ≤ pmfTruncMGF ν B θ := by
  unfold pmfTruncMGF
  exact tsum_nonneg fun j => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le

@[expose] noncomputable def pmfTruncMean (ν : PMF ℕ) (B : ℕ) : ℝ :=
  ∑' j : ℕ, (ν j).toReal * truncInc B j

lemma summable_pmfTruncMean (ν : PMF ℕ) (B : ℕ) :
    Summable fun j : ℕ => (ν j).toReal * truncInc B j := by
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg ENNReal.toReal_nonneg (truncInc_nonneg B j)) ?_
    ((summable_pmf_toReal ν).mul_right (B : ℝ))
  intro j
  exact mul_le_mul_of_nonneg_left (truncInc_le_B B j) ENNReal.toReal_nonneg

lemma pmfTruncMGF_exp_le {ν : PMF ℕ} {B : ℕ} (s : ℝ) :
    pmfTruncMGF ν B s ≤
      Real.exp (s * pmfTruncMean ν B + s ^ 2 * (B : ℝ) ^ 2 / 8) := by
  classical
  let μ := ν.toMeasure
  let g : ℕ → ℝ := fun j => truncInc B j
  let E : ℝ := pmfTruncMean ν B
  have hEeq : (∫ j, g j ∂μ) = E := by
    have hint_g : Integrable g μ := by
      refine Integrable.of_bound ?_ (B : ℝ) ?_
      · exact Measurable.of_discrete.aestronglyMeasurable
      · filter_upwards with j
        have hg0 : 0 ≤ g j := truncInc_nonneg B j
        have hgB : g j ≤ (B : ℝ) := truncInc_le_B B j
        rw [Real.norm_eq_abs, abs_of_nonneg hg0]
        exact hgB
    rw [PMF.integral_eq_tsum ν g hint_g]
    simp only [smul_eq_mul]
    rfl
  have hmeasg : AEMeasurable g μ :=
    (Measurable.of_discrete (f := g)).aemeasurable
  have hbg : ∀ᵐ j ∂μ, g j ∈ Set.Icc (0 : ℝ) (B : ℝ) := by
    filter_upwards with j
    exact ⟨truncInc_nonneg B j, truncInc_le_B B j⟩
  have hSub0 := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hmeasg hbg
  have hSub : ProbabilityTheory.HasSubgaussianMGF (fun j => g j - E)
      ((‖(B : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    simpa [hEeq] using hSub0
  have hmgf_bound := hSub.mgf_le s
  have hint_exp : Integrable (fun j => Real.exp (s * g j)) μ := by
    refine Integrable.of_bound ?_ (Real.exp (|s| * (B : ℝ))) ?_
    · exact (Real.measurable_exp.comp (measurable_const.mul
        (Measurable.of_discrete (f := g)))).aestronglyMeasurable
    · filter_upwards with j
      have hg0 : 0 ≤ g j := truncInc_nonneg B j
      have hgB : g j ≤ (B : ℝ) := truncInc_le_B B j
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hB0 : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
      by_cases hs : 0 ≤ s
      · have h1 : s * g j ≤ |s| * g j := mul_le_mul_of_nonneg_right (le_abs_self s) hg0
        have h2 : |s| * g j ≤ |s| * (B : ℝ) := mul_le_mul_of_nonneg_left hgB (abs_nonneg s)
        linarith
      · have hsneg : s ≤ 0 := le_of_not_ge hs
        have h1 : s * g j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hsneg hg0
        have h2 : 0 ≤ |s| * (B : ℝ) := mul_nonneg (abs_nonneg s) hB0
        linarith
  have hcenter : ProbabilityTheory.mgf (fun j => g j - E) μ s =
      Real.exp (-(s * E)) * pmfTruncMGF ν B s := by
    unfold ProbabilityTheory.mgf
    calc
      (∫ j, Real.exp (s * (g j - E)) ∂μ)
          = ∫ j, Real.exp (-(s * E)) * Real.exp (s * g j) ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun j => ?_)
            dsimp only
            rw [← Real.exp_add]
            congr 1
            ring
      _ = Real.exp (-(s * E)) * ∫ j, Real.exp (s * g j) ∂μ :=
            integral_const_mul _ _
      _ = Real.exp (-(s * E)) * pmfTruncMGF ν B s := by
            congr 1
            rw [PMF.integral_eq_tsum ν (fun j => Real.exp (s * g j)) hint_exp]
            unfold pmfTruncMGF
            refine tsum_congr fun j => ?_
            simp only [smul_eq_mul]
            rfl
  have hSub' : ProbabilityTheory.mgf (fun j => g j - E) μ s ≤
      Real.exp ((B : ℝ) ^ 2 * s ^ 2 / 8) := by
    have hnorm : ‖(B : ℝ) - 0‖₊ = (B : NNReal) := by
      rw [sub_zero]
      exact Real.nnNorm_natCast B
    have h := hmgf_bound
    rw [hnorm] at h
    refine h.trans_eq ?_
    congr 1
    norm_num
    ring
  have hMGF_eq : pmfTruncMGF ν B s =
      Real.exp (s * E) * ProbabilityTheory.mgf (fun j => g j - E) μ s := by
    calc
      pmfTruncMGF ν B s
          = Real.exp (s * E) * (Real.exp (-(s * E)) * pmfTruncMGF ν B s) := by
              rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (s * E) * ProbabilityTheory.mgf (fun j => g j - E) μ s := by
              rw [hcenter]
  rw [hMGF_eq]
  calc
    Real.exp (s * E) * ProbabilityTheory.mgf (fun j => g j - E) μ s
        ≤ Real.exp (s * E) * Real.exp ((B : ℝ) ^ 2 * s ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hSub' (Real.exp_pos _).le
    _ = Real.exp (s * E + s ^ 2 * (B : ℝ) ^ 2 / 8) := by
          rw [← Real.exp_add]
          congr 1
          ring

end EJP.Lib.Probability
