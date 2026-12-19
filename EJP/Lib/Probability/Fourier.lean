module

public import Mathlib.MeasureTheory.Measure.IntegralCharFun
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Probability.Independence.CharacteristicFunction

public section

namespace EJP.Lib.Probability

open MeasureTheory Complex Filter Topology
open scoped BigOperators ENNReal RealInnerProductSpace Interval

/-!
# Fourier analysis and anti-concentration on the circle

Reusable characteristic-function infrastructure for integer-valued random variables:

- integer-character orthogonality and Fourier inversion on `[-π, π]`;
- atom bounds and characteristic functions of finite independent sums;
- the squared-modulus identity `‖φ_X(θ)‖² = 1 - E[1 - cos(θ(X - X'))]`;
- the two-event lower bound and small-`θ` characteristic-function decay;
- an abstract product Fourier integral bound assuming small-`θ` decay and
  aperiodicity.
-/

/-- Orthogonality of integer characters on `[-π, π]`. -/
lemma integral_cexp_int_mul_I {n : ℤ} :
    (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, ↓reduceIte]
    rw [intervalIntegral.integral_const]
    norm_num
    ring
  · simp only [hn, ↓reduceIte]
    have hc : (n : ℂ) * Complex.I ≠ 0 := by
      intro h
      rcases mul_eq_zero.mp h with h1 | h2
      · exact hn (Int.cast_eq_zero.mp h1)
      · exact Complex.I_ne_zero h2
    have hrewrite :
        (fun θ : ℝ => Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) =
          fun θ : ℝ => Complex.exp (((n : ℂ) * Complex.I) * (θ : ℂ)) := by
      funext θ
      congr 1
      ring
    rw [hrewrite, integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc]
    have hplus : Complex.exp (((n : ℂ) * Complex.I) * (Real.pi : ℂ)) = (-1 : ℂ) ^ n := by
      have harg : ((n : ℂ) * Complex.I) * (Real.pi : ℂ) = (n : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
        ring
      rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hminus : Complex.exp (((n : ℂ) * Complex.I) * (((-Real.pi : ℝ) : ℂ))) = (-1 : ℂ) ^ n := by
      have harg : ((n : ℂ) * Complex.I) * (((-Real.pi : ℝ) : ℂ)) =
          (n : ℂ) * (((-Real.pi : ℝ) : ℂ) * Complex.I) := by ring
      have hneg : (((-Real.pi : ℝ) : ℂ) * Complex.I) = -((Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, hneg, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      simp
    rw [hplus, hminus, sub_self, zero_div]

/-- Fourier inversion for an integer-valued measurable function under a finite measure.
The integral of `exp(-i a θ) φ_X(θ)` over `[-π, π]` is `2π μ{X = a}`. -/
lemma intervalIntegral_cexp_neg_mul_charFun_int
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (X : α → ℤ) (hX : Measurable X) (a : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-((a : ℂ) * (θ : ℂ) * Complex.I)) *
          ∫ x, Complex.exp ((X x : ℂ) * (θ : ℂ) * Complex.I) ∂μ) =
      ((2 * Real.pi : ℝ) : ℂ) * (μ.real {x | X x = a} : ℂ) := by
  classical
  let F : ℝ → α → ℂ := fun θ x =>
    Complex.exp (-((a : ℂ) * (θ : ℂ) * Complex.I)) *
      Complex.exp ((X x : ℂ) * (θ : ℂ) * Complex.I)
  have hF_eq : ∀ θ x,
      F θ x = Complex.exp ((((X x - a : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
    intro θ x
    dsimp [F]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hmeasF : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun p : ℝ × α =>
        -((a : ℂ) * (p.1 : ℂ) * Complex.I) := by fun_prop
    have h2 : Measurable fun p : ℝ × α =>
        (X p.2 : ℂ) * (p.1 : ℂ) * Complex.I := by
      have hIntReal : Measurable (fun n : ℤ => (n : ℝ)) := measurable_of_countable _
      have hXc : Measurable fun p : ℝ × α => (X p.2 : ℂ) :=
        (Complex.continuous_ofReal.measurable.comp hIntReal).comp (hX.comp measurable_snd)
      exact (hXc.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul measurable_const
    exact (Complex.continuous_exp.measurable.comp h1).mul
      (Complex.continuous_exp.measurable.comp h2)
  have hInt : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (-Real.pi) Real.pi)).prod μ) := by
    rw [← integrable_norm_iff hmeasF.aestronglyMeasurable]
    have hnorm_one : (fun p : ℝ × α => ‖Function.uncurry F p‖) = fun _ => (1 : ℝ) := by
      funext p
      rcases p with ⟨θ, x⟩
      simp only [Function.uncurry_apply_pair, F, norm_mul, Complex.norm_exp]
      have h1 : ((-((a : ℂ) * (θ : ℂ) * Complex.I)).re) = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      have h2 : (((X x : ℂ) * (θ : ℂ) * Complex.I).re) = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [h1, h2, Real.exp_zero, mul_one]
    rw [hnorm_one]
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
    exact integrable_const _
  have hswap := intervalIntegral_integral_swap (μ := μ) (f := F) hInt
  calc (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-((a : ℂ) * (θ : ℂ) * Complex.I)) *
          ∫ x, Complex.exp ((X x : ℂ) * (θ : ℂ) * Complex.I) ∂μ)
      = ∫ θ in (-Real.pi)..Real.pi, ∫ x, F θ x ∂μ := by
          refine intervalIntegral.integral_congr fun θ _ => ?_
          dsimp [F]
          rw [← integral_const_mul]
    _ = ∫ x, (∫ θ in (-Real.pi)..Real.pi, F θ x) ∂μ := hswap
    _ = ∫ x, (∫ θ in (-Real.pi)..Real.pi,
          Complex.exp ((((X x - a : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          refine intervalIntegral.integral_congr fun θ _ => ?_
          exact hF_eq θ x
    _ = ∫ x, (if X x = a then ((2 * Real.pi : ℝ) : ℂ) else 0) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          have h := integral_cexp_int_mul_I (n := X x - a)
          rw [h]
          by_cases hxa : X x = a
          · have hsub : X x - a = 0 := sub_eq_zero.mpr hxa
            simp [hxa]
          · have hsub : X x - a ≠ 0 := fun hh => hxa (sub_eq_zero.mp hh)
            simp [hxa, hsub]
    _ = ∫ x, ({x | X x = a}.indicator (fun _ => ((2 * Real.pi : ℝ) : ℂ)) x) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          by_cases h : X x = a <;> simp [h]
    _ = μ.real {x | X x = a} • ((2 * Real.pi : ℝ) : ℂ) := by
          exact integral_indicator_const (μ := μ) ((2 * Real.pi : ℝ) : ℂ)
            (s := {x | X x = a}) (hX (measurableSet_singleton a))
    _ = ((2 * Real.pi : ℝ) : ℂ) * (μ.real {x | X x = a} : ℂ) := by
          rw [Complex.real_smul]
          ring

/-- Absolute-value Fourier bound for an atom of an integer-valued random variable. -/
lemma measureReal_int_eq_le_integral_charFun
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (X : α → ℤ) (hX : Measurable X) (a : ℤ) :
    μ.real {x | X x = a} ≤
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ‖MeasureTheory.charFun (μ.map (fun x => (X x : ℝ))) θ‖ := by
  let ν : Measure ℝ := μ.map (fun x => (X x : ℝ))
  have hν_prob : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  have hmeasX : Measurable fun x => (X x : ℝ) :=
    (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp hX
  have hchar_eq : ∀ θ : ℝ,
      MeasureTheory.charFun ν θ =
        ∫ x, Complex.exp ((X x : ℂ) * (θ : ℂ) * Complex.I) ∂μ := by
    intro θ
    rw [MeasureTheory.charFun_apply_real]
    rw [integral_map hmeasX.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    push_cast
    ring_nf
  have hinv := intervalIntegral_cexp_neg_mul_charFun_int (μ := μ) X hX a
  have hinv' : (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-((a : ℂ) * (θ : ℂ) * Complex.I)) *
          MeasureTheory.charFun ν θ) =
      ((2 * Real.pi : ℝ) : ℂ) * (μ.real {x | X x = a} : ℂ) := by
    calc ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-((a : ℂ) * (θ : ℂ) * Complex.I)) *
            MeasureTheory.charFun ν θ
        = ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (-((a : ℂ) * (θ : ℂ) * Complex.I)) *
              ∫ x, Complex.exp ((X x : ℂ) * (θ : ℂ) * Complex.I) ∂μ := by
          refine intervalIntegral.integral_congr fun θ _ => ?_
          rw [hchar_eq θ]
      _ = _ := hinv
  let g : ℝ → ℂ := fun θ =>
    Complex.exp (-((a : ℂ) * (θ : ℂ) * Complex.I)) * MeasureTheory.charFun ν θ
  have hnorm_eq_int :
      (∫ θ in (-Real.pi)..Real.pi, ‖g θ‖) =
        ∫ θ in (-Real.pi)..Real.pi, ‖MeasureTheory.charFun ν θ‖ := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp [g]
    rw [norm_mul]
    have hnorm_exp : ‖Complex.exp (-((a : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-((a : ℂ) * (θ : ℂ) * Complex.I)).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre, Real.exp_zero]
    rw [hnorm_exp, one_mul]
  have hint_norm :
      ‖∫ θ in (-Real.pi)..Real.pi, g θ‖ ≤
        ∫ θ in (-Real.pi)..Real.pi, ‖MeasureTheory.charFun ν θ‖ := by
    calc ‖∫ θ in (-Real.pi)..Real.pi, g θ‖
        ≤ ∫ θ in (-Real.pi)..Real.pi, ‖g θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
      _ = ∫ θ in (-Real.pi)..Real.pi, ‖MeasureTheory.charFun ν θ‖ := hnorm_eq_int
  have hnorm_eq :
      ‖((2 * Real.pi : ℝ) : ℂ) * (μ.real {x | X x = a} : ℂ)‖ =
        (2 * Real.pi) * μ.real {x | X x = a} := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real]
    have hpi : 0 ≤ (2 * Real.pi : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hpi]
    have hmeas : 0 ≤ μ.real {x | X x = a} := measureReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hmeas]
  have hle : (2 * Real.pi) * μ.real {x | X x = a} ≤
      ∫ θ in (-Real.pi)..Real.pi, ‖MeasureTheory.charFun ν θ‖ := by
    calc (2 * Real.pi) * μ.real {x | X x = a}
        = ‖∫ θ in (-Real.pi)..Real.pi, g θ‖ := by
          rw [hinv', hnorm_eq]
      _ ≤ ∫ θ in (-Real.pi)..Real.pi, ‖MeasureTheory.charFun ν θ‖ := hint_norm
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  calc μ.real {x | X x = a}
      = ((2 * Real.pi) * μ.real {x | X x = a}) / (2 * Real.pi) := by
          field_simp [hpi_pos.ne']
    _ ≤ (∫ θ in (-Real.pi)..Real.pi, ‖MeasureTheory.charFun ν θ‖) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hle hpi_pos.le
    _ = (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi, ‖MeasureTheory.charFun ν θ‖ := by ring


/-- Characteristic function of an integer-valued variable, expressed as a complex
integral over the original space. -/
lemma charFun_map_int_eq_integral
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (X : α → ℤ) (hX : Measurable X) (θ : ℝ) :
    MeasureTheory.charFun (μ.map (fun x => (X x : ℝ))) θ =
      ∫ x, Complex.exp ((X x : ℂ) * (θ : ℂ) * Complex.I) ∂μ := by
  rw [MeasureTheory.charFun_apply_real]
  have hmeasX : Measurable fun x => (X x : ℝ) :=
    (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp hX
  rw [integral_map hmeasX.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  push_cast
  ring_nf

/-- Characteristic function of a finite sum of independent integer-valued
variables on a product probability space. -/
lemma charFun_pi_sum_int
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [MeasurableSpace α] (μ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)]
    (X : ι → α → ℤ) (hX : ∀ i, Measurable (X i)) (θ : ℝ) :
    MeasureTheory.charFun
        ((Measure.pi μ).map
          (fun ω : ι → α => ((∑ i, X i (ω i) : ℤ) : ℝ))) θ =
      ∏ i, MeasureTheory.charFun ((μ i).map (fun x => (X i x : ℝ))) θ := by
  classical
  let F : (ι → α) → ℝ := fun ω => ((∑ i, X i (ω i) : ℤ) : ℝ)
  have hF_meas : Measurable F := by
    have hsum_int : Measurable fun ω : ι → α => (∑ i, X i (ω i) : ℤ) :=
      Finset.measurable_sum _ fun i _ => (hX i).comp (measurable_pi_apply i)
    exact (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp hsum_int
  rw [MeasureTheory.charFun_apply_real]
  rw [integral_map hF_meas.aemeasurable (by fun_prop)]
  have hpoint : ∀ ω : ι → α,
      Complex.exp ((θ : ℂ) * (F ω : ℂ) * Complex.I) =
        ∏ i, Complex.exp ((X i (ω i) : ℂ) * (θ : ℂ) * Complex.I) := by
    intro ω
    have harg : (θ : ℂ) * (F ω : ℂ) * Complex.I =
        (∑ i : ι, ((X i (ω i) : ℂ) * (θ : ℂ) * Complex.I)) := by
      dsimp [F]
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [harg, Complex.exp_sum]
  rw [integral_congr_ae (ae_of_all _ hpoint)]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun i (x : α) => Complex.exp ((X i x : ℂ) * (θ : ℂ) * Complex.I))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [charFun_map_int_eq_integral (μ := μ i) (X := X i) (hX i) θ]

/-- For a real random variable `X`, the squared modulus of its characteristic function
is `1 - E[1 - cos(θ (X - X'))]` with `X, X'` independent copies. -/
lemma norm_sq_charFun_eq_one_sub_integral_cos
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (X : α → ℝ) (hX : Measurable X) (θ : ℝ) :
    ‖MeasureTheory.charFun (μ.map X) θ‖ ^ 2 =
      1 - ∫ p : α × α,
        (1 - Real.cos (θ * (X p.1 - X p.2))) ∂(μ.prod μ) := by
  classical
  let ν : Measure ℝ := μ.map X
  let ψ : α → ℂ := fun x => Complex.exp ((θ : ℂ) * (X x : ℂ) * Complex.I)
  have hψ_meas : Measurable ψ := by fun_prop
  have hψ_norm : ∀ x, ‖ψ x‖ = 1 := by
    intro x
    dsimp [ψ]
    rw [Complex.norm_exp]
    have hre : ((θ : ℂ) * (X x : ℂ) * Complex.I).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  have hψ_int : Integrable ψ μ :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [hψ_norm])
  have hchar : MeasureTheory.charFun ν θ = ∫ x, ψ x ∂μ := by
    rw [MeasureTheory.charFun_apply_real]
    rw [integral_map hX.aemeasurable (by fun_prop)]
  have hconj : starRingEnd ℂ (MeasureTheory.charFun ν θ) =
      ∫ x, starRingEnd ℂ (ψ x) ∂μ := by
    rw [hchar]
    exact (integral_conj (μ := μ) (f := ψ)).symm
  have hconj_point : ∀ x, starRingEnd ℂ (ψ x) =
      Complex.exp (-((θ : ℂ) * (X x : ℂ) * Complex.I)) := by
    intro x
    dsimp [ψ]
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I]
  have hprod : MeasureTheory.charFun ν θ * starRingEnd ℂ (MeasureTheory.charFun ν θ) =
      ∫ p : α × α, ψ p.1 * starRingEnd ℂ (ψ p.2) ∂(μ.prod μ) := by
    nth_rewrite 1 [hchar]
    rw [hconj]
    exact (MeasureTheory.integral_prod_mul (μ := μ) (ν := μ) ψ
      (fun x => starRingEnd ℂ (ψ x))).symm
  have hpoint : ∀ p : α × α,
      ψ p.1 * starRingEnd ℂ (ψ p.2) =
        Complex.exp (((θ * (X p.1 - X p.2) : ℝ) : ℂ) * Complex.I) := by
    intro p
    rw [hconj_point p.2]
    dsimp [ψ]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  let F : α × α → ℂ := fun p =>
    Complex.exp (((θ * (X p.1 - X p.2) : ℝ) : ℂ) * Complex.I)
  have hF_meas : Measurable F := by
    dsimp [F]
    fun_prop
  have hF_norm : ∀ p, ‖F p‖ = 1 := by
    intro p
    dsimp [F]
    rw [Complex.norm_exp]
    have hre : (((θ * (X p.1 - X p.2) : ℝ) : ℂ) * Complex.I).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  have hF_int : Integrable F (μ.prod μ) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [hF_norm])
  have hprod_F : MeasureTheory.charFun ν θ * starRingEnd ℂ (MeasureTheory.charFun ν θ) =
      ∫ p, F p ∂(μ.prod μ) := by
    rw [hprod]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    exact hpoint p
  have hre_comm : ∫ p, Complex.reCLM (F p) ∂(μ.prod μ) =
      Complex.reCLM (∫ p, F p ∂(μ.prod μ)) :=
    ContinuousLinearMap.integral_comp_comm Complex.reCLM hF_int
  have hreal : (∫ p, F p ∂(μ.prod μ)).re =
      ∫ p, Real.cos (θ * (X p.1 - X p.2)) ∂(μ.prod μ) := by
    change Complex.reCLM (∫ p, F p ∂(μ.prod μ)) =
      ∫ p, Real.cos (θ * (X p.1 - X p.2)) ∂(μ.prod μ)
    rw [← hre_comm]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    change (F p).re = Real.cos (θ * (X p.1 - X p.2))
    dsimp [F]
    exact Complex.exp_ofReal_mul_I_re _
  have hnorm : (MeasureTheory.charFun ν θ * starRingEnd ℂ (MeasureTheory.charFun ν θ)).re =
      ‖MeasureTheory.charFun ν θ‖ ^ 2 := by
    rw [Complex.mul_conj']
    simp [pow_two, Complex.mul_re]
  have hcos_int : Integrable (fun p : α × α =>
      Real.cos (θ * (X p.1 - X p.2))) (μ.prod μ) := by
    have hmeas : Measurable fun p : α × α => Real.cos (θ * (X p.1 - X p.2)) := by
      fun_prop
    exact Integrable.of_bound hmeas.aestronglyMeasurable 1
      (ae_of_all _ fun p => Real.abs_cos_le_one _)
  have hsub_int : Integrable (fun p : α × α =>
      (1 : ℝ) - Real.cos (θ * (X p.1 - X p.2))) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).sub hcos_int
  have hprobreal : (μ.prod μ).real Set.univ = 1 := by
    have : IsProbabilityMeasure (μ.prod μ) := by infer_instance
    exact probReal_univ
  calc ‖MeasureTheory.charFun ν θ‖ ^ 2
      = (∫ p, F p ∂(μ.prod μ)).re := by
          rw [← hprod_F, hnorm]
    _ = ∫ p, Real.cos (θ * (X p.1 - X p.2)) ∂(μ.prod μ) := hreal
    _ = ∫ p, (1 - (1 - Real.cos (θ * (X p.1 - X p.2)))) ∂(μ.prod μ) := by
          refine integral_congr_ae (ae_of_all _ fun p => ?_)
          ring
    _ = ∫ p, (1 : ℝ) ∂(μ.prod μ) -
          ∫ p, (1 - Real.cos (θ * (X p.1 - X p.2))) ∂(μ.prod μ) :=
          integral_sub (integrable_const (1 : ℝ)) hsub_int
    _ = 1 - ∫ p, (1 - Real.cos (θ * (X p.1 - X p.2))) ∂(μ.prod μ) := by
          rw [integral_const, hprobreal]
          simp


/-- Fourier inversion bound for the sum of independent integer-valued variables on a
finite product probability space. -/
lemma measureReal_pi_sum_int_eq_le_integral_charFun
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (X : ι → α → ℤ) (hX : ∀ i, Measurable (X i)) (a : ℤ) :
    (Measure.pi fun _ : ι => μ).real
        {ω : ι → α | (∑ i, X i (ω i)) = a} ≤
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∏ i, ‖MeasureTheory.charFun (μ.map (fun x => (X i x : ℝ))) θ‖ := by
  let Ω := ι → α
  let μΩ : Measure Ω := Measure.pi fun _ : ι => μ
  let Y : Ω → ℤ := fun ω => ∑ i, X i (ω i)
  have hY : Measurable Y :=
    Finset.measurable_sum _ fun i _ => (hX i).comp (measurable_pi_apply i)
  have : IsProbabilityMeasure μΩ := by
    dsimp [μΩ]
    infer_instance
  have hbound := measureReal_int_eq_le_integral_charFun (μ := μΩ) Y hY a
  have hchar : ∀ θ : ℝ,
      MeasureTheory.charFun (μΩ.map (fun ω => (Y ω : ℝ))) θ =
        ∏ i, MeasureTheory.charFun (μ.map (fun x => (X i x : ℝ))) θ := by
    intro θ
    dsimp [μΩ, Y]
    exact charFun_pi_sum_int (fun _ : ι => μ) X hX θ
  have hint_eq :
      (∫ θ in (-Real.pi)..Real.pi,
          ‖MeasureTheory.charFun (μΩ.map (fun ω => (Y ω : ℝ))) θ‖) =
        ∫ θ in (-Real.pi)..Real.pi,
          ∏ i, ‖MeasureTheory.charFun (μ.map (fun x => (X i x : ℝ))) θ‖ := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [hchar θ, norm_prod]
  rw [hint_eq] at hbound
  simpa [μΩ, Y] using hbound


/-- Integer-valued version of the squared-modulus identity. -/
lemma norm_sq_charFun_int_eq_one_sub_integral_cos
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (X : α → ℤ) (hX : Measurable X) (θ : ℝ) :
    ‖MeasureTheory.charFun (μ.map (fun x => (X x : ℝ))) θ‖ ^ 2 =
      1 - ∫ p : α × α,
        (1 - Real.cos (θ * ((X p.1 : ℝ) - (X p.2 : ℝ)))) ∂(μ.prod μ) := by
  have hmeas : Measurable fun x : α => (X x : ℝ) :=
    (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp hX
  have h := norm_sq_charFun_eq_one_sub_integral_cos
    (μ := μ) (fun x : α => (X x : ℝ)) hmeas θ
  simpa [Int.cast_sub] using h

/-- Elementary trigonometric lower bound: `1 - cos x ≥ x²/4` for `0 ≤ x ≤ 1`. -/
lemma one_sub_cos_ge_sq_div_four {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 2 / 4 ≤ 1 - Real.cos x := by
  have hsin : x / 2 - (x / 2) ^ 3 / 6 ≤ Real.sin (x / 2) :=
    Real.sin_ge_sub_cube (by positivity)
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hx3 : x ^ 3 ≤ x := by nlinarith [sq_nonneg (x - 1)]
  have hcube_le : (x / 2) ^ 3 / 6 ≤ x / 48 := by
    have : (x / 2) ^ 3 / 6 = x ^ 3 / 48 := by ring
    rw [this]
    nlinarith
  have hsin_ge : 23 / 48 * x ≤ Real.sin (x / 2) := by
    linarith
  have hcos_id : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h1 : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (x / 2)
      have hx : 2 * (x / 2) = x := by ring
      rwa [hx] at this
    have h2 : Real.sin (x / 2) ^ 2 + Real.cos (x / 2) ^ 2 = 1 := by
      have := Real.sin_sq (x / 2)
      have := Real.cos_sq (x / 2)
      nlinarith
    nlinarith
  rw [hcos_id]
  have hsin_nonneg : 0 ≤ 23 / 48 * x := by positivity
  have hsq : (23 / 48 * x) ^ 2 ≤ Real.sin (x / 2) ^ 2 :=
    pow_le_pow_left₀ hsin_nonneg hsin_ge 2
  nlinarith

/-- If `A` and `B` are two events for a nonnegative integer random variable, with `X ≥ l`
and `X ≤ u` on `A` and `X ≤ l/2` on `B`, then the Fourier inversion formula yields the
squared-modulus lower bound `1 - ‖φ_X(θ)‖² ≥ (θ l/2)²/4 · P(A) · P(B)`. -/
lemma charFun_sq_sub_one_ge_of_two_events
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → ℤ) (hX : Measurable X) (hX_nonneg : ∀ ω, 0 ≤ (X ω : ℝ)) (θ : ℝ)
    {A B : Set Ω} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    {l u : ℝ} (hl : 0 < l) (hθ : 0 < θ)
    (hA : ∀ ω ∈ A, l ≤ (X ω : ℝ) ∧ (X ω : ℝ) ≤ u)
    (hB : ∀ ω ∈ B, (X ω : ℝ) ≤ l / 2)
    (hθl_pos : 0 < θ * (l / 2))
    (hθu_le : θ * u ≤ 1) :
    ((θ * (l / 2)) ^ 2 / 4) * (μ.real A * μ.real B) ≤
      1 - ‖MeasureTheory.charFun (μ.map (fun ω => (X ω : ℝ))) θ‖ ^ 2 := by
  classical
  let ν : Measure (Ω × Ω) := μ.prod μ
  let g : Ω × Ω → ℝ := fun p =>
    1 - Real.cos (θ * ((X p.1 : ℝ) - (X p.2 : ℝ)))
  let const : ℝ := (θ * (l / 2)) ^ 2 / 4
  have hconst_nonneg : 0 ≤ const := by
    dsimp only [const]
    positivity
  have hXreal : Measurable fun ω : Ω => (X ω : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp hX
  have hg_meas : Measurable g := by
    dsimp only [g]
    fun_prop
  have hg_bound : ∀ p : Ω × Ω, ‖g p‖ ≤ 2 := by
    intro p
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · have hc := Real.neg_one_le_cos (θ * ((X p.1 : ℝ) - (X p.2 : ℝ)))
      have hc2 := Real.cos_le_one (θ * ((X p.1 : ℝ) - (X p.2 : ℝ)))
      linarith
    · exact sub_nonneg.mpr (Real.cos_le_one _)
  have hg_int : Integrable g ν :=
    (integrable_const (2 : ℝ)).mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ hg_bound)
  have hABm : MeasurableSet (A ×ˢ B) := hAm.prod hBm
  have hpoint : ∀ p : Ω × Ω,
      (A ×ˢ B).indicator (fun _ => const) p ≤ g p := by
    intro p
    by_cases hp : p ∈ A ×ˢ B
    · rw [Set.indicator_of_mem hp]
      rcases p with ⟨ω, ω'⟩
      simp only [Set.mem_prod] at hp
      obtain ⟨hAω, hBω'⟩ := hp
      obtain ⟨hAl, hAu⟩ := hA ω hAω
      have hBω'le := hB ω' hBω'
      have hXω'nn := hX_nonneg ω'
      have hdiff_ge : l / 2 ≤ (X ω : ℝ) - (X ω' : ℝ) := by linarith
      have hdiff_le : (X ω : ℝ) - (X ω' : ℝ) ≤ u := by linarith
      have hangle_ge : θ * (l / 2) ≤ θ * ((X ω : ℝ) - (X ω' : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiff_ge hθ.le
      have hangle_le : θ * ((X ω : ℝ) - (X ω' : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hdiff_le hθ.le
        linarith
      have hangle_nonneg : 0 ≤ θ * ((X ω : ℝ) - (X ω' : ℝ)) :=
        le_trans hθl_pos.le hangle_ge
      have htrig := one_sub_cos_ge_sq_div_four hangle_nonneg hangle_le
      have hsq : (θ * (l / 2)) ^ 2 ≤ (θ * ((X ω : ℝ) - (X ω' : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hθl_pos.le hangle_ge 2
      dsimp only [const, g]
      nlinarith
    · rw [Set.indicator_of_notMem hp]
      dsimp only [g]
      exact sub_nonneg.mpr (Real.cos_le_one _)
  have hind_int : Integrable ((A ×ˢ B).indicator (fun _ => const)) ν :=
    (integrable_const const).indicator hABm
  have hInt_le : ∫ p, (A ×ˢ B).indicator (fun _ => const) p ∂ν ≤ ∫ p, g p ∂ν :=
    integral_mono hind_int hg_int hpoint
  have hInt_ind : ∫ p, (A ×ˢ B).indicator (fun _ => const) p ∂ν =
      const * (μ.real A * μ.real B) := by
    rw [integral_indicator hABm, setIntegral_const, smul_eq_mul, mul_comm,
      measureReal_prod_prod]
  have hInt_ge : ∫ p, g p ∂ν =
      1 - ‖MeasureTheory.charFun (μ.map (fun ω => (X ω : ℝ))) θ‖ ^ 2 := by
    have hchar := norm_sq_charFun_int_eq_one_sub_integral_cos (μ := μ) X hX θ
    dsimp only [g, ν]
    linarith
  rw [hInt_ind, hInt_ge] at hInt_le
  simpa [const, mul_comm, mul_left_comm, mul_assoc] using hInt_le

/-- There is an explicit threshold `T(N)` beyond which the scale
`x(t) = exp(t/2)/t³` dominates `max (2N) 4` and `t ≥ 24`. -/
lemma scale_threshold_eventually (N : ℕ) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      max (2 * (N : ℝ)) 4 ≤ Real.exp (t / 2) / t ^ 3 ∧ 24 ≤ t := by
  have hx_tendsto : Tendsto (fun t : ℝ => Real.exp (t / 2) / t ^ 3) atTop atTop := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (t / 2) / (t / 2) ^ 3) atTop atTop := by
      refine (Real.tendsto_exp_div_pow_atTop 3).comp ?_
      exact tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have h2 : Tendsto (fun t : ℝ =>
        (Real.exp (t / 2) / (t / 2) ^ 3) / 8) atTop atTop :=
      h1.atTop_div_const (by norm_num : (0 : ℝ) < 8)
    refine h2.congr fun t => ?_
    field_simp
    ring
  have hTev : ∀ᶠ t : ℝ in atTop,
      max (2 * (N : ℝ)) 4 ≤ Real.exp (t / 2) / t ^ 3 ∧ 24 ≤ t :=
    (hx_tendsto.eventually (eventually_ge_atTop (max (2 * (N : ℝ)) 4))).and
      (eventually_ge_atTop 24)
  exact Filter.eventually_atTop.mp hTev

/-- The uniform small-`θ` threshold associated to a scale cutoff `N`. -/
@[expose] noncomputable def smallTheta (N : ℕ) : ℝ :=
  Real.exp (-max (Classical.choose (scale_threshold_eventually N)) 24)

/-- **Small-`θ` characteristic-function decay.** Suppose a nonnegative integer variable `X`
has, eventually for all `D ≥ N`, a window lower bound
`P(c_low D²/log D ≤ X ≤ D² (log D)^5) ≥ c₄/(D log D)` and a small upper tail
`P(X > c_low D²/(2 log D)) ≤ 1/2`. Then for all sufficiently small `θ > 0`,
`1 - ‖φ_X(θ)‖² ≥ c₅ √θ / (-log θ)^12`. -/
lemma small_theta_charFun_decay_of_window
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℤ} (hX : Measurable X) (hX_nonneg : ∀ ω, 0 ≤ (X ω : ℝ))
    {cLow c4 : ℝ} (hcLow : 0 < cLow) (hc4 : 0 < c4) (N : ℕ)
    (hWin : ∀ D : ℕ, N ≤ D →
      c4 / ((D : ℝ) * Real.log (D : ℝ)) ≤
        μ.real {ω : Ω |
          cLow * ((D : ℝ) ^ 2 / Real.log (D : ℝ)) ≤ (X ω : ℝ) ∧
            (X ω : ℝ) ≤ (D : ℝ) ^ 2 * (Real.log (D : ℝ)) ^ 5})
    (hTail : ∀ D : ℕ, N ≤ D →
      μ.real {ω : Ω |
        cLow * ((D : ℝ) ^ 2 / Real.log (D : ℝ)) / 2 < (X ω : ℝ)} ≤ 1 / 2) :
    0 < cLow ^ 2 * c4 / 512 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ smallTheta N →
        1 - ‖MeasureTheory.charFun (μ.map (fun ω => (X ω : ℝ))) θ‖ ^ 2 ≥
          (cLow ^ 2 * c4 / 512) * Real.sqrt θ / (-Real.log θ) ^ 12 := by
  classical
  refine ⟨by positivity, ?_⟩
  intro θ hθpos hθle
  let T : ℝ := Classical.choose (scale_threshold_eventually N)
  have hT := Classical.choose_spec (scale_threshold_eventually N)
  let C₀ : ℝ := max (2 * (N : ℝ)) 4
  let xfun : ℝ → ℝ := fun t => Real.exp (t / 2) / t ^ 3
  set T' : ℝ := max T 24 with hT'def
  have hθle' : θ ≤ Real.exp (-T') := by simpa [smallTheta, T', T] using hθle
  set t : ℝ := -Real.log θ with htdef
  have hT'_le_t : T' ≤ t := by
    have hlog : Real.log θ ≤ -T' := (Real.log_le_iff_le_exp hθpos).mpr hθle'
    dsimp only [t]
    linarith
  have hTt : T ≤ t := le_trans (le_max_left T 24) hT'_le_t
  have ht24 : 24 ≤ t := le_trans (le_max_right T 24) hT'_le_t
  have htpos : 0 < t := by linarith
  have hx_ge : C₀ ≤ xfun t := by
    have hspec := (hT t hTt).1
    simpa [C₀, xfun] using hspec
  set x : ℝ := xfun t with hxdef
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
    (le_trans (le_max_right _ _) hx_ge)
  let D : ℕ := ⌊x⌋₊
  have hD_le_x : (D : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hD_gt_half : x / 2 < (D : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hx_ge
    linarith
  have hD_ge_N : N ≤ D := by
    have hNle : (N : ℝ) ≤ x / 2 := by
      have hx2N : 2 * (N : ℝ) ≤ x := le_trans (le_max_left _ _) hx_ge
      linarith
    have hND : (N : ℝ) ≤ (D : ℝ) := le_trans hNle hD_gt_half.le
    exact_mod_cast hND
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hx_ge
  have hD_ge2 : 2 ≤ D := by
    have h2r : (2 : ℝ) ≤ (D : ℝ) := by linarith
    exact_mod_cast h2r
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  -- `θ = exp(-t)`, hence `√θ = exp(-t/2) = 1 / exp(t/2)`
  have hθ_eq : θ = Real.exp (-t) := by
    dsimp only [t]
    rw [neg_neg, Real.exp_log hθpos]
  have hsqrt_eq : Real.sqrt θ = Real.exp (-(t / 2)) := by
    rw [hθ_eq]
    have := Real.exp_half (-t)
    rw [← this]
    congr 1
    ring
  have hθx2 : θ * x ^ 2 = 1 / t ^ 6 := by
    dsimp only [x, xfun]
    rw [hθ_eq]
    have hexp : Real.exp (-t) * (Real.exp (t / 2) / t ^ 3) ^ 2 =
        (Real.exp (-t) * Real.exp t) / t ^ 6 := by
      rw [div_pow]
      have hsquare : Real.exp (t / 2) ^ 2 = Real.exp t := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [hsquare]
      field_simp [htpos.ne']
    rw [hexp, ← Real.exp_add]
    have hzero : -t + t = 0 := by ring
    rw [hzero, Real.exp_zero]
  -- logarithm bounds
  have hlogx : Real.log x = t / 2 - 3 * Real.log t := by
    dsimp only [x, xfun]
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_pow]
    ring
  have hlogt_nonneg : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlogx_le : Real.log x ≤ t := by
    rw [hlogx]
    linarith
  have hlogD_lt : Real.log (D : ℝ) ≤ t := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
    have := Real.log_le_log hDpos hD_le_x
    linarith
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hlogD_nonneg : 0 ≤ Real.log (D : ℝ) := hlogD_pos.le
  -- the two events
  let l : ℝ := cLow * ((D : ℝ) ^ 2 / Real.log (D : ℝ))
  let u : ℝ := (D : ℝ) ^ 2 * (Real.log (D : ℝ)) ^ 5
  let A : Set Ω := {ω | l ≤ (X ω : ℝ) ∧ (X ω : ℝ) ≤ u}
  let B : Set Ω := {ω | (X ω : ℝ) ≤ l / 2}
  have hl_pos : 0 < l := by
    dsimp only [l]
    positivity
  have hXreal : Measurable fun ω : Ω => (X ω : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp hX
  have hAm : MeasurableSet A := by
    dsimp only [A]
    exact (hXreal measurableSet_Ici).inter (hXreal measurableSet_Iic)
  have hBm : MeasurableSet B := by
    dsimp only [B]
    exact hXreal measurableSet_Iic
  have hA_ge : c4 / ((D : ℝ) * Real.log (D : ℝ)) ≤ μ.real A := by
    simpa [A, l, u] using hWin D hD_ge_N
  have hB_ge : (1 / 2 : ℝ) ≤ μ.real B := by
    let Cset : Set Ω := {ω | l / 2 < (X ω : ℝ)}
    have hCm : MeasurableSet Cset := hXreal measurableSet_Ioi
    have hC_le : μ.real Cset ≤ 1 / 2 := by
      simpa [Cset, l] using hTail D hD_ge_N
    have hBcompl : B = Csetᶜ := by
      ext ω
      simp only [B, Cset, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    have hadd := measureReal_add_measureReal_compl (μ := μ) hCm
    have huniv : μ.real Set.univ = 1 := by
      rw [measureReal_def, measure_univ]
      norm_num
    rw [hBcompl]
    linarith
  -- angle bounds
  have hθu_le : θ * u ≤ 1 := by
    have hu_le : u ≤ x ^ 2 * t ^ 5 := by
      dsimp only [u]
      have hD2 : (D : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hDpos.le hD_le_x 2
      have hpow : (Real.log (D : ℝ)) ^ 5 ≤ t ^ 5 :=
        pow_le_pow_left₀ hlogD_nonneg hlogD_lt 5
      exact mul_le_mul hD2 hpow (pow_nonneg hlogD_nonneg 5) (sq_nonneg x)
    have hθx2' : θ * x ^ 2 = 1 / t ^ 6 := hθx2
    have hθnonneg : 0 ≤ θ := hθpos.le
    calc θ * u
        ≤ θ * (x ^ 2 * t ^ 5) := mul_le_mul_of_nonneg_left hu_le hθnonneg
      _ = (θ * x ^ 2) * t ^ 5 := by ring
      _ = (1 / t ^ 6) * t ^ 5 := by rw [hθx2']
      _ = 1 / t := by field_simp [htpos.ne']
      _ ≤ 1 := by
          rw [div_le_one htpos]
          linarith
  have hθl_ge : cLow / (8 * t ^ 7) ≤ θ * (l / 2) := by
    have hD2 : x ^ 2 / 4 ≤ (D : ℝ) ^ 2 := by
      have hhalf : 0 ≤ x / 2 := by positivity
      have := pow_le_pow_left₀ hhalf hD_gt_half.le 2
      nlinarith
    have hdiv : (x ^ 2 / 4) / t ≤ (D : ℝ) ^ 2 / Real.log (D : ℝ) := by
      have hlog_pos := hlogD_pos
      have hD2pos : 0 < (D : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast (by omega : D ≠ 0))
      rw [div_le_div_iff₀ htpos hlog_pos]
      -- need x²/4 * logD ≤ D² * t; use logD≤t and D²≥x²/4
      have h1 : (x ^ 2 / 4) * Real.log (D : ℝ) ≤ (x ^ 2 / 4) * t :=
        mul_le_mul_of_nonneg_left hlogD_lt (by positivity)
      have h2 : (x ^ 2 / 4) * t ≤ (D : ℝ) ^ 2 * t :=
        mul_le_mul_of_nonneg_right hD2 htpos.le
      linarith
    have hθl : θ * (l / 2) =
        θ * (cLow / 2) * ((D : ℝ) ^ 2 / Real.log (D : ℝ)) := by
      dsimp only [l]
      ring
    rw [hθl]
    have hnonneg : 0 ≤ θ * (cLow / 2) := by positivity
    have hmain : (θ * (cLow / 2)) * ((x ^ 2 / 4) / t) = cLow / (8 * t ^ 7) := by
      calc (θ * (cLow / 2)) * ((x ^ 2 / 4) / t)
          = cLow * (θ * x ^ 2) / (8 * t) := by ring
        _ = cLow * (1 / t ^ 6) / (8 * t) := by rw [hθx2]
        _ = cLow / (8 * t ^ 7) := by
              field_simp [htpos.ne']
    rw [← hmain]
    exact mul_le_mul_of_nonneg_left hdiv hnonneg
  -- apply the two-event Fourier bound
  have hθl_pos : 0 < θ * (l / 2) := by positivity
  have hchar := charFun_sq_sub_one_ge_of_two_events (μ := μ) X hX hX_nonneg θ hAm hBm
    (l := l) (u := u) hl_pos hθpos (fun ω hω => hω) (fun ω hω => hω)
    hθl_pos hθu_le
  have hconst_ge : (cLow / (8 * t ^ 7)) ^ 2 / 4 ≤ (θ * (l / 2)) ^ 2 / 4 := by
    have hsq : (cLow / (8 * t ^ 7)) ^ 2 ≤ (θ * (l / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hθl_ge 2
    linarith
  have hDlog_ge : Real.sqrt θ * t ^ 2 ≤
      1 / ((D : ℝ) * Real.log (D : ℝ)) := by
    have hx_sqrt : x * Real.sqrt θ = 1 / t ^ 3 := by
      dsimp only [x, xfun]
      rw [hsqrt_eq]
      have hexp : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
        rw [← Real.exp_add]
        convert Real.exp_zero using 1
        ring_nf
      field_simp [htpos.ne']
      nlinarith [hexp]
    have hDlog_le : (D : ℝ) * Real.log (D : ℝ) ≤ x * t :=
      mul_le_mul hD_le_x hlogD_lt hlogD_nonneg hx_pos.le
    have hbound : Real.sqrt θ * t ^ 2 * ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hDlog_le (by positivity : 0 ≤ Real.sqrt θ * t ^ 2)
      calc Real.sqrt θ * t ^ 2 * ((D : ℝ) * Real.log (D : ℝ))
          ≤ Real.sqrt θ * t ^ 2 * (x * t) := hmul
        _ = (x * Real.sqrt θ) * t ^ 3 := by ring
        _ = (1 / t ^ 3) * t ^ 3 := by rw [hx_sqrt]
        _ = 1 := by field_simp [htpos.ne']
    have hDlog_pos : 0 < (D : ℝ) * Real.log (D : ℝ) := mul_pos hDpos hlogD_pos
    exact (le_div_iff₀ hDlog_pos).mpr hbound
  have hprod_ge : (c4 / ((D : ℝ) * Real.log (D : ℝ))) * (1 / 2) ≤
      μ.real A * μ.real B := by
    calc (c4 / ((D : ℝ) * Real.log (D : ℝ))) * (1 / 2)
        ≤ μ.real A * (1 / 2) :=
          mul_le_mul_of_nonneg_right hA_ge (by norm_num)
      _ ≤ μ.real A * μ.real B :=
          mul_le_mul_of_nonneg_left hB_ge measureReal_nonneg
  have hconst_prod : (cLow / (8 * t ^ 7)) ^ 2 / 4 *
      ((c4 / ((D : ℝ) * Real.log (D : ℝ))) * (1 / 2)) ≤
      (θ * (l / 2)) ^ 2 / 4 * (μ.real A * μ.real B) := by
    have h1 : 0 ≤ (c4 / ((D : ℝ) * Real.log (D : ℝ))) * (1 / 2) := by positivity
    have h2 : 0 ≤ (θ * (l / 2)) ^ 2 / 4 := by positivity
    exact mul_le_mul hconst_ge hprod_ge h1 h2
  have hstep := hconst_prod.trans hchar
  have hlower : cLow ^ 2 * c4 / 512 * Real.sqrt θ / t ^ 12 ≤
      (cLow / (8 * t ^ 7)) ^ 2 / 4 *
        ((c4 / ((D : ℝ) * Real.log (D : ℝ))) * (1 / 2)) := by
    have hcoeff_nonneg : 0 ≤ (cLow / (8 * t ^ 7)) ^ 2 / 4 * (c4 / 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hDlog_ge hcoeff_nonneg
    have hleft_eq : (cLow / (8 * t ^ 7)) ^ 2 / 4 * (c4 / 2) *
        (Real.sqrt θ * t ^ 2) =
        cLow ^ 2 * c4 / 512 * Real.sqrt θ / t ^ 12 := by
      field_simp [htpos.ne']
      ring
    have hright_eq : (cLow / (8 * t ^ 7)) ^ 2 / 4 * (c4 / 2) *
        (1 / ((D : ℝ) * Real.log (D : ℝ))) =
        (cLow / (8 * t ^ 7)) ^ 2 / 4 *
          ((c4 / ((D : ℝ) * Real.log (D : ℝ))) * (1 / 2)) := by ring
    rw [hleft_eq, hright_eq] at hmul
    exact hmul
  have hres := hlower.trans hstep
  have ht_eq : t = -Real.log θ := rfl
  simpa [ht_eq] using hres

private lemma exp_neg_le_inv_pow {κ : ℝ} (hκ : 0 < κ) {M : ℕ}
    (hM : (29 : ℕ).factorial / κ ^ 29 ≤ (M : ℝ)) :
    Real.exp (-(κ * (M : ℝ))) ≤ 1 / (M : ℝ) ^ 28 := by
  have hMpos : 0 < (M : ℝ) := by
    have hpos : 0 < (29 : ℕ).factorial / κ ^ 29 := by positivity
    linarith
  have hfacpos : (0 : ℝ) < ((29 : ℕ).factorial : ℝ) := by positivity
  have hκpowpos : 0 < κ ^ 29 := by positivity
  have hMfac : ((29 : ℕ).factorial : ℝ) ≤ κ ^ 29 * (M : ℝ) := by
    have := mul_le_mul_of_nonneg_right hM hκpowpos.le
    rw [div_mul_cancel₀ _ hκpowpos.ne'] at this
    simpa [mul_comm] using this
  have hpolymul : (M : ℝ) ^ 28 * ((29 : ℕ).factorial : ℝ) ≤
      (κ * (M : ℝ)) ^ 29 := by
    calc (M : ℝ) ^ 28 * ((29 : ℕ).factorial : ℝ)
        = ((29 : ℕ).factorial : ℝ) * (M : ℝ) ^ 28 := by ring
      _ ≤ (κ ^ 29 * (M : ℝ)) * (M : ℝ) ^ 28 :=
          mul_le_mul_of_nonneg_right hMfac (pow_nonneg hMpos.le 28)
      _ = (κ * (M : ℝ)) ^ 29 := by
          rw [mul_pow]
          ring
  have hpoly_le : (M : ℝ) ^ 28 ≤ (κ * (M : ℝ)) ^ 29 / ((29 : ℕ).factorial : ℝ) := by
    rw [le_div_iff₀ hfacpos]
    exact hpolymul
  have hpow := Real.pow_div_factorial_le_exp (κ * (M : ℝ)) (by positivity) 29
  have hexp_ge : (M : ℝ) ^ 28 ≤ Real.exp (κ * (M : ℝ)) := hpoly_le.trans hpow
  have hinv := one_div_le_one_div_of_le (pow_pos hMpos 28) hexp_ge
  rw [Real.exp_neg, one_div]
  simpa [one_div] using hinv

private lemma exp_neg_nat_mul_log (M n : ℕ) (hM : 0 < (M : ℝ)) :
    Real.exp (-((n : ℝ) * Real.log (M : ℝ))) = 1 / (M : ℝ) ^ n := by
  have h : -((n : ℝ) * Real.log (M : ℝ)) = (n : ℕ) * (-Real.log (M : ℝ)) := by
    ring
  rw [h, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hM, inv_pow, one_div]

/-- If `0 ≤ x ≤ 1` and `a ≤ 1 - x²`, then `x ≤ exp(-a/2)`. -/
private lemma le_exp_neg_of_one_sub_sq_ge {x a : ℝ} (hx1 : x ≤ 1)
    (h : a ≤ 1 - x ^ 2) :
    x ≤ Real.exp (-(a / 2)) := by
  have ha_le1 : a ≤ 1 := by linarith [sq_nonneg x]
  have hxle : x ≤ 1 - a / 2 := by
    have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    have h1x : 0 ≤ 1 - x := by linarith
    have hsum : 1 + x ≤ 2 := by linarith
    have hmul : (1 - x) * (1 + x) ≤ (1 - x) * 2 :=
      mul_le_mul_of_nonneg_left hsum h1x
    have : a ≤ 2 * (1 - x) := by linarith
    linarith
  have hexp := Real.add_one_le_exp (-(a / 2))
  linarith

/-- `g(θ) = √θ / (-log θ)^12` is nondecreasing on `(0, exp(-1)]`. -/
private lemma gfun_mono_small {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ Real.exp (-1)) :
    Real.sqrt a / (-Real.log a) ^ 12 ≤ Real.sqrt b / (-Real.log b) ^ 12 := by
  have hbpos : 0 < b := ha.trans_le hab
  have hlog_ge_one : ∀ x : ℝ, 0 < x → x ≤ Real.exp (-1) → 1 ≤ -Real.log x := by
    intro x hx hxle
    have hlog_le : Real.log x ≤ -1 := by
      have := Real.log_le_log hx hxle
      rwa [Real.log_exp] at this
    linarith
  have hloga : 1 ≤ -Real.log a := hlog_ge_one a ha (hab.trans hb)
  have hlogb : 1 ≤ -Real.log b := hlog_ge_one b hbpos hb
  have hloga_pos : 0 < -Real.log a := by linarith
  have hlogb_pos : 0 < -Real.log b := by linarith
  have hsqrt_le : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hpow_le : (-Real.log b) ^ 12 ≤ (-Real.log a) ^ 12 := by
    have hle : -Real.log b ≤ -Real.log a := by
      have := Real.log_le_log ha hab
      linarith
    exact pow_le_pow_left₀ hlogb_pos.le hle 12
  have hcross : Real.sqrt a * (-Real.log b) ^ 12 ≤
      Real.sqrt b * (-Real.log a) ^ 12 := by
    calc Real.sqrt a * (-Real.log b) ^ 12
        ≤ Real.sqrt b * (-Real.log b) ^ 12 :=
          mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
      _ ≤ Real.sqrt b * (-Real.log a) ^ 12 :=
          mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg b)
  have hden_a_pos : 0 < (-Real.log a) ^ 12 := by positivity
  have hden_b_pos : 0 < (-Real.log b) ^ 12 := by positivity
  rw [div_le_div_iff₀ hden_a_pos hden_b_pos]
  nlinarith

private lemma sqrt_thetaCut_eq (C L : ℝ) (M : ℕ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hM : 0 < (M : ℝ)) :
    Real.sqrt (C * (L ^ 26 / (M : ℝ) ^ 2)) = Real.sqrt C * L ^ 13 / (M : ℝ) := by
  have hM2pos : 0 < (M : ℝ) ^ 2 := pow_pos hM 2
  have hCL : 0 ≤ C * (L ^ 26 / (M : ℝ) ^ 2) := by positivity
  have hL26_nonneg : 0 ≤ L ^ 26 := pow_nonneg hL 26
  rw [Real.sqrt_mul hC (L ^ 26 / (M : ℝ) ^ 2)]
  rw [Real.sqrt_div hL26_nonneg]
  have hL26 : Real.sqrt (L ^ 26) = L ^ 13 := by
    have hsq : (L ^ 13) ^ 2 = L ^ 26 := by ring
    rw [← hsq, Real.sqrt_sq (pow_nonneg hL 13)]
  have hM2 : Real.sqrt ((M : ℝ) ^ 2) = (M : ℝ) := Real.sqrt_sq hM.le
  rw [hL26, hM2]
  ring

set_option maxHeartbeats 2000000 in
/-- Abstract product Fourier integral bound. -/
theorem product_charFun_integral_bound
    {Y₀ : ℕ}
    (φ : ℕ → ℝ → ℝ)
    (hφ_meas : ∀ y, Measurable (φ y))
    (hφ_nonneg : ∀ y θ, 0 ≤ φ y θ)
    (hφ_even : ∀ y θ, φ y (-θ) = φ y θ)
    (hφ_le1 : ∀ y θ, φ y θ ≤ 1)
    {θ₀ c₅ c₆ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀le : θ₀ ≤ Real.exp (-1))
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆)
    (hsmall : ∀ y, 1 ≤ y → y ≤ Y₀ → ∀ θ, 0 < θ → θ ≤ θ₀ →
      1 - (φ y θ) ^ 2 ≥ c₅ * Real.sqrt θ / (-Real.log θ) ^ 12)
    (haper : ∀ y, 1 ≤ y → y ≤ Y₀ → ∀ θ, θ₀ ≤ θ → θ ≤ Real.pi →
      φ y θ ≤ 1 - c₆) :
    ∃ (Cint : ℝ) (M0 : ℕ), 0 < Cint ∧ 1 ≤ M0 ∧
      ∀ M : ℕ, M0 ≤ M → ∀ y : Fin M → ℕ,
        (∀ j, 1 ≤ y j) → (∀ j, y j ≤ Y₀) →
          (1 / (2 * Real.pi)) *
            ∫ θ in (-Real.pi)..Real.pi, ∏ j : Fin M, φ (y j) θ ≤
            Cint * (Real.log (M : ℝ)) ^ 26 / (M : ℝ) ^ 2 := by
  classical
  let gfun : ℝ → ℝ := fun θ => Real.sqrt θ / (-Real.log θ) ^ 12
  let B : ℝ := 6 * (2 : ℝ) ^ 13 / c₅
  let Cstar : ℝ := max 1 (B ^ 2)
  have hCstar_ge1 : 1 ≤ Cstar := le_max_left _ _
  have hCstar_pos : 0 < Cstar := lt_of_lt_of_le zero_lt_one hCstar_ge1
  have hfactor_ge : 6 ≤ c₅ * Real.sqrt Cstar / (2 : ℝ) ^ 13 := by
    by_cases hB : 1 ≤ B ^ 2
    · have hCeq : Cstar = B ^ 2 := max_eq_right hB
      have hBpos : 0 ≤ B := by
        dsimp only [B]
        positivity
      have hsqrt : Real.sqrt Cstar = B := by
        rw [hCeq, Real.sqrt_sq hBpos]
      rw [hsqrt]
      dsimp only [B]
      have hc5ne : c₅ ≠ 0 := hc₅.ne'
      have h2pow : ((2 : ℝ) ^ 13) ≠ 0 := by positivity
      field_simp [hc5ne, h2pow]
      norm_num
    · have hBlt : B ^ 2 < 1 := lt_of_not_ge hB
      have hCeq : Cstar = 1 := max_eq_left hBlt.le
      have hsqrt : Real.sqrt Cstar = 1 := by rw [hCeq, Real.sqrt_one]
      rw [hsqrt, mul_one]
      dsimp only [B] at hBlt
      have hBpos : 0 < B := by dsimp only [B]; positivity
      have hc_gt : 6 * (2 : ℝ) ^ 13 < c₅ := by
        have hb : B < 1 := by nlinarith
        dsimp only [B] at hb
        have := (div_lt_one hc₅).mp hb
        linarith
      have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ 13 := by positivity
      rw [le_div_iff₀ h2pow_pos]
      linarith
  let κmid : ℝ := c₅ * gfun θ₀ / 2
  have hlogθ₀ : 1 ≤ -Real.log θ₀ := by
    have hlog_le : Real.log θ₀ ≤ -1 := by
      have := Real.log_le_log hθ₀ hθ₀le
      rwa [Real.log_exp] at this
    linarith
  have hlogθ₀_pos : 0 < -Real.log θ₀ := by linarith
  have hgθ₀_pos : 0 < gfun θ₀ := by
    dsimp only [gfun]
    positivity
  have hκmid_pos : 0 < κmid := by dsimp only [κmid]; positivity
  let thresh1 : ℕ := Nat.ceil ((29 : ℕ).factorial / κmid ^ 29)
  let thresh2 : ℕ := Nat.ceil ((29 : ℕ).factorial / c₆ ^ 29)
  let Mex : ℕ := max 4 (max thresh1 thresh2)
  have hMex_ge4 : 4 ≤ Mex := le_max_left _ _
  have hthresh1_le : thresh1 ≤ Mex :=
    le_trans (le_max_left _ _) (le_max_right 4 _)
  have hthresh2_le : thresh2 ≤ Mex :=
    le_trans (le_max_right _ _) (le_max_right 4 _)
  have hthr1_le_real : (29 : ℕ).factorial / κmid ^ 29 ≤ (thresh1 : ℝ) :=
    Nat.le_ceil _
  have hthr2_le_real : (29 : ℕ).factorial / c₆ ^ 29 ≤ (thresh2 : ℝ) :=
    Nat.le_ceil _
  -- eventual cut `θ_* ≤ θ₀`
  have hlog_nat_div : Tendsto (fun M : ℕ =>
      Real.log (M : ℝ) ^ 26 / (M : ℝ)) atTop (𝓝 0) := by
    have hcont : Tendsto (fun x : ℝ => Real.log x ^ 26 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 26 one_ne_zero
    exact hcont.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv_nat : Tendsto (fun M : ℕ => (1 : ℝ) / (M : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def, one_div] using h
  have hlim : Tendsto (fun M : ℕ =>
      Real.log (M : ℝ) ^ 26 / (M : ℝ) ^ 2) atTop (𝓝 0) := by
    have hmul := hlog_nat_div.mul hinv_nat
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    have hMpos : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    field_simp
  have hlimC : Tendsto (fun M : ℕ =>
      Cstar * (Real.log (M : ℝ) ^ 26 / (M : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa using hlim.const_mul Cstar
  have hcut_ev : ∀ᶠ M : ℕ in atTop,
      Cstar * (Real.log (M : ℝ) ^ 26 / (M : ℝ) ^ 2) ≤ θ₀ := by
    have hlt : ∀ᶠ M : ℕ in atTop,
        Cstar * (Real.log (M : ℝ) ^ 26 / (M : ℝ) ^ 2) < θ₀ :=
      hlimC.eventually (Iio_mem_nhds hθ₀)
    filter_upwards [hlt] with M hM
    exact le_of_lt hM
  have hall_ev : ∀ᶠ M : ℕ in atTop,
      Mex ≤ M ∧ Cstar * (Real.log (M : ℝ) ^ 26 / (M : ℝ) ^ 2) ≤ θ₀ :=
    (eventually_ge_atTop Mex).and hcut_ev
  obtain ⟨Mcut, hMcut⟩ := Filter.eventually_atTop.mp hall_ev
  let M0 : ℕ := max 1 Mcut
  let Cint : ℝ := (Cstar + 1 + Real.pi) / Real.pi
  have hCint_pos : 0 < Cint := by
    dsimp only [Cint]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  refine ⟨Cint, M0, hCint_pos, le_max_left 1 Mcut, ?_⟩
  intro M hM y hy1 hyY
  have hMge1 : 1 ≤ M := le_trans (le_max_left 1 Mcut) hM
  have hMcutle : Mcut ≤ M := le_trans (le_max_right 1 Mcut) hM
  have hprops := hMcut M hMcutle
  have hMex_le : Mex ≤ M := hprops.1
  have hcut_le : Cstar * (Real.log (M : ℝ) ^ 26 / (M : ℝ) ^ 2) ≤ θ₀ := hprops.2
  let L : ℝ := Real.log (M : ℝ)
  let θs : ℝ := Cstar * (L ^ 26 / (M : ℝ) ^ 2)
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMge4 : 4 ≤ M := le_trans hMex_ge4 hMex_le
  have hL1 : 1 ≤ L := by
    have hexp_le : Real.exp 1 ≤ (M : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have h4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMge4
      linarith
    exact (Real.le_log_iff_exp_le hMpos).mpr hexp_le
  have hLpos : 0 < L := by linarith
  have hLnonneg : 0 ≤ L := hLpos.le
  have hLlog_nonneg : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hθs_pos : 0 < θs := by
    dsimp only [θs]
    positivity
  have hθs_le_θ0 : θs ≤ θ₀ := by
    simpa [θs, L] using hcut_le
  have hθs_le_exp : θs ≤ Real.exp (-1) := hθs_le_θ0.trans hθ₀le
  have hθs_le_θ₀ := hθs_le_θ0
  let f : ℝ → ℝ := fun θ => ∏ j : Fin M, φ (y j) θ
  have hf_meas : Measurable f := by
    dsimp only [f]
    exact Finset.measurable_prod Finset.univ fun j _ => hφ_meas (y j)
  have hf_nonneg : ∀ θ, 0 ≤ f θ := by
    intro θ
    dsimp only [f]
    exact Finset.prod_nonneg fun j _ => hφ_nonneg (y j) θ
  have hf_le1 : ∀ θ, f θ ≤ 1 := by
    intro θ
    dsimp only [f]
    calc ∏ j : Fin M, φ (y j) θ ≤ ∏ _j : Fin M, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ => hφ_nonneg (y j) θ)
            (fun j _ => hφ_le1 (y j) θ)
      _ = 1 := by simp
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
    intro a b
    refine IntervalIntegrable.mono_fun' (f := f) (g := fun _ => (1 : ℝ))
      intervalIntegrable_const hf_meas.aestronglyMeasurable ?_
    filter_upwards with θ
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg θ)]
    exact hf_le1 θ
  -- pointwise product bounds
  have hprod_small : ∀ θ, 0 < θ → θ ≤ θ₀ →
      f θ ≤ Real.exp (-((M : ℝ) * (c₅ * gfun θ / 2))) := by
    intro θ hθpos hθle
    have hlog_ge : 1 ≤ -Real.log θ := by
      have hlog_le : Real.log θ ≤ -1 := by
        have := Real.log_le_log hθpos (hθle.trans hθ₀le)
        rwa [Real.log_exp] at this
      linarith
    have hg_nonneg : 0 ≤ gfun θ := by
      dsimp only [gfun]
      have : 0 < -Real.log θ := by linarith
      positivity
    have hfactor_le : ∀ j : Fin M, φ (y j) θ ≤ Real.exp (-(c₅ * gfun θ / 2)) := by
      intro j
      have hgap := hsmall (y j) (hy1 j) (hyY j) θ hθpos hθle
      have hgap' : c₅ * gfun θ ≤ 1 - (φ (y j) θ) ^ 2 := by
        dsimp only [gfun]
        rw [← mul_div_assoc]
        exact hgap
      exact le_exp_neg_of_one_sub_sq_ge (hφ_le1 _ _) hgap'
    dsimp only [f]
    calc ∏ j : Fin M, φ (y j) θ
        ≤ ∏ _j : Fin M, Real.exp (-(c₅ * gfun θ / 2)) :=
          Finset.prod_le_prod₀ (fun j _ => hφ_nonneg (y j) θ) (fun j _ => hfactor_le j)
      _ = Real.exp (∑ j : Fin M, (-(c₅ * gfun θ / 2))) := by
          rw [Real.exp_sum]
      _ = Real.exp (-((M : ℝ) * (c₅ * gfun θ / 2))) := by
          congr 1
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul]
          ring
  have hprod_aper : ∀ θ, θ₀ ≤ θ → θ ≤ Real.pi →
      f θ ≤ Real.exp (-(c₆ * (M : ℝ))) := by
    intro θ hθ0 hθpi
    have hfac_le : ∀ j : Fin M, φ (y j) θ ≤ 1 - c₆ :=
      fun j => haper (y j) (hy1 j) (hyY j) θ hθ0 hθpi
    have hprod_le : f θ ≤ (1 - c₆) ^ M := by
      dsimp only [f]
      calc ∏ j : Fin M, φ (y j) θ ≤ ∏ _j : Fin M, (1 - c₆) :=
            Finset.prod_le_prod₀ (fun j _ => hφ_nonneg (y j) θ) (fun j _ => hfac_le j)
        _ = (1 - c₆) ^ M := by simp
    have hMpos1 : 0 < M := by omega
    let j0 : Fin M := ⟨0, hMpos1⟩
    have hnonneg_base : 0 ≤ 1 - c₆ := by
      have h := hφ_nonneg (y j0) θ
      have hle := hfac_le j0
      linarith
    have hexp_le : 1 - c₆ ≤ Real.exp (-c₆) := by
      have h := Real.add_one_le_exp (-c₆)
      linarith
    have hpow_le : (1 - c₆) ^ M ≤ (Real.exp (-c₆)) ^ M :=
      pow_le_pow_left₀ hnonneg_base hexp_le M
    have hexp_eq : (Real.exp (-c₆)) ^ M = Real.exp (-(c₆ * (M : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    exact hprod_le.trans (hpow_le.trans (le_of_eq hexp_eq))
  -- lower bound for `gfun θs`
  let low : ℝ := (Real.sqrt Cstar / (2 : ℝ) ^ 12) * (L / (M : ℝ))
  have hgθs_lower : low ≤ gfun θs := by
    have hsqrtθs : Real.sqrt θs = Real.sqrt Cstar * L ^ 13 / (M : ℝ) := by
      dsimp only [θs]
      exact sqrt_thetaCut_eq Cstar L M hCstar_pos.le hLnonneg hMpos
    have hlogθs : Real.log θs = Real.log Cstar + 26 * Real.log L - 2 * L := by
      have hθ_eq : θs = Cstar * L ^ 26 / (M : ℝ) ^ 2 := by
        dsimp only [θs]
        ring
      rw [hθ_eq]
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul hCstar_pos.ne' (by positivity),
        Real.log_pow, Real.log_pow]
      ring
    have hneg_logθs_le : -Real.log θs ≤ 2 * L := by
      rw [hlogθs]
      have hlogC : 0 ≤ Real.log Cstar := Real.log_nonneg hCstar_ge1
      linarith
    have hneg_logθs_pos : 0 < -Real.log θs := by
      have hlog_le : Real.log θs ≤ -1 := by
        have := Real.log_le_log hθs_pos hθs_le_exp
        rwa [Real.log_exp] at this
      linarith
    have hden_le : (-Real.log θs) ^ 12 ≤ (2 * L) ^ 12 :=
      pow_le_pow_left₀ hneg_logθs_pos.le hneg_logθs_le 12
    have hden_pos : 0 < (-Real.log θs) ^ 12 := by positivity
    have h2Lpos : 0 < 2 * L := by linarith
    have hnum_nonneg : 0 ≤ Real.sqrt Cstar * L ^ 13 / (M : ℝ) := by positivity
    have hinv_le : 1 / (2 * L) ^ 12 ≤ 1 / (-Real.log θs) ^ 12 :=
      one_div_le_one_div_of_le hden_pos hden_le
    have hquot_lower : (Real.sqrt Cstar * L ^ 13 / (M : ℝ)) / (2 * L) ^ 12 ≤
        (Real.sqrt Cstar * L ^ 13 / (M : ℝ)) / (-Real.log θs) ^ 12 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le hnum_nonneg
    have halg : (Real.sqrt Cstar * L ^ 13 / (M : ℝ)) / (2 * L) ^ 12 = low := by
      dsimp only [low]
      field_simp [hLpos.ne', hMpos.ne']
    calc low = (Real.sqrt Cstar * L ^ 13 / (M : ℝ)) / (2 * L) ^ 12 := halg.symm
      _ ≤ (Real.sqrt Cstar * L ^ 13 / (M : ℝ)) / (-Real.log θs) ^ 12 := hquot_lower
      _ = gfun θs := by
          dsimp only [gfun]
          rw [hsqrtθs]
  have hmul_factor : 3 * L ≤ (M : ℝ) * (c₅ * gfun θs / 2) := by
    have hlow_scaled : (M : ℝ) * (c₅ * low / 2) =
        (c₅ * Real.sqrt Cstar / (2 : ℝ) ^ 13) * L := by
      dsimp only [low]
      field_simp [hMpos.ne']
    have h6 : 6 * L ≤ (M : ℝ) * (c₅ * low / 2) := by
      rw [hlow_scaled]
      exact mul_le_mul_of_nonneg_right hfactor_ge hLpos.le
    have hmono : (M : ℝ) * (c₅ * low / 2) ≤ (M : ℝ) * (c₅ * gfun θs / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hMpos.le
      have h1 : c₅ * low ≤ c₅ * gfun θs :=
        mul_le_mul_of_nonneg_left hgθs_lower hc₅.le
      exact div_le_div_of_nonneg_right h1 (by norm_num)
    linarith
  -- integral over `[0, π]`
  have hI1 : ∫ θ in (0 : ℝ)..θs, f θ ≤ θs := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (f := f) (g := fun _ => (1 : ℝ))
      hθs_pos.le (hf_int 0 θs) intervalIntegrable_const (fun θ _ => hf_le1 θ)
    simpa [intervalIntegral.integral_const] using h
  have hI2 : ∫ θ in θs..θ₀, f θ ≤ 1 / (M : ℝ) ^ 3 := by
    have hpt : ∀ θ ∈ Set.Icc θs θ₀, f θ ≤ 1 / (M : ℝ) ^ 3 := by
      intro θ hθI
      rcases hθI with ⟨hθs_le, hθleθ0⟩
      have hθpos : 0 < θ := lt_of_lt_of_le hθs_pos hθs_le
      have hprod := hprod_small θ hθpos hθleθ0
      have hgmono : gfun θs ≤ gfun θ :=
        gfun_mono_small hθs_pos hθs_le (hθleθ0.trans hθ₀le)
      have hA_ge : 3 * L ≤ (M : ℝ) * (c₅ * gfun θ / 2) := by
        have hle1 : (M : ℝ) * (c₅ * gfun θs / 2) ≤
            (M : ℝ) * (c₅ * gfun θ / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hMpos.le
          have h1 : c₅ * gfun θs ≤ c₅ * gfun θ :=
            mul_le_mul_of_nonneg_left hgmono hc₅.le
          exact div_le_div_of_nonneg_right h1 (by norm_num)
        linarith
      calc f θ ≤ Real.exp (-((M : ℝ) * (c₅ * gfun θ / 2))) := hprod
        _ ≤ Real.exp (-(3 * L)) := by
            apply Real.exp_le_exp.mpr
            linarith
        _ = 1 / (M : ℝ) ^ 3 := by
            have h := exp_neg_nat_mul_log M 3 hMpos
            have harg : 3 * L = ((3 : ℕ) : ℝ) * Real.log (M : ℝ) := by
              dsimp only [L]
              norm_num
            rw [harg]
            exact h
    have h := intervalIntegral.integral_mono_on (μ := volume) (f := f)
      (g := fun _ => 1 / (M : ℝ) ^ 3) hθs_le_θ0 (hf_int θs θ₀)
      intervalIntegrable_const hpt
    have hlen : θ₀ - θs ≤ 1 := by
      have hθ0le1 : θ₀ ≤ 1 := hθ₀le.trans (by simp)
      have : 0 ≤ θs := hθs_pos.le
      linarith
    have hconst : 0 ≤ 1 / (M : ℝ) ^ 3 := by positivity
    calc ∫ θ in θs..θ₀, f θ ≤ (θ₀ - θs) * (1 / (M : ℝ) ^ 3) := by
          simpa [intervalIntegral.integral_const, smul_eq_mul] using h
      _ ≤ 1 / (M : ℝ) ^ 3 := by nlinarith
  have hθ₀_le_pi : θ₀ ≤ Real.pi := by
    have hexp1 : Real.exp (-1) ≤ 1 := by simp
    have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    linarith
  have hI3 : ∫ θ in θ₀..Real.pi, f θ ≤ Real.pi * (1 / (M : ℝ) ^ 28) := by
    have hthr1 : (29 : ℕ).factorial / κmid ^ 29 ≤ (M : ℝ) := by
      have h1 : (29 : ℕ).factorial / κmid ^ 29 ≤ (thresh1 : ℝ) := hthr1_le_real
      have h2 : (thresh1 : ℝ) ≤ (Mex : ℝ) := by exact_mod_cast hthresh1_le
      have h3 : (Mex : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMex_le
      linarith
    have hthr2 : (29 : ℕ).factorial / c₆ ^ 29 ≤ (M : ℝ) := by
      have h1 : (29 : ℕ).factorial / c₆ ^ 29 ≤ (thresh2 : ℝ) := hthr2_le_real
      have h2 : (thresh2 : ℝ) ≤ (Mex : ℝ) := by exact_mod_cast hthresh2_le
      have h3 : (Mex : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMex_le
      linarith
    have hpt : ∀ θ ∈ Set.Icc θ₀ Real.pi, f θ ≤ 1 / (M : ℝ) ^ 28 := by
      intro θ hθI
      rcases hθI with ⟨hθ0, hθpi⟩
      have hprod := hprod_aper θ hθ0 hθpi
      have hexp := exp_neg_le_inv_pow hc₆ hthr2
      exact hprod.trans (by simpa [mul_comm] using hexp)
    have h := intervalIntegral.integral_mono_on (μ := volume) (f := f)
      (g := fun _ => 1 / (M : ℝ) ^ 28) hθ₀_le_pi (hf_int θ₀ Real.pi)
      intervalIntegrable_const hpt
    have hlen : Real.pi - θ₀ ≤ Real.pi := by linarith [hθ₀]
    have hconst : 0 ≤ 1 / (M : ℝ) ^ 28 := by positivity
    calc ∫ θ in θ₀..Real.pi, f θ ≤ (Real.pi - θ₀) * (1 / (M : ℝ) ^ 28) := by
          simpa [intervalIntegral.integral_const, smul_eq_mul] using h
      _ ≤ Real.pi * (1 / (M : ℝ) ^ 28) := by nlinarith
  -- combine the intervals
  have hsplit01 : ∫ θ in (0 : ℝ)..θ₀, f θ =
      (∫ θ in (0 : ℝ)..θs, f θ) + ∫ θ in θs..θ₀, f θ :=
    (intervalIntegral.integral_add_adjacent_intervals (f := f)
      (hf_int 0 θs) (hf_int θs θ₀)).symm
  have hsplit02 : ∫ θ in (0 : ℝ)..Real.pi, f θ =
      (∫ θ in (0 : ℝ)..θ₀, f θ) + ∫ θ in θ₀..Real.pi, f θ :=
    (intervalIntegral.integral_add_adjacent_intervals (f := f)
      (hf_int 0 θ₀) (hf_int θ₀ Real.pi)).symm
  have hM3_le : (1 : ℝ) / (M : ℝ) ^ 3 ≤ L ^ 26 / (M : ℝ) ^ 2 := by
    have hM2le3 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMge1
      exact pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 3)
    have hinv_le : 1 / (M : ℝ) ^ 3 ≤ 1 / (M : ℝ) ^ 2 := by
      exact one_div_le_one_div_of_le (pow_pos hMpos 2) hM2le3
    have hpow_le : 1 / (M : ℝ) ^ 2 ≤ L ^ 26 / (M : ℝ) ^ 2 := by
      have hL26 : 1 ≤ L ^ 26 := one_le_pow₀ hL1
      have hden : 0 ≤ (M : ℝ) ^ 2 := by positivity
      exact div_le_div_of_nonneg_right hL26 hden
    linarith
  have hM28_le : (1 : ℝ) / (M : ℝ) ^ 28 ≤ L ^ 26 / (M : ℝ) ^ 2 := by
    have h1 : 1 / (M : ℝ) ^ 28 ≤ 1 / (M : ℝ) ^ 2 := by
      have hM2le28 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 28 := by
        have h1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMge1
        exact pow_le_pow_right₀ h1r (by norm_num : 2 ≤ 28)
      exact one_div_le_one_div_of_le (pow_pos hMpos 2) hM2le28
    have h2 : 1 / (M : ℝ) ^ 2 ≤ L ^ 26 / (M : ℝ) ^ 2 := by
      have hL26 : 1 ≤ L ^ 26 := one_le_pow₀ hL1
      have hden : 0 ≤ (M : ℝ) ^ 2 := by positivity
      exact div_le_div_of_nonneg_right hL26 hden
    linarith
  have hI_total : ∫ θ in (0 : ℝ)..Real.pi, f θ ≤
      (Cstar + 1 + Real.pi) * (L ^ 26 / (M : ℝ) ^ 2) := by
    calc ∫ θ in (0 : ℝ)..Real.pi, f θ
        = (∫ θ in (0 : ℝ)..θ₀, f θ) + ∫ θ in θ₀..Real.pi, f θ := hsplit02
      _ = ((∫ θ in (0 : ℝ)..θs, f θ) + ∫ θ in θs..θ₀, f θ) +
            ∫ θ in θ₀..Real.pi, f θ := by rw [hsplit01]
      _ ≤ θs + (1 / (M : ℝ) ^ 3) + Real.pi * (1 / (M : ℝ) ^ 28) := by
            linarith
      _ ≤ Cstar * (L ^ 26 / (M : ℝ) ^ 2) + L ^ 26 / (M : ℝ) ^ 2 +
            Real.pi * (L ^ 26 / (M : ℝ) ^ 2) := by
          have hθs_eq : θs = Cstar * (L ^ 26 / (M : ℝ) ^ 2) := rfl
          have hpi_nonneg : 0 ≤ Real.pi := Real.pi_pos.le
          nlinarith
      _ = (Cstar + 1 + Real.pi) * (L ^ 26 / (M : ℝ) ^ 2) := by ring
  -- evenness and symmetry of the Fourier integral
  have hf_even : ∀ θ : ℝ, f (-θ) = f θ := by
    intro θ
    dsimp only [f]
    exact Finset.prod_congr rfl fun j _ => hφ_even (y j) θ
  have hneg_left : ∫ θ in (0 : ℝ)..Real.pi, f (-θ) = ∫ θ in (-Real.pi)..0, f θ := by
    simpa only [neg_zero] using
      intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) f
  have hleft_eq : ∫ θ in (-Real.pi)..0, f θ = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    rw [← hneg_left]
    exact intervalIntegral.integral_congr fun θ _ => hf_even θ
  have hadj := intervalIntegral.integral_add_adjacent_intervals (f := f)
    (a := -Real.pi) (b := 0) (c := Real.pi) (hf_int (-Real.pi) 0) (hf_int 0 Real.pi)
  have hsym : ∫ θ in (-Real.pi)..Real.pi, f θ =
      2 * ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    rw [← hadj, hleft_eq]
    ring
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hCstar_plus_pos : 0 < Cstar + 1 + Real.pi := by
    linarith [hCstar_pos, hpi_pos]
  calc (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ
      = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f θ := by
        rw [hsym]
        field_simp [hpi_pos.ne']
    _ ≤ (1 / Real.pi) * ((Cstar + 1 + Real.pi) *
          (L ^ 26 / (M : ℝ) ^ 2)) := by
        exact mul_le_mul_of_nonneg_left hI_total (by positivity)
    _ = Cint * (Real.log (M : ℝ)) ^ 26 / (M : ℝ) ^ 2 := by
        dsimp only [Cint, L]
        field_simp [hpi_pos.ne', hMpos.ne']

end EJP.Lib.Probability
