module

public import Mathlib.MeasureTheory.Measure.IntegralCharFun
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Independence.CharacteristicFunction

public section

namespace EJP.P25_EJP1460

open MeasureTheory Complex Filter
open scoped RealInnerProductSpace Interval

/-!
# Fourier-lattice infrastructure for Step 5C (Question 1.5)

This module supplies the generic Fourier/characteristic-function ingredients used in
the Step 5C anti-concentration argument for `Question_1_5_walker_depth`
(Blanc-Renaudie–Cazaux–Conchon-Kerjan–Lions–Singh, EJP 31 (2026), article 23).

Main results:
- `integral_cexp_int_mul_I`: orthogonality of integer characters on `[-π, π]`;
- `intervalIntegral_cexp_neg_mul_charFun_int`: Fourier inversion for an
  integer-valued measurable function on a probability space;
- `measureReal_int_eq_le_integral_charFun`: the resulting absolute-value bound on
  an atom probability;
- `charFun_map_int_eq_integral`, `charFun_pi_sum_int`, and
  `measureReal_pi_sum_int_eq_le_integral_charFun`: characteristic functions of
  integer-valued variables, products for finite independent sums, and the
  corresponding Fourier inversion bound;
- `norm_sq_charFun_eq_one_sub_integral_cos`: the identity
  `‖φ_X(θ)‖² = 1 - E[1 - cos(θ(X - X'))]`.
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

end EJP.P25_EJP1460
