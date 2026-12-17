module

public import EJP.P25_EJP1460.TBRWVolumeTransfer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter Topology Complex
open scoped BigOperators ENNReal

/-!
# Uniform characteristic-function decay for Step 5C (Question 1.5)

This module proves the small-`θ` characteristic-function decay for a nonnegative
integer-valued random variable with a uniform window lower bound and a small upper tail,
and then instantiates it for the full subtree local time `Ṽ = bpTotalSum`.

Main results:
- `one_sub_cos_ge_sq_div_four`;
- `charFun_sq_sub_one_ge_of_two_events`: the two-event Fourier lower bound
  `1 - ‖φ_X(θ)‖² ≥ (θ l/2)²/4 · P(A) · P(B)`;
- `small_theta_charFun_decay_of_window`: abstract small-`θ` decay
  `1 - ‖φ_X(θ)‖² ≥ c₅ √θ / (-log θ)^12`;
- `eventually_bpTotalSum_tail_small`: uniform `O(log D / D)` upper tail for `Ṽ` at
  threshold `c' D²/(2 log D)`;
- `bpTotalSum_charFun_small_theta_decay`: the branching specialization
  `1 - ‖E_y[e^{i θ Ṽ}]‖² ≥ c₅ √θ / (-log θ)^12` uniformly for `1 ≤ y ≤ Y₀` and all
  sufficiently small `θ > 0`.
-/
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
private lemma scale_threshold_eventually (N : ℕ) :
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
noncomputable def smallTheta (N : ℕ) : ℝ :=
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


set_option maxHeartbeats 1000000 in
/-- Eventual `O(log D / D)` upper-tail bound for `Ṽ` at the threshold
`cLow D²/(2 log D)`, uniform over `1 ≤ y ≤ Y₀`. -/
lemma eventually_bpTotalSum_tail_small (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    {t : ℝ} (ht_gt1 : 1 < t) (ht2 : t ^ 2 < ρ)
    (hαt : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t)
    (Y₀ : ℕ) {cLow : ℝ} (hcLow : 0 < cLow) :
    ∃ Ctail : ℝ, 0 < Ctail ∧ ∀ᶠ D : ℕ in atTop, ∀ y : ℕ, 1 ≤ y → y ≤ Y₀ →
      (bpTrajectory ρ hρ ν y).real
          {Z : ℕ → List ℕ |
            cLow * ((D : ℝ) ^ 2 / Real.log (D : ℝ)) / 2 < (bpTotalSum Z : ℝ)} ≤
        Ctail * (Real.log (D : ℝ) / (D : ℝ)) := by
  obtain ⟨Csurv, hCsurvpos, hSurv⟩ := survReal_le_pow_mul_log_div (ρ := ρ) hρ
    hν_summ hν_pos hcrit ht_gt1 ht2 hαt
  obtain ⟨Cwt, hCwtpos, hCwt1, hwt⟩ := critical_tsum_mul_urnMatrixPow_le_geom (ρ := ρ)
    hρ hν_summ hν_pos hcrit ht_gt1 ht2 hαt
  let Ctail : ℝ := Csurv * t ^ Y₀ + 2 * Cwt * t ^ Y₀ / cLow
  have htpos : 0 < t := lt_trans zero_lt_one ht_gt1
  have hCtailpos : 0 < Ctail := by
    dsimp only [Ctail]
    positivity
  refine ⟨Ctail, hCtailpos, ?_⟩
  have hlog1 : ∀ᶠ D : ℕ in atTop, 1 ≤ Real.log (D : ℝ) :=
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop (16 : ℕ), hlog1] with D hD16 hlogD
  intro y hy1 hyY
  set L : ℝ := Real.log (D : ℝ) with hLdef
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hlogD
  have hD2 : 2 ≤ D := by omega
  let μ := bpTrajectory ρ hρ ν y
  let U : ℝ := cLow * ((D : ℝ) ^ 2 / L) / 2
  have hUpos : 0 < U := by
    dsimp only [U]
    positivity
  -- survival tail
  have hsurv_tail : μ.real {Z : ℕ → List ℕ | Z D ≠ []} ≤
      Csurv * t ^ Y₀ * (L / (D : ℝ)) := by
    rw [measureReal_bpTrajectory_ne_empty_eq_survReal]
    have hsurv_real := hSurv D y hD2
    have htpow : t ^ y ≤ t ^ Y₀ := pow_le_pow_right₀ ht_gt1.le hyY
    calc survReal ρ hρ ν D y
        ≤ Csurv * t ^ y * Real.log (D : ℝ) / (D : ℝ) := hsurv_real
      _ ≤ Csurv * t ^ Y₀ * Real.log (D : ℝ) / (D : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hDpos.le
          have h1 : Csurv * t ^ y ≤ Csurv * t ^ Y₀ :=
            mul_le_mul_of_nonneg_left htpow hCsurvpos.le
          exact mul_le_mul_of_nonneg_right h1 hLpos.le
      _ = Csurv * t ^ Y₀ * (L / (D : ℝ)) := by ring
  -- Markov tail on `bpSumFromOne D`
  let X : (ℕ → List ℕ) → ℝ := fun Z => ((bpSumFromOne D Z : ℕ) : ℝ)
  have hsum_lin : ∫⁻ Z, ((bpSumFromOne D Z : ℕ) : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((D : ℝ) * (Cwt * t ^ y)) := by
    simpa [μ] using lintegral_bpSumFromOne_le_of_rowBound (ρ := ρ) hρ ν (D := D) (i := y) hwt
  have hint_and := integral_bpSumFromOne_le_of_lintegral_le (ρ := ρ) hρ ν (D := D) (i := y)
    (B := (D : ℝ) * (Cwt * t ^ y)) (by positivity) (by simpa [μ] using hsum_lin)
  have hint_int : Integrable X μ := by simpa [X, μ] using hint_and.1
  have hint_le : ∫ Z, X Z ∂μ ≤ (D : ℝ) * (Cwt * t ^ Y₀) := by
    have hbase : ∫ Z, X Z ∂μ ≤ (D : ℝ) * (Cwt * t ^ y) := by
      simpa [X, μ] using hint_and.2
    have htpow : t ^ y ≤ t ^ Y₀ := pow_le_pow_right₀ ht_gt1.le hyY
    have h1 : Cwt * t ^ y ≤ Cwt * t ^ Y₀ :=
      mul_le_mul_of_nonneg_left htpow hCwtpos.le
    calc ∫ Z, X Z ∂μ
        ≤ (D : ℝ) * (Cwt * t ^ y) := hbase
      _ ≤ (D : ℝ) * (Cwt * t ^ Y₀) :=
          mul_le_mul_of_nonneg_left h1 hDpos.le
  have hmarkov_tail : μ.real {Z : ℕ → List ℕ | U < X Z} ≤
      (2 * Cwt * t ^ Y₀ / cLow) * (L / (D : ℝ)) := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := X)
      (ae_of_all _ fun Z => by dsimp only [X]; exact Nat.cast_nonneg _) hint_int U
    have hsub_ge : {Z : ℕ → List ℕ | U < X Z} ⊆ {Z : ℕ → List ℕ | U ≤ X Z} :=
      fun Z hZ => show U ≤ X Z from le_of_lt hZ
    have hle1 : μ.real {Z : ℕ → List ℕ | U < X Z} ≤
        μ.real {Z : ℕ → List ℕ | U ≤ X Z} := measureReal_mono hsub_ge
    have hle2 : μ.real {Z : ℕ → List ℕ | U ≤ X Z} ≤
        ((D : ℝ) * (Cwt * t ^ Y₀)) / U := by
      rw [le_div_iff₀ hUpos]
      have hmul : U * μ.real {Z : ℕ → List ℕ | U ≤ X Z} ≤ ∫ Z, X Z ∂μ := hmarkov
      calc μ.real {Z : ℕ → List ℕ | U ≤ X Z} * U
          = U * μ.real {Z : ℕ → List ℕ | U ≤ X Z} := mul_comm _ _
        _ ≤ ∫ Z, X Z ∂μ := hmul
        _ ≤ (D : ℝ) * (Cwt * t ^ Y₀) := hint_le
    calc μ.real {Z : ℕ → List ℕ | U < X Z}
        ≤ μ.real {Z : ℕ → List ℕ | U ≤ X Z} := hle1
      _ ≤ ((D : ℝ) * (Cwt * t ^ Y₀)) / U := hle2
      _ = (2 * Cwt * t ^ Y₀ / cLow) * (L / (D : ℝ)) := by
          dsimp only [U]
          field_simp [hDpos.ne', hLpos.ne', hcLow.ne']
  -- combine
  have hsubset : {Z : ℕ → List ℕ | U < (bpTotalSum Z : ℝ)} ⊆
      {Z : ℕ → List ℕ | Z D ≠ []} ∪ {Z : ℕ → List ℕ | U < X Z} := by
    intro Z hZ
    by_cases hnil : Z D = []
    · right
      have hle_int := bpTotalSum_le_of_empty Z hnil
      have hle_real : (bpTotalSum Z : ℝ) ≤ X Z := by
        dsimp only [X]
        exact_mod_cast hle_int
      exact lt_of_lt_of_le hZ hle_real
    · exact Or.inl hnil
  have hupper : μ.real {Z : ℕ → List ℕ | U < (bpTotalSum Z : ℝ)} ≤
      μ.real {Z : ℕ → List ℕ | Z D ≠ []} + μ.real {Z : ℕ → List ℕ | U < X Z} :=
    (measureReal_mono hsubset).trans (measureReal_union_le _ _)
  calc μ.real {Z : ℕ → List ℕ | U < (bpTotalSum Z : ℝ)}
      ≤ μ.real {Z : ℕ → List ℕ | Z D ≠ []} + μ.real {Z : ℕ → List ℕ | U < X Z} := hupper
    _ ≤ Csurv * t ^ Y₀ * (L / (D : ℝ)) +
          (2 * Cwt * t ^ Y₀ / cLow) * (L / (D : ℝ)) := add_le_add hsurv_tail hmarkov_tail
    _ = Ctail * (Real.log (D : ℝ) / (D : ℝ)) := by
        dsimp only [Ctail]
        ring


set_option maxHeartbeats 1000000 in
/-- **Uniform small-`θ` decay of `φ_y(θ) = E_y[e^{i θ Ṽ}]`.** Under the hypotheses of
Question 1.5 (finite second leaf moment, critical bias), for every fixed type cutoff
`Y₀` there exist `θ₀, c₅ > 0` such that for all `1 ≤ y ≤ Y₀` and `0 < θ ≤ θ₀`,
`1 - ‖E_y[e^{i θ Ṽ}]‖² ≥ c₅ √θ / (-log θ)^12`. -/
theorem bpTotalSum_charFun_small_theta_decay {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht_lt : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρpos ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (ht_gt1 : 1 < t)
    (hαt : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t)
    (Y₀ : ℕ) :
    ∃ θ₀ c₅ : ℝ, 0 < θ₀ ∧ 0 < c₅ ∧
      ∀ y : ℕ, 1 ≤ y → y ≤ Y₀ →
        ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
          1 - ‖MeasureTheory.charFun
              ((bpTrajectory ρ hρpos ν y).map (fun Z => (bpTotalSum Z : ℝ))) θ‖ ^ 2 ≥
            c₅ * Real.sqrt θ / (-Real.log θ) ^ 12 := by
  obtain ⟨cLow, c4, hcLow, hc4, hWinEv⟩ :=
    eventually_bpTotalSum_window_ge_uniform (ρ := ρ) (t := t) (C := C) (c := c)
      ν hm hρ hρpos ht_lt ht ht2 hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha
      hC0 hc hclog hC hfin hν_summ hρν hm_pos hcrit ht_gt1 hαt Y₀
  obtain ⟨Nw, hWinN⟩ := Filter.eventually_atTop.mp hWinEv
  obtain ⟨Ctail, hCtailpos, hTailEv⟩ := eventually_bpTotalSum_tail_small (ρ := ρ) hρpos ν
    hν_summ hm_pos hcrit ht_gt1 ht2 hαt Y₀ hcLow
  -- `log D / D → 0`
  have hdiv0 : Tendsto (fun D : ℕ => Real.log (D : ℝ) / (D : ℝ)) atTop (nhds 0) := by
    have hcont : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
    exact hcont.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hratio_ev : ∀ᶠ D : ℕ in atTop,
      Ctail * (Real.log (D : ℝ) / (D : ℝ)) ≤ 1 / 2 := by
    have hsmall := hdiv0.eventually
      (eventually_le_nhds (show (0 : ℝ) < 1 / (2 * Ctail) by positivity))
    filter_upwards [hsmall] with D hD
    calc Ctail * (Real.log (D : ℝ) / (D : ℝ))
        ≤ Ctail * (1 / (2 * Ctail)) :=
          mul_le_mul_of_nonneg_left hD hCtailpos.le
      _ = 1 / 2 := by field_simp [hCtailpos.ne']
  have hTailSmallEv : ∀ᶠ D : ℕ in atTop, ∀ y : ℕ, 1 ≤ y → y ≤ Y₀ →
      (bpTrajectory ρ hρpos ν y).real
          {Z : ℕ → List ℕ |
            cLow * ((D : ℝ) ^ 2 / Real.log (D : ℝ)) / 2 < (bpTotalSum Z : ℝ)} ≤ 1 / 2 := by
    filter_upwards [hTailEv, hratio_ev] with D hD hratio
    intro y hy1 hyY
    exact (hD y hy1 hyY).trans hratio
  obtain ⟨Nt, hTailSmallN⟩ := Filter.eventually_atTop.mp hTailSmallEv
  let N : ℕ := max Nw Nt
  refine ⟨smallTheta N, cLow ^ 2 * c4 / 512, Real.exp_pos _, by positivity, ?_⟩
  intro y hy1 hyY θ hθpos hθle
  have hWinN' : ∀ D : ℕ, N ≤ D →
      c4 / ((D : ℝ) * Real.log (D : ℝ)) ≤
        (bpTrajectory ρ hρpos ν y).real
          {Z : ℕ → List ℕ |
            cLow * ((D : ℝ) ^ 2 / Real.log (D : ℝ)) ≤ (bpTotalSum Z : ℝ) ∧
              (bpTotalSum Z : ℝ) ≤ (D : ℝ) ^ 2 * (Real.log (D : ℝ)) ^ 5} := by
    intro D hD
    exact hWinN D (le_trans (le_max_left Nw Nt) hD) y hy1 hyY
  have hTailN' : ∀ D : ℕ, N ≤ D →
      (bpTrajectory ρ hρpos ν y).real
          {Z : ℕ → List ℕ |
            cLow * ((D : ℝ) ^ 2 / Real.log (D : ℝ)) / 2 < (bpTotalSum Z : ℝ)} ≤ 1 / 2 := by
    intro D hD
    exact hTailSmallN D (le_trans (le_max_right Nw Nt) hD) y hy1 hyY
  have hX_nonneg : ∀ Z : ℕ → List ℕ, 0 ≤ (bpTotalSum Z : ℝ) := by
    intro Z
    exact_mod_cast bpTotalSum_nonneg Z
  have hres := small_theta_charFun_decay_of_window (μ := bpTrajectory ρ hρpos ν y)
    (X := bpTotalSum) measurable_bpTotalSum hX_nonneg hcLow hc4 N hWinN' hTailN'
  exact hres.2 θ hθpos hθle

end EJP.P25_EJP1460
