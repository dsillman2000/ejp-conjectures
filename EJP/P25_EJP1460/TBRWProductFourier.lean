module

public import EJP.P25_EJP1460.TBRWCharFunDecay
public import EJP.P25_EJP1460.TBRWAperiodicity
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter Topology Complex
open scoped BigOperators ENNReal

/-!
# Product Fourier integral bound (Step 5C, Question 1.5)

Combines the uniform small-`θ` decay and the aperiodicity bound on `[θ₀, π]`
for the subtree local-time characteristic functions into a single-cutoff product
integral bound `O((log M)^26 / M²)`.

Main results:
- `product_charFun_integral_bound`: an abstract product Fourier integral bound
  assuming small-`θ` decay `1 - φ_y(θ)² ≥ c₅ √θ / (-log θ)^12` on `(0, θ₀]`
  and aperiodicity `φ_y(θ) ≤ 1 - c₆` on `[θ₀, π]`;
- `bpTotalSum_product_charFun_integral_bound`: the specialization to
  `φ_y(θ) = ‖E_y[e^{i θ Ṽ}]‖`.
-/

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

set_option maxHeartbeats 2000000 in
/-- Specialization of `product_charFun_integral_bound` to the subtree local time
`Ṽ = bpTotalSum`. -/
theorem bpTotalSum_product_charFun_integral_bound {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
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
    (hν0 : ν 0 < 1)
    (Y₀ : ℕ) (hY₀ : 1 ≤ Y₀) :
    ∃ (Cint : ℝ) (M0 : ℕ), 0 < Cint ∧ 1 ≤ M0 ∧
      ∀ M : ℕ, M0 ≤ M → ∀ y : Fin M → ℕ,
        (∀ j, 1 ≤ y j) → (∀ j, y j ≤ Y₀) →
          (1 / (2 * Real.pi)) *
            ∫ θ in (-Real.pi)..Real.pi,
              ∏ j : Fin M,
                ‖MeasureTheory.charFun
                  ((bpTrajectory ρ hρpos ν (y j)).map
                    (fun Z => (bpTotalSum Z : ℝ))) θ‖
            ≤ Cint * (Real.log (M : ℝ)) ^ 26 / (M : ℝ) ^ 2 := by
  classical
  obtain ⟨θ₀, c₅, hθ₀pos, hc₅pos, hsmall⟩ :=
    bpTotalSum_charFun_small_theta_decay (ρ := ρ) ν hm hρ hρpos ht_lt ht ht2 hκ hk1
      hmean hsecond hmean_top hsecond_top hconst ha hC0 hc hclog hC hfin hν_summ hρν
      hm_pos hcrit ht_gt1 hαt Y₀
  let θ₀' : ℝ := min θ₀ (Real.exp (-1))
  have hθ₀'pos : 0 < θ₀' := lt_min hθ₀pos (Real.exp_pos _)
  have hθ₀'leθ₀ : θ₀' ≤ θ₀ := min_le_left _ _
  have hθ₀'leexp : θ₀' ≤ Real.exp (-1) := min_le_right _ _
  have hθ₀'lepi : θ₀' ≤ Real.pi := hθ₀'leexp.trans (by
    have h := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ 0 by norm_num)
    have hpi := Real.pi_gt_three
    have hexp1 : Real.exp (-1) ≤ 1 := by simp
    linarith)
  obtain ⟨c₆, hc₆pos, haper⟩ :=
    bpTotalSum_aperiodicity_bound ρ hρpos ν hν0 Y₀ hY₀ hθ₀'pos hθ₀'lepi
  refine product_charFun_integral_bound (Y₀ := Y₀)
    (fun y θ => ‖MeasureTheory.charFun
      ((bpTrajectory ρ hρpos ν y).map (fun Z => (bpTotalSum Z : ℝ))) θ‖)
    ?hmeas ?hnonneg ?heven ?hle1 hθ₀'pos hθ₀'leexp hc₅pos hc₆pos ?hsmall' ?haper'
  · intro y
    exact (MeasureTheory.measurable_charFun (μ :=
      (bpTrajectory ρ hρpos ν y).map (fun Z => (bpTotalSum Z : ℝ)))).norm
  · intro y θ
    exact norm_nonneg _
  · intro y θ
    rw [MeasureTheory.charFun_neg, Complex.norm_conj]
  · intro y θ
    exact MeasureTheory.norm_charFun_le_one θ
  · intro y hy1 hyY θ hθpos hθle
    have h := hsmall y hy1 hyY θ hθpos (hθle.trans hθ₀'leθ₀)
    simpa [norm_pow, sq_abs] using h
  · intro y hy1 hyY θ hθa hθpi
    have hθpos : 0 ≤ θ := le_trans hθ₀'pos.le hθa
    have hθa_abs : θ₀' ≤ |θ| := by rwa [abs_of_nonneg hθpos]
    have hθpi_abs : |θ| ≤ Real.pi := by rwa [abs_of_nonneg hθpos]
    exact haper y hy1 hyY θ hθa_abs hθpi_abs

end EJP.P25_EJP1460
