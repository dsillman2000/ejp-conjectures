module

public import EJP.P25_EJP1460.TBRWCharFunDecay
public import EJP.P25_EJP1460.TBRWAperiodicity
public import EJP.Lib.Probability.Fourier
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

public section

namespace EJP.P25_EJP1460

open EJP.Lib.Probability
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
