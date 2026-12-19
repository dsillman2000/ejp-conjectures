module

public import EJP.P25_EJP1460.TBRWVolumeTransfer
public import EJP.Lib.Probability.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public section

namespace EJP.P25_EJP1460

open EJP.Lib.Probability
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
