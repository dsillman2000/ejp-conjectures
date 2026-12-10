module

public import EJP.P25_EJP1465.EpochDriftMass

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace EJP.P25_EJP1465

/-!
# Final L7 epoch drift bound

Packages `mass_sum_epochDrift_gt_le` into the paper's shape
`O((γ + γ_t + 1/N) Δp/p + sqrt(Δp log N / (p^2 N)))` with explicit constants
and tail probability `4 N^(-15)`.
-/

/-- The epoch edge-density drop `Δp = L (1−q) / C(N,2)`. -/
@[expose] noncomputable def epochDensityDrop (N L : ℕ) (q : ℝ) : ℝ :=
  (L : ℝ) * (1 - q) / (Nat.choose N 2 : ℝ)

/-- Deterministic constant in the L7 epoch drift bound. -/
@[expose] noncomputable def epochDriftDetConst (ε η : ℝ) : ℝ :=
  4 + 16 / (η * (1 - η)) + 16 / (ε * η * (1 - η))

/-- Noise constant in the L7 epoch drift bound. -/
@[expose] noncomputable def epochDriftNoiseConst (q ε η : ℝ) : ℝ :=
  8000 * (1 / q + 1 / (ε * η * (1 - η)))

private lemma two_mul_choose_two_real {N : ℕ} (hN : 2 ≤ N) :
    2 * (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
  have hnat : 2 * Nat.choose N 2 = N * (N - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
  have hcast : ((2 * Nat.choose N 2 : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast [Nat.cast_sub (show 1 ≤ N by omega)] at hcast
  exact hcast

private lemma exp_tail_le_zpow {Nf V J t : ℝ}
    (hNf : 1 < Nf) (hV : 0 < V) (hJ : 0 ≤ J) (ht : 0 < t)
    (htsq : t ^ 2 = 64 * V * Real.log Nf)
    (hJV : J * t / 3 ≤ V) :
    2 * Nf * Real.exp (-(t ^ 2) / (2 * (V + J * t / 3))) ≤ 2 * Nf ^ (-15 : ℤ) := by
  have hNf0 : 0 < Nf := by linarith
  have hlog : 0 < Real.log Nf := Real.log_pos hNf
  have hden_pos : 0 < 2 * (V + J * t / 3) := by positivity
  have hden_le : 2 * (V + J * t / 3) ≤ 4 * V := by linarith
  have hfrac : 16 * Real.log Nf ≤ t ^ 2 / (2 * (V + J * t / 3)) := by
    rw [le_div_iff₀ hden_pos, htsq]
    nlinarith
  have hexp_arg : -(t ^ 2) / (2 * (V + J * t / 3)) ≤ -(16 * Real.log Nf) := by
    rw [neg_div]
    linarith
  have hexp_le : Real.exp (-(t ^ 2) / (2 * (V + J * t / 3))) ≤ Real.exp (-(16 * Real.log Nf)) :=
    Real.exp_le_exp.mpr hexp_arg
  have hexp_eq : Real.exp (-(16 * Real.log Nf)) = Nf ^ (-16 : ℤ) := by
    rw [Real.exp_neg, show (16 : ℝ) * Real.log Nf = ((16 : ℕ) : ℝ) * Real.log Nf by norm_num,
      Real.exp_nat_mul, Real.exp_log hNf0]
    rw [show (-16 : ℤ) = -((16 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  rw [hexp_eq] at hexp_le
  have hmul : Nf * Nf ^ (-16 : ℤ) = Nf ^ (-15 : ℤ) := by
    rw [← zpow_one_add₀ (ne_of_gt hNf0)]
    norm_num
  calc
    2 * Nf * Real.exp (-(t ^ 2) / (2 * (V + J * t / 3)))
        ≤ 2 * Nf * Nf ^ (-16 : ℤ) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = 2 * (Nf * Nf ^ (-16 : ℤ)) := by ring
    _ = 2 * Nf ^ (-15 : ℤ) := by rw [hmul]

private lemma det_sum_le {Nf Lf Δ q γ γt ε η : ℝ}
    (hNf1 : 1 < Nf) (_hLf : 0 ≤ Lf) (hΔ : 0 ≤ Δ)
    (_h1mq : 0 ≤ 1 - q) (hε0 : 0 < ε) (hη0 : 0 < η) (h1mη : 0 < 1 - η)
    (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt)
    (hLf1mq_divN : Lf * (1 - q) / Nf ≤ Nf * Δ / 2) :
    16 * (1 - q) * Lf * (γ + γt + 1 / Nf) / (Nf * η * (1 - η))
      + 16 * (1 - q) * Lf * (1 + γt) / (Nf ^ 2 * η * (1 - η))
      + 16 * (1 - q) * (1 + γt) * Lf / (ε * η * (1 - η) * Nf ^ 2)
      + 8 * (1 - q) * Lf / Nf ^ 2
      + 16 * (1 - q) * (γ + 1 / Nf) * Lf / (ε * η * (1 - η) * Nf)
    ≤ epochDriftDetConst ε η * Nf * Δ * (γ + γt + 1 / Nf) := by
  have hNf0 : 0 < Nf := by linarith
  set S : ℝ := γ + γt + 1 / Nf
  have h1gt_divN : (1 + γt) / Nf ≤ S := by
    dsimp [S]
    have hγt_div : γt / Nf ≤ γt := div_le_self hγt0 (by linarith)
    have h1 : (1 + γt) / Nf = 1 / Nf + γt / Nf := by ring
    linarith
  have hdet1 :
      16 * (1 - q) * Lf * S / (Nf * η * (1 - η)) ≤ (8 / (η * (1 - η))) * Nf * Δ * S := by
    calc
      16 * (1 - q) * Lf * S / (Nf * η * (1 - η))
          = (16 * S / (η * (1 - η))) * (Lf * (1 - q) / Nf) := by
            field_simp [ne_of_gt hNf0, ne_of_gt hη0, ne_of_gt h1mη]
      _ ≤ (16 * S / (η * (1 - η))) * (Nf * Δ / 2) :=
            mul_le_mul_of_nonneg_left hLf1mq_divN (by positivity)
      _ = (8 / (η * (1 - η))) * Nf * Δ * S := by ring
  have hdet2 :
      16 * (1 - q) * Lf * (1 + γt) / (Nf ^ 2 * η * (1 - η)) ≤
        (8 / (η * (1 - η))) * Nf * Δ * S := by
    calc
      16 * (1 - q) * Lf * (1 + γt) / (Nf ^ 2 * η * (1 - η))
          = (16 / (η * (1 - η))) * (Lf * (1 - q) / Nf) * ((1 + γt) / Nf) := by
            field_simp [ne_of_gt hNf0, ne_of_gt hη0, ne_of_gt h1mη]
      _ ≤ (16 / (η * (1 - η))) * (Nf * Δ / 2) * S := by gcongr
      _ = (8 / (η * (1 - η))) * Nf * Δ * S := by ring
  have hdet3 :
      16 * (1 - q) * (1 + γt) * Lf / (ε * η * (1 - η) * Nf ^ 2) ≤
        (8 / (ε * η * (1 - η))) * Nf * Δ * S := by
    calc
      16 * (1 - q) * (1 + γt) * Lf / (ε * η * (1 - η) * Nf ^ 2)
          = (16 / (ε * η * (1 - η))) * (Lf * (1 - q) / Nf) * ((1 + γt) / Nf) := by
            field_simp [ne_of_gt hNf0, ne_of_gt hε0, ne_of_gt hη0, ne_of_gt h1mη]
      _ ≤ (16 / (ε * η * (1 - η))) * (Nf * Δ / 2) * S := by gcongr
      _ = (8 / (ε * η * (1 - η))) * Nf * Δ * S := by ring
  have hdet4 : 8 * (1 - q) * Lf / Nf ^ 2 ≤ 4 * Nf * Δ * S := by
    have h1N : 1 / Nf ≤ S := by dsimp [S]; linarith
    calc
      8 * (1 - q) * Lf / Nf ^ 2
          = 8 * (Lf * (1 - q) / Nf) * (1 / Nf) := by field_simp [ne_of_gt hNf0]
      _ ≤ 8 * (Nf * Δ / 2) * S := by gcongr
      _ = 4 * Nf * Δ * S := by ring
  have hdet5 :
      16 * (1 - q) * (γ + 1 / Nf) * Lf / (ε * η * (1 - η) * Nf) ≤
        (8 / (ε * η * (1 - η))) * Nf * Δ * S := by
    have hγN : γ + 1 / Nf ≤ S := by dsimp [S]; linarith
    calc
      16 * (1 - q) * (γ + 1 / Nf) * Lf / (ε * η * (1 - η) * Nf)
          = (16 / (ε * η * (1 - η))) * (Lf * (1 - q) / Nf) * (γ + 1 / Nf) := by
            field_simp [ne_of_gt hNf0, ne_of_gt hε0, ne_of_gt hη0, ne_of_gt h1mη]
      _ ≤ (16 / (ε * η * (1 - η))) * (Nf * Δ / 2) * S := by gcongr
      _ = (8 / (ε * η * (1 - η))) * Nf * Δ * S := by ring
  have hcomb :
      (8 / (η * (1 - η))) * Nf * Δ * S
      + (8 / (η * (1 - η))) * Nf * Δ * S
      + (8 / (ε * η * (1 - η))) * Nf * Δ * S
      + 4 * Nf * Δ * S
      + (8 / (ε * η * (1 - η))) * Nf * Δ * S
      = epochDriftDetConst ε η * Nf * Δ * S := by
    unfold epochDriftDetConst
    ring
  linarith

private lemma noise_sum_le {N L : ℕ} {q ε η : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (h1mη : 0 < 1 - η)
    (hLlog : 64 * Real.log (N : ℝ) ≤ (L : ℝ))
    (hbd : 12 * (1 - q) / q ≤
      Real.sqrt ((N : ℝ) * epochDensityDrop N L q * Real.log (N : ℝ)))
    (hLf1mq_divN : (L : ℝ) * (1 - q) / (N : ℝ) ≤ (N : ℝ) * epochDensityDrop N L q / 2) :
    12 * (1 - q) / q
      + 8 * Real.sqrt (phiVarBudget N L q * Real.log (N : ℝ))
      + 2 * (8 * Real.sqrt (muPhiVarBudget N L q ε η * Real.log (N : ℝ)))
    ≤ epochDriftNoiseConst q ε η *
        Real.sqrt ((N : ℝ) * epochDensityDrop N L q * Real.log (N : ℝ)) := by
  have hNf2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set Nf : ℝ := (N : ℝ)
  set Lf : ℝ := (L : ℝ)
  set logn : ℝ := Real.log Nf
  set Δ : ℝ := epochDensityDrop N L q
  have hNf0 : 0 < Nf := by linarith
  have hlog : 0 < logn := Real.log_pos (by linarith)
  have hLf : 0 < Lf := by linarith
  have h1mq : 0 ≤ 1 - q := by linarith
  have hchoose_pos : 0 < (Nat.choose N 2 : ℝ) := by
    have := two_mul_choose_two_real hN
    nlinarith
  have hΔ : 0 ≤ Δ := by
    dsimp [Δ, epochDensityDrop]
    positivity
  have hVφ_le : phiVarBudget N L q ≤ 2048 / q ^ 2 * (Nf * Δ) := by
    have hVφ_eq : phiVarBudget N L q = (4096 / q ^ 2) * (1 - q) * (Lf * (1 - q) / Nf) := by
      unfold phiVarBudget
      field_simp [ne_of_gt hq, ne_of_gt hNf0]
      ring
    rw [hVφ_eq]
    calc
      (4096 / q ^ 2) * (1 - q) * (Lf * (1 - q) / Nf)
          ≤ (4096 / q ^ 2) * 1 * (Nf * Δ / 2) := by gcongr; linarith
      _ = 2048 / q ^ 2 * (Nf * Δ) := by ring
  have htφ_le :
      8 * Real.sqrt (phiVarBudget N L q * logn) ≤ (512 / q) * Real.sqrt (Nf * Δ * logn) := by
    have hVφ_nn : 0 ≤ phiVarBudget N L q := by unfold phiVarBudget; positivity
    have hsq :
        (8 * Real.sqrt (phiVarBudget N L q * logn)) ^ 2 ≤
          ((512 / q) * Real.sqrt (Nf * Δ * logn)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : 8 ^ 2 * (phiVarBudget N L q * logn) ≤
          8 ^ 2 * (2048 / q ^ 2 * (Nf * Δ) * logn) := by gcongr
      have hdiff : (512 / q) ^ 2 * (Nf * Δ * logn) -
          8 ^ 2 * (2048 / q ^ 2 * (Nf * Δ) * logn) =
          131072 / q ^ 2 * (Nf * Δ * logn) := by ring
      have hnn : 0 ≤ 131072 / q ^ 2 * (Nf * Δ * logn) := by positivity
      linarith
    nlinarith [show 0 ≤ 8 * Real.sqrt (phiVarBudget N L q * logn) by positivity,
      show 0 ≤ (512 / q) * Real.sqrt (Nf * Δ * logn) by positivity]
  have hmuC_div_q : muPhiJumpConst q ε η / q ≤ 256 * (1 / q + 1 / (ε * η * (1 - η))) := by
    unfold muPhiJumpConst
    have heq : 64 * (1 + 4 * q / (ε * η * (1 - η))) / q =
        64 * (1 / q) + 256 * (1 / (ε * η * (1 - η))) := by
      field_simp [ne_of_gt hq, ne_of_gt hε0, ne_of_gt hη0, ne_of_gt h1mη]
      ring
    rw [heq]
    have hqinv : 0 ≤ 1 / q := by positivity
    linarith
  have hVμ_le : muPhiVarBudget N L q ε η ≤ 2 * (Nf * Δ) * (muPhiJumpConst q ε η / q) ^ 2 := by
    have hVμ_eq : muPhiVarBudget N L q ε η =
        4 * (1 - q) * (Lf * (1 - q) / Nf) * (muPhiJumpConst q ε η / q) ^ 2 := by
      unfold muPhiVarBudget
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hNf0)]
      field_simp [ne_of_gt hq, ne_of_gt hNf0]
      ring
    rw [hVμ_eq]
    calc
      4 * (1 - q) * (Lf * (1 - q) / Nf) * (muPhiJumpConst q ε η / q) ^ 2
          ≤ 4 * 1 * (Nf * Δ / 2) * (muPhiJumpConst q ε η / q) ^ 2 := by gcongr; linarith
      _ = 2 * (Nf * Δ) * (muPhiJumpConst q ε η / q) ^ 2 := by ring
  have htμ_le :
      2 * (8 * Real.sqrt (muPhiVarBudget N L q ε η * logn)) ≤
        6000 * (1 / q + 1 / (ε * η * (1 - η))) * Real.sqrt (Nf * Δ * logn) := by
    set R : ℝ := 1 / q + 1 / (ε * η * (1 - η))
    have hR : 0 ≤ R := by positivity
    have hmuC_nn : 0 ≤ muPhiJumpConst q ε η := by unfold muPhiJumpConst; positivity
    have hVμ_nn : 0 ≤ muPhiVarBudget N L q ε η := by unfold muPhiVarBudget; positivity
    have hsq :
        (2 * (8 * Real.sqrt (muPhiVarBudget N L q ε η * logn))) ^ 2 ≤
          (6000 * R * Real.sqrt (Nf * Δ * logn)) ^ 2 := by
      rw [show 2 * (8 * Real.sqrt (muPhiVarBudget N L q ε η * logn)) =
            16 * Real.sqrt (muPhiVarBudget N L q ε η * logn) by ring,
        mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : 16 ^ 2 * (muPhiVarBudget N L q ε η * logn) ≤
          16 ^ 2 * (2 * (Nf * Δ) * (muPhiJumpConst q ε η / q) ^ 2 * logn) := by gcongr
      have h2 : (muPhiJumpConst q ε η / q) ^ 2 ≤ (256 * R) ^ 2 := by
        nlinarith [hmuC_div_q, show 0 ≤ muPhiJumpConst q ε η / q by positivity]
      have h3 : 16 ^ 2 * (2 * (Nf * Δ) * (muPhiJumpConst q ε η / q) ^ 2 * logn) ≤
          16 ^ 2 * (2 * (Nf * Δ) * (256 * R) ^ 2 * logn) := by gcongr
      have hdiff : (6000 * R) ^ 2 * (Nf * Δ * logn) -
          16 ^ 2 * (2 * (Nf * Δ) * (256 * R) ^ 2 * logn) =
          2445568 * R ^ 2 * (Nf * Δ * logn) := by ring
      have hnn : 0 ≤ 2445568 * R ^ 2 * (Nf * Δ * logn) := by positivity
      linarith
    nlinarith [show 0 ≤ 2 * (8 * Real.sqrt (muPhiVarBudget N L q ε η * logn)) by positivity,
      show 0 ≤ 6000 * R * Real.sqrt (Nf * Δ * logn) by positivity]
  have h1q : (1 : ℝ) ≤ 1 / q := (one_le_div hq).mpr hq1
  have hbd' : 12 * (1 - q) / q ≤ (1 / q) * Real.sqrt (Nf * Δ * logn) :=
    hbd.trans (by nlinarith [Real.sqrt_nonneg (Nf * Δ * logn)])
  have hcoef :
      1 / q + 512 / q + 6000 * (1 / q + 1 / (ε * η * (1 - η))) ≤
        epochDriftNoiseConst q ε η := by
    unfold epochDriftNoiseConst
    have hqinv : 0 ≤ 1 / q := by positivity
    have heinv : 0 ≤ 1 / (ε * η * (1 - η)) := by positivity
    have h512 : 512 / q = 512 * (1 / q) := by ring
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (Nf * Δ * logn) := Real.sqrt_nonneg _
  nlinarith

private lemma phi_jump_mul_t_le {N L : ℕ} {q : ℝ}
    (hq : 0 < q) (hq1lt : q < 1) (hN : 2 ≤ N)
    (hLlog : 64 * Real.log (N : ℝ) ≤ (L : ℝ)) :
    phiJumpBudget N q * (8 * Real.sqrt (phiVarBudget N L q * Real.log (N : ℝ))) / 3 ≤
      phiVarBudget N L q := by
  have hNf2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set Nf : ℝ := (N : ℝ)
  set Lf : ℝ := (L : ℝ)
  set logn : ℝ := Real.log Nf
  have hNf0 : 0 < Nf := by linarith
  have h1mq : 0 < 1 - q := by linarith
  have hlog : 0 < logn := Real.log_pos (by linarith)
  have hLf : 0 < Lf := by linarith
  have hVφ : 0 < phiVarBudget N L q := by unfold phiVarBudget; positivity
  have hJφ : 0 ≤ phiJumpBudget N q := by unfold phiJumpBudget; positivity
  set tφ : ℝ := 8 * Real.sqrt (phiVarBudget N L q * logn)
  have htφ_sq : tφ ^ 2 = 64 * phiVarBudget N L q * logn := by
    dsimp [tφ]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hsq : (phiJumpBudget N q * tφ / 3) ^ 2 ≤ (phiVarBudget N L q) ^ 2 := by
    rw [div_pow, mul_pow, htφ_sq, div_le_iff₀ (by norm_num : (0 : ℝ) < 3 ^ 2)]
    have hsqrtN : 1 ≤ Real.sqrt Nf := by rw [Real.one_le_sqrt]; linarith
    have hJφ_sq : (phiJumpBudget N q) ^ 2 ≤ ((1 - q) / (2 * q * Nf)) ^ 2 * (4096 * Nf) := by
      unfold phiJumpBudget
      rw [mul_pow]
      have h2 : (32 * Real.sqrt Nf + 32) ^ 2 ≤ (64 * Real.sqrt Nf) ^ 2 := by
        nlinarith [Real.sqrt_nonneg Nf]
      have h3 : (64 * Real.sqrt Nf) ^ 2 = 4096 * Nf := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hNf0)]; norm_num
      rw [h3] at h2
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have hJφ_Vφ : 64 * (phiJumpBudget N q) ^ 2 * logn ≤ 9 * phiVarBudget N L q := by
      have h1 : 64 * (phiJumpBudget N q) ^ 2 * logn ≤
          64 * (((1 - q) / (2 * q * Nf)) ^ 2 * (4096 * Nf)) * logn := by gcongr
      have h2 : 64 * (((1 - q) / (2 * q * Nf)) ^ 2 * (4096 * Nf)) * logn =
          (16 * logn) * (((1 - q) / (2 * q * Nf)) ^ 2 * (16384 * Nf)) := by ring
      have h3 : 9 * phiVarBudget N L q =
          (9 * Lf) * (((1 - q) / (2 * q * Nf)) ^ 2 * (16384 * Nf)) := by
        unfold phiVarBudget; ring
      have h4 : 16 * logn ≤ 9 * Lf := by linarith
      have h5 : 0 ≤ ((1 - q) / (2 * q * Nf)) ^ 2 * (16384 * Nf) := by positivity
      nlinarith
    nlinarith
  nlinarith [show 0 ≤ phiJumpBudget N q * tφ / 3 by positivity]

private lemma muPhi_jump_mul_t_le {N L : ℕ} {q ε η : ℝ}
    (hq : 0 < q) (hq1lt : q < 1) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hLlog : 64 * Real.log (N : ℝ) ≤ (L : ℝ)) :
    muPhiJumpBudget N q ε η * (8 * Real.sqrt (muPhiVarBudget N L q ε η * Real.log (N : ℝ))) / 3 ≤
      muPhiVarBudget N L q ε η := by
  have hNf2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set Nf : ℝ := (N : ℝ)
  set Lf : ℝ := (L : ℝ)
  set logn : ℝ := Real.log Nf
  have hNf0 : 0 < Nf := by linarith
  have h1mq : 0 < 1 - q := by linarith
  have h1mη : 0 < 1 - η := by linarith
  have hlog : 0 < logn := Real.log_pos (by linarith)
  have hLf : 0 < Lf := by linarith
  have hmuC : 0 < muPhiJumpConst q ε η := by unfold muPhiJumpConst; positivity
  have hVμ : 0 < muPhiVarBudget N L q ε η := by unfold muPhiVarBudget; positivity
  have hJμ : 0 ≤ muPhiJumpBudget N q ε η := by unfold muPhiJumpBudget; positivity
  set tμ : ℝ := 8 * Real.sqrt (muPhiVarBudget N L q ε η * logn)
  have htμ_sq : tμ ^ 2 = 64 * muPhiVarBudget N L q ε η * logn := by
    dsimp [tμ]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hsq : (muPhiJumpBudget N q ε η * tμ / 3) ^ 2 ≤ (muPhiVarBudget N L q ε η) ^ 2 := by
    rw [div_pow, mul_pow, htμ_sq, div_le_iff₀ (by norm_num : (0 : ℝ) < 3 ^ 2)]
    have hVμ_Jμ : muPhiVarBudget N L q ε η = Lf * (muPhiJumpBudget N q ε η) ^ 2 := by
      unfold muPhiVarBudget muPhiJumpBudget; rfl
    have h1 : 64 * (muPhiJumpBudget N q ε η) ^ 2 * logn ≤ 9 * muPhiVarBudget N L q ε η := by
      rw [hVμ_Jμ]
      have h2 : 64 * logn ≤ 9 * Lf := by linarith
      nlinarith [sq_nonneg (muPhiJumpBudget N q ε η)]
    nlinarith
  nlinarith [show 0 ≤ muPhiJumpBudget N q ε η * tμ / 3 by positivity]

/-- **Final L7 epoch drift bound** in the paper's `Δp/p` and `√(Δp log N / (p² N))` shape. -/
theorem mass_epochDrift_le_deltaP {N L : ℕ} {q γ γt ε η p : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hq1lt : q < 1)
    (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ)) (hγt0 : 0 ≤ γt)
    (s0 : State N) (hp : 0 < p)
    (hLlog : 64 * Real.log (N : ℝ) ≤ (L : ℝ))
    (hbd : 12 * (1 - q) / q ≤
      Real.sqrt ((N : ℝ) * epochDensityDrop N L q * Real.log (N : ℝ))) :
    EJP.Lib.Probability.massOf
      (EJP.Lib.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        p * (N : ℝ) *
          (epochDriftDetConst ε η * (γ + γt + 1 / (N : ℝ)) *
              (epochDensityDrop N L q / p) +
            epochDriftNoiseConst q ε η *
              Real.sqrt (epochDensityDrop N L q * Real.log (N : ℝ) / (p ^ 2 * (N : ℝ))))
        < ‖∑ n : Fin L,
            if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
            else epochDrift q (ω n.castSucc)‖}
      ≤ 4 * (N : ℝ) ^ (-15 : ℤ) := by
  have hNf2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set Nf : ℝ := (N : ℝ)
  set Lf : ℝ := (L : ℝ)
  set logn : ℝ := Real.log Nf
  set Δ : ℝ := epochDensityDrop N L q
  have hNf1 : (1 : ℝ) < Nf := by linarith
  have hNf0 : 0 < Nf := by linarith
  have h1mq : 0 < 1 - q := by linarith
  have h1mη : 0 < 1 - η := by linarith
  have hlog : 0 < logn := Real.log_pos hNf1
  have hLf : 0 < Lf := by linarith
  have hchoose_eq : 2 * (Nat.choose N 2 : ℝ) = Nf * (Nf - 1) := two_mul_choose_two_real hN
  have hchoose_pos : 0 < (Nat.choose N 2 : ℝ) := by nlinarith
  have hΔ : 0 < Δ := by unfold Δ epochDensityDrop; positivity
  have hLf1mq_divN : Lf * (1 - q) / Nf ≤ Nf * Δ / 2 := by
    have hLf1mq_eq : Lf * (1 - q) = Δ * (Nat.choose N 2 : ℝ) := by
      dsimp [Lf, Δ, epochDensityDrop]
      field_simp [ne_of_gt hchoose_pos]
    rw [div_le_iff₀ hNf0]
    nlinarith
  -- Step 2: Thresholds
  set tφ : ℝ := 8 * Real.sqrt (phiVarBudget N L q * logn)
  set tμ : ℝ := 8 * Real.sqrt (muPhiVarBudget N L q ε η * logn)
  have hVφ : 0 < phiVarBudget N L q := by unfold phiVarBudget; positivity
  have hmuC : 0 < muPhiJumpConst q ε η := by unfold muPhiJumpConst; positivity
  have hVμ : 0 < muPhiVarBudget N L q ε η := by unfold muPhiVarBudget; positivity
  have hJφ : 0 ≤ phiJumpBudget N q := by unfold phiJumpBudget; positivity
  have hJμ : 0 ≤ muPhiJumpBudget N q ε η := by unfold muPhiJumpBudget; positivity
  have htφ : 0 < tφ := by positivity
  have htμ : 0 < tμ := by positivity
  -- Step 3: Simplify the p-form
  have hsqrt_p : p * Nf * Real.sqrt (Δ * logn / (p ^ 2 * Nf)) = Real.sqrt (Nf * Δ * logn) := by
    nlinarith [show 0 ≤ p * Nf * Real.sqrt (Δ * logn / (p ^ 2 * Nf)) by positivity,
      show 0 ≤ Real.sqrt (Nf * Δ * logn) by positivity,
      Real.sq_sqrt (show 0 ≤ Δ * logn / (p ^ 2 * Nf) by positivity),
      Real.sq_sqrt (show 0 ≤ Nf * Δ * logn by positivity),
      show (p * Nf * Real.sqrt (Δ * logn / (p ^ 2 * Nf))) ^ 2 =
        (p * Nf) ^ 2 * (Real.sqrt (Δ * logn / (p ^ 2 * Nf))) ^ 2 by ring,
      show (p * Nf) ^ 2 * (Δ * logn / (p ^ 2 * Nf)) = Nf * Δ * logn by
        field_simp [ne_of_gt hp, ne_of_gt hNf0]]
  have hp_simp :
      p * Nf *
        (epochDriftDetConst ε η * (γ + γt + 1 / Nf) * (Δ / p) +
          epochDriftNoiseConst q ε η * Real.sqrt (Δ * logn / (p ^ 2 * Nf))) =
      epochDriftDetConst ε η * Nf * Δ * (γ + γt + 1 / Nf) +
        epochDriftNoiseConst q ε η * Real.sqrt (Nf * Δ * logn) := by
    have hdet_p : p * Nf * (epochDriftDetConst ε η * (γ + γt + 1 / Nf) * (Δ / p)) =
        epochDriftDetConst ε η * Nf * Δ * (γ + γt + 1 / Nf) := by
      field_simp [ne_of_gt hp]
    calc
      p * Nf *
          (epochDriftDetConst ε η * (γ + γt + 1 / Nf) * (Δ / p) +
            epochDriftNoiseConst q ε η * Real.sqrt (Δ * logn / (p ^ 2 * Nf)))
          = p * Nf * (epochDriftDetConst ε η * (γ + γt + 1 / Nf) * (Δ / p)) +
            epochDriftNoiseConst q ε η * (p * Nf * Real.sqrt (Δ * logn / (p ^ 2 * Nf))) := by ring
      _ = epochDriftDetConst ε η * Nf * Δ * (γ + γt + 1 / Nf) +
            epochDriftNoiseConst q ε η * Real.sqrt (Nf * Δ * logn) := by rw [hdet_p, hsqrt_p]
  -- Step 4: Deterministic + noise bound
  have hdet := det_sum_le hNf1 (le_of_lt hLf) (le_of_lt hΔ) (le_of_lt h1mq) hε0 hη0 h1mη
    hγ0 hγt0 hLf1mq_divN
  have hnoise := noise_sum_le hq hq1 hN hε0 hη0 h1mη hLlog hbd hLf1mq_divN
  have hE :
      12 * (1 - q) / q + tφ + 2 * tμ
        + 16 * (1 - q) * Lf * (γ + γt + 1 / Nf) / (Nf * η * (1 - η))
        + 16 * (1 - q) * Lf * (1 + γt) / (Nf ^ 2 * η * (1 - η))
        + 16 * (1 - q) * (1 + γt) * Lf / (ε * η * (1 - η) * Nf ^ 2)
        + 8 * (1 - q) * Lf / Nf ^ 2
        + 16 * (1 - q) * (γ + 1 / Nf) * Lf / (ε * η * (1 - η) * Nf)
      ≤ p * Nf *
          (epochDriftDetConst ε η * (γ + γt + 1 / Nf) * (Δ / p) +
            epochDriftNoiseConst q ε η * Real.sqrt (Δ * logn / (p ^ 2 * Nf))) := by
    rw [hp_simp]
    linarith
  -- Step 5: Apply mass_sum_epochDrift_gt_le
  have hmass := mass_sum_epochDrift_gt_le hF hq0 hq1 hq hq1lt hN hε0 hη0 hη1 hγ0 hγ hNbig hγt0
    s0 htφ htμ hE
  -- Step 6: Bound the two exponential tails
  have htφ_sq : tφ ^ 2 = 64 * phiVarBudget N L q * logn := by
    dsimp [tφ]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have htμ_sq : tμ ^ 2 = 64 * muPhiVarBudget N L q ε η * logn := by
    dsimp [tμ]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hJφ_le : phiJumpBudget N q * tφ / 3 ≤ phiVarBudget N L q :=
    phi_jump_mul_t_le hq hq1lt hN hLlog
  have hJμ_le : muPhiJumpBudget N q ε η * tμ / 3 ≤ muPhiVarBudget N L q ε η :=
    muPhi_jump_mul_t_le hq hq1lt hN hε0 hη0 hη1 hLlog
  have htailφ := exp_tail_le_zpow hNf1 hVφ hJφ htφ htφ_sq hJφ_le
  have htailμ := exp_tail_le_zpow hNf1 hVμ hJμ htμ htμ_sq hJμ_le
  -- Step 7: Combine
  calc
    EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
        {ω : Fin (L + 1) → State N |
          p * Nf *
            (epochDriftDetConst ε η * (γ + γt + 1 / Nf) * (Δ / p) +
              epochDriftNoiseConst q ε η * Real.sqrt (Δ * logn / (p ^ 2 * Nf)))
          < ‖∑ n : Fin L,
              if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
              else epochDrift q (ω n.castSucc)‖}
        ≤ 2 * Nf * Real.exp (-(tφ ^ 2) / (2 * (phiVarBudget N L q + phiJumpBudget N q * tφ / 3)))
          + 2 * Nf * Real.exp (-(tμ ^ 2) /
              (2 * (muPhiVarBudget N L q ε η + muPhiJumpBudget N q ε η * tμ / 3))) := hmass
    _ ≤ 2 * Nf ^ (-15 : ℤ) + 2 * Nf ^ (-15 : ℤ) := add_le_add htailφ htailμ
    _ = 4 * Nf ^ (-15 : ℤ) := by ring

end EJP.P25_EJP1465
