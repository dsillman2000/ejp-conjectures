module

public import EJP.P25_EJP1465.EpochScheduleAsymptotics

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 2000000

public section

namespace EJP.P25_EJP1465

/-- `scheduleT` is `O(N^{3/8})`. -/
theorem scheduleT_le_three_eighths {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop,
      scheduleT ε η N ≤ 64 / Real.sqrt (ε * η) * (N : ℝ) ^ (3 / 8 : ℝ) := by
  filter_upwards [eventually_log_le_quarter, Filter.eventually_ge_atTop 1] with N hlog hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hεη : 0 < ε * η := mul_pos hε0 hη0
  have hsqrtN : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
  have hmul : Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [hsqrtN]
    calc (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ)
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hN0.le _)
      _ = (N : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hN0]; norm_num
  have harg : Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η) ≤
      (N : ℝ) ^ (3 / 4 : ℝ) / (ε * η) :=
    div_le_div_of_nonneg_right hmul hεη.le
  have hnum : 0 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hN0.le _
  have hsqrt : Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) ≤
      (N : ℝ) ^ (3 / 8 : ℝ) / Real.sqrt (ε * η) := by
    calc Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))
        ≤ Real.sqrt ((N : ℝ) ^ (3 / 4 : ℝ) / (ε * η)) := Real.sqrt_le_sqrt harg
      _ = Real.sqrt ((N : ℝ) ^ (3 / 4 : ℝ)) / Real.sqrt (ε * η) := by
          rw [Real.sqrt_div hnum]
      _ = (N : ℝ) ^ (3 / 8 : ℝ) / Real.sqrt (ε * η) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; norm_num
  unfold scheduleT
  calc 64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))
      ≤ 64 * ((N : ℝ) ^ (3 / 8 : ℝ) / Real.sqrt (ε * η)) := by linarith
    _ = 64 / Real.sqrt (ε * η) * (N : ℝ) ^ (3 / 8 : ℝ) := by ring


/-- The `tμc` term is `O(N^{3/8})`. -/
theorem schedTMuC_term_le_three_eighths {q ε η : ℝ} {L : ℕ → ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hL_le : ∀ᶠ N : ℕ in Filter.atTop,
      (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (1 - q) / q * schedTMuC q ε η L N ≤
        8 * Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 / q) * (N : ℝ) ^ (3 / 8 : ℝ) := by
  filter_upwards [hL_le, eventually_log_le_quarter, Filter.eventually_ge_atTop 1]
    with N hL hlog hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq0' : q ≠ 0 := ne_of_gt hq0
  have h1q : 1 - q ≠ 0 := ne_of_gt (by linarith : 0 < 1 - q)
  have hN0' : (N : ℝ) ≠ 0 := ne_of_gt hN0
  have hC0 : 0 ≤ muPhiCoordConst ε η := by unfold muPhiCoordConst; positivity
  have hbase : 0 ≤ muPhiCoordConst ε η * (1 - q) ^ 2 / q := by positivity
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hid : (1 - q) / q * schedTMuC q ε η L N =
      8 * (N : ℝ) * Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 * (L N : ℝ) /
        (q * (N : ℝ) ^ 3) * Real.log (N : ℝ)) := by
    unfold schedTMuC
    field_simp
  rw [hid]
  have hN3 : (N : ℝ) ^ 3 = (N : ℝ) * (N : ℝ) ^ 2 := by ring
  have hinner : muPhiCoordConst ε η * (1 - q) ^ 2 * (L N : ℝ) /
        (q * (N : ℝ) ^ 3) * Real.log (N : ℝ) ≤
      (muPhiCoordConst ε η * (1 - q) ^ 2 / q) * (N : ℝ) ^ (-5 / 4 : ℝ) := by
    have hratio : (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ^ 3 ≤
        (N : ℝ) ^ (-5 / 4 : ℝ) := by
      have hLL : (L N : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
        calc (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hL
          _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Real.rpow_one, Real.sqrt_eq_rpow]
          _ = (N : ℝ) ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add hN0]; norm_num
      have hprod : (L N : ℝ) * Real.log (N : ℝ) ≤
          (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul hLL hlog hlog0 (Real.rpow_nonneg hN0.le _)
      have hpow : (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) =
          (N : ℝ) ^ (7 / 4 : ℝ) := by
        rw [← Real.rpow_add hN0]; norm_num
      have hdiv : (N : ℝ) ^ (7 / 4 : ℝ) / (N : ℝ) ^ 3 = (N : ℝ) ^ (-5 / 4 : ℝ) := by
        rw [show (N : ℝ) ^ 3 = (N : ℝ) ^ (3 : ℝ) by
          exact (Real.rpow_natCast (N : ℝ) 3).symm]
        rw [← Real.rpow_sub hN0]; norm_num
      have hprodd : (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ^ 3 ≤
          (N : ℝ) ^ (7 / 4 : ℝ) / (N : ℝ) ^ 3 := by
        rw [hpow] at hprod
        exact div_le_div_of_nonneg_right hprod (by positivity)
      rw [hdiv] at hprodd
      exact hprodd
    calc muPhiCoordConst ε η * (1 - q) ^ 2 * (L N : ℝ) /
          (q * (N : ℝ) ^ 3) * Real.log (N : ℝ)
        = (muPhiCoordConst ε η * (1 - q) ^ 2 / q) *
            ((L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ^ 3) := by field_simp
      _ ≤ (muPhiCoordConst ε η * (1 - q) ^ 2 / q) * (N : ℝ) ^ (-5 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hratio hbase
  have hsqrt := Real.sqrt_le_sqrt hinner
  have hsqrt_eq : Real.sqrt ((muPhiCoordConst ε η * (1 - q) ^ 2 / q) *
        (N : ℝ) ^ (-5 / 4 : ℝ)) =
      Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 / q) * (N : ℝ) ^ (-5 / 8 : ℝ) := by
    rw [Real.sqrt_mul hbase]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
    norm_num
  rw [hsqrt_eq] at hsqrt
  have hNmul : (N : ℝ) * (N : ℝ) ^ (-5 / 8 : ℝ) = (N : ℝ) ^ (3 / 8 : ℝ) := by
    have h1 : (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one (N : ℝ)).symm
    nth_rewrite 1 [h1]
    rw [← Real.rpow_add hN0]
    norm_num
  calc 8 * (N : ℝ) * Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 * (L N : ℝ) /
        (q * (N : ℝ) ^ 3) * Real.log (N : ℝ))
      ≤ 8 * (N : ℝ) * (Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 / q) *
          (N : ℝ) ^ (-5 / 8 : ℝ)) := by
        have hNnn : 0 ≤ (N : ℝ) := hN0.le
        nlinarith [hsqrt, hNnn] 
    _ = 8 * Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 / q) * (N : ℝ) ^ (3 / 8 : ℝ) := by
        rw [← hNmul]; ring

end EJP.P25_EJP1465
