module

public import EJP.P25_EJP1465.EpochScheduleDecay
public import EJP.P25_EJP1465.EpochInduction

open scoped BigOperators

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 4000000

public section

namespace EJP.P25_EJP1465

/-- The initial envelope is at most `γmax`. -/
theorem hMainGamma0_le_gammaMax {q εg γmax : ℝ} (hq1 : q < 1) (hεg : 0 < εg)
    (hγmax : 0 ≤ γmax) :
    hMainGamma0 q εg γmax ≤ γmax := by
  unfold hMainGamma0
  have h1mq : 0 < 1 - q := by linarith
  have hpos : 0 < (1 - q) * εg := mul_pos h1mq hεg
  have h4 : 0 ≤ 4 / ((1 - q) * εg) := div_nonneg (by norm_num) hpos.le
  have h1 : Real.exp (-(4 / ((1 - q) * εg) + 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [Real.exp_pos (-(4 / ((1 - q) * εg) + 1)), hγmax]

/-- The schedule starts at `γ0` and never goes below it. -/
theorem hMainGamma_ge_gamma0 {q εg γmax : ℝ} {L : ℕ → ℕ} {N k : ℕ}
    (hq1 : q < 1) (hεg : 0 < εg) (hγmax : 0 ≤ γmax) (hγmax1 : γmax ≤ 1)
    (hεg1 : εg ≤ 1) (hN : 2 ≤ N) :
    hMainGamma0 q εg γmax ≤ hMainGamma q εg γmax L N k := by
  have hmono := hMainGamma_mono (q := q) (εg := εg) (γmax := γmax) (L := L) (N := N)
    hq1 hεg hγmax hγmax1 hN hεg1
  have h0 : hMainGamma q εg γmax L N 0 = hMainGamma0 q εg γmax :=
    hMainGamma_zero q εg γmax L N
  exact le_trans (le_of_eq h0.symm) (hmono (Nat.zero_le k))

/-- For `N < 2` the schedule is either `γ0` or `1/εg`, both above `γ0`. -/
theorem hMainGamma_ge_gamma0_small {q εg γmax : ℝ} {L : ℕ → ℕ} {N k : ℕ}
    (hq1 : q < 1) (hεg : 0 < εg) (hγmax : 0 ≤ γmax)
    (hγmax1 : γmax ≤ 1) (hεg1 : εg ≤ 1) (hN : N < 2) :
    hMainGamma0 q εg γmax ≤ hMainGamma q εg γmax L N k := by
  have hC0 : Nat.choose N 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hα0 : hMainAlpha εg L N = 0 := by
    unfold hMainAlpha
    rw [hC0, Nat.cast_zero, mul_zero, div_zero]
  have hK0 : hMainK q L N = 0 := by
    unfold hMainK
    rw [hC0, Nat.cast_zero, mul_zero, zero_div]
    simp
  have hγ0le : hMainGamma0 q εg γmax ≤ 1 / εg := by
    unfold hMainGamma0
    have hγmax_le : γmax ≤ 1 / εg := by
      rw [le_div_iff₀ hεg]
      nlinarith [hγmax, hγmax1, hεg1]
    have h1mq : 0 < 1 - q := by linarith
    have hpos : 0 < (1 - q) * εg := mul_pos h1mq hεg
    have h4 : 0 ≤ 4 / ((1 - q) * εg) := div_nonneg (by norm_num) hpos.le
    have he : Real.exp (-(4 / ((1 - q) * εg) + 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-(4 / ((1 - q) * εg) + 1)), hγmax_le]
  unfold hMainGamma
  rw [hK0]
  by_cases hk : k ≤ 0
  · rw [ite_eq_left hk]
    rw [hα0]
    simp
  · rw [ite_eq_right hk]
    exact hγ0le

end EJP.P25_EJP1465
