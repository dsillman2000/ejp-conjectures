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

end EJP.P25_EJP1465
