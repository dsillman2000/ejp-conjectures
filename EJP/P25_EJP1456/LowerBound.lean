module

public import EJP.P25_EJP1456.Conjectures
public import EJP.Lib.FinGraph.DoubleBarbellPotential
public import EJP.Lib.FinGraph.DoubleBarbellOccupation
public import EJP.Lib.Probability.TotalVariation

open scoped BigOperators

public section

namespace EJP.P25_EJP1456

open EJP.Lib.FinGraph.Cycle
open EJP.Lib.Probability

/-!
# Towards the sharpness lower bound for the double barbell

This file assembles the pieces of the attack on Question 2.4. The final estimate — that
the drift bound is `< 1/4` at the time scale `b * N^(2/(1-alpha))` — is stated separately;
everything here converts the potential estimates into a lower bound on the total
variation distance between the laws started at the two endpoints.
-/

/-- The cut potential vanishes at the origin. -/
theorem barbellPot_origin {N : ℕ} [NeZero N] (hN : 12 ≤ N) :
    barbellPot N (0 : ZMod N) = 0 := by
  apply barbellPot_eq_zero_of_lt
  rw [ZMod.val_zero]
  omega

/-- The cut potential equals one at the antipode `N / 2`. -/
theorem barbellPot_antipode {N : ℕ} [NeZero N] (hN : 12 ≤ N) :
    barbellPot N ((N / 2 : ℕ) : ZMod N) = 1 := by
  have hNpos : 0 < N := by omega
  have hlt : N / 2 < N := by omega
  apply barbellPot_eq_one_of_mem hN
  · rw [ZMod.val_natCast_of_lt hlt]
    omega
  · rw [ZMod.val_natCast_of_lt hlt]
    omega

/-- **Potential gap gives distance.** If the potential expectation is at most `delta`
from the origin and at least `1 - delta` from the antipode, then the two laws are more
than `1/4` apart in total variation, provided `delta < 1/4`. -/
theorem tvDist_gt_quarter_of_pot {N : ℕ} [NeZero N] (hN : 12 ≤ N)
    (c : CondFamily N) (T : ℕ) (delta : ℝ) (hdelta : delta < 1 / 4)
    (h0 : ∑ u, lawAt c T 0 u * barbellPot N u ≤ delta)
    (h1 : 1 - delta ≤ ∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u) :
    1 / 4 < tvDist (lawAt c T 0) (lawAt c T ((N / 2 : ℕ) : ZMod N)) := by
  have hb0 : ∀ u, 0 ≤ barbellPot N u := fun u => barbellPot_nonneg N u
  have hb1 : ∀ u, barbellPot N u ≤ 1 := fun u => barbellPot_le_one hN u
  have hbridge := abs_sum_mul_sub_le_two_tvDist
    (lawAt c T 0) (lawAt c T ((N / 2 : ℕ) : ZMod N)) (barbellPot N) hb0 hb1
  have hdiff : 1 - 2 * delta ≤
      |(∑ u, lawAt c T 0 u * barbellPot N u) -
        ∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u| := by
    have hsub : 1 - 2 * delta ≤
        (∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u) -
          ∑ u, lawAt c T 0 u * barbellPot N u := by linarith
    calc 1 - 2 * delta ≤
        (∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u) -
          ∑ u, lawAt c T 0 u * barbellPot N u := hsub
      _ = -((∑ u, lawAt c T 0 u * barbellPot N u) -
            ∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u) := by
            rw [neg_sub]
      _ ≤ |(∑ u, lawAt c T 0 u * barbellPot N u) -
            ∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u| :=
            neg_le_abs _
  linarith

end EJP.P25_EJP1456
