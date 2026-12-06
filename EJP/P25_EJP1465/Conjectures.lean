module

public import EJP.P25_EJP1465.Series
public import EJP.P25_EJP1465.Dynamics

public section

namespace EJP.P25_EJP1465

/-!
# Open conjectures (P25_EJP1465)

DO NOT import this module into any theorem intended to be unconditional.

* Conjecture 4.1: open (provisional literature verdict).
* Conjecture 4.2, intended form with the corrected series `S`: open.
* Conjecture 4.2 as literally printed (with `b`) is false at `q = 1/2`; see
  `literal_conj_4_2_false` in `PartialResults`.
-/

/-- OPEN_CONJECTURE (EHS Conjecture 4.1, p. 8): for fixed `q ∈ (0, 1)`, the complete initial
graph and balanced initial opinions, the probability of disconnected consensus `B_N` tends
to `0` as `N → ∞`. -/
axiom conjecture_4_1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Filter.Tendsto (fun N : ℕ => probB N q hq0.le hq1.le) Filter.atTop (nhds 0)

/-- OPEN_CONJECTURE (EHS Conjecture 4.2, p. 9, INTENDED form with the corrected survival
series `S`): for fixed `q ∈ (0, 1)`, `P(A_N) → S(q / (2 * (1 - q)))`. The printed series `b`
with exponent `(j+1)^2` is not used. -/
axiom conjecture_4_2_intended (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Filter.Tendsto (fun N : ℕ => probA N q hq0.le hq1.le) Filter.atTop
      (nhds (S (q / (2 * (1 - q)))))

end EJP.P25_EJP1465
