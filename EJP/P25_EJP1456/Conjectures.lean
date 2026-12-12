module

public import EJP.Lib.FinGraph.Cycle
public import EJP.Lib.Probability.TotalVariation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

namespace EJP.P25_EJP1456

open EJP.Lib.FinGraph.Cycle
open EJP.Lib.Probability

/-!
# Question 2.4 of Moumeni (EJP 2026, paper 6), as a proposition

Moumeni studies time-inhomogeneous Markov chains whose environments are
non-decreasing. On the cycle $V_N = \mathbb{Z}/N\mathbb{Z}$ with conductances
$c_t \ge 0$, reversible masses $\pi_t(x) = \sum_y c_t(x,y)$, lazy kernels
$K_t = \tfrac12(I + P_t)$ and $\varphi(t) = \sup_x \pi_t(x)$, Theorem 1.8 gives,
for $\varphi(t) = t^\alpha$,

$$T_{\mathrm{mer}}(\eta) \le A(\alpha)\,\big[N^2\big((\alpha+1)\log N + \log(1/\eta)\big)\big]^{1/(1-\alpha)}.$$

Question 2.4 (p. 12) asks whether the exponent $N^{2/(1-\alpha)}$ is sharp: for
$\alpha \in (0,1)$, whether some non-decreasing conductance family with
$\varphi(t) = t^\alpha$ keeps the chain unmerged below that order.

Two points of the printed question are imprecise, and the proposition below makes
the corresponding choices explicit.

* Examples 2.1 and 2.3 assume $c_0 = 1$ on the edges *and* $\varphi(t) = t^\alpha$
  for all $t \ge 1$. Each vertex has two incident edges, so $c_t \ge c_0$ forces
  $\pi_t(x) \ge 2$, while $1^\alpha = 1$: the equality cannot hold at $t = 1$.
  The proposition rescales the floor to $c_t \ge 1/2$, which gives $\pi_1(x) \ge 1$
  and keeps the growth condition intact.
* The floor cannot simply be dropped. Zero-conductance edges split the cycle into
  blocks, and a family that disconnects $\{0,1\}$ from the rest admits no merging
  at all, so the lower bound on $T_{\mathrm{mer}}$ would hold for every constant
  $b$ and the proposition would be trivially true. `EdgeLowerBound c (1/2)` is what
  rules this out, and it makes `PositiveMass` redundant: `mass_pos` derives it.
* The display in Question 2.4 keeps $(1+\log(1/\eta))$ outside the exponent
  $1/(1-\alpha)$, unlike Theorem 1.8. The proposition asks only for the exponent,
  at the fixed level $\eta = 1/4$. The matching upper bound is the paper's
  Theorem 1.8 with Example 2.3; it is a proved theorem, not part of the open
  question, and is therefore not restated in Lean.

This file only *states* the proposition. It is proved in
`EJP/P25_EJP1456/LowerBound.lean` as `question_2_4_sharp`, via the double-barbell
construction and the excursion estimate; no axiom or `sorry` occurs in the proof.

The precise claim established there, and the one a reader should cite: for the
paper's chain, driven by `K_1, ..., K_t`, the exponent `N^{2/(1-alpha)}` in
Question 2.4 is *attained* at the fixed level `eta = 1/4`, under the normalization
repair `c_t >= 1/2` in place of the paper's inconsistent `c_t >= c_0 = 1`. It does
not establish the `log(1/eta)` dependence of the printed display, and the constant
`b(alpha)` is not sharp.

The definitions are not merely stated: `EJP.Lib.FinGraph.Cycle` proves that the lazy
kernel has unit row sums (`lazyKernel_sum`), that the time-`t` laws are probability
vectors (`lawAt_sum`, `lawAt_nonneg`), and that the total variation distance between
two such laws is at most one (`tvDist_lawAt_le_one`). So `MergesBy c t x y (1/4)` is a
genuine threshold on a probability space, not an arbitrary constant.
-/

/-- The chains started at `x` and at `y` have merged to level `eta` by time `t`. -/
@[expose] def MergesBy {N : ℕ} [NeZero N] (c : CondFamily N) (t : ℕ) (x y : ZMod N)
    (eta : ℝ) : Prop :=
  tvDist (lawAt c t x) (lawAt c t y) ≤ eta

/-- Not having merged at time `t` is the same as still being farther apart than `eta`. -/
theorem not_mergesBy_iff {N : ℕ} [NeZero N] (c : CondFamily N) (t : ℕ) (x y : ZMod N)
    (eta : ℝ) : ¬ MergesBy c t x y eta ↔ eta < tvDist (lawAt c t x) (lawAt c t y) := by
  unfold MergesBy
  exact not_le

/-- **Question 2.4** (Moumeni, EJP 31 (2026), paper 6, p. 12), as a proposition.

For every $\alpha \in (0,1)$ there is a constant $b = b(\alpha) > 0$ such that for
every $N \ge 2$ some non-decreasing, symmetric, edge-supported conductance family
on $\mathbb{Z}/N\mathbb{Z}$ with masses bounded above by $t^\alpha$ and attaining
$t^\alpha$ at every $t \ge 1$ keeps two starting points at total variation
distance greater than $1/4$ until time $b\,N^{2/(1-\alpha)}$.

The constant $b$ is uniform in $N$, which is the content of sharpness: the
$N^{2/(1-\alpha)}$ order cannot be improved. The source states the bound with an
additional $\eta$-dependent factor; see the module docstring. -/
@[expose] def Question_2_4_sharp : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    ∃ b : ℝ, 0 < b ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N →
      ∃ c : CondFamily N,
        Nonnegative c ∧ EdgeLowerBound c (1 / 2) ∧ Symmetric c ∧
          EdgeSupported c ∧ Nondecreasing c ∧
          (∀ t : ℕ, 1 ≤ t → (∀ x, mass c t x ≤ (t : ℝ) ^ α) ∧
            ∃ x, mass c t x = (t : ℝ) ^ α) ∧
          ∃ x y : ZMod N, ∀ t : ℕ,
            (t : ℝ) < b * (N : ℝ) ^ (2 / (1 - α)) → ¬ MergesBy c t x y (1 / 4)

end EJP.P25_EJP1456
