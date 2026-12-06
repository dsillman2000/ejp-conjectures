import Verso
import VersoManual
import VersoBlueprint
import EJP.Lib.RandomWalk.SpectralLimit
import EJP.Lib.Probability.Binomial
import EJP.Lib.RandomWalk.LazySSRW
import EJP.P25_EJP1465.Series
import EJP.P25_EJP1465.Spectral
import EJP.P25_EJP1465.PartialResults

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The diffusive scaling limit" =>
%%%
tag := "ch-scaling-limit"
%%%

How do the finite spectral expansion, the survival series, and the walk–deletion coupling combine to prove Theorem 3.1 and refute the literal printed Conjecture 4.2? This chapter assembles all three earlier layers: it passes the midpoint spectral sum of {ref "ch-killed-walk"}[the killed lazy walk] to the diffusive limit, identifies the limit with {bpref "ovmodel_S"}[the corrected survival series] from {ref "ch-series"}[the survival-series chapter], controls the deletion error via finite Chebyshev bounds, and converts {bpref "ovmodel_probA_ge_survProb_sub_binom"}[the coupling lower bound] from {ref "ch-states"}[the states chapter] into Theorem 3.1.

:::group "scaling_limit"
Scaling limit.
:::

:::definition "ejp_lib_limitTerm" (parent := "scaling_limit") (lean := "EJP.Lib.RandomWalk.limitTerm")
The limiting term of odd mode $`2j+1` is $`(4/\pi)\frac{(-1)^j}{2j+1}\exp(-(1-\alpha)\pi^2(2j+1)^2 x/2)`.
:::

:::theorem "ejp_lib_tendsto_spectralCoeff_odd" (parent := "scaling_limit") (lean := "EJP.Lib.RandomWalk.tendsto_spectralCoeff_odd")
For each fixed odd mode $`2j+1`, the spectral coefficient {uses "ejp_lib_spectralCoeff_odd"}[$`c_{2j+1}`] converges to $`4/((2j+1)\pi)` as $`M \to \infty`.
:::

:::proof "ejp_lib_tendsto_spectralCoeff_odd"
Write $`c_{2j+1} = (4/((2j+1)\pi))\cos\theta \cdot (\theta/\sin\theta)` with $`\theta = (2j+1)\pi/(4M) \to 0` and apply $`\sin\theta/\theta \to 1`.
:::

:::theorem "ejp_lib_tendsto_eigval_pow_floor" (parent := "scaling_limit") (lean := "EJP.Lib.RandomWalk.tendsto_eigval_pow_floor")
For $`0 < \alpha < 1` and $`x > 0`, the eigenvalue power of {uses "ejp_lib_step_sinMode"}[the sine mode] $`(\alpha + (1-\alpha)\cos((2j+1)\pi/(2M)))^{\lfloor 4M^2 x \rfloor}` converges to $`\exp(-(1-\alpha)\pi^2(2j+1)^2 x/2)`.
:::

:::proof "ejp_lib_tendsto_eigval_pow_floor"
Write the eigenvalue as $`1 - u` with $`u = 2(1-\alpha)\sin^2\theta`, use $`\log(1-u)/u \to -1` together with $`4M^2 u \to (1-\alpha)(2j+1)^2\pi^2/2`, and exponentiate.
:::

:::theorem "ejp_lib_abs_spectralCoeff_odd_le" (parent := "scaling_limit") (lean := "EJP.Lib.RandomWalk.abs_spectralCoeff_odd_le")
Uniformly for all $`M > j`, the odd-mode coefficient {uses "ejp_lib_spectralCoeff_odd"}[$`c_{2j+1}`] satisfies $`|c_{2j+1}| \le 2/(2j+1)`.
:::

:::proof "ejp_lib_abs_spectralCoeff_odd_le"
Use $`0 \le \cos\theta \le 1` and Jordan's inequality $`\sin\theta \ge (2/\pi)\theta`.
:::

:::theorem "ejp_lib_abs_eigval_odd_le_exp" (parent := "scaling_limit") (lean := "EJP.Lib.RandomWalk.abs_eigval_odd_le_exp")
With $`c = \min(2(1-\alpha), 2\alpha) > 0` and $`t = (2j+1)/(2M)`, the eigenvalue of {uses "ejp_lib_step_sinMode"}[the sine mode] satisfies $`|\mathrm{eigval}| \le \exp(-ct^2)` uniformly in $`M > j`.
:::

:::proof "ejp_lib_abs_eigval_odd_le_exp"
Bound $`\mathrm{eigval} \le 1 - 2(1-\alpha)t^2 \le \exp(-2(1-\alpha)t^2)` above via Jordan's inequality, and bound $`-\mathrm{eigval} \le 1 - 2\alpha \le \exp(-2\alpha t^2)` below.
:::

:::theorem "ejp_lib_tendsto_survProb_midpoint_even" (parent := "scaling_limit") (lean := "EJP.Lib.RandomWalk.tendsto_survProb_midpoint_even") (uses := "ejp_lib_survProb_midpoint_even, ejp_lib_limitTerm, ejp_lib_tendsto_spectralCoeff_odd, ejp_lib_tendsto_eigval_pow_floor, ejp_lib_abs_spectralCoeff_odd_le, ejp_lib_abs_eigval_odd_le_exp")
For $`0 < \alpha < 1` and $`x > 0`, $`\mathrm{survProb}(2M, \alpha, \lfloor 4M^2 x \rfloor, M)` converges to $`\sum_j \mathrm{limitTerm}(\alpha, x, j)`.
:::

:::proof "ejp_lib_tendsto_survProb_midpoint_even"
Rewrite the finite midpoint sum as an $`\mathbb{N}`-indexed `tsum` and apply dominated convergence, using the two uniform bounds to construct a summable geometric majorant.
:::

At this point the limit is still stated in terms of the generic library term $`\mathrm{limitTerm}`. Specializing the laziness parameter to $`\alpha = 1-q` and rescaling time identifies this limit with {bpref "ovmodel_S"}[the corrected survival series $`S`] from {ref "ch-series"}[the survival-series chapter].

:::group "paper_limit"
Paper limit.
:::

:::theorem "ovmodel_tsum_limitTerm_eq_S" (parent := "paper_limit") (lean := "EJP.P25_EJP1465.tsum_limitTerm_eq_S")
Setting $`\alpha = 1-q`, the library {uses "ejp_lib_limitTerm"}[limit term] sums to {uses "ovmodel_S"}[the corrected survival series $`S(qx)`] of Theorem 3.1 and the corrected Conjecture 4.2.
:::

:::proof "ovmodel_tsum_limitTerm_eq_S"
Substitute $`\alpha = 1-q` into $`\mathrm{limitTerm}`; the exponential factor matches that of $`\mathrm{sTerm}(qx)`, and `tsum_mul_left` factors out $`4/\pi`.
:::

:::theorem "ovmodel_tendsto_survProb_midpoint_S" (parent := "paper_limit") (lean := "EJP.P25_EJP1465.tendsto_survProb_midpoint_S")
For $`0 < q < 1` and $`x > 0`, the library {uses "ejp_lib_tendsto_survProb_midpoint_even"}[midpoint limit] together with {uses "ovmodel_tsum_limitTerm_eq_S"}[the series identity] give $`\mathrm{survProb}(2M, 1-q, \lfloor 4M^2 x \rfloor, M) \to S(qx)`.
:::

:::proof "ovmodel_tendsto_survProb_midpoint_S"
Instantiate the library limit at $`\alpha = 1-q` and rewrite the limit using the series identity.
:::

:::theorem "ovmodel_tendsto_survProb_midpoint_S_rescaled" (parent := "paper_limit") (lean := "EJP.P25_EJP1465.tendsto_survProb_midpoint_S_rescaled")
Rescaling time to $`\lfloor 4M^2 (x/q) \rfloor` in {uses "ovmodel_tendsto_survProb_midpoint_S"}[the midpoint survival limit] gives convergence to $`S(x)`.
:::

:::proof "ovmodel_tendsto_survProb_midpoint_S_rescaled"
Specialize the preceding theorem at $`x/q` and simplify $`q(x/q) = x`.
:::

The remaining term in {bpref "ovmodel_probA_ge_survProb_sub_binom"}[the coupling lower bound] is the binomial lower tail of the deletion count. To show that this error vanishes as $`M \to \infty`, we prove a finite Chebyshev bound for the binomial law, alongside two elementary symmetries of the killed walk for comparing intervals.

:::group "binomial"
Binomial tails.
:::

:::definition "ejp_lib_binomProb" (parent := "binomial") (lean := "EJP.Lib.Probability.binomProb")
The binomial probability mass $`\binom nk p^k (1-p)^{n-k}`.
:::

:::theorem "ejp_lib_binom_variance" (parent := "binomial") (lean := "EJP.Lib.Probability.binom_variance")
The variance of the binomial distribution {uses "ejp_lib_binomProb"}[with mass $`\binom nk p^k (1-p)^{n-k}`] is $`np(1-p)`.
:::

:::proof "ejp_lib_binom_variance"
Compute the second factorial moment using $`k(k-1)\binom nk = n(n-1)\binom{n-2}{k-2}` and the binomial theorem.
:::

:::theorem "ejp_lib_binom_lower_tail_le" (parent := "binomial") (lean := "EJP.Lib.Probability.binom_lower_tail_le")
For $`m < np`, finite Chebyshev based on {uses "ejp_lib_binom_variance"}[the binomial variance] gives $`\sum_{k < m} \mathbb{P}(k) \le np(1-p)/(np - m)^2`.
:::

:::proof "ejp_lib_binom_lower_tail_le"
Apply a finite Chebyshev argument: on $`k < m` we have $`(np - m)^2 \le (np - k)^2`, and summing $`(np - k)^2 \mathbb{P}(k)` over all $`k` yields the variance.
:::

:::theorem "ejp_lib_survProb_mono_N" (parent := "binomial") (lean := "EJP.Lib.RandomWalk.survProb_mono_N")
The killed-walk survival probability is monotone in the interval length $`N`.
:::

:::proof "ejp_lib_survProb_mono_N"
On the smaller interior the step operator agrees with that of the larger interval, while outside the smaller interior it is zero.
:::

:::theorem "ejp_lib_survProb_reflect" (parent := "binomial") (lean := "EJP.Lib.RandomWalk.survProb_reflect")
The killed walk is symmetric under spatial reflection $`x \mapsto N - x`.
:::

Every ingredient is now in place: {bpref "ovmodel_tendsto_survProb_midpoint_S"}[the midpoint walk limit] converges to the corrected series $`S`, {bpref "ovmodel_probA_ge_survProb_sub_binom"}[the coupling bound] controls $`P(A_{2M})` from below, and {bpref "ejp_lib_binom_lower_tail_le"}[the Chebyshev tail estimate] vanishes in the limit. Combining them yields Theorem 3.1 for even $`N` and refutes the literal printed Conjecture 4.2.

:::group "partial_results"
Partial results.
:::

:::theorem "ovmodel_theorem_3_1_eventually_ge" (parent := "partial_results") (lean := "EJP.P25_EJP1465.theorem_3_1_eventually_ge")
For $`0 < q < 1` and $`\varepsilon > 0`, eventually $`S(q/(2(1-q))) - \varepsilon \le P(A_{2M})`, combining {uses "ovmodel_probA_ge_survProb_sub_binom"}[the coupling lower bound], {uses "ovmodel_tendsto_survProb_midpoint_S"}[the midpoint survival limit], {uses "ejp_lib_binom_lower_tail_le"}[the Chebyshev tail bound] and continuity of {uses "ovmodel_S"}[the corrected series].
:::

:::proof "ovmodel_theorem_3_1_eventually_ge"
Set $`x_0 = q/(2(1-q))`. By continuity of $`S`, choose $`x_1 > 1/(2(1-q))` with $`S(qx_1) \ge S(x_0) - \varepsilon/4`. Apply the coupling lower bound at $`n = \lfloor 4M^2 x_1 \rfloor`: the survival term converges to $`S(qx_1)`, while finite Chebyshev bounds the binomial tail by $`O(1/M^2)`.
:::

:::theorem "ovmodel_theorem_3_1" (parent := "partial_results") (lean := "EJP.P25_EJP1465.theorem_3_1")
For $`0 < q < 1`, the eventual lower bound {uses "ovmodel_theorem_3_1_eventually_ge"}[valid for every $`\varepsilon > 0`] yields $`S(q/(2(1-q))) \le \liminf_M P(A_{2M})`.
:::

:::proof "ovmodel_theorem_3_1"
Apply the eventual lower bound for every $`\varepsilon > 0`; the bound $`P(A_{2M}) \le 1` ensures the `liminf` is well behaved.
:::

:::theorem "ovmodel_literal_conj_4_2_false" (parent := "partial_results") (lean := "EJP.P25_EJP1465.literal_conj_4_2_false")
The literal printed Conjecture 4.2 with the series $`b` is false: {uses "ovmodel_S_half_gt_b_half"}[the strict gap $`b(1/2) < S(1/2)`] and {uses "ovmodel_theorem_3_1_eventually_ge"}[the eventual lower bound] imply that at $`q = 1/2`, $`P(A_{2M})` does not converge to $`b(1/2)`.
:::

:::proof "ovmodel_literal_conj_4_2_false"
Take $`\varepsilon = (S(1/2) - b(1/2))/2 > 0`. Convergence to $`b(1/2)` would eventually force $`P(A_{2M}) < b(1/2) + \varepsilon`, contradicting the eventual bound $`P(A_{2M}) \ge S(1/2) - \varepsilon = b(1/2) + \varepsilon`.
:::

Conjecture 4.1 and the corrected Conjecture 4.2 remain open and are not asserted in this formalization. What is proved here is the asymptotic lower bound of {bpref "ovmodel_theorem_3_1"}[Theorem 3.1] (for even $`N`) together with {bpref "ovmodel_literal_conj_4_2_false"}[the refutation of the printed Conjecture 4.2].
