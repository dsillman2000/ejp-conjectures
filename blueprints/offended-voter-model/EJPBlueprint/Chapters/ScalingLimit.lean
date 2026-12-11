import Verso
import VersoManual
import VersoBlueprint
import EJP.Lib.RandomWalk.SpectralLimit
import EJP.Lib.Probability.Binomial
import EJP.Lib.RandomWalk.LazySSRW
import EJP.P25_EJP1465.Series
import EJP.P25_EJP1465.Spectral
import EJP.P25_EJP1465.PartialResults
import EJP.P25_EJP1465.NearBoundary
import EJP.P25_EJP1465.EpochConjecturesFinal
import EJP.P25_EJP1465.NearBoundaryExit
import EJP.P25_EJP1465.SpinProduct
import EJP.P25_EJP1465.MatrixL2
import EJP.P25_EJP1465.External.Matrix
import EJP.P25_EJP1465.EpochBootstrap
import EJP.P25_EJP1465.SpinDrift
import EJP.P25_EJP1465.EpochNorms
import EJP.P25_EJP1465.EpochIncrements
import EJP.P25_EJP1465.EpochFreedman
import EJP.P25_EJP1465.EpochJumpBounds
import EJP.P25_EJP1465.EpochStopped
import EJP.P25_EJP1465.EpochSharp
import EJP.P25_EJP1465.EpochVariation
import EJP.P25_EJP1465.EpochVariance
import EJP.P25_EJP1465.EpochInitial
import EJP.P25_EJP1465.EpochGatedDrift
import EJP.P25_EJP1465.EpochGatedBound
import EJP.P25_EJP1465.EpochCrudeDrift
import EJP.P25_EJP1465.EpochSixEvent
import EJP.P25_EJP1465.EpochDiscordantDecomp
import EJP.P25_EJP1465.EpochLaplacian
import EJP.P25_EJP1465.EpochGenerator
import EJP.P25_EJP1465.EpochMuPhiGenerator
import EJP.P25_EJP1465.EpochTelescoping
import EJP.P25_EJP1465.EpochMuPhiTelescoping
import EJP.P25_EJP1465.EpochLoewner
import EJP.P25_EJP1465.EpochMartingaleVariance
import EJP.P25_EJP1465.EpochMuPhiVariance
import EJP.P25_EJP1465.EpochScaledVariance
import EJP.P25_EJP1465.EpochFreedmanPhi
import EJP.P25_EJP1465.EpochDriftDecomp
import EJP.P25_EJP1465.EpochDriftSharp
import EJP.P25_EJP1465.EpochDriftSum
import EJP.P25_EJP1465.EpochDriftEgoodSum
import EJP.P25_EJP1465.EpochDriftBoundary
import EJP.P25_EJP1465.EpochDriftAssembly
import EJP.P25_EJP1465.EpochMuPhiMatrix
import EJP.P25_EJP1465.EpochDriftMass
import EJP.P25_EJP1465.EpochDriftFinal
import EJP.P25_EJP1465.EpochScaledJumps
import EJP.P25_EJP1465.EpochScaledVarianceQ
import EJP.P25_EJP1465.EpochMuPhiCoord
import EJP.P25_EJP1465.EpochDegreeDecomp
import EJP.P25_EJP1465.EpochDegreeMuPhi
import EJP.P25_EJP1465.EpochDegreeRowZ
import EJP.P25_EJP1465.EpochDegreeSharp
import EJP.P25_EJP1465.EpochDegreeDuhamel
import EJP.P25_EJP1465.EpochDegreeDuhamelExp
import EJP.P25_EJP1465.EpochDegreeDuhamelTail
import EJP.P25_EJP1465.EpochDegreeDuhamelBound
import EJP.P25_EJP1465.EpochDegreeSharp2
import EJP.P25_EJP1465.EpochDegreeSharp3
import EJP.P25_EJP1465.EpochMuStability
import EJP.P25_EJP1465.EpochMuPhiCoordTail
import EJP.P25_EJP1465.EpochDuhamelUnion
import EJP.P25_EJP1465.EpochDriftMassSharp
import EJP.P25_EJP1465.EpochConcGoodDrift
import EJP.P25_EJP1465.EpochGronwallBridge
import EJP.P25_EJP1465.EpochBootstrapDrift
import EJP.P25_EJP1465.EpochStructure
import EJP.P25_EJP1465.EpochDeterministic
import EJP.P25_EJP1465.EpochMartingales
import EJP.P25_EJP1465.EpochStep
import EJP.Lib.Probability.PathPMF
import EJP.P25_EJP1465.EpochCut
import EJP.P25_EJP1465.EpochInduction
import EJP.Lib.Probability.StoppedKernel
import EJP.P25_EJP1465.Conjectures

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

:::theorem "ejp_lib_continuousAt_tsum_limitTerm" (parent := "scaling_limit") (lean := "EJP.Lib.RandomWalk.continuousAt_tsum_limitTerm")
For $`0 < \alpha < 1`, the limit series $`x \mapsto \sum_j \mathrm{limitTerm}(\alpha,x,j)` is continuous at every $`x > 0`.
:::

:::proof "ejp_lib_continuousAt_tsum_limitTerm"
On $`[x/2,\infty)` bound $`|\mathrm{limitTerm}(\alpha,y,j)|` by the summable geometric majorant $`2e^{-cx/4}(e^{-cx/2})^j` and apply the Weierstrass $`M`-test in the form `continuousOn_tsum`.
:::

:::theorem "ejp_lib_tendsto_survProb_midpoint" (parent := "scaling_limit") (lean := "EJP.Lib.RandomWalk.tendsto_survProb_midpoint") (uses := "ejp_lib_tendsto_survProb_midpoint_even, ejp_lib_continuousAt_tsum_limitTerm, ejp_lib_survProb_mono_N, ejp_lib_survProb_reflect, ejp_lib_survProb_antitone")
For every $`N` (both parities of $`N`), the midpoint survival probability $`\mathrm{survProb}(N,\alpha,\lfloor N^2x\rfloor,N/2)` converges to $`\sum_j \mathrm{limitTerm}(\alpha,x,j)` as $`N \to \infty`.
:::

:::proof "ejp_lib_tendsto_survProb_midpoint"
The even subsequence is {uses "ejp_lib_tendsto_survProb_midpoint_even"}[the even midpoint limit]. For odd $`N = 2M+1` started at $`M`, {uses "ejp_lib_survProb_mono_N"}[monotonicity in the interval] and {uses "ejp_lib_survProb_reflect"}[reflection] trap the survival probability between the even walks on $`2M` and $`2M+2`; {uses "ejp_lib_survProb_antitone"}[antitonicity in time] converts the parameter shifts $`x \pm \delta/2` into step-count comparisons, and {uses "ejp_lib_continuousAt_tsum_limitTerm"}[continuity of the limit series] lets $`\delta \to 0`. The even and odd subsequences have the same limit.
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

:::theorem "ovmodel_tendsto_survProb_midpoint_S_all_N" (parent := "paper_limit") (lean := "EJP.P25_EJP1465.tendsto_survProb_midpoint_S_all_N") (uses := "ejp_lib_tendsto_survProb_midpoint, ovmodel_tsum_limitTerm_eq_S")
For $`0 < q < 1` and $`x > 0`, the all-`N` midpoint survival probability with laziness $`1-q` converges to $`S(qx)`:
$`\mathrm{survProb}(N,1-q,\lfloor N^2x\rfloor,N/2) \to S(qx)` as $`N \to \infty`.
:::

:::proof "ovmodel_tendsto_survProb_midpoint_S_all_N"
Instantiate {uses "ejp_lib_tendsto_survProb_midpoint"}[the all-N library limit] at $`\alpha = 1-q` and rewrite the limit using {uses "ovmodel_tsum_limitTerm_eq_S"}[the series identity].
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

:::theorem "ejp_lib_sum_Ico_binomProb_eq_mul_sum" (parent := "binomial") (lean := "EJP.Lib.Probability.sum_Ico_binomProb_eq_mul_sum")
Negative-binomial identity: the binomial upper tail equals $`p\sum_{t<n}\binom tk p^k(1-p)^{t-k}`, i.e. the probability that the $`(k+1)`-st success occurs before time $`n`.
:::

:::proof "ejp_lib_sum_Ico_binomProb_eq_mul_sum"
Induct on $`n` using the Pascal recurrence for the tail; each step adds $`p` times the mass at the previous index.
:::

:::theorem "ejp_lib_survProb_mono_N" (parent := "binomial") (lean := "EJP.Lib.RandomWalk.survProb_mono_N")
The killed-walk survival probability is monotone in the interval length $`N`.
:::

:::proof "ejp_lib_survProb_mono_N"
On the smaller interior the step operator agrees with that of the larger interval, while outside the smaller interior it is zero.
:::

:::theorem "ejp_lib_survProb_reflect" (parent := "binomial") (lean := "EJP.Lib.RandomWalk.survProb_reflect")
The killed walk is symmetric under spatial reflection $`x \mapsto N - x`: for $`x < N`, $`\mathrm{survProb}(N,\alpha,n,x) = \mathrm{survProb}(N,\alpha,n,N-x)`.
:::

:::proof "ejp_lib_survProb_reflect"
The interior indicator is invariant under $`x \mapsto N - x`, and the step operator commutes with reflection because the two neighbours are exchanged. Induction on $`n` therefore transports the identity through the iterated operator.
:::

Every ingredient is now in place: {bpref "ovmodel_tendsto_survProb_midpoint_S"}[the midpoint walk limit] converges to the corrected series $`S`, {bpref "ovmodel_probA_ge_survProb_sub_binom"}[the coupling bound] controls $`P(A_{2M})` from below, and {bpref "ejp_lib_binom_lower_tail_le"}[the Chebyshev tail estimate] vanishes in the limit. Combining them yields Theorem 3.1 for even $`N` and refutes the literal printed Conjecture 4.2.

:::group "partial_results"
Partial results.
:::

:::theorem "ovmodel_probA_le_one" (parent := "partial_results") (lean := "EJP.P25_EJP1465.probA_le_one") (uses := "ovmodel_prob_partition, ovmodel_probA")
The segregation probability satisfies $`P(A_N) \le 1`, since it is one term of {uses "ovmodel_prob_partition"}[the terminal partition $`P(A_N)+P(B_N)+P(C_N)=1`] with nonnegative summands.
:::

:::proof "ovmodel_probA_le_one"
The probabilities $`P(B_N)` and $`P(C_N)` are finite sums of nonnegative terminal masses, so $`P(A_N) = 1 - P(B_N) - P(C_N) \le 1`.
:::

:::theorem "ovmodel_theorem_3_1_eventually_ge" (parent := "partial_results") (lean := "EJP.P25_EJP1465.theorem_3_1_eventually_ge")
For $`0 < q < 1` and $`\varepsilon > 0`, eventually $`S(q/(2(1-q))) - \varepsilon \le P(A_{2M})`, combining {uses "ovmodel_probA_ge_survProb_sub_binom"}[the coupling lower bound], {uses "ovmodel_tendsto_survProb_midpoint_S"}[the midpoint survival limit], {uses "ejp_lib_binom_lower_tail_le"}[the Chebyshev tail bound] and continuity of {uses "ovmodel_S"}[the corrected series].
:::

:::proof "ovmodel_theorem_3_1_eventually_ge"
Set $`x_0 = q/(2(1-q))`. By continuity of $`S`, choose $`x_1 > 1/(2(1-q))` with $`S(qx_1) \ge S(x_0) - \varepsilon/4`. Apply the coupling lower bound at $`n = \lfloor 4M^2 x_1 \rfloor`: the survival term converges to $`S(qx_1)`, while finite Chebyshev bounds the binomial tail by $`O(1/M^2)`.
:::

:::theorem "ovmodel_theorem_3_1_eventually_ge_all_N" (parent := "partial_results") (lean := "EJP.P25_EJP1465.theorem_3_1_eventually_ge_all_N") (uses := "ovmodel_probA_ge_survProb_sub_binom, ovmodel_tendsto_survProb_midpoint_S_all_N, ejp_lib_binom_lower_tail_le, ovmodel_S")
For $`0 < q < 1` and $`\varepsilon > 0`, eventually $`S(q/(2(1-q))) - \varepsilon \le P(A_N)` at *every* $`N`, both even and odd.
:::

:::proof "ovmodel_theorem_3_1_eventually_ge_all_N"
Repeat the even-$`N` argument with {uses "ovmodel_tendsto_survProb_midpoint_S_all_N"}[the all-N midpoint survival limit] and the general Chebyshev tail bound $`O(1/N^2)` below $`\binom{N}{2}`; the coupling lower bound {uses "ovmodel_probA_ge_survProb_sub_binom"}[walk–deletion lower bound] applies verbatim at $`N/2`.
:::

:::theorem "ovmodel_theorem_3_1" (parent := "partial_results") (lean := "EJP.P25_EJP1465.theorem_3_1")
For $`0 < q < 1`, the eventual lower bound {uses "ovmodel_theorem_3_1_eventually_ge"}[valid for every $`\varepsilon > 0`] yields $`S(q/(2(1-q))) \le \liminf_M P(A_{2M})`.
:::

:::proof "ovmodel_theorem_3_1"
Apply the eventual lower bound for every $`\varepsilon > 0`; the bound $`P(A_{2M}) \le 1` ensures the `liminf` is well behaved.
:::

:::theorem "ovmodel_theorem_3_1_all_N" (parent := "partial_results") (lean := "EJP.P25_EJP1465.theorem_3_1_all_N") (uses := "ovmodel_theorem_3_1_eventually_ge_all_N, ovmodel_probA_le_one")
For $`0 < q < 1`, the all-`N` eventual lower bound gives $`S(q/(2(1-q))) \le \liminf_N P(A_N)`.
:::

:::proof "ovmodel_theorem_3_1_all_N"
Apply {uses "ovmodel_theorem_3_1_eventually_ge_all_N"}[the eventual lower bound] for every $`\varepsilon > 0`; the bound $`P(A_N) \le 1` from the terminal partition ensures the `liminf` is well behaved.
:::

:::theorem "ovmodel_literal_conj_4_2_false" (parent := "partial_results") (lean := "EJP.P25_EJP1465.literal_conj_4_2_false")
The literal printed Conjecture 4.2 with the series $`b` is false: {uses "ovmodel_S_half_gt_b_half"}[the strict gap $`b(1/2) < S(1/2)`] and {uses "ovmodel_theorem_3_1_eventually_ge"}[the eventual lower bound] imply that at $`q = 1/2`, $`P(A_{2M})` does not converge to $`b(1/2)`.
:::

:::proof "ovmodel_literal_conj_4_2_false"
Take $`\varepsilon = (S(1/2) - b(1/2))/2 > 0`. Convergence to $`b(1/2)` would eventually force $`P(A_{2M}) < b(1/2) + \varepsilon`, contradicting the eventual bound $`P(A_{2M}) \ge S(1/2) - \varepsilon = b(1/2) + \varepsilon`.
:::

The lower bound of {bpref "ovmodel_theorem_3_1_all_N"}[the all-N Theorem 3.1], together with {bpref "ovmodel_prob_partition"}[the terminal partition], reduces the two open conjectures to a single lower bound on the connected-consensus probability.

:::group "conjectures"
Open conjectures.
:::

:::definition "ovmodel_Conjecture_4_1" (parent := "conjectures") (lean := "EJP.P25_EJP1465.Conjecture_4_1")
`OPEN_CONJECTURE`. Conjecture 4.1 of Eichhorn–Hermann–Seiler, stated as a proposition: for fixed $`q`, the disconnected-consensus probability {uses "ovmodel_events"}[$`P(B_N)`] tends to $`0` as $`N \to \infty`. This is a `Prop`-valued definition, not an axiom; nothing here asserts it.
:::

:::definition "ovmodel_Conjecture_4_2_corrected" (parent := "conjectures") (lean := "EJP.P25_EJP1465.Conjecture_4_2_corrected")
`OPEN_CONJECTURE`. Conjecture 4.2 in its intended (corrected) form, stated as a proposition: {uses "ovmodel_S"}[$`P(A_N) \to S(q/(2(1-q)))`]. The printed series $`b` with exponent $`(j+1)^2` is deliberately not used. This is a `Prop`-valued definition, not an axiom.
:::

:::theorem "ovmodel_conj_4_1_and_4_2_iff_liminf_probC" (parent := "conjectures") (lean := "EJP.P25_EJP1465.conj_4_1_and_4_2_iff_liminf_probC") (uses := "ovmodel_Conjecture_4_1, ovmodel_Conjecture_4_2_corrected, ovmodel_theorem_3_1_all_N, ovmodel_prob_partition")
For $`q \in (0,1)`, the conjunction of {uses "ovmodel_Conjecture_4_1"}[Conjecture 4.1] and {uses "ovmodel_Conjecture_4_2_corrected"}[the corrected Conjecture 4.2] is equivalent to
$`1 - S(q/(2(1-q))) \le \liminf_N P(C_N)`.
This is the formal attack surface: proving either side proves both conjectures.
:::

:::proof "ovmodel_conj_4_1_and_4_2_iff_liminf_probC"
Forward: if $`P(A_N) \to S` and $`P(B_N) \to 0`, the partition gives $`P(C_N) \to 1-S`. Converse: from $`\liminf_N P(C_N) \ge 1-S` we get, for every $`\varepsilon>0` and eventually, $`P(C_N) \ge 1-S-\varepsilon`; {uses "ovmodel_theorem_3_1_all_N"}[the all-N Theorem 3.1] supplies $`P(A_N) \ge S-\varepsilon/2`, and the partition with $`P(B_N) \ge 0` then gives $`P(A_N) \le S+\varepsilon/2` and $`P(B_N) \le \varepsilon`. Hence $`P(A_N) \to S` and $`P(B_N) \to 0`.
:::

:::theorem "ovmodel_conj_4_1_and_4_2_of_eventually_ge_probC" (parent := "conjectures") (lean := "EJP.P25_EJP1465.conj_4_1_and_4_2_of_eventually_ge_probC") (uses := "ovmodel_conj_4_1_and_4_2_iff_liminf_probC, ovmodel_theorem_3_1_eventually_ge_all_N, ovmodel_prob_partition")
Eventual ($`\varepsilon`-form) reduction matching {uses "ovmodel_theorem_3_1_eventually_ge_all_N"}[the eventual Theorem 3.1]: if for every $`\varepsilon > 0` eventually $`1 - S(q/(2(1-q))) - \varepsilon \le P(C_N)`, then both conjectures hold.
:::

:::proof "ovmodel_conj_4_1_and_4_2_of_eventually_ge_probC"
Convert the eventual bound into $`1 - S(q/(2(1-q))) \le \liminf_N P(C_N)` with `le_liminf_of_le` and apply {uses "ovmodel_conj_4_1_and_4_2_iff_liminf_probC"}[the liminf reduction].
:::

The two conjectures can be reduced to a single graph-dynamical input. Write `probDisconnected`
for the terminal probability of a disconnected surviving graph (the disjoint union $`A_N \cup B_N`)
and `probDenseDisconnected ε` for its part with at least $`\varepsilon\binom N2` edges. A finite-`n`
coupling split bounds `probDisconnected` by the dense part, the binomial upper tail of the deletion
count, and the survival probability of the shadow walk; letting $`n` scale like $`N^2` turns this
into a bound on the `limsup` of $`P(A_N)+P(B_N)`.

:::definition "ovmodel_probDisconnected" (parent := "conjectures") (lean := "EJP.P25_EJP1465.probDisconnected") (uses := "ovmodel_events")
The terminal probability that the surviving graph is disconnected, i.e. the mass of absorbed states in {uses "ovmodel_events"}[$`A_N \cup B_N`].
:::

:::theorem "ovmodel_probA_add_probB_eq_probDisconnected" (parent := "conjectures") (lean := "EJP.P25_EJP1465.probA_add_probB_eq_probDisconnected") (uses := "ovmodel_prob_partition, ovmodel_probA, ovmodel_probDisconnected")
The terminal mass of disconnected graphs is exactly $`P(A_N)+P(B_N)`.
:::

:::proof "ovmodel_probA_add_probB_eq_probDisconnected"
For an absorbed state, $`\neg\text{Connected}` is equivalent to $`A_N \cup B_N` (split on
$`Z^{\min}=0`), and the two classes are disjoint.
:::

:::definition "ovmodel_probDenseDisconnected" (parent := "conjectures") (lean := "EJP.P25_EJP1465.probDenseDisconnected")
The terminal probability of a disconnected graph that still has at least
$`\varepsilon\binom N2` surviving edges.
:::

:::definition "ovmodel_NoDenseDisconnection" (parent := "conjectures") (lean := "EJP.P25_EJP1465.NoDenseDisconnection")
*OPEN input.* For every $`\varepsilon>0`, the probability of a disconnected terminal graph with at
least $`\varepsilon\binom N2` edges tends to $`0`. This is the remaining graph-dynamical statement;
it is not proved here.
:::

:::theorem "ovmodel_massOf_coupledChain_delGe_le" (parent := "conjectures") (lean := "EJP.P25_EJP1465.massOf_coupledChain_delGe_le") (uses := "ejp_lib_sum_Ico_binomProb_eq_mul_sum")
The coupled mass of states whose deletion counter is at least $`j` is bounded by the binomial upper
tail $`\sum_{k\ge j}\binom nk(1-q)^k q^{n-k}`.
:::

:::proof "ovmodel_massOf_coupledChain_delGe_le"
The counter increases only on deletions. Summing the one-step recurrence and using
{uses "ejp_lib_sum_Ico_binomProb_eq_mul_sum"}[the negative-binomial identity] gives the binomial tail.
:::

:::theorem "ovmodel_probDisconnected_le_dense_add_binom_tail" (parent := "conjectures") (lean := "EJP.P25_EJP1465.probDisconnected_le_dense_add_binom_tail") (uses := "ovmodel_probDenseDisconnected, ovmodel_massOf_coupledChain_delGe_le, ovmodel_probA_add_probB_eq_probDisconnected, ovmodel_probA_ge_survProb_sub_binom")
For $`N\ge 2` and $`\varepsilon\in(0,1)`, at any time $`n`,
$`P(A_N)+P(B_N) \le \mathbb P(\mathcal D_\varepsilon) + \mathbb P(\mathrm{Bin}(n,1-q) > (1-\varepsilon)\binom N2) + \mathrm{survProb}(N,1-q,n,N/2)`.
:::

:::proof "ovmodel_probDisconnected_le_dense_add_binom_tail"
Partition the coupled states at time $`n` by whether the surviving edge count is at least
$`\varepsilon\binom N2`. The dense part is bounded by the terminal dense probability using
monotone convergence; in the sparse part the deletion counter is at least
$`\lceil(1-\varepsilon)\binom N2\rceil`, so {uses "ovmodel_massOf_coupledChain_delGe_le"}[the deletion tail]
applies. The not-yet-absorbed mass is bounded by {uses "ovmodel_probA_ge_survProb_sub_binom"}[the walk survival bound].
:::

:::theorem "ovmodel_limsup_probA_add_probB_le_S" (parent := "conjectures") (lean := "EJP.P25_EJP1465.limsup_probA_add_probB_le_S") (uses := "ovmodel_NoDenseDisconnection, ovmodel_probDisconnected_le_dense_add_binom_tail, ovmodel_tendsto_survProb_midpoint_S_rescaled, ovmodel_S")
Assuming {uses "ovmodel_NoDenseDisconnection"}[no dense disconnection], the `limsup` of
$`P(A_N)+P(B_N)` is at most $`S(q/(2(1-q)))`.
:::

:::proof "ovmodel_limsup_probA_add_probB_le_S"
Choose $`n=\lfloor N^2 x/q\rfloor` with $`x=(1-\delta)x_q` and $`\delta>\varepsilon`; equivalently $`n=\lfloor N^2(1-\delta)/(2(1-q))\rfloor`. The binomial
upper tail vanishes by Chebyshev, the survival term tends to $`S(x)` by
{uses "ovmodel_tendsto_survProb_midpoint_S_rescaled"}[the rescaled midpoint limit], and the dense term tends
to $`0` by hypothesis. Let $`\delta\to0` and use continuity of {uses "ovmodel_S"}[$`S`].
:::

:::theorem "ovmodel_conj_4_1_and_4_2_of_noDenseDisconnection" (parent := "conjectures") (lean := "EJP.P25_EJP1465.conj_4_1_and_4_2_of_noDenseDisconnection") (uses := "ovmodel_limsup_probA_add_probB_le_S, ovmodel_theorem_3_1_all_N, ovmodel_Conjecture_4_1, ovmodel_Conjecture_4_2_corrected, ovmodel_partition")
If {uses "ovmodel_NoDenseDisconnection"}[no dense disconnection] holds, then both Conjecture 4.1 and the
corrected Conjecture 4.2 hold.
:::

:::proof "ovmodel_conj_4_1_and_4_2_of_noDenseDisconnection"
The `limsup` bound of {uses "ovmodel_limsup_probA_add_probB_le_S"}[the reduction] and the all-`N` lower
bound of {uses "ovmodel_theorem_3_1_all_N"}[Theorem 3.1] sandwich the `liminf` and `limsup` of
$`P(A_N)` at $`S(q/(2(1-q)))`; hence $`P(A_N)\to S` and $`P(B_N)\to0` by the partition.
:::

The remaining input for {bpref "ovmodel_NoDenseDisconnection"}[`NoDenseDisconnection`] splits into a dense-phase quasi-randomness estimate and a near-boundary exit estimate. The deterministic graph core of the exit is formalized here: if a state has a cut margin larger than the number of remaining deletions, then the graph is connected after those deletions. The probabilistic statement that this margin holds with probability $`1-o(1)`$ up to the boundary time is still open and is not asserted.

:::group "near_boundary"
Near-boundary deterministic exit.
:::

:::definition "ejp_lib_cutEdges" (parent := "near_boundary") (lean := "EJP.Lib.FinGraph.cutEdges")
The cut edges of a finite simple graph $`G` across a vertex set $`S`: edges with exactly one endpoint in $`S`.
:::

:::theorem "ejp_lib_cutEdges_sdiff_subset_deleted" (parent := "near_boundary") (lean := "EJP.Lib.FinGraph.cutEdges_sdiff_subset_deleted")
Cut edges lost after deleting edges are among the deleted edges.
:::

:::theorem "ejp_lib_connected_of_forall_cutEdges_nonempty" (parent := "near_boundary") (lean := "EJP.Lib.FinGraph.connected_of_forall_cutEdges_nonempty") (uses := "ejp_lib_cutEdges")
A finite nonempty graph is connected if every nonempty proper vertex set has a crossing edge.
:::

:::definition "ovmodel_NearBoundaryRegular" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.State.NearBoundaryRegular") (uses := "ejp_lib_cutEdges")
A state is near-boundary regular for an exit window of $`T` deletions if $`Z^{\min} \le \eta N`, the surviving graph has at least $`\varepsilon\binom N2` edges, and every nonempty proper cut has more than $`T` edges.
:::

:::theorem "ovmodel_connected_of_cut_card_gt_deleted" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.State.connected_of_cut_card_gt_deleted") (uses := "ejp_lib_connected_of_forall_cutEdges_nonempty, ejp_lib_cutEdges_sdiff_subset_deleted")
If every nonempty proper cut of $`s` has more than $`T` surviving edges, and at most $`T` edges are deleted to reach $`t`, then $`t` is connected.
:::

:::proof "ovmodel_connected_of_cut_card_gt_deleted"
If a cut of $`t` were empty, all its edges in $`s` would be among the deleted edges, so its size in $`s` would be at most $`T`, contradicting the margin. Hence every cut of $`t` is nonempty, and {uses "ejp_lib_connected_of_forall_cutEdges_nonempty"}[the cut criterion] gives connectivity.
:::

:::theorem "ovmodel_nearBoundary_connected_of_deletions" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.State.nearBoundary_connected_of_deletions") (uses := "ovmodel_NearBoundaryRegular, ovmodel_connected_of_cut_card_gt_deleted")
*Part C, deterministic core.* From a {uses "ovmodel_NearBoundaryRegular"}[near-boundary regular state], any later state obtained by at most $`T` edge deletions is connected.
:::

:::proof "ovmodel_nearBoundary_connected_of_deletions"
Apply {uses "ovmodel_connected_of_cut_card_gt_deleted"}[the cut-margin theorem] to the cut condition in the regularity hypothesis. The probabilistic estimate that near-boundary regularity holds with probability $`1-o(1)`$ is the remaining open input.
:::

:::theorem "ovmodel_eventC_of_nearBoundary_absorbed" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.State.eventC_of_nearBoundary_absorbed") (uses := "ovmodel_nearBoundary_connected_of_deletions, ovmodel_partition")
*Part C, terminal form.* If `t` is absorbed and is reached from a {bpref "ovmodel_NearBoundaryRegular"}[near-boundary regular state] by at most $`T` edge deletions, then `t` is connected consensus (`C_N`); in particular it is neither in $`A_N` nor in $`B_N`.
:::

:::proof "ovmodel_eventC_of_nearBoundary_absorbed"
The graph is connected by {uses "ovmodel_nearBoundary_connected_of_deletions"}[the deterministic exit]. Since `t` is absorbed, {uses "ovmodel_partition"}[the absorbed-state partition] lists the possibilities $`A_N`, $`B_N`, $`C_N`; the first two contain disconnectedness, so only $`C_N` remains.
:::

The probabilistic half of Part C is now formalized. The entropy potential
$`\varphi_H(z) = z\log(H/z)`$ gives a uniform drift $`-q\kappa/(6N)`$ at every minority
level; a half-stopped coupled chain freezes the voter coordinate on the stopping region while
the deletion graph keeps thinning, so that $`\operatorname{probDenseDisconnected}`$ is harmonic;
and the deletion-graph exponential moments give the min-degree and all-cuts tails.

:::theorem "ovmodel_logPot_le_half_mul_log" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.logPot_le_half_mul_log")
*Proved.* For $`\eta \le e^{-2}`$, $`1 \le z \le \eta N`$ and $`H \le \sqrt{\eta}N`$, the entropy potential satisfies $`z\log(H/z) \le \tfrac12 \eta \log(1/\eta) N`$.
:::

:::theorem "ovmodel_probDenseDisconnected_eq_expect_exitChain" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.probDenseDisconnected_eq_expect_exitChain") (uses := "ovmodel_logPot_le_half_mul_log")
*Proved (harmonicity).* The dense-disconnection probability equals its expectation along the half-stopped coupled chain, for every horizon.
:::

:::theorem "ovmodel_expect_logPot_exitChain_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expect_logPot_exitChain_le") (uses := "ovmodel_probDenseDisconnected_eq_expect_exitChain")
*Proved (telescoped drift).* The expected entropy potential decreases by $`q\kappa/(6N)`$ for every step spent outside the stopping region.
:::

:::theorem "ovmodel_massOf_notStop_exitChain_antitone" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.massOf_notStop_exitChain_antitone") (uses := "ovmodel_expect_logPot_exitChain_le")
*Proved.* The mass of the live region is antitone along the half-stopped chain, because the stopping region is absorbing.
:::

:::theorem "ovmodel_deletionGraph_minDegree_tail_of_goodGraph" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.deletionGraph_minDegree_tail_of_goodGraph")
*Proved.* At the exit horizon $`\lceil N^2/8\rceil`$, a good dense graph loses so few edges that the deletion graph has minimum degree at least $`\varepsilon N/32`$, outside probability $`N e^{-\varepsilon N/32}`$.
:::

:::theorem "ovmodel_deletionGraph_disconnected_tail_of_goodGraph" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.deletionGraph_disconnected_tail_of_goodGraph") (uses := "ovmodel_deletionGraph_minDegree_tail_of_goodGraph")
*Proved.* At the exit horizon, the deletion graph is disconnected with probability at most $`2N e^{-\varepsilon N/32}`$; both tails follow from the exponential-moment bound for surviving counts in an arbitrary edge set.
:::

:::theorem "ovmodel_nearBoundaryExit_aux" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.nearBoundaryExit_aux") (uses := "ovmodel_probDenseDisconnected_eq_expect_exitChain, ovmodel_expect_logPot_exitChain_le, ovmodel_massOf_notStop_exitChain_antitone, ovmodel_deletionGraph_minDegree_tail_of_goodGraph, ovmodel_deletionGraph_disconnected_tail_of_goodGraph")
*Proved (Part C, quantitative).* From a good dense near-boundary state, with $`\kappa=\varepsilon/32`$ and a barrier $`\sqrt\eta N/2 \le H \le \sqrt\eta N`$, $`2H \le \kappa N`$,
$`\operatorname{probDenseDisconnectedFrom} \le (2+1536/(q\varepsilon))\sqrt\eta + 3N e^{-\varepsilon N/32}`$.
:::

:::theorem "ovmodel_nearBoundaryExitProp_eventually" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.nearBoundaryExitProp_eventually") (uses := "ovmodel_nearBoundaryExit_aux")
*Proved (Part C).* For fixed $`q,\varepsilon,\eta`$ with $`\eta \le e^{-2}`$, $`\eta \le 1/16`$ and $`2\sqrt\eta \le \varepsilon/32`$, the near-boundary exit bound holds for all sufficiently large $`N`$ with $`C = 2 + 1536/(q\varepsilon)`$ and $`\operatorname{err}(N) = 3N e^{-\varepsilon N/32}`$.
:::

The deterministic algebra behind the direct `P_n = s_n s_n^T` route is formalized in `EJP.P25_EJP1465.SpinProduct`: the spin matrix, Laplacian, the leading operator $`T_0 = pN(I-J/N)`, the rank-one factorization $`\Delta L\,Q = w s^T`, and the Hadamard diagonal-scaling identity. These are the exact identities used by Part B; the probabilistic epoch estimates are not asserted.

:::definition "ovmodel_spinProduct" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.SpinProduct.spinMatrix")
The spin-product matrix $`P = s s^T`, together with the all-ones matrix, the graph Laplacian $`L_A`, the leading operator $`T_0`, and $`Q = P - \mu^2 J`.
:::

:::theorem "ovmodel_deltaL_mul_Q" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.SpinProduct.deltaL_mul_Q") (uses := "ovmodel_spinProduct")
*Rank-one factorization.* $`\Delta L\,J = 0`, hence $`\Delta L\,Q = (\Delta L\,s)s^T`.
:::

:::theorem "ovmodel_hadamard_rankOne" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.SpinProduct.hadamard_rankOne") (uses := "ovmodel_spinProduct")
*Hadamard diagonal scaling.* $`A \odot (w s^T) = \operatorname{diag}(w)\,A\,\operatorname{diag}(s)`.
:::

:::definition "ovmodel_Bphi" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.SpinProduct.Bphi") (uses := "ovmodel_spinProduct")
The weighted centered spin-product average $`B_\phi = \sum_n w_n\,\phi_n\phi_n^T`, with $`\phi_n = s_n - \mu_n 1` and weights $`w_n = 1/(L d_n)`; the module also defines $`B_Q` and $`\Psi = \sum_n w_n\mu_n\phi_n`.
:::

:::theorem "ovmodel_Bphi_telescoping" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.SpinProduct.Bphi_telescoping") (uses := "ovmodel_Bphi, ovmodel_spinProduct")
*`B_φ` telescoping (cross-multiplied form).* If the one-step spin-product difference is the expanded drift plus a martingale increment, then
$`(q p N L)\,B_\phi = -\text{boundary} + M + 2q\,\text{diagonal} - (q/2)\,\Delta L`.
:::

:::theorem "ovmodel_l2_opNorm_hadamard_rankOne_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.l2_opNorm_hadamard_rankOne_le") (uses := "ovmodel_spinProduct")
*Rank-one spectral Schur bound.* For the rank-one matrix $`w s^T`, $`\|A \odot (w s^T)\| \le \|A\|\,\|w\|\,\|s\|` in the $`\ell^2\to\ell^2` operator norm. This is the rank-one specialization of the general Schur multiplier bound in `google-deepmind/formal-papers` (`PaperLib/Analysis/Matrix/HadamardProduct.lean`, commit `e40841e`), whose proof depends on TauCeti; the rank-one case is proved here from `Matrix.l2_opNorm_diagonal` and `Matrix.l2_opNorm_mul`.
:::

:::theorem "ovmodel_l2_opNorm_hadamard_deltaL_Q_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.l2_opNorm_hadamard_deltaL_Q_le") (uses := "ovmodel_l2_opNorm_hadamard_rankOne_le, ovmodel_deltaL_mul_Q")
*`C_H` rank-one estimate.* Since $`\Delta L\,Q = w s^T`, the spectral norm of $`A \odot (\Delta L\,Q)` is at most $`\|A\|\,\|w\|\,\|s\|`.
:::

:::definition "ovmodel_GoodGraph" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.GoodGraph")
The Part B good-graph invariant: degree regularity $`|d(v)-p(N-1)| \le \gamma_t pN` and the spectral bound $`\|A-pJ\| \le \gamma pN`, with $`p=|E|/\binom N2`.
:::

:::definition "ovmodel_bootstrapStop" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.bootstrapStop") (uses := "ovmodel_GoodGraph")
The stopping region of the epoch bootstrap: absorption, sparsity $`|E|<\varepsilon\binom N2`, near-boundary $`Z^{\min}\le\eta N`, or failure of the good-graph invariant.
:::

:::definition "ovmodel_GoodGraphSchedule" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.GoodGraphSchedule")
A nondecreasing, $`N`-indexed good-graph schedule: $`\gamma_s(N,k)\le\gamma_s(N,k+1)` and $`\gamma_{t,s}(N,k)\le\gamma_{t,s}(N,k+1)`. The monotonicity gives $`G_k\subseteq G_{k+1}` via {bpref "ovmodel_GoodGraph_mono"}[monotonicity of the good-graph invariant].
:::

:::theorem "ovmodel_GoodGraph_mono" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.GoodGraph.mono") (uses := "ovmodel_GoodGraph")
*Proved.* The good-graph invariant is monotone in the two error parameters: if $`\gamma\le\gamma'` and $`\gamma_t\le\gamma_t'`, then $`G(\gamma,\gamma_t)\subseteq G(\gamma',\gamma_t')`.
:::

:::definition "ovmodel_GoodGraphEnvelope" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.GoodGraphEnvelope")
The schedule stays below the outer envelope up to epoch $`K`: $`\gamma_s(N,k)\le\gamma_{\max}` and $`\gamma_{t,s}(N,k)\le\gamma_{t,\max}` for all $`k\le K`. This gives $`G_K\subseteq G_{\max}` and hence $`\neg G_{\max}\subseteq\neg G_K`.
:::

:::definition "ovmodel_OneEpochBootstrapProp" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.OneEpochBootstrapProp") (uses := "ovmodel_GoodGraph, ovmodel_bootstrapStop")
*OPEN per-epoch input, nested schedule.* The outer envelope $`(\gamma_{\max},\gamma_{t,\max})` defines the time-homogeneous stopped kernel. The inner schedule $`\gamma_s(N,k),\gamma_{t,s}(N,k)` is nondecreasing in $`k` at fixed $`N`. From a state in $`G_k` and outside the stopping region, one epoch lands outside $`G_{k+1}` with mass at most `err N`. The nested schedule is necessary because the Gronwall recursion is expanding: a single fixed envelope cannot be preserved across epochs.
:::

:::definition "ovmodel_NearBoundaryExitProp" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.NearBoundaryExitProp") (uses := "ovmodel_GoodGraph, ovmodel_NearBoundaryRegular")
*OPEN Part C input.* From a good, dense, near-boundary state, the terminal mass of dense disconnected states is at most $`C\sqrt{\eta}+o(1)`. The deterministic cut bridge is in {bpref "ovmodel_nearBoundary_connected_of_deletions"}[the near-boundary exit]; this probabilistic estimate is not proved here.
:::

:::theorem "ovmodel_cut_card_ge_of_goodGraph" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.cut_card_ge_of_goodGraph") (uses := "ovmodel_GoodGraph")
*Proved.* If $`s` is good at density at least $`\varepsilon`, then every $`S` with $`|S|\le N/2` has at least $`(\varepsilon/8)N|S|` cut edges. The proof combines the degree-regularity lower bound on $`\sum_{v\in S} d(v)` with the spectral upper bound on the internal-edge quadratic form $`1_S^\top(A-pJ)1_S`. The cut count is bridged to the matrix expression by the generic double-count {bpref "ejp_lib_cutEdges"}[the cut-edge sum].
:::

:::theorem "ovmodel_connected_of_goodGraph_dense" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.connected_of_goodGraph_dense") (uses := "ovmodel_cut_card_ge_of_goodGraph")
*Proved.* A good graph at density at least $`\varepsilon` is connected. If it were disconnected, the smaller side $`T` of a component cut would satisfy $`|T|\le N/2` and have no cut edges; {bpref "ovmodel_cut_card_ge_of_goodGraph"}[the cut bound] gives $`(\varepsilon/8)N|T|\le0`, impossible for nonempty $`T`. No minimum-degree input is needed. In particular, every absorbed dense disconnected state lies in the bad region $`\neg\mathrm{GoodGraph}`.
:::

:::theorem "ovmodel_massOf_iterate_le_stopped" (parent := "near_boundary") (lean := "EJP.Lib.Probability.massOf_iterate_le_stopped") (uses := "ovmodel_OneEpochBootstrapProp, ovmodel_NearBoundaryExitProp")
*Proved (generic).* Finite-horizon first-entry comparison: if a kernel $`K` is frozen on a stopping set and agrees with the original kernel $`P` off it, and the stopping set splits into a bad part (terminal mass $`\le1`), a near part (terminal mass $`\le C_b`), and a zero part (terminal mass $`0`), then the horizon-$`n` mass of the dense-disconnected set under $`P` is at most the stopped mass on the bad part plus $`C_b` times the stopped mass on the near part. No strong Markov property is used; the proof is a direct induction on the horizon.
:::

:::theorem "ovmodel_massOf_bad_le_epochs" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.massOf_bad_le_epochs") (uses := "ovmodel_OneEpochBootstrapProp")
*Proved, nested schedule.* From a state in $`G_0` and outside the stopping region, after $`K` epochs of length $`L(N)` the stopped kernel has mass at most $`K\cdot\mathrm{err}(N)` on $`\neg G_K`. The induction uses $`G_k\subseteq G_{k+1}`: states in $`G_k` that are stopped are frozen inside $`G_{k+1}`, states in $`G_k` that are active contribute at most `err N`, and states outside $`G_k` contribute at most their total mass, which is the previous bound.
:::

:::theorem "ovmodel_massOf_stopped_add_le" (parent := "near_boundary") (lean := "EJP.Lib.Probability.massOf_stopped_add_le") (uses := "ovmodel_massOf_iterate_le_stopped")
*Proved (generic tail comparison).* If a kernel is frozen on `stop` and `Bad ⊆ stop`, then the bad mass at any later time is at most the bad mass at time $`T` plus the mass outside `stop` at time $`T`. This is the tail step that turns the finite-horizon bound into a uniform-in-time bound.
:::

:::theorem "ovmodel_massOf_stopped_bad_mono" (parent := "near_boundary") (lean := "EJP.Lib.Probability.massOf_stopped_bad_mono") (uses := "ovmodel_bootstrapStop")
*Proved (generic monotonicity).* For a kernel frozen on `stop` and `Bad ⊆ stop`, the bad mass is monotone in time. This lets the finite-horizon bound at time $`T` control every earlier horizon $`n\le T`, while {bpref "ovmodel_massOf_stopped_add_le"}[the tail comparison] controls $`n=T+m`.
:::

:::theorem "ovmodel_iterateKernel_stopped_le_of_not_mem" (parent := "near_boundary") (lean := "EJP.Lib.Probability.iterateKernel_stopped_le_of_not_mem") (uses := "ovmodel_massOf_stopped_add_le")
*Proved (generic pointwise dominance).* If a kernel is frozen on `stop` and agrees with the original kernel off `stop`, then for every state `u` outside `stop`, the mass at `u` under the stopped kernel is at most the mass under the original kernel. This is the pointwise comparison behind the tail bound.
:::

:::theorem "ovmodel_coupledChain_notAbsorbed_delLt_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.coupledChain_notAbsorbed_delLt_le") (uses := "ovmodel_partition")
*Proved (binomial domination).* The unabsorbed coupled mass truncated at deletion count $`m` is at most the binomial lower tail $`\sum_{k<m}\mathrm{Bin}(n,1-q)(k)`. The proof groups the mass by the exact deletion count and uses `notAbsAt_mass_le_binom`.
:::

:::theorem "ovmodel_massOf_stopped_compl_le_binom_lower_tail" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.massOf_stopped_compl_le_binom_lower_tail") (uses := "ovmodel_iterateKernel_stopped_le_of_not_mem, ovmodel_coupledChain_notAbsorbed_delLt_le")
*Proved (tail bridge).* The stopped-kernel mass outside the stopping region is at most the binomial lower tail below $`(1-\varepsilon)\binom N2`$. The proof composes pointwise dominance with the coupled-chain marginal: a non-stopped state is not absorbed and not sparse, so edge-plus-deletion conservation forces the deletion count below $`(1-\varepsilon)\binom N2`$, and the truncated unabsorbed mass is binomial-dominated.
:::

:::theorem "ovmodel_expect_stepPMF_edges_card" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expect_stepPMF_edges_card")
*Proved (one-step drift).* The expected change of the surviving edge count in one voter step is $`-(1-q)`$. This is the first unconditional finite-sum input to the Part B epoch estimate.
:::

:::theorem "ovmodel_laplacian_mulVec_spinVec" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.laplacian_mulVec_spinVec")
*Proved (Laplacian identity).* For the $\pm1$ spin vector, $`L_{A_n} s_n = 2 d_D s_n` entrywise, where $`d_D` is the discordant degree. This is the key algebraic identity behind the spin-product drift.
:::

:::theorem "ovmodel_expect_stepPMF_spinVec" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expect_stepPMF_spinVec") (uses := "ovmodel_laplacian_mulVec_spinVec")
*Proved (spin-vector drift).* $`\mathbb E[s_{n+1} - s_n \mid \mathcal F_n] = -\frac{q}{2 d_n} L_{A_n} s_n` entrywise. Summing over vertices gives $`\mathbb E[\mu_{n+1} - \mu_n] = 0`.
:::

:::theorem "ovmodel_expect_stepPMF_spinProd" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expect_stepPMF_spinProd") (uses := "ovmodel_laplacian_mulVec_spinVec")
*Proved (exact spin-product drift, (6.4)).* $`\mathbb E[P_{n+1} - P_n \mid \mathcal F_n] = -\frac{q}{2 d_n}(L_n P_n + P_n L_n) + \frac{2q}{d_n}\operatorname{diag}(d_D)`$, on and off the diagonal. This is the exact one-step equation at the heart of the direct $`P_n = s_n s_n^\top`$ telescoping.
:::

:::theorem "ovmodel_expect_stepPMF_adjMatrix" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expect_stepPMF_adjMatrix") (uses := "ovmodel_expect_stepPMF_edges_card")
*Proved (adjacency drift).* The entrywise expected one-step change of the adjacency matrix is $`-((1-q)/|D|)\,\mathrm{discAdjMatrix}(s)`, where $`D` is the discordant edge set. This is the matrix drift (1.1) consumed by the operator-norm epoch estimate.
:::

:::theorem "ovmodel_expectMatrix_mul" (parent := "near_boundary") (lean := "EJP.Lib.Probability.expectMatrix_mul_left") (uses := "ovmodel_expect_stepPMF_adjMatrix")
*Proved (linearity).* Left and right matrix multiplication pass through `expectMatrix`. This is the algebraic step that lets $`\Pi_\perp`$ conjugation be pulled outside the one-step expectation.
:::

:::definition "ovmodel_piPerp" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.piPerp")
The centering projector $`\Pi_\perp = I - \frac1N J`.
:::

:::definition "ovmodel_phiMatrix" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.phiMatrix") (uses := "ovmodel_piPerp")
The centered spin-product matrix $`\phi_n\phi_n^\top = \Pi_\perp s_n s_n^\top \Pi_\perp`.
:::

:::theorem "ovmodel_graphLaplacian_mul_piPerp" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.graphLaplacian_mul_piPerp")
*Proved.* The graph Laplacian annihilates the all-ones direction, so $`L_{A_n}\Pi_\perp = L_{A_n}`$ (and $`\Pi_\perp L_{A_n} = L_{A_n}`$).
:::

:::theorem "ovmodel_expect_stepPMF_phiMatrix" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expect_stepPMF_phiMatrix") (uses := "ovmodel_expect_stepPMF_spinProd, ovmodel_graphLaplacian_mul_piPerp")
*Proved (exact centered drift, (6.42)).* Conjugating the exact spin-product drift by $`\Pi_\perp`$ gives $`\mathbb E[\phi_{n+1}\phi_{n+1}^\top - \phi_n\phi_n^\top \mid \mathcal F_n] = -\frac{q}{2d_n}(L_n P_n + P_n L_n) + \frac{2q}{d_n}\Pi_\perp\operatorname{diag}(d_D)\Pi_\perp`$.
:::

:::theorem "ovmodel_expect_stepPMF_meanSpin" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expect_stepPMF_meanSpin") (uses := "ovmodel_expect_stepPMF_spinVec")
*Proved (mean-spin martingale).* Summing the spin-vector drift over vertices and using $`\sum_i (L_n s_n)_i = 0`$ gives $`\mathbb E[\mu_{n+1} - \mu_n \mid \mathcal F_n] = 0`$.
:::

:::theorem "ovmodel_expect_stepPMF_muPhi" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expect_stepPMF_muPhi") (uses := "ovmodel_expect_stepPMF_meanSpin")
*Proved (mean-phi drift).* The exact one-step drift of $`\mu_n \phi_n(i)`$, including the single-flip covariation term $`\frac{2q}{Nd_n}(d_D(i) - 2d_n/N)`$.
:::

:::theorem "ovmodel_expect_stepPMF_rowZ" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expect_stepPMF_rowZ") (uses := "ovmodel_expect_stepPMF_spinVec")
*Proved (row-Z drift).* The exact one-step drift of the degree-recursion row functional $`s_n(v)\sum_i a_i \phi_n(i)`$. Together with the spun-product drift, this closes the parallel degree recursion.
:::

:::definition "ovmodel_pathPMF" (parent := "near_boundary") (lean := "EJP.Lib.Probability.pathPMF")
The finite path distribution of $`L`$ kernel steps, as a `PMF` on $`\mathrm{Fin}(L+1)\to\alpha`$. This is the path-space adapter that keeps the discrete concentration interface free of measure-theoretic filtrations.
:::

:::theorem "ovmodel_pathPMF_map_last" (parent := "near_boundary") (lean := "EJP.Lib.Probability.pathPMF_map_last") (uses := "ovmodel_pathPMF")
*Proved.* The endpoint marginal of the path distribution is the iterated kernel: $`(\\mathrm{pathPMF}\\ K\\ L\\ s_0).\\mathrm{map}(\\omega\\mapsto\\omega(\\mathrm{last}\\,L)) = K^L s_0`$. This is the bridge from the discrete path interface back to `chainPMF`.
:::

:::definition "ovmodel_DiscreteMatrixFreedmanStatement" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.External.DiscreteMatrixFreedmanStatement") (uses := "ovmodel_pathPMF, ovmodel_MatrixFreedmanStatement")
*EXTERNAL INPUT, discrete form.* Matrix Freedman for a finite Markov kernel, with Markov-step increments $`Y_n(s,t')`$, zero conditional mean, a support-restricted uniform bound, and a support-restricted predictable quadratic variation bound. This is the interface consumed by the epoch martingale layer; it is not proved here.
:::

:::definition "ovmodel_stoppedIncrement" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.stoppedIncrement")
The stopped increment: set to zero on the bootstrap stopping region, otherwise the given state-dependent matrix increment.
:::

:::theorem "ovmodel_expectMatrix_stoppedIncrement_of_stop" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expectMatrix_stoppedIncrement_of_stop") (uses := "ovmodel_stoppedIncrement, ovmodel_bootstrapStop")
*Proved.* On the stopping region the stopped kernel is `pure s` and the stopped increment is zero, so its expectation is zero.
:::

:::theorem "ovmodel_expectMatrix_stoppedIncrement_of_not_stop" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expectMatrix_stoppedIncrement_of_not_stop") (uses := "ovmodel_stoppedIncrement")
*Proved.* Off the stopping region the stopped increment agrees with the original increment.
:::

:::theorem "ovmodel_chain_dense_le_uniform_epoch_bound" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.chain_dense_le_uniform_epoch_bound") (uses := "ovmodel_massOf_iterate_le_stopped, ovmodel_massOf_stopped_bad_mono, ovmodel_massOf_stopped_add_le, ovmodel_massOf_bad_le_epochs, ovmodel_massOf_stopped_compl_le_binom_lower_tail")
*Proved (uniform in time).* For every horizon $`n`, the dense-disconnected mass of the original chain is at most $`K\cdot\mathrm{err}(N)`$ plus the binomial lower tail plus $`C\sqrt{\eta}+\mathrm{err}(N)`$. The proof splits on $`n\le T`$ (monotonicity of the frozen bad mass) and $`n=T+m`$ (the stopped-kernel tail comparison).
:::

:::theorem "ovmodel_probDenseDisconnected_le_probDisconnected" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.probDenseDisconnected_le_probDisconnected")
*Proved.* The terminal dense-disconnected mass is at most the terminal disconnected mass, since the dense-disconnected states are a subset of the disconnected states.
:::

:::theorem "ovmodel_tendsto_massOf_chain_absorbed" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.tendsto_massOf_chain_absorbed")
*Proved (monotone convergence).* The mass of a finite set of absorbed states converges to the sum of their terminal masses. This is the glue lemma that removes the separate `hSplit` decomposition.
:::

:::theorem "ovmodel_probDenseDisconnected_le_uniform_epoch_bound" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.probDenseDisconnected_le_uniform_epoch_bound") (uses := "ovmodel_chain_dense_le_uniform_epoch_bound, ovmodel_tendsto_massOf_chain_absorbed")
*Proved (terminal bound).* The terminal dense-disconnected probability is at most the uniform epoch bound, by passing the finite-horizon bound to the limit. This eliminates `hSplit`.
:::

:::theorem "ovmodel_probDenseDisconnected_le_chainDense_add_binom_tail" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.probDenseDisconnected_le_chainDense_add_binom_tail") (uses := "ovmodel_probDenseDisconnected_le_probDisconnected, ovmodel_partition")
*Proved (finite-horizon bridge).* The terminal dense-disconnected probability is at most the horizon-$`n`$ dense mass plus the binomial upper tail of the deletion count and the walk survival probability. This is the finite-horizon variant of {bpref "ovmodel_probDisconnected_le_dense_add_binom_tail"}[the dense/deletion/survival split].
:::

:::theorem "ovmodel_noDenseDisconnection_of_epoch_and_boundary" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.noDenseDisconnection_of_epoch_and_boundary") (uses := "ovmodel_chain_dense_le_uniform_epoch_bound, ovmodel_probDenseDisconnected_le_chainDense_add_binom_tail, ovmodel_NoDenseDisconnection")
*CONDITIONAL CLOSURE, not an unconditional proof.* This assembles the proved epoch chain into `NoDenseDisconnection` modulo the two explicit Props: {bpref "ovmodel_OneEpochBootstrapProp"}[the one-epoch bootstrap] and {bpref "ovmodel_NearBoundaryExitProp"}[the near-boundary exit], together with the schedule/envelope/initial-state hypotheses and the numerical inequality on the proved uniform bound. The measure-theoretic glue (`hSplit`) has been eliminated by {bpref "ovmodel_probDenseDisconnected_le_uniform_epoch_bound"}[the terminal-bound monotone-convergence lemma]. *The conjectures remain OPEN*: the two Props are not yet discharged.
:::

:::theorem "ovmodel_chain_dense_le_epoch_bound" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.chain_dense_le_epoch_bound") (uses := "ovmodel_massOf_iterate_le_stopped, ovmodel_massOf_bad_le_epochs, ovmodel_connected_of_goodGraph_dense")
*Proved (finite horizon, nested schedule).* Combining the first-entry comparison, the nested multi-epoch bound, the envelope inclusion $`\neg G_{\max}\subseteq\neg G_K`, and the deterministic zero-region facts (sparsity is forward-invariant; absorbed non-dense-disconnected states are fixed), the dense-disconnected mass after $`K` epochs is at most $`K\cdot\mathrm{err}(N)+C\sqrt{\eta}+\mathrm{err}(N)`. Sending $`N\to\infty` at fixed $`\eta`, then $`\eta\to0`, gives {bpref "ovmodel_NoDenseDisconnection"}[no dense disconnection], hence Conjectures 4.1 and the corrected 4.2.
:::

:::definition "ovmodel_MatrixFreedmanStatement" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.External.MatrixFreedmanStatement")
*EXTERNAL INPUT, not proved.* The finite-horizon norm form of Tropp's Matrix Freedman inequality, with the predictable quadratic variation left abstract. Mirrors `measureReal_exists_le_norm_sum_ge_and_quadVar_le` in [PaperLib MatrixFreedman](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Probability/Martingale/MatrixFreedman.lean). The external proof depends on TauCeti; this is a `Prop` hypothesis, not an axiom.
:::

:::definition "ovmodel_LiebConcavityStatement" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.External.LiebConcavityStatement")
*EXTERNAL INPUT, not proved.* Lieb concavity: for symmetric real $`H`, $`P \mapsto \operatorname{tr}(\exp(H+P))` is concave on positive-definite matrices. Mirrors `Matrix.concaveOn_trace_exp_add_cfc_log_real` and `Matrix.integral_trace_exp_add_le_real` in [PaperLib LiebConcavity](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Analysis/Matrix/LiebConcavity.lean). The external proof depends on TauCeti; this is a `Prop` hypothesis, not an axiom.
:::

:::definition "ovmodel_SchurOperatorNormStatement" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.External.SchurOperatorNormStatement")
*EXTERNAL INPUT, general form.* The spectral Hadamard bound $`\|A \odot B\| \le \|A\|\,\|B\|`. Mirrors `Matrix.l2_opNorm_hadamard_le` in [PaperLib HadamardProduct](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Analysis/Matrix/HadamardProduct.lean). The rank-one case is proved locally in {bpref "ovmodel_l2_opNorm_hadamard_rankOne_le"}[the rank-one Schur bound].
:::

:::theorem "ovmodel_Bphi_norm_bound_l2" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.Bphi_norm_bound_l2") (uses := "ovmodel_Bphi_norm_bound")
*Spectral-norm `B_phi` bound.* The conditional four-term `B_phi` estimate, with the abstract seminorm instantiated by mathlib's scoped `Matrix.Norms.L2Operator` norm.
:::

:::theorem "ovmodel_Bphi_norm_bound" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.SpinProduct.Bphi_norm_bound") (uses := "ovmodel_Bphi_telescoping")
*`B_φ` norm bound.* For any abstract submultiplicative seminorm, the telescoping identity gives the conditional four-term estimate underlying Lemma 6.5.
:::

:::theorem "ovmodel_BQ_eq_Bphi_add" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.SpinProduct.BQ_eq_Bphi_add") (uses := "ovmodel_Bphi, ovmodel_spinProduct")
*Weighted decomposition.* $`B_Q = B_\phi + 1\Psi^T + \Psi 1^T`.
:::

:::theorem "ovmodel_rowSum_deltaL_Q_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.SpinProduct.rowSum_deltaL_Q_le") (uses := "ovmodel_deltaL_mul_Q, ovmodel_hadamard_rankOne")
*Row-sum `C_H` bound.* For a spin vector with $`|s_j| \le 1`, the row sum of $`A \odot (\Delta L\,Q)` is at most $`|(\Delta L\,s)_i|` times the row sum of $`|A|`. This is the deterministic row-level estimate used in the proposed degree closure.
:::

The one-step drifts above are exact but conditional; the epoch step turns them into a
statement about the endpoint. The deterministic half is an unconditional perturbation
transfer for the two good-graph invariants, and the probabilistic half is a single named
concentration interface. Everything between them is proved: what remains open is the five
Freedman applications that supply the interface, and the telescoping identity that turns
their five events into the endpoint perturbation bound.

:::definition "ovmodel_EpochConcGood" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.EpochConcGood")
The net one-epoch perturbation: the endpoint adjacency differs from the start adjacency by
the density change times $`J` up to $`\delta_A` in operator norm, and every degree differs
from the density-implied degree by at most $`\delta_d` after subtracting the density change.
This is the path-level event that the deterministic transfer consumes.
:::

:::theorem "ovmodel_goodGraph_of_perturbation" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.goodGraph_of_perturbation") (uses := "ovmodel_EpochConcGood, ovmodel_GoodGraph")
*Proved (deterministic transfer).* If $`s` is good with constants $`(\gamma,\gamma_t)`$ and the
net perturbation is at most $`(\delta_A,\delta_d)`$, then $`s'`$ is good with $`(\gamma',\gamma_t')`$
whenever the two Gronwall inequalities
$`\gamma p_s N + \delta_A \le \gamma' p_{s'} N`$ and
$`\gamma_t p_s N + \delta_d \le \gamma_t' p_{s'} N`$ hold. The proof splits each invariant into
the perturbation plus the old invariant and applies the triangle inequality in $`\mathbb R`$
and in the spectral norm.
:::

:::theorem "ovmodel_endpoint_goodGraph_of_epochConcGood" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.endpoint_goodGraph_of_epochConcGood") (uses := "ovmodel_goodGraph_of_perturbation")
*Proved (endpoint closure).* The state-level form of the transfer: a good start plus
`EpochConcGood` plus the two Gronwall inequalities places the endpoint in the next good set.
:::

:::definition "ovmodel_EpochMartingaleGood" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.EpochMartingaleGood")
The conjunction of the five path-level concentration events (deletion matrix, deleted
degrees, the centered spin-product martingale, the mean-phi martingale, and the row-sum
martingales). Each conjunct is an abstract predicate on paths, to be supplied by one
application of the discrete matrix Freedman interface.
:::

:::theorem "ovmodel_massOf_not_epochMartingaleGood_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.massOf_not_epochMartingaleGood_le") (uses := "ovmodel_EpochMartingaleGood, ovmodel_massOf_union_le")
*Proved (union bound).* The mass of the complement of the five-fold conjunction is at most
the sum of the five complement masses. The proof iterates the finite union bound four times;
no measurability or independence is needed.
:::

:::definition "ovmodel_EpochConcGoodMassBound" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.EpochConcGoodMassBound") (uses := "ovmodel_EpochConcGood, ovmodel_pathPMF, ovmodel_oneEpochBootstrapProp_of_epochConcGood")
*OPEN concentration interface.* For every epoch $`k`, every $`N`$, and every good start
$`s_0`$ outside the stopping region, the stopped path distribution puts mass at most
$`\mathrm{err}(N)`$ on paths whose endpoint is not `EpochConcGood` measured from $`s_0`$.
The perturbation tolerances $`\delta_A(N,k)`$ and $`\delta_d(N,k)`$ carry the epoch index, because
the per-epoch error scales with the current good-graph constant and the Gronwall recursion
is multiplicative. This is the single input that the five Freedman applications must
supply; it is stated as a `Prop`, not an axiom and not a proof.
:::

:::theorem "ovmodel_epochConcGoodMassBound_of_five" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.epochConcGoodMassBound_of_five") (uses := "ovmodel_EpochConcGoodMassBound, ovmodel_massOf_not_epochMartingaleGood_le")
*Proved (reduction to five events plus teleology).* If failure of `EpochConcGood` forces
failure of one of the five concentration events, and the five-fold failure has mass at most
$`\mathrm{err}(N)`$ from every good, non-stopped start, then `EpochConcGoodMassBound` holds.
The deterministic teleology is an explicit hypothesis here; it is the telescoping step that
is not yet proved.
:::

:::theorem "ovmodel_oneEpochBootstrapProp_of_epochConcGood" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.oneEpochBootstrapProp_of_epochConcGood") (uses := "ovmodel_EpochConcGoodMassBound, ovmodel_endpoint_goodGraph_of_epochConcGood, ovmodel_pathPMF_map_last")
*Proved (conditional one-epoch bootstrap).* `OneEpochBootstrapProp` follows from
`EpochConcGoodMassBound` and the per-epoch Gronwall inequalities, with the Gronwall
hypothesis now restricted to endpoints reachable within the epoch's edge-drop budget. The
proof rewrites the iterated-kernel endpoint mass as a path mass via the endpoint marginal,
splits the bad endpoints into concentration failures and unreachable endpoints (the latter
have zero mass), shows that a reachable bad endpoint which is `EpochConcGood` from the
start would contradict the deterministic endpoint closure, and bounds the remaining mass
by the concentration interface.
:::

:::theorem "ovmodel_pathPMF_support_zero" (parent := "near_boundary") (lean := "EJP.Lib.Probability.pathPMF_support_zero") (uses := "ovmodel_pathPMF")
*Proved (path head).* Every path in the support of the path distribution starts at its
initial state. The proof is an induction on the horizon using the support lemmas for
`bind` and `map`.
:::

:::theorem "ovmodel_massOf_pathPMF_head_ne" (parent := "near_boundary") (lean := "EJP.Lib.Probability.massOf_pathPMF_head_ne") (uses := "ovmodel_pathPMF_support_zero")
*Proved (zero mass off the head).* Paths whose head is not the initial state have zero
mass under the path distribution. This is what lets the epoch step work on the full finite
path space instead of a support-restricted subtype.
:::

:::theorem "ovmodel_massOf_union_le" (parent := "near_boundary") (lean := "EJP.Lib.Probability.massOf_union_le")
*Proved (finite union bound).* For a `PMF` on a finite type and two finite sets,
$`\mathrm{mass}(s \cup t) \le \mathrm{mass}(s) + \mathrm{mass}(t)`$. This is the generic
real-valued union bound used by the five-event concentration layer.
:::

The drift layer is now packaged as five Markov-step increments and fed to the discrete
Freedman interface. Each increment is the one-step change of an epoch observable minus its
exact conditional mean, so the cumulative sum is a martingale increment. The predictable
quadratic variation is derived from the jump size alone.

:::theorem "ovmodel_l2_opNorm_le_sum_abs" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.l2_opNorm_le_sum_abs")
*Proved.* The spectral norm of a real square matrix is at most its entrywise absolute sum.
:::

:::theorem "ovmodel_l2_opNorm_discAdjMatrix_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.l2_opNorm_discAdjMatrix_le") (uses := "ovmodel_l2_opNorm_le_sum_abs")
*Proved.* The spectral norm of the discordant adjacency matrix is at most twice the number of discordant edges.
:::

:::definition "ovmodel_incA" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.incA")
The centered-adjacency martingale increment: the one-step adjacency change minus its exact conditional mean.
:::

:::theorem "ovmodel_expectMatrix_incA" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expectMatrix_incA") (uses := "ovmodel_incA")
*Proved.* The centered-adjacency increment has zero conditional mean.
:::

:::definition "ovmodel_incDegH" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.incDegH")
The drift-subtracted degree increment, a scalar matrix.
:::

:::theorem "ovmodel_expect_stepPMF_degree" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expect_stepPMF_degree")
*Proved.* The expected one-step change of a vertex degree is the negative discordant degree at that vertex, scaled by the per-edge deletion probability.
:::

:::theorem "ovmodel_expectMatrix_incDegH" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expectMatrix_incDegH") (uses := "ovmodel_incDegH, ovmodel_expect_stepPMF_degree")
*Proved.* The degree increment has zero conditional mean.
:::

:::definition "ovmodel_incPhiPhi" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.incPhiPhi")
The drift-subtracted centered spin-product increment.
:::

:::theorem "ovmodel_expectMatrix_incPhiPhi" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expectMatrix_incPhiPhi") (uses := "ovmodel_incPhiPhi, ovmodel_expect_stepPMF_phiMatrix")
*Proved.* The centered spin-product increment has zero conditional mean.
:::

:::definition "ovmodel_incMuPhi" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.incMuPhi")
The drift-subtracted mean-phi increment.
:::

:::theorem "ovmodel_expectMatrix_incMuPhi" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expectMatrix_incMuPhi") (uses := "ovmodel_incMuPhi, ovmodel_expect_stepPMF_muPhi")
*Proved.* The mean-phi increment has zero conditional mean.
:::

:::definition "ovmodel_incRowZ" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.incRowZ")
The drift-subtracted row-Z increment.
:::

:::theorem "ovmodel_expectMatrix_incRowZ" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expectMatrix_incRowZ") (uses := "ovmodel_incRowZ, ovmodel_expect_stepPMF_rowZ")
*Proved.* The row-Z increment has zero conditional mean.
:::

:::theorem "ovmodel_norm_sum_expectMatrix_mul_self_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_sum_expectMatrix_mul_self_le") (uses := "ovmodel_DiscreteMatrixFreedmanStatement")
*Proved.* Symmetric increments bounded by a jump size have predictable quadratic variation at most the horizon times the square of the jump size.
:::

:::definition "ovmodel_FreedmanWitness" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.FreedmanWitness")
The data for one Freedman application: the increment, its jump bound, symmetry, and the zero-mean proof against the one-step kernel.
:::

:::theorem "ovmodel_mass_freedman_stopped_tail_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_freedman_stopped_tail_le") (uses := "ovmodel_FreedmanWitness, ovmodel_DiscreteMatrixFreedmanStatement, ovmodel_norm_sum_expectMatrix_mul_self_le")
*Proved.* One Freedman application to the stopped kernel, with the variation hypothesis derived from the jump bound.
:::

:::theorem "ovmodel_mass_eventA_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_eventA_le") (uses := "ovmodel_mass_freedman_stopped_tail_le, ovmodel_incA")
*Proved.* Freedman application A: the centered-adjacency martingale tail.
:::

:::theorem "ovmodel_mass_eventDegH_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_eventDegH_le") (uses := "ovmodel_mass_freedman_stopped_tail_le, ovmodel_incDegH")
*Proved.* Freedman application D: the scalar degree martingale tail.
:::

:::theorem "ovmodel_mass_eventPhiPhi_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_eventPhiPhi_le") (uses := "ovmodel_mass_freedman_stopped_tail_le, ovmodel_incPhiPhi")
*Proved.* Freedman application P: the centered spin-product martingale tail.
:::

:::theorem "ovmodel_mass_eventMuPhi_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_eventMuPhi_le") (uses := "ovmodel_mass_freedman_stopped_tail_le, ovmodel_incMuPhi")
*Proved.* Freedman application M: the mean-phi martingale tail.
:::

:::theorem "ovmodel_mass_eventRowZ_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_eventRowZ_le") (uses := "ovmodel_mass_freedman_stopped_tail_le, ovmodel_incRowZ")
*Proved.* Freedman application R: the row-Z martingale tail.
:::

The jump bounds are now proved for the degree increment and the centered-adjacency
increment, so those two Freedman applications are unconditional. The remaining three keep
their jump bounds as the only explicit input. The five tail bounds are assembled into the
epoch concentration mass bound.

:::theorem "ovmodel_stepPMF_support" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.stepPMF_support") (uses := "ovmodel_bootstrapStop")
*Proved.* A state reachable in one voter step is either the source state or the result of adopting one, adopting zero, or deleting one discordant edge.
:::

:::theorem "ovmodel_edges_card_support_bounds" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.edges_card_support_bounds") (uses := "ovmodel_stepPMF_support")
*Proved.* Along one supported step the edge count decreases by at most one.
:::

:::theorem "ovmodel_abs_edgeDensity_sub_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_edgeDensity_sub_le") (uses := "ovmodel_edges_card_support_bounds")
*Proved.* Along one supported step the edge density changes by at most the reciprocal of the number of possible edges.
:::

:::theorem "ovmodel_l2_opNorm_onesMatrix_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.l2_opNorm_onesMatrix_le") (uses := "ovmodel_l2_opNorm_le_sum_abs")
*Proved.* The all-ones matrix has spectral norm at most the vertex count.
:::

:::theorem "ovmodel_norm_scalarMatrix_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_scalarMatrix_le")
*Proved.* A scalar matrix has spectral norm at most the absolute value of its entry.
:::

:::theorem "ovmodel_discRowSum_bounds" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.discRowSum_bounds")
*Proved.* The discordant row sum lies between zero and the vertex count.
:::

:::theorem "ovmodel_deletionCoef_bounds" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.deletionCoef_bounds")
*Proved.* Off absorption the deletion coefficient lies in the unit interval.
:::

:::theorem "ovmodel_abs_degree_sub_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_degree_sub_le")
*Proved.* The absolute difference of two vertex degrees is at most the vertex count.
:::

:::theorem "ovmodel_norm_incDegH_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_incDegH_le") (uses := "ovmodel_incDegH, ovmodel_abs_edgeDensity_sub_le, ovmodel_discRowSum_bounds, ovmodel_deletionCoef_bounds")
*Proved (jump bound for the degree increment).* On the support of one voter step the degree increment is at most twice the vertex count plus two.
:::

:::theorem "ovmodel_norm_incA_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_incA_le") (uses := "ovmodel_incA, ovmodel_abs_edgeDensity_sub_le, ovmodel_l2_opNorm_onesMatrix_le, ovmodel_l2_opNorm_discAdjMatrix_le")
*Proved (jump bound for the centered-adjacency increment).* On the support of one voter step the centered-adjacency increment is at most twice the vertex count plus six.
:::

:::theorem "ovmodel_mass_eventDegH_le_prime" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_eventDegH_le'") (uses := "ovmodel_norm_incDegH_le, ovmodel_mass_eventDegH_le")
*Proved.* The unconditional Freedman tail for the degree increment, with the jump bound discharged.
:::

:::theorem "ovmodel_mass_eventA_le_prime" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_eventA_le'") (uses := "ovmodel_norm_incA_le, ovmodel_mass_eventA_le")
*Proved.* The unconditional Freedman tail for the centered-adjacency increment, with the jump bound discharged.
:::

:::definition "ovmodel_bAOf" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.bAOf")
The good centered-adjacency event family: the complement of the Freedman tail event.
:::

:::definition "ovmodel_bDOf" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.bDOf")
The good degree event family.
:::

:::definition "ovmodel_bPOf" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.bPOf")
The good centered spin-product event family.
:::

:::definition "ovmodel_bMOf" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.bMOf")
The good mean-phi event family.
:::

:::definition "ovmodel_bROf" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.bROf")
The good row-Z event family.
:::

:::theorem "ovmodel_epochConcGoodMassBound_of_five_freedman" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.epochConcGoodMassBound_of_five_freedman") (uses := "ovmodel_bAOf, ovmodel_EpochConcGoodMassBound")
*Proved (assembly).* The five Freedman tail bounds, with errors summed into the concentration error, feed the five-event epoch concentration mass bound. The deterministic teleology remains an explicit hypothesis.
:::

:::theorem "ovmodel_epochConcGoodMassBound_of_five_freedman_two_proved" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.epochConcGoodMassBound_of_five_freedman_two_proved") (uses := "ovmodel_mass_eventA_le_prime, ovmodel_mass_eventDegH_le_prime, ovmodel_epochConcGoodMassBound_of_five_freedman")
*Proved (assembly, two tails unconditional).* The `A` and `D` tails are explicit Freedman expressions; the `P`, `M` and `R` tails remain mass-bound hypotheses.
:::

The Gronwall hypothesis of the epoch step is now restricted to reachable endpoints:
at most one edge disappears per step, so an `L`-step endpoint has dropped at most `L`
edges. Unreachable endpoints carry zero path mass.

:::definition "ovmodel_EpochReachable" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.EpochReachable")
The edge-drop budget: the endpoint has dropped at most `L` edges relative to the start.
:::

:::theorem "ovmodel_stoppedStep_edges_card_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.stoppedStep_edges_card_le") (uses := "ovmodel_edges_card_support_bounds")
*Proved.* One step of the stopped kernel drops at most one edge.
:::

:::theorem "ovmodel_pathPMF_edges_card_reachable" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.pathPMF_edges_card_reachable") (uses := "ovmodel_EpochReachable, ovmodel_pathPMF")
*Proved.* Along a supported path of `L` steps the edge count drops by at most `L`.
:::

:::theorem "ovmodel_massOf_pathPMF_not_reachable_eq_zero" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.massOf_pathPMF_not_reachable_eq_zero") (uses := "ovmodel_pathPMF_edges_card_reachable")
*Proved.* Paths that violate the edge-drop budget have zero mass. This is what lets the epoch step restrict the Gronwall hypothesis to reachable endpoints without changing the mass bound.
:::

The exact telescoping of the increments is now formalized: consecutive differences over
a finite path sum to the endpoint difference, and the centered-adjacency increment
telescopes to the endpoint perturbation plus the discordant-edge drift.

:::theorem "ovmodel_sum_sub_succ_castSucc" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_sub_succ_castSucc")
*Proved (finite telescope).* The sum of consecutive differences over a finite path is the endpoint difference.
:::

:::theorem "ovmodel_sum_incA_eq" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_incA_eq") (uses := "ovmodel_sum_sub_succ_castSucc, ovmodel_incA")
*Proved (exact telescoping).* The cumulative centered-adjacency increment equals the endpoint perturbation plus the cumulative discordant-edge drift. This is the deterministic half of the epoch teleology.
:::

All five increments now telescope exactly: the cumulative increment equals the endpoint
observable difference plus the cumulative drift. A scalar-matrix norm identity and a
deterministic drift-control predicate then give the epoch teleology from the `A` and `D`
martingale bounds.

:::theorem "ovmodel_scalarMatrix_apply_zero" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.scalarMatrix_apply_zero")
*Proved.* A scalar matrix is determined by its single entry.
:::

:::theorem "ovmodel_sum_scalarMatrix" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_scalarMatrix")
*Proved.* A finite sum of scalar matrices is the scalar matrix of the summed entries.
:::

:::theorem "ovmodel_norm_scalarMatrix" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_scalarMatrix")
*Proved.* The spectral norm of a scalar matrix equals the absolute value of its entry.
:::

:::theorem "ovmodel_sum_incDegH_eq" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_incDegH_eq") (uses := "ovmodel_sum_sub_succ_castSucc, ovmodel_sum_scalarMatrix, ovmodel_incDegH")
*Proved (exact telescoping).* The cumulative degree increment equals the endpoint degree perturbation plus the cumulative discordant-degree drift.
:::

:::theorem "ovmodel_sum_incPhiPhi_eq" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_incPhiPhi_eq") (uses := "ovmodel_sum_sub_succ_castSucc, ovmodel_incPhiPhi")
*Proved (exact telescoping).* The cumulative centered spin-product increment equals the endpoint difference plus the cumulative Laplacian and diagonal drifts.
:::

:::theorem "ovmodel_sum_incMuPhi_eq" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_incMuPhi_eq") (uses := "ovmodel_sum_sub_succ_castSucc, ovmodel_sum_scalarMatrix, ovmodel_incMuPhi")
*Proved (exact telescoping).* The cumulative mean-phi increment equals the endpoint difference plus the cumulative drift.
:::

:::theorem "ovmodel_sum_incRowZ_eq" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_incRowZ_eq") (uses := "ovmodel_sum_sub_succ_castSucc, ovmodel_sum_scalarMatrix, ovmodel_incRowZ")
*Proved (exact telescoping).* The cumulative row-Z increment equals the endpoint difference plus the cumulative drift.
:::

:::definition "ovmodel_EpochDriftControl" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.EpochDriftControl")
The deterministic drift control: the cumulative discordant-edge drift is bounded in operator norm, and the cumulative degree drift is bounded uniformly in the vertex. This is the remaining deterministic Part B estimate.
:::

:::theorem "ovmodel_epochConcGood_of_incA_incDegH" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.epochConcGood_of_incA_incDegH") (uses := "ovmodel_sum_incA_eq, ovmodel_sum_incDegH_eq, ovmodel_EpochDriftControl")
*Proved (epoch teleology, unstopped).* If the cumulative centered-adjacency and degree sums are below their thresholds and the drift control holds, the endpoint is `EpochConcGood` with tolerances `t_A + Δ_A` and `t_d + Δ_d`. This is the deterministic implication behind `hTele`.
:::

The stopped chain has its own telescoping identity: on a supported stopped path the
stopped increments sum to the endpoint difference plus the drift of the active steps, with
the drift gated by the stopping predicate. This yields the stopped epoch teleology with the
good-start and path-support hypotheses.

:::theorem "ovmodel_pathPMF_step_mem_support" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.pathPMF_step_mem_support") (uses := "ovmodel_pathPMF")
*Proved.* Every consecutive pair of a supported path is a supported kernel step.
:::

:::theorem "ovmodel_sum_stoppedIncrement_eq" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_stoppedIncrement_eq") (uses := "ovmodel_pathPMF_step_mem_support, ovmodel_sum_sub_succ_castSucc")
*Proved (stopped telescoping).* On a supported stopped path, the stopped increments of `(f t - f s) + drift s` sum to the endpoint difference plus the gated drift sum.
:::

:::theorem "ovmodel_scalarMatrix_add_prime" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.scalarMatrix_add'")
*Proved.* Scalar matrices are additive.
:::

:::theorem "ovmodel_scalarMatrix_sub_prime" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.scalarMatrix_sub'")
*Proved.* Scalar matrices are subtractive.
:::

:::definition "ovmodel_StoppedEpochDriftControl" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.StoppedEpochDriftControl") (uses := "ovmodel_EpochDriftControl")
The gated drift control: the cumulative discordant-edge drift and the per-vertex degree drift are bounded with the stopping predicate gating each summand.
:::

:::theorem "ovmodel_epochConcGood_of_stopped_incA_incDegH" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.epochConcGood_of_stopped_incA_incDegH") (uses := "ovmodel_sum_stoppedIncrement_eq, ovmodel_StoppedEpochDriftControl")
*Proved (stopped epoch teleology).* With the good-start and path-support hypotheses, the stopped `A` and `D` martingale bounds plus the gated drift control imply `EpochConcGood` at the endpoint. This is the deterministic content of `hTele`.
:::

The degree concentration is now stated uniformly in the vertex, with a finite union
bound over the vertex set, and the assembly feeds it into the five-event epoch mass bound.
The stopped teleology yields the `hTele` implication on supported paths.

:::theorem "ovmodel_massOf_exists_le_sum" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.massOf_exists_le_sum") (uses := "ovmodel_massOf_union_le")
*Proved (finite union bound).* The mass of "some `P i` holds" is at most the sum of the masses of the `P i`.
:::

:::definition "ovmodel_bDOfAll" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.bDOfAll") (uses := "ovmodel_mass_eventDegH_le")
The good degree event family, uniform in the vertex: every vertex degree martingale stays below its threshold.
:::

:::theorem "ovmodel_epochConcGoodMassBound_of_five_freedman_all" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.epochConcGoodMassBound_of_five_freedman_all") (uses := "ovmodel_bDOfAll, ovmodel_EpochConcGoodMassBound")
*Proved (assembly, all-vertex degree event).* The five bad-set mass bounds, with the degree bound for the union over all vertices, feed the five-event epoch concentration mass bound.
:::

:::theorem "ovmodel_hTele_of_stopped_incA_incDegH" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.hTele_of_stopped_incA_incDegH") (uses := "ovmodel_epochConcGood_of_stopped_incA_incDegH, ovmodel_StoppedEpochDriftControl")
*Proved (`hTele` on supported paths).* On a supported stopped path with the same start, the five good events imply `EpochConcGood`, given the gated drift control and the threshold inequalities. This is the `hTele` implication, proved by telescoping.
:::

`hTele` is now discharged: the supported implication is lifted to the full path space
through support monotonicity of the path mass, so the concentration mass bound follows from
the five bad-set mass bounds, the gated drift control, and the threshold inequalities.

:::theorem "ovmodel_massOf_filter_mono_support" (parent := "near_boundary") (lean := "EJP.Lib.Probability.massOf_filter_mono_support")
*Proved (support monotonicity).* If two events are ordered on the support of a `PMF`, their masses are ordered. This is what lifts the supported `hTele` implication to the full path space.
:::

:::theorem "ovmodel_epochConcGoodMassBound_of_five_freedman_support" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.epochConcGoodMassBound_of_five_freedman_support") (uses := "ovmodel_epochConcGoodMassBound_of_five_freedman_all, ovmodel_hTele_of_stopped_incA_incDegH, ovmodel_massOf_filter_mono_support")
*Proved (end-to-end assembly).* The five bad-set mass bounds, the gated drift control and the threshold inequalities give `EpochConcGoodMassBound` with `hTele` no longer a hypothesis: the supported implication is lifted to the full path space by support monotonicity of the mass.
:::

The scalar increments now have their jump bounds too: the mean-spin and centered-spin
bounds give the mean-phi bound, and the same bounds plus `discDeg ≤ |D|` cancel the
deletion coefficient in the row-Z bound. Four of the five Freedman applications are
therefore unconditional.

:::theorem "ovmodel_abs_stateMeanSpin_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_stateMeanSpin_le")
*Proved.* The mean spin lies in `[-1, 1]`.
:::

:::theorem "ovmodel_abs_statePhiVec_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_statePhiVec_le") (uses := "ovmodel_abs_stateMeanSpin_le")
*Proved.* The centered spin vector has entries in `[-2, 2]`.
:::

:::theorem "ovmodel_abs_laplacian_mulVec_statePhiVec_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_laplacian_mulVec_statePhiVec_le") (uses := "ovmodel_abs_statePhiVec_le")
*Proved.* The graph Laplacian of the centered spin vector is `O(N)` entrywise.
:::

:::theorem "ovmodel_discDeg_le_discCard" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.discDeg_le_discCard")
*Proved.* The discordant degree is at most the number of discordant edges.
:::

:::theorem "ovmodel_norm_incMuPhi_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_incMuPhi_le") (uses := "ovmodel_incMuPhi, ovmodel_abs_stateMeanSpin_le, ovmodel_abs_statePhiVec_le, ovmodel_abs_laplacian_mulVec_statePhiVec_le, ovmodel_discDeg_le_discCard")
*Proved (jump bound for the mean-phi increment).* On a supported step the mean-phi increment is at most twice the vertex count plus six.
:::

:::theorem "ovmodel_norm_incRowZ_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_incRowZ_le") (uses := "ovmodel_incRowZ, ovmodel_abs_stateMeanSpin_le, ovmodel_abs_statePhiVec_le, ovmodel_abs_laplacian_mulVec_statePhiVec_le, ovmodel_discDeg_le_discCard")
*Proved (jump bound for the row-Z increment).* On a supported step the row-Z increment is at most `(6N + 8)` times the sum of the absolute weights.
:::

:::theorem "ovmodel_mass_eventMuPhi_le_prime" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_eventMuPhi_le'") (uses := "ovmodel_norm_incMuPhi_le, ovmodel_mass_eventMuPhi_le")
*Proved.* The unconditional Freedman tail for the mean-phi increment.
:::

:::theorem "ovmodel_mass_eventRowZ_le_prime" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_eventRowZ_le'") (uses := "ovmodel_norm_incRowZ_le, ovmodel_mass_eventRowZ_le")
*Proved.* The unconditional Freedman tail for the row-Z increment.
:::

All five increments now have proved support-restricted jump bounds. The matrix increment
`incPhiPhi` is handled by the spin-product, projector, diagonal and Laplacian norm bounds,
so every Freedman application in the epoch layer is unconditional in its jump hypothesis.

:::theorem "ovmodel_l2_opNorm_adjMatrix_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.l2_opNorm_adjMatrix_le") (uses := "ovmodel_l2_opNorm_le_sum_abs")
*Proved.* The spectral norm of the `0/1` adjacency matrix is at most the vertex count.
:::

:::theorem "ovmodel_norm_spinProd_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_spinProd_le")
*Proved.* The spin-product matrix has spectral norm at most the vertex count.
:::

:::theorem "ovmodel_norm_piPerp_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_piPerp_le") (uses := "ovmodel_l2_opNorm_onesMatrix_le")
*Proved.* The centering projector has spectral norm at most two.
:::

:::theorem "ovmodel_norm_diagonal_discDeg_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_diagonal_discDeg_le") (uses := "ovmodel_discDeg_le_discCard")
*Proved.* The diagonal of the discordant degree has spectral norm at most the number of discordant edges.
:::

:::theorem "ovmodel_norm_phiMatrix_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_phiMatrix_le") (uses := "ovmodel_norm_spinProd_le, ovmodel_norm_piPerp_le, ovmodel_phiMatrix")
*Proved.* The centered spin-product matrix has spectral norm at most four times the vertex count.
:::

:::theorem "ovmodel_norm_laplacian_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_laplacian_le") (uses := "ovmodel_l2_opNorm_adjMatrix_le")
*Proved.* The graph Laplacian has spectral norm at most twice the vertex count.
:::

:::theorem "ovmodel_norm_incPhiPhi_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_incPhiPhi_le") (uses := "ovmodel_incPhiPhi, ovmodel_norm_phiMatrix_le, ovmodel_norm_laplacian_le, ovmodel_norm_diagonal_discDeg_le, ovmodel_norm_piPerp_le")
*Proved (jump bound for the centered spin-product increment).* On a supported step the centered spin-product increment is at most `8N² + 8N + 8`.
:::

:::theorem "ovmodel_mass_eventPhiPhi_le_prime" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_eventPhiPhi_le'") (uses := "ovmodel_norm_incPhiPhi_le, ovmodel_mass_eventPhiPhi_le")
*Proved.* The unconditional Freedman tail for the centered spin-product increment.
:::

The stopped drift control is now proved: each gated drift step is bounded by `4` in
operator norm and by `N+1` per vertex, so the cumulative drift is at most `4L` and
`(N+1)L`. The end-to-end epoch mass bound therefore needs no drift hypothesis.

:::theorem "ovmodel_norm_gatedDriftA_step_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_gatedDriftA_step_le") (uses := "ovmodel_l2_opNorm_discAdjMatrix_le, ovmodel_l2_opNorm_onesMatrix_le, ovmodel_deletionCoef_bounds")
*Proved.* Off the stopping region one gated `A`-drift step is at most `4` in operator norm.
:::

:::theorem "ovmodel_abs_gatedDriftD_step_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_gatedDriftD_step_le") (uses := "ovmodel_discRowSum_bounds, ovmodel_deletionCoef_bounds")
*Proved.* Off the stopping region one gated degree-drift step is at most `N+1`.
:::

:::theorem "ovmodel_isAbsorbed_of_le_one" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.isAbsorbed_of_le_one")
*Proved.* For `N ≤ 1` every state is absorbed.
:::

:::theorem "ovmodel_stoppedEpochDriftControl_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.stoppedEpochDriftControl_le") (uses := "ovmodel_norm_gatedDriftA_step_le, ovmodel_abs_gatedDriftD_step_le, ovmodel_StoppedEpochDriftControl")
*Proved.* For `N ≥ 2`, the gated drift control holds with constants `4L` and `(N+1)L`.
:::

:::theorem "ovmodel_stoppedEpochDriftControl_all" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.stoppedEpochDriftControl_all") (uses := "ovmodel_stoppedEpochDriftControl_le, ovmodel_isAbsorbed_of_le_one")
*Proved.* The gated drift control holds for every `N`, with the degenerate `N ≤ 1` case handled by absorption.
:::

:::theorem "ovmodel_hTele_of_stopped_incA_incDegH_good" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.hTele_of_stopped_incA_incDegH_good") (uses := "ovmodel_hTele_of_stopped_incA_incDegH, ovmodel_GoodGraph, ovmodel_bootstrapStop")
*Proved (`hTele`, explicit hypotheses).* The same supported implication, with the good-start and `¬ bootstrapStop` hypotheses carried explicitly so the bootstrap composition can supply them.
:::

:::theorem "ovmodel_epochConcGoodMassBound_of_five_freedman_noDrift" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.epochConcGoodMassBound_of_five_freedman_noDrift") (uses := "ovmodel_epochConcGoodMassBound_of_five_freedman_support, ovmodel_stoppedEpochDriftControl_all")
*Proved (end-to-end, no drift hypothesis).* The five bad-set mass bounds and the threshold inequalities give `EpochConcGoodMassBound`; the stopped drift control is discharged with constants `4L` and `(N+1)L`.
:::

The one-step difference bounds sharpen the two smoke-test jumps to `O(1)`: the degree
increment jumps by at most `4` and the centered-adjacency increment by at most `8` (the
paper's `R = 1` and `R = 2` after normalization). This is the first step toward a
quantitatively non-vacuous Freedman tail.

:::theorem "ovmodel_discRowSum_le_discCard" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.discRowSum_le_discCard")
*Proved.* The discordant row sum is at most the number of discordant edges (an injection into the discordant edge set).
:::

:::theorem "ovmodel_abs_degree_sub_le_one" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_degree_sub_le_one") (uses := "ovmodel_stepPMF_support")
*Proved.* Along one supported voter step the degree changes by at most one.
:::

:::theorem "ovmodel_norm_adjMatrix_sub_le_two" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_adjMatrix_sub_le_two") (uses := "ovmodel_stepPMF_support, ovmodel_l2_opNorm_le_sum_abs")
*Proved.* Along one supported voter step the adjacency matrix changes by at most two in operator norm.
:::

:::theorem "ovmodel_norm_incDegH_le_sharp" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_incDegH_le_sharp") (uses := "ovmodel_abs_degree_sub_le_one, ovmodel_abs_edgeDensity_sub_le, ovmodel_discRowSum_le_discCard")
*Proved (sharp jump).* The degree increment jumps by at most `4` on a supported step.
:::

:::theorem "ovmodel_norm_incA_le_sharp" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_incA_le_sharp") (uses := "ovmodel_norm_adjMatrix_sub_le_two, ovmodel_abs_edgeDensity_sub_le, ovmodel_norm_gatedDriftA_step_le")
*Proved (sharp jump).* The centered-adjacency increment jumps by at most `8` on a supported step.
:::

:::theorem "ovmodel_norm_incDegH_le_two" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_incDegH_le_two") (uses := "ovmodel_stepPMF_support, ovmodel_incDegH, ovmodel_discRowSum_le_discCard, ovmodel_deletionCoef_bounds")
*Proved (sharp jump, `R = 2`).* The signed one-step analysis gives `|Δdeg − (N−1)Δp| ≤ 1` and `|c(discRowSum − (d/C)(N−1))| ≤ 1`, so the degree increment jumps by at most `2`.
:::

:::theorem "ovmodel_mass_eventDegH_le_two" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_eventDegH_le_two") (uses := "ovmodel_norm_incDegH_le_two, ovmodel_mass_eventDegH_le")
*Proved.* The Freedman tail for the degree increment with `R = 2`.
:::

:::theorem "ovmodel_mass_eventDegH_le_sharp" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_eventDegH_le_sharp") (uses := "ovmodel_norm_incDegH_le_sharp, ovmodel_mass_eventDegH_le")
*Proved.* The Freedman tail for the degree increment with `R = 4`.
:::

:::theorem "ovmodel_mass_eventA_le_sharp" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_eventA_le_sharp") (uses := "ovmodel_norm_incA_le_sharp, ovmodel_mass_eventA_le")
*Proved.* The Freedman tail for the centered-adjacency increment with `R = 8`.
:::

The structural lower bound on the discordant edge count is now reduced to the good-graph
operator-norm invariant and the mean spin: a double-counting identity gives
`2|D| = |E| − ½ sᵀAs`, and the quadratic form splits into the density term and the
good-graph deviation. This is the input for the sharp variance `V = O(Δp·N)`.

:::theorem "ovmodel_sum_adjMatrix_spinProd" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_adjMatrix_spinProd")
*Proved (double counting).* The spin quadratic form of the adjacency matrix equals twice the edge count minus four times the discordant edge count.
:::

:::theorem "ovmodel_discCard_lower_of_goodGraph" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.discCard_lower_of_goodGraph") (uses := "ovmodel_sum_adjMatrix_spinProd, ovmodel_GoodGraph")
*Proved (structural lower bound).* The discordant edge count satisfies `2|D| ≥ pC − pN²μ²/2 − γpN²/2`: the quadratic form splits into the density term and the good-graph deviation.
:::

The near-boundary bridge closes the structural chain: the mean spin is an explicit
function of the opinion count, `|μ| ≤ 1 − 2η` outside the near-boundary region, and the
discordant edge count is `Ω(pN²)` on a good graph with small `γ`.

:::theorem "ovmodel_sum_spinVec_eq" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_spinVec_eq")
*Proved.* The spin sum is `2|Z| − N`.
:::

:::theorem "ovmodel_stateMeanSpin_eq_zCount" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.stateMeanSpin_eq_zCount") (uses := "ovmodel_sum_spinVec_eq")
*Proved.* The mean spin is `2 zCount / N − 1`.
:::

:::theorem "ovmodel_abs_stateMeanSpin_le_of_not_nearBoundary" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_stateMeanSpin_le_of_not_nearBoundary") (uses := "ovmodel_stateMeanSpin_eq_zCount, ovmodel_NearBoundaryRegular")
*Proved (near-boundary bridge).* Outside the near-boundary region the mean spin satisfies `|μ| ≤ 1 − 2η`. The proof rewrites the spin sum and uses `zMin > ηN`.
:::

:::theorem "ovmodel_discCard_ge_of_goodGraph_not_nearBoundary" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.discCard_ge_of_goodGraph_not_nearBoundary") (uses := "ovmodel_discCard_lower_of_goodGraph, ovmodel_abs_stateMeanSpin_le_of_not_nearBoundary")
*Proved (structural `Ω(pN²)` bound).* On a good graph with `γ ≤ η(1−η)` and `N ≥ 1/(η(1−η))`, outside the near-boundary region the discordant edge count is at least `pN²η(1−η)/4`. This is the structural input for the sharp predictable quadratic variation.
:::

The Freedman interface is now parameterized by an explicit predictable quadratic
variation, and the state-dependent variation bound is proved: if the conditional second
moment at a state is at most `b s` in operator norm, the cumulative variation along a path
is at most the sum of `b` over the visited states. This is the interface for the sharp
`V = O(Δp·N)`.

:::theorem "ovmodel_norm_expectMatrix_mul_self_le_of_bound" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_expectMatrix_mul_self_le_of_bound")
*Proved.* If the squared increment is bounded by `b s` on the support, the conditional second moment at `s` has operator norm at most `b s`.
:::

:::theorem "ovmodel_norm_sum_expectMatrix_mul_self_le_of_bound" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_sum_expectMatrix_mul_self_le_of_bound") (uses := "ovmodel_norm_expectMatrix_mul_self_le_of_bound")
*Proved (state-dependent variation).* The cumulative conditional second moment along a path is bounded by the sum of the per-state bounds.
:::

:::theorem "ovmodel_mass_freedman_stopped_tail_le_var" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_freedman_stopped_tail_le_var") (uses := "ovmodel_mass_freedman_stopped_tail_le")
*Proved (Freedman with explicit `V`).* The stopped Freedman tail with the predictable quadratic variation supplied by the caller, instead of derived from the jump bound.
:::

The sharp variance is now proved for the centered-adjacency increment. The one-step
second moment is computed exactly: averaging over the discordant edge and the three
outcomes leaves the deletion branch, whose squared shifted single-edge matrices sum to a
matrix of operator norm `O(N)`. Dividing by `|D|` gives `O(N/|D|)` per step, and the
structural `|D| = Ω(pN²)` bound turns the path sum into `O(L/(pN))`.

:::definition "ovmodel_edgeMat" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.edgeMat")
The adjacency matrix of a single edge.
:::

:::definition "ovmodel_incAEdge" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.incAEdge")
The edge part of the centered-adjacency increment: the one-step adjacency change with the density change removed.
:::

:::theorem "ovmodel_incA_eq_incAEdge_add" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.incA_eq_incAEdge_add") (uses := "ovmodel_incA, ovmodel_incAEdge")
*Proved.* The centered-adjacency increment is the edge part plus the state-dependent drift.
:::

:::theorem "ovmodel_sum_edgeMat_sq" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_edgeMat_sq") (uses := "ovmodel_edgeMat")
*Proved.* The sum of the squared single-edge matrices over the discordant edges is the diagonal of the discordant degrees.
:::

:::theorem "ovmodel_expectMatrix_incAEdge_sq" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expectMatrix_incAEdge_sq") (uses := "ovmodel_incAEdge, ovmodel_sum_edgeMat_sq")
*Proved (exact one-step second moment).* Conditional on the state, the edge part has second moment `((1−q)/|D|)` times the sum of the squared shifted single-edge matrices.
:::

:::theorem "ovmodel_norm_expectMatrix_incA_sq_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_expectMatrix_incA_sq_le") (uses := "ovmodel_expectMatrix_incAEdge_sq")
*Proved (sharp one-step variance).* The centered-adjacency increment has conditional second moment of operator norm at most `20N/|D|`.
:::

:::theorem "ovmodel_norm_sum_expectMatrix_incA_sq_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_sum_expectMatrix_incA_sq_le") (uses := "ovmodel_norm_expectMatrix_incA_sq_le")
*Proved (path-level sharp variance).* Along any path the cumulative conditional second moment is at most the sum of `20N/|D(ω_n)|` over the non-stopped states.
:::

:::theorem "ovmodel_edgeDensity_path_ge" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.edgeDensity_path_ge") (uses := "ovmodel_abs_edgeDensity_sub_le")
*Proved (density floor).* Along a supported path each step drops the density by at most `1/C`, so after `n` steps the density is at least `p(s_0) − n/C`. This discharges the pathwise density floor needed by the sharp variance.
:::

:::theorem "ovmodel_norm_sum_expectMatrix_incA_sq_le_of_density" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_sum_expectMatrix_incA_sq_le_of_density") (uses := "ovmodel_norm_sum_expectMatrix_incA_sq_le, ovmodel_discCard_ge_of_goodGraph_not_nearBoundary")
*Proved (sharp `V`).* If every non-stopped state along the path is good, outside the near-boundary region, and has density at least `p`, the cumulative variation is at most `80L/(pNη(1−η))`, i.e. `O(L/N)` at constant density.
:::

The initial-state conjuncts of the epoch parameter bundle are now verified: the balanced
complete-graph start is a good graph, and it lies outside the bootstrap stopping region.
The near-boundary hypothesis is parity-aware, `ηN < (N−1)/2`, because for odd `N` the
minority count is `(N−1)/2` rather than `N/2`.

:::theorem "ovmodel_goodGraph_balancedInit" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.goodGraph_balancedInit") (uses := "ovmodel_GoodGraph")
*Proved (initial good graph).* The balanced complete-graph start is a good graph for `γt ≥ 0` and `γ ≥ 1/N`.
:::

:::theorem "ovmodel_not_bootstrapStop_balancedInit" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.not_bootstrapStop_balancedInit") (uses := "ovmodel_goodGraph_balancedInit, ovmodel_bootstrapStop")
*Proved (initial non-stopping).* The balanced start is outside the bootstrap stopping region for `ε < 1`, `ηN < (N−1)/2`, `γt ≥ 0`, `γ ≥ 1/N`.
:::

The epoch Gronwall no longer obstructs the schedule: if the per-epoch drift is a
`1/(4n)` fraction of `γ p N` and the density drops by at most the same relative factor,
the geometric schedule `γ ↦ γ(1 + 1/(4n))²` satisfies the Gronwall inequality and stays
below twice its initial value. The remaining Part B input is the gated edge-bias estimate
(paper Lemma B.2) that supplies the relative drift bound.

:::theorem "ovmodel_gated_gronwall_step" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.gated_gronwall_step")
*Proved.* The geometric schedule satisfies one epoch of the Gronwall inequality under the relative drift and density-drop hypotheses.
:::

:::theorem "ovmodel_geometric_schedule_envelope" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.geometric_schedule_envelope")
*Proved.* The geometric schedule stays below twice its initial value.
:::

:::theorem "ovmodel_geometric_schedule_gronwall" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.geometric_schedule_gronwall") (uses := "ovmodel_gated_gronwall_step")
*Proved.* The Gronwall inequality holds along the whole geometric schedule.
:::

The gated edge-bias estimate is *probabilistic*, not path-uniform. The support of the
stopped kernel contains every adversarial sequence of outcomes, and such a sequence can keep
the discordant adjacency concentrated for `Ω(L)` steps. The crude path-uniform estimate is
`O(L/(εN))`, too large at the scale `γ p N/(4(K+1))` needed by the Gronwall. The hypothesis,
paper Lemma B.2, is therefore a mass bound on the exceptional event.

:::definition "ovmodel_GatedDriftEvent" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.GatedDriftEvent") (uses := "ovmodel_StoppedEpochDriftControl")
The gated edge-bias event: the epoch drift is at most `N/(C(K+1))`.
:::

:::definition "ovmodel_GatedEpochDriftMassBound" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.GatedEpochDriftMassBound") (uses := "ovmodel_GatedDriftEvent")
The probabilistic gated edge-bias estimate (paper Lemma B.2): the stopped path distribution puts mass at most `errDrift N` on paths whose drift exceeds the gated scale. This is the remaining Part B input; the crude path-uniform estimate is insufficient at this scale.
:::

The crude structural drift bound is now proved: using `d ≥ εN²η(1−η)/4` and
`‖A_D‖ ≤ N`, the gated drift per step is at most `8/(εη(1−η)N)`, hence `8L/(εη(1−η)N)`
per epoch. This is a factor `N` better than the earlier `4L`, but the constant is still
too large for the `γmax ≤ 1/4` envelope: over `K ≈ N²/(2(1−q)L)` epochs the cumulative
relative drift is `4/((1−q)ε²η(1−η)) ≥ 4`, while the envelope allows less than `1/4`.
The sharp `O(γpN/K)` estimate (Lemma B.2) therefore remains necessary.

:::theorem "ovmodel_stoppedEpochDriftControl_crude" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.stoppedEpochDriftControl_crude") (uses := "ovmodel_discCard_ge_of_goodGraph_not_nearBoundary, ovmodel_StoppedEpochDriftControl")
*Proved (crude structural drift).* Off the stopping region the per-step drift is at most `8/(εη(1−η)N)`, giving `8L/(εη(1−η)N)` per epoch for both the operator-norm and per-vertex drift.
:::

The epoch assembly now accepts six concentration events: the five Freedman events and
the probabilistic gated edge-bias event. This is the form needed to consume Lemma B.2
without a deterministic path-uniform drift hypothesis.

:::theorem "ovmodel_epochConcGoodMassBound_of_six" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.epochConcGoodMassBound_of_six") (uses := "ovmodel_EpochConcGoodMassBound, ovmodel_GatedEpochDriftMassBound")
*Proved (six-event assembly).* If failure of `EpochConcGood` forces one of the six events to fail, and the six-fold failure has mass at most `errConc N`, then `EpochConcGoodMassBound` holds.
:::

The drift can be analysed exactly via the spin conjugation `A_D = (A − SAS)/2`. This
identifies the problematic drift with the conditional drift of `φφᵀ` and `μφ`, which the
existing increments already control, so the edge-bias estimate no longer needs the
fast-mixing Lemma B.1.

:::theorem "ovmodel_discAdjMatrix_eq_half_sub_conj" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.discAdjMatrix_eq_half_sub_conj") 
*Proved (spin conjugation).* With `S = diagonal (spinVec s)`, the discordant adjacency is `(A − S A S)/2`.
:::

:::theorem "ovmodel_discRowSum_eq_half" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.discRowSum_eq_half") (uses := "ovmodel_discAdjMatrix_eq_half_sub_conj")
*Proved.* The discordant degree is the row-sum form `(row sum A − σ_v (Aσ)_v)/2`.
:::

The centered spin vector is an eigenvector of the leading Laplacian `T0 = pN(I − J/N)`,
and the graph Laplacian differs from it by `deltaL`, whose operator norm is
`(γ + γ_t + 1/N) pN` on a good graph. This is the contraction that replaces the
fast-mixing lemma.

:::theorem "ovmodel_graphLaplacian_mulVec_statePhiVec" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.graphLaplacian_mulVec_statePhiVec") (uses := "ovmodel_discAdjMatrix_eq_half_sub_conj")
*Proved (Laplacian contraction).* On `1^⊥`, `L φ = pN φ + deltaL φ`.
:::

:::theorem "ovmodel_norm_deltaL_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_deltaL_le") (uses := "ovmodel_graphLaplacian_mulVec_statePhiVec, ovmodel_GoodGraph")
*Proved.* On a good graph, `‖deltaL‖ ≤ (γ + γ_t + 1/N) pN`.
:::

The `φφᵀ` increment now has its exact generator identity in contraction form:
`E[φφᵀ drift] = −(q p N/d) φφᵀ − (q/(2d))(δL φφᵀ + φφᵀ δL) + Q`, with
`‖Q‖ ≤ 4(1+γ_t) pN`, i.e. `O(q/N)` after the `2q/d` scaling. This is the time-averaged
cancellation that replaces the fast-mixing lemma.

:::theorem "ovmodel_phiMatrix_eq_rankOne" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.phiMatrix_eq_rankOne")
*Proved.* `phiMatrix s = φ φᵀ`.
:::

:::theorem "ovmodel_graphLaplacian_mul_phiMatrix" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.graphLaplacian_mul_phiMatrix") (uses := "ovmodel_graphLaplacian_mulVec_statePhiVec, ovmodel_phiMatrix_eq_rankOne")
*Proved.* `L φφᵀ = pN φφᵀ + δL φφᵀ`.
:::

:::theorem "ovmodel_phiMatrix_mul_graphLaplacian" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.phiMatrix_mul_graphLaplacian")
*Proved.* `φφᵀ L = pN φφᵀ + φφᵀ δL`.
:::

:::theorem "ovmodel_expect_stepPMF_phiMatrix_contraction" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expect_stepPMF_phiMatrix_contraction") (uses := "ovmodel_graphLaplacian_mul_phiMatrix, ovmodel_phiMatrix_mul_graphLaplacian, ovmodel_expect_stepPMF_phiMatrix")
*Proved (generator identity).* The conditional drift of `φφᵀ` is the contraction term plus the quadratic-variation drift.
:::

:::theorem "ovmodel_norm_piPerp_diagonal_discDeg_piPerp_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_piPerp_diagonal_discDeg_piPerp_le") (uses := "ovmodel_norm_piPerp_le, ovmodel_GoodGraph")
*Proved.* `‖Π⊥ diag(d_D) Π⊥‖ ≤ 4(1+γ_t) pN`.
:::

The `μ φ` increment has the same generator structure: contraction at rate `q p N/(2d)`,
a `deltaL` error, and a quadratic-variation drift of size `O(1/N²)` per coordinate. This
completes the pair of generator identities needed for the time-averaged cancellation.

:::theorem "ovmodel_expect_stepPMF_muPhi_contraction" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expect_stepPMF_muPhi_contraction") (uses := "ovmodel_expect_stepPMF_muPhi, ovmodel_graphLaplacian_mulVec_statePhiVec")
*Proved (generator identity).* The conditional drift of `μ φ_i` is `−(q p N/(2d)) μ φ_i` plus the `deltaL` error and the quadratic-variation drift.
:::

:::theorem "ovmodel_abs_muPhi_drift_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_muPhi_drift_le") (uses := "ovmodel_expect_stepPMF_muPhi_contraction")
*Proved.* The `μ φ` quadratic-variation drift is at most `2q(1+γ_t)/d + 4q/N²` per coordinate.
:::

The `φφᵀ` drift is now decomposed exactly: the gated contraction drift equals the
endpoint difference, the martingale sum, the `deltaL` error and the quadratic-variation
drift, rescaled by `(1−q)/(2qN)`. This is the time-averaged replacement for the edge-bias
lemma.

:::theorem "ovmodel_sum_drift_add_martingale_eq_boundary" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_drift_add_martingale_eq_boundary")
*Proved (drift–martingale telescope).* For any matrix-valued observable, the sum of conditional drifts plus the sum of martingale increments equals the endpoint difference.
:::

:::theorem "ovmodel_sum_phiMatrix_drift_eq" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_phiMatrix_drift_eq") (uses := "ovmodel_sum_drift_add_martingale_eq_boundary, ovmodel_expect_stepPMF_phiMatrix_contraction")
*Proved (drift equation).* The gated `φφᵀ` contraction drift equals `(1−q)/(2qN)` times the endpoint, martingale, `deltaL` and quadratic-variation terms.
:::

The `μ φ_i` drift is decomposed by the same telescope: the gated contraction drift
equals `(1−q)/(qN)` times the endpoint, martingale, `deltaL` and quadratic-variation
terms. This is Gemini's equation (6), completing the pair of drift equations.

:::theorem "ovmodel_sum_muPhi_drift_eq" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_muPhi_drift_eq") (uses := "ovmodel_sum_drift_add_martingale_eq_boundary, ovmodel_expect_stepPMF_muPhi_contraction")
*Proved (drift equation).* The gated `μ φ_i` contraction drift equals `(1−q)/(qN)` times the endpoint, martingale, `deltaL` and quadratic-variation terms.
:::

The Loewner comparison for the rank-two square is proved in the correct `ℓ²` form:
`(uφᵀ + φuᵀ)²` is dominated by `2(u·u) φφᵀ + 2(φ·φ) uuᵀ`. The default norm on
`Fin N → ℝ` is the sup norm, so the statement must use dot products (equivalently the
`ℓ²` norm), not the ambient `‖·‖`. The `φφᵀ` observable also has its supported-step jump
bound `16√N + 16`.

:::theorem "ovmodel_rankOne_add_sq_quadform_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.rankOne_add_sq_quadform_le_dotProduct")
*Proved (Loewner comparison).* For all `x`, `xᵀ(uφᵀ + φuᵀ)²x ≤ xᵀ(2(u·u)φφᵀ + 2(φ·φ)uuᵀ)x`.
:::

:::theorem "ovmodel_norm_phiMatrix_diff_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_phiMatrix_diff_le")
*Proved (jump bound).* Along one supported voter step, `‖φ_tφ_tᵀ − φ_sφ_sᵀ‖ ≤ 16√N + 16`.
:::

The `φφᵀ` martingale has conditional second moment `O(N)` per step. After the
`(1−q)/(2qN)` normalization this is `O(1/(q²N))`, hence `V_φφ = O(L/N)` along an epoch —
the same `N`-scaling as the objective's `O((1−q)²L/(qN))`.

:::theorem "ovmodel_norm_expectMatrix_phiMartingale_sq_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_expectMatrix_phiMartingale_sq_le") (uses := "ovmodel_norm_phiMatrix_diff_le, ovmodel_norm_expectMatrix_le_of_bound")
*Proved (conditional second moment).* `‖E[M Mᵀ | s]‖ ≤ 16384 N`.
:::

:::theorem "ovmodel_norm_expectMatrix_le_of_bound" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_expectMatrix_le_of_bound")
*Proved.* The operator norm of an entrywise expectation is at most the support-restricted supremum.
:::

The mean-phi increment has an `O(1/(εη(1−η)))` uniform jump bound off the stopping
region (the structural `d = Ω(εN²η(1−η))` cancels the `N/d` Laplacian factor), hence
conditional second moment `O((εη)⁻²)` and scaled `V_μφ = O(L/(N²(εη)²))`, far below
`V_φφ`.

:::theorem "ovmodel_norm_incMuPhi_le_uniform" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_incMuPhi_le_uniform") (uses := "ovmodel_discCard_ge_of_goodGraph_not_nearBoundary, ovmodel_abs_laplacian_mulVec_statePhiVec_le")
*Proved (uniform jump).* Off the stopping region, `‖incMuPhi q i s t‖ ≤ 14/(εη(1−η))`.
:::

:::theorem "ovmodel_norm_expectMatrix_incMuPhi_sq_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_expectMatrix_incMuPhi_sq_le") (uses := "ovmodel_norm_incMuPhi_le_uniform, ovmodel_norm_expectMatrix_le_of_bound")
*Proved (conditional second moment).* `‖E[incMuPhi² | s]‖ ≤ (14/(εη(1−η)))²`.
:::

:::theorem "ovmodel_norm_sum_scaled_incMuPhi_sq_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_sum_scaled_incMuPhi_sq_le") (uses := "ovmodel_norm_expectMatrix_incMuPhi_sq_le")
*Proved (path-level scaled `V_μφ`).* With the drift-equation scaling, the cumulative second moment is at most `L(1−q)²/(qN)²·(14/(εη(1−η)))²`.
:::

The scaled `φφᵀ` martingale now has its path-level variance bound:
`V_φφ ≤ L c² (16384 N) = O((1−q)²L/(q²N))` with `c = (1−q)/(2qN)`. Together with the
`μφ` analogue, both inputs to the Freedman interface are in place.

:::theorem "ovmodel_expectMatrix_const_smul" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expectMatrix_const_smul")
*Proved.* The entrywise expectation commutes with a constant scalar.
:::

:::theorem "ovmodel_norm_sum_scaled_phiMartingale_sq_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_sum_scaled_phiMartingale_sq_le") (uses := "ovmodel_norm_expectMatrix_phiMartingale_sq_le, ovmodel_expectMatrix_const_smul")
*Proved (path-level scaled `V_φφ`).* The cumulative conditional second moment of the scaled `φφᵀ` martingale is at most `L c² (16384 N)`.
:::

L6 is complete: both scaled martingales are fed to the explicit-`V` Matrix Freedman
interface. The `φφᵀ` tail has `d = N`, `R = c(32√N+32)`, `V = L c²(16384N)`; the `μφᵢ`
tail has `d = 1`, `R = c′·14/(εη(1−η))`, `V = L c′²(14/(εη(1−η)))²`.

:::theorem "ovmodel_mass_phiMartingale_tail_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_phiMartingale_tail_le") (uses := "ovmodel_mass_freedman_stopped_tail_le_var, ovmodel_norm_sum_scaled_phiMartingale_sq_le")
*Proved (Freedman tail, `φφᵀ`).* The scaled `φφᵀ` martingale satisfies the sub-exponential Freedman tail with `V = L c² 16384N` and `R = c(32√N+32)`.
:::

:::theorem "ovmodel_mass_muPhiMartingale_tail_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_muPhiMartingale_tail_le") (uses := "ovmodel_mass_freedman_stopped_tail_le_var, ovmodel_norm_sum_scaled_incMuPhi_sq_le")
*Proved (Freedman tail, `μφ`).* The scaled `μφᵢ` martingale satisfies the tail with `V = L c′²(14/(εη(1−η)))²` and `R = c′·14/(εη(1−η))`.
:::

The matrix drift decomposition behind L7 is proved: the deviation of the discordant
adjacency from the uniform density matrix is `−(p/2)(φφᵀ + μ(1φᵀ+φ1ᵀ))` up to
`O((γ + 1/N)pN)`. This is Gemini's equation (2) in operator-norm form.

:::theorem "ovmodel_norm_discAdj_decomp_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_discAdj_decomp_le") (uses := "ovmodel_discAdjMatrix_eq_half_sub_conj, ovmodel_phiMatrix_eq_rankOne, ovmodel_sum_adjMatrix_spinProd")
*Proved (matrix drift decomposition).* `‖A_D − (d/C)J + (p/2)(φφᵀ + μ(1φᵀ+φ1ᵀ))‖ ≤ 4(γ + 1/N)pN`.
:::

The drift splits sharply into the rank-two spin term and the `E_good` error, and the
pointwise drift is `O(1/N)` per step:

:::theorem "ovmodel_epochDrift_eq_decomp" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.epochDrift_eq_decomp") (uses := "ovmodel_norm_discAdj_decomp_le")
*Proved (sharp drift decomposition).* `epochDrift = −(p/2)(φφᵀ + μ(1φᵀ+φ1ᵀ))·((1−q)/d) + ((1−q)/d)·E_good`.
:::

:::theorem "ovmodel_norm_driftEgood_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_driftEgood_le") (uses := "ovmodel_norm_discAdj_decomp_le")
*Proved.* `‖E_good‖ ≤ 4(γ + 1/N)pN`.
:::

:::theorem "ovmodel_norm_epochDrift_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_epochDrift_le") (uses := "ovmodel_epochDrift_eq_decomp, ovmodel_norm_driftEgood_le")
*Proved (sharp pointwise drift).* `‖epochDrift‖ ≤ 8(1−q)pN/d + 4(1−q)(γ+1/N)pN/d`.
:::

The gated epoch drift is the sum of the rank-two spin terms and the `E_good` sum; the
rank-two sum is exactly the drift sum controlled by the L4/L4f equations and the L6
Freedman tails.

:::theorem "ovmodel_sum_epochDrift_eq_decomp" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_epochDrift_eq_decomp") (uses := "ovmodel_epochDrift_eq_decomp")
*Proved (aggregate drift decomposition).* The gated epoch drift sum equals the rank-two spin sum plus the `E_good` sum.
:::

The `E_good` sum in the epoch drift decomposition is `O((γ + 1/N)L/(εη(1−η)N))`,
giving the `O((γ+1/N)Δp/p)` term after dividing by `pN`.

:::theorem "ovmodel_norm_sum_driftEgood_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_sum_driftEgood_le") (uses := "ovmodel_norm_driftEgood_le, ovmodel_discCard_ge_of_goodGraph_not_nearBoundary")
*Proved (`E_good` sum).* `‖∑ ((1−q)/d) E_good‖ ≤ L · 16(1−q)(γ+1/N)/(εη(1−η)N)`.
:::

The endpoint boundary terms in the two drift equations are `O(N)` and `O(1)`:

:::theorem "ovmodel_norm_phiMatrix_sub_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_phiMatrix_sub_le") (uses := "ovmodel_norm_phiMatrix_le")
*Proved.* `‖φ_tφ_tᵀ − φ_sφ_sᵀ‖ ≤ 8N`.
:::

:::theorem "ovmodel_abs_muPhi_sub_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_muPhi_sub_le")
*Proved.* `|μ_tφ_t(i) − μ_sφ_s(i)| ≤ 4`.
:::

The deterministic assembly of L7 is complete: substituting the `φφᵀ` and `μ φ` drift
equations into the gated drift decomposition turns the epoch drift into the endpoint
terms, the two martingales, the `deltaL` and quadratic-variation errors, and the
`E_good` sum. Every term except the martingales is bounded deterministically by
`d ≥ p N² η(1−η)/4`; the martingales are supplied by L6.

:::theorem "ovmodel_norm_rankTwo_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_rankTwo_le")
*Proved.* If `|v i| ≤ b` for all `i`, then `‖1 vᵀ + v 1ᵀ‖ ≤ 2 N b`.
:::

:::theorem "ovmodel_sum_phiMartingale_eq_stopped" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_phiMartingale_eq_stopped") (uses := "ovmodel_mass_phiMartingale_tail_le")
*Proved.* On a supported stopped path, the ungated centered `φφᵀ` increments are the stopped `phiMartingale` increments.
:::

:::theorem "ovmodel_sum_incMuPhiVec_eq_stopped" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_incMuPhiVec_eq_stopped") (uses := "ovmodel_mass_muPhiMartingale_tail_le")
*Proved.* On a supported stopped path, the `μ φ` martingale vector is the stopped sum of `incMuPhiVec`.
:::

:::theorem "ovmodel_norm_sum_epochDrift_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_sum_epochDrift_le") (uses := "ovmodel_sum_epochDrift_eq_decomp, ovmodel_sum_phiMatrix_drift_eq, ovmodel_sum_muPhi_drift_eq, ovmodel_norm_sum_driftEgood_le")
*Proved (deterministic epoch drift bound).* On a supported stopped path, given the two scaled martingale sums bounded by `t_φ` and `t_μ`, the gated epoch drift is at most `12(1−q)/q + t_φ + 2t_μ + O((γ+γ_t+1/N)L/(Nη(1−η)))` with explicit constants.
:::

The `μ φ` martingale is handled in its natural matrix form: the rank-two matrix
`1 vᵀ + v 1ᵀ` built from the whole increment vector `v = (incMuPhi_i)`. Because a single
voter step changes the spin vector in at most two coordinates, the vector jump is `O(1)`
and the matrix jump is `O(√N)`. This yields a Freedman tail at the same scale as the
`φφᵀ` one, avoiding the `√N` loss of a coordinatewise assembly.

:::theorem "ovmodel_sum_spinVec_sub_sq_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_spinVec_sub_sq_le")
*Proved.* Along a supported voter step, `∑ i (σ_t(i) − σ_s(i))² ≤ 8`: at most two coordinates change, each by at most `2`.
:::

:::theorem "ovmodel_norm_incMuPhiVec_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_incMuPhiVec_le") (uses := "ovmodel_sum_spinVec_sub_sq_le, ovmodel_norm_incMuPhi_le_uniform")
*Proved (sharp joint jump).* Off the stopping region, the whole `μ φ` increment vector has `ℓ²` norm at most `64(1 + 4q/(εη(1−η)))`.
:::

:::theorem "ovmodel_mass_muPhiMatrix_tail_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_muPhiMatrix_tail_le") (uses := "ovmodel_mass_freedman_stopped_tail_le_var, ovmodel_norm_incMuPhiVec_le")
*Proved (matrix Freedman tail, `μ φ`).* The scaled rank-two `μ φ` martingale satisfies the sub-exponential Freedman tail with `d = N`, `V = L R²` and `R = ((1−q)/(qN))·2√N·64(1+4q/(εη(1−η)))`.
:::

The two Freedman tails are now combined with the deterministic assembly: on paths whose
scaled `φφᵀ` and rank-two `μ φ` martingale sums stay below `t_φ` and `t_μ`, the gated epoch
drift is at most `E`. Taking the union bound over the two tail events gives the
probabilistic epoch drift bound.

:::theorem "ovmodel_mass_sum_epochDrift_gt_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_sum_epochDrift_gt_le") (uses := "ovmodel_norm_sum_epochDrift_le, ovmodel_mass_phiMartingale_tail_le, ovmodel_mass_muPhiMatrix_tail_le")
*Proved (probabilistic epoch drift bound).* The mass of paths whose gated epoch drift exceeds `E` is at most the sum of the `φφᵀ` and `μ φ` Freedman tails, where `E` is the deterministic assembly bound with thresholds `t_φ`, `t_μ`.
:::

With the thresholds chosen as `t_φ = 8√(V_φφ log N)` and `t_μ = 8√(V_μφ log N)`, both
Freedman exponents are at least `16 log N`, so the exceptional mass is `O(N^{-15})`. The
deterministic terms are absorbed using `L(1−q) = N Δp (N−1)/2`, and the noise terms using
`√(N Δp log N)`; this yields the final epoch drift bound in the paper's shape, with
`Δp = L(1−q)/C(N,2)`.

:::theorem "ovmodel_mass_epochDrift_le_deltaP" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_epochDrift_le_deltaP") (uses := "ovmodel_mass_sum_epochDrift_gt_le")
*Proved (L7 epoch drift bound, replacing B.2).* For `L ≥ 64 log N`, with probability at least `1 − 4/N^15` the gated epoch drift is at most `pN(C_det (γ+γ_t+1/N) Δp/p + C_noise √(Δp log N/(p²N)))`, i.e. `O((γ+γ_t)Δp/p + √(Δp log N/(p²N)))`.
:::

The unscaled jumps turn into the paper's scaled jump budgets under the drift-equation
scalings: `(1−q)/(2qN)` for `φφᵀ` gives `O((1−q)/(q√N))`, and `(1−q)/(qN)` for `μ φ_i`
gives `O((1−q)/(qN))`.

:::theorem "ovmodel_norm_scaled_phiMartingale_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_scaled_phiMartingale_le") (uses := "ovmodel_norm_phiMatrix_diff_le")
*Proved (scaled `φφᵀ` jump).* One supported step changes the scaled spin-product martingale by at most `((1−q)/(2qN))(32√N+32) = O((1−q)/(q√N))`.
:::

:::theorem "ovmodel_norm_scaled_incMuPhi_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_scaled_incMuPhi_le") (uses := "ovmodel_norm_incMuPhi_le_uniform")
*Proved (scaled `μ φ` jump).* Off the stopping region, one supported step changes `((1−q)/(qN)) μ φ_i` by at most `((1−q)/(qN))·14/(εη(1−η)) = O((1−q)/(qN))`.
:::

The extra `1/q` in the crude `V_φφ` is removed: a deletion leaves the spin product
unchanged, so only the opinion-adoption outcomes (total mass `q`) contribute to the
variance of the centered increment. This gives the paper's
`V_φφ = O((1−q)²L/(qN))` up to the `(1+γ_t)²/(η(1−η))²` constants.

:::theorem "ovmodel_massOf_adoptionSet_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.massOf_adoptionSet_le")
*Proved.* The total mass of opinion-adoption outcomes of one voter step is at most `q`.
:::

:::theorem "ovmodel_phiMatrix_eq_of_not_mem_adoptionSet" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.phiMatrix_eq_of_not_mem_adoptionSet")
*Proved.* Off the adoption outcomes the spin product is unchanged, so the `φφᵀ` increment vanishes.
:::

:::theorem "ovmodel_norm_expectMatrix_phiMartingale_sq_le_q" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_expectMatrix_phiMartingale_sq_le_q") (uses := "ovmodel_massOf_adoptionSet_le, ovmodel_phiMatrix_eq_of_not_mem_adoptionSet, ovmodel_norm_phiMatrix_diff_le")
*Proved (sharpened conditional second moment).* `‖E[M² | s]‖ ≤ q·65536 N (1+γ_t)²/(η(1−η))²`, gaining the adoption-probability factor `q`.
:::

:::theorem "ovmodel_norm_sum_scaled_phiMartingale_sq_le_q" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_sum_scaled_phiMartingale_sq_le_q") (uses := "ovmodel_norm_expectMatrix_phiMartingale_sq_le_q")
*Proved (sharpened `V_φφ`).* The path-level scaled variance is `O((1−q)²L/(qN))`, removing the extra `1/q`.
:::

The coordinatewise `V_μφ` now has the paper's `1/N³` scaling. The point is that a fixed
vertex `i` is the flipped endpoint of the chosen discordant edge with probability
`discDeg(i)/|D| = O(1/N)`, so the `O(1)` worst-case increment only occurs with mass
`O(q/N)`; the deletion outcomes have zero increment and the flips at other vertices are
`O(1/N)`.

:::theorem "ovmodel_massOf_spinChangedSet_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.massOf_spinChangedSet_le") (uses := "ovmodel_massOf_adoptionSet_le")
*Proved.* The total mass of outcomes whose spin vector changes is at most `q`.
:::

:::theorem "ovmodel_massOf_spinChangedAt_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.massOf_spinChangedAt_le") (uses := "ovmodel_massOf_adoptionSet_le")
*Proved (local flip probability).* A fixed vertex flips with probability at most `4q/(εNη(1−η))`.
:::

:::theorem "ovmodel_norm_expectMatrix_incMuPhi_sq_le_coord" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_expectMatrix_incMuPhi_sq_le_coord") (uses := "ovmodel_massOf_spinChangedAt_le, ovmodel_massOf_spinChangedSet_le")
*Proved (per-coordinate second moment).* `E[incMuPhi_i² | s] ≤ (q/N)·4096/(εη(1−η))² = O(q/N)`.
:::

:::theorem "ovmodel_norm_sum_scaled_incMuPhi_sq_le_coord" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_sum_scaled_incMuPhi_sq_le_coord") (uses := "ovmodel_norm_expectMatrix_incMuPhi_sq_le_coord")
*Proved (path-level coordinatewise `V_μφ`).* The cumulative scaled second moment is `L((1−q)/(qN))²·O(q/N)`.
:::

:::theorem "ovmodel_norm_sum_scaled_incMuPhi_sq_le_cubic" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_sum_scaled_incMuPhi_sq_le_cubic") (uses := "ovmodel_norm_sum_scaled_incMuPhi_sq_le_coord")
*Proved (`V_μφ = O((1−q)²L/(qN³))`).* `V_μφ ≤ C (1−q)² L/(qN³)` coordinatewise, matching the paper.
:::

L8 starts from the exact row-sum decomposition of the discordant degree. Writing
`A = p(J−I) + E_A` and `σ = μ1 + φ`, the centered row sum is the `μφ` drift plus the
`E_A` row term and a global `E_A` residual; the `φφᵀ` drift equation is not needed because
`⟨φ,1⟩ = 0`. The row-wise ℓ1–ℓ∞ bound keeps the `pN` scaling (the ℓ2 route would lose a
factor `√N`).

:::theorem "ovmodel_sum_discAdjMatrix_eq" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_discAdjMatrix_eq")
*Proved.* The total discordant-adjacency mass is twice the number of discordant edges.
:::

:::theorem "ovmodel_discRowSum_decomp" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.discRowSum_decomp") (uses := "ovmodel_discAdjMatrix_eq_half_sub_conj, ovmodel_sum_discAdjMatrix_eq")
*Proved (row-sum decomposition).* `discRowSum_v − (d/C)(N−1) = −½pN(μφ)_v + ½(E_A1)_v − ½σ_v(E_Aσ)_v − (1/2N)(1ᵀE_A1 − σᵀE_Aσ)`.
:::

:::theorem "ovmodel_abs_mulVec_adjPerturb_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_mulVec_adjPerturb_le") (uses := "ovmodel_GoodGraph")
*Proved (row-wise ℓ1–ℓ∞ bound).* On a good graph, `|(E_A x)_v| ≤ (2+γ_t)pN‖x‖_∞`.
:::

:::theorem "ovmodel_abs_Y_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_Y_le") (uses := "ovmodel_abs_mulVec_adjPerturb_le")
*Proved.* The `Y_v` term is `O(pN)`.
:::

:::theorem "ovmodel_abs_EA_phi_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_EA_phi_le") (uses := "ovmodel_abs_mulVec_adjPerturb_le")
*Proved.* The deterministic `E_A φ` row term is `O(pN)`.
:::

The three summands of the row-sum decomposition are now bounded. The `μφ` term is exactly
`−N` times the left-hand side of the μφ drift equation, so its bound follows from the
endpoint, the rank-two μφ martingale, and the δL/Q residuals; the coordinate bound
`|w_i| ≤ ‖rankTwo w‖/√N` uses `w ⟂ 1`. The `Y_v` and global `E_A` terms are bounded
directly by the row-wise ℓ1–ℓ∞ estimates.

:::theorem "ovmodel_incMuPhiVec_dot_ones" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.incMuPhiVec_dot_ones")
*Proved.* The mean-phi increment vector sums to zero, i.e. it is orthogonal to `1`.
:::

:::theorem "ovmodel_abs_coord_le_rankTwo_div_sqrt" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_coord_le_rankTwo_div_sqrt")
*Proved.* If `w ⬝ 1 = 0`, then `|w i| ≤ ‖rankTwo w‖/√N`.
:::

:::theorem "ovmodel_abs_sum_gated_muPhi_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_sum_gated_muPhi_le") (uses := "ovmodel_sum_muPhi_drift_eq, ovmodel_abs_muPhi_sub_le, ovmodel_abs_coord_le_rankTwo_div_sqrt")
*Proved (gated μφ term).* The μφ contribution to the degree drift is at most `4(1−q)/q + t_μ√N + O((1−q)L/(Nη) + (1−q)(1+γ_t)L/(εηN²))`.
:::

:::theorem "ovmodel_abs_sum_gated_Y_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_sum_gated_Y_le") (uses := "ovmodel_abs_Y_le")
*Proved.* The `Y_v` sum is `O((1−q)(2+γ_t)L/(Nη(1−η)))`.
:::

:::theorem "ovmodel_abs_sum_gated_globalEA_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_sum_gated_globalEA_le") (uses := "ovmodel_abs_EA_phi_le, ovmodel_abs_mulVec_adjPerturb_le")
*Proved.* The global `E_A` residual sum is `O((1−q)(2+γ_t)L/(Nη(1−η)))`.
:::

L8 is now assembled. The centered Laplacian is `ΔL = E_D − E_A`, so its row-ℓ1 mass is
`O((1+γ_t)pN)` and the `μ φ` `R_i` term gains the required `1/N`; with the sharpened
`μφ` sum, the `Y_v` and global `E_A` sums, and the L7 adjacency assembly, both components
of `StoppedEpochDriftControl` are bounded with explicit `ΔA`, `Δd`.

:::theorem "ovmodel_deltaL_eq_diagonal_sub_adjPerturb" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.deltaL_eq_diagonal_sub_adjPerturb")
*Proved.* `ΔL = E_D − E_A`.
:::

:::theorem "ovmodel_abs_deltaL_mulVec_statePhiVec_coord_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_deltaL_mulVec_statePhiVec_coord_le") (uses := "ovmodel_abs_mulVec_adjPerturb_le, ovmodel_GoodGraph")
*Proved (coordinate `ΔL φ` bound).* `|(ΔL φ)_i| ≤ 4(1+γ_t)pN`, giving the sharp `1/N` scaling after division by `d`.
:::

:::theorem "ovmodel_abs_sum_gated_muPhi_le_sharp" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_sum_gated_muPhi_le_sharp") (uses := "ovmodel_abs_sum_gated_muPhi_le, ovmodel_abs_deltaL_mulVec_statePhiVec_coord_le")
*Proved (sharp gated μφ bound).* The μφ term is at most `4(1−q)/(qN) + t_μ/√N + O((1−q)(1+γ_t)L/(εN²η))`.
:::

:::theorem "ovmodel_stoppedEpochDriftControl_sharp" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.stoppedEpochDriftControl_sharp") (uses := "ovmodel_norm_sum_epochDrift_le, ovmodel_abs_sum_gated_muPhi_le_sharp, ovmodel_abs_sum_gated_Y_le, ovmodel_abs_sum_gated_globalEA_le, ovmodel_discRowSum_decomp")
*Proved (L7 + L8 gated drift control).* On a supported path, given the scaled `φφᵀ` and rank-two `μ φ` martingale bounds, both the adjacency and degree components of `StoppedEpochDriftControl` hold with explicit `ΔA`, `Δd`.
:::

The `Δd` sharpening starts from the exact constant-rate recursion for
`W_v = (E_A φ)_v`. Let `λ_s = q p_s N/(2d_s)` and `E_D = diag(deg − p(N−1))`; then
`E[W_v(t) − W_v(s)] = −λ_s W_v(s) + R_v(s)`, where the residual is homogeneous in
`γ, γ_t` and `O(1/q)` after division by `λ_s`. This is the algebraic foundation for the
Duhamel decay that removes the inhomogeneous `O(L/N)` terms.

:::theorem "ovmodel_expect_stepPMF_edgeDensity" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expect_stepPMF_edgeDensity")
*Proved.* One voter step changes the edge density in expectation by `−(1−q)/C(N,2)`.
:::

:::theorem "ovmodel_expect_Wcoord_step" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expect_Wcoord_step") (uses := "ovmodel_expect_stepPMF_adjMatrix, ovmodel_expect_stepPMF_edgeDensity, ovmodel_graphLaplacian_mulVec_statePhiVec")
*Proved (exact `W_v` recursion).* `E[W_v(t) − W_v(s)] = −λ_s W_v(s) + R_v(s)` with `λ_s = q p_s N/(2d_s)`.
:::

:::theorem "ovmodel_abs_Rcoord_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_Rcoord_le") (uses := "ovmodel_abs_mulVec_adjPerturb_le, ovmodel_abs_statePhiVec_le")
*Proved (homogeneous residual).* `|R_v| ≤ λ_s[(2γ_t(2+γ_t) + γ√(2+γ_t)/√ε)p_sN + 16(1+γ_t)/q]`.
:::

The exact `d` and `λ` formulas and the Duhamel expansion are now in place:
`d = (pN²(1−μ²) − σᵀE_Aσ)/4`, `λ = 2q/(N(1−μ² − σᵀE_Aσ/(pN²)))`, and
`W_v(n) = r^n W_v(0) + Σ r^{n−1−k}((λ_0−λ_k)W_v(k)+R_v(k)) + Σ r^{n−1−k}ξ_v(k+1)`.
The remaining Step-2 ingredients are the `μ`-stability Freedman event, the Duhamel
martingale variance, and the final `Δd` assembly.

:::theorem "ovmodel_sum_adjPerturb_eq_zero" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_adjPerturb_eq_zero")
*Proved.* The perturbation `E_A` has total mass zero.
:::

:::theorem "ovmodel_discCard_eq_four" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.discCard_eq_four") (uses := "ovmodel_sum_discAdjMatrix_eq, ovmodel_sum_adjPerturb_eq_zero")
*Proved.* `d = (pN²(1−μ²) − σᵀE_Aσ)/4`.
:::

:::theorem "ovmodel_lambdaRate_eq_four" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.lambdaRate_eq_four") (uses := "ovmodel_discCard_eq_four")
*Proved.* `λ = 2q/(N(1−μ² − σᵀE_Aσ/(pN²)))`.
:::

:::theorem "ovmodel_Wcoord_duhamel" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.Wcoord_duhamel") (uses := "ovmodel_expect_Wcoord_step, ovmodel_lambdaRate_eq_four")
*Proved (Duhamel expansion).* `W_v(n) = r^n W_v(0) + Σ r^{n−1−k}((λ_0−λ_k)W_v(k)+R_v(k)) + Σ r^{n−1−k}ξ_v(k+1)`.
:::

The Duhamel martingale now has its uniform jump bound and scalar Freedman tail:
`|W_v(t) − W_v(s)| ≤ 32(1+γ_t)`, `|ξ_v| ≤ 64(1+γ_t)`, and the weighted sum
`Σ r^{n−1−k}ξ_v(k+1)` satisfies a Freedman tail with `V = O(N/(q(1−q)))`.

:::theorem "ovmodel_abs_Wcoord_sub_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_Wcoord_sub_le") (uses := "ovmodel_expect_Wcoord_step")
*Proved.* A supported step changes `W_v` by at most `32(1+γ_t)`.
:::

:::theorem "ovmodel_abs_Wxi_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_Wxi_le") (uses := "ovmodel_abs_Wcoord_sub_le")
*Proved.* The centered increment satisfies `|ξ_v| ≤ 64(1+γ_t)`.
:::

:::theorem "ovmodel_mass_duhamel_tail_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_duhamel_tail_le") (uses := "ovmodel_abs_Wxi_le, ovmodel_mass_freedman_stopped_tail_le_var")
*Proved (Duhamel martingale tail).* The weighted centered increments satisfy a scalar Freedman tail with `d=1`, `R = 64(1+γ_t)`, `V = O(N/(q(1−q)))`.
:::

Under `μ`-stability the running rate is within a quarter of the frozen rate, and the
Duhamel expansion then gives the deterministic bound
`|W_v(n)| ≤ 2ρ^n|W_v(0)| + C(γ+γ_t)pN + C/q + 2t_W`, which replaces the crude
`|W_v| ≤ (2+γ_t)pN` and removes the inhomogeneous `O(L/N)` terms from `Δd`.

:::theorem "ovmodel_abs_lambdaRate_sub_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_lambdaRate_sub_le") (uses := "ovmodel_lambdaRate_eq_four")
*Proved.* Under `|μ_s−μ_0| ≤ δμ`, `δμ,γ ≤ η(1−η)/16`, the running rate differs from the frozen rate by at most `λ_0/4`.
:::

:::theorem "ovmodel_abs_Wcoord_le_duhamel" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_Wcoord_le_duhamel") (uses := "ovmodel_Wcoord_duhamel, ovmodel_abs_lambdaRate_sub_le, ovmodel_abs_Rcoord_le, ovmodel_mass_duhamel_tail_le")
*Proved (deterministic `W_v` bound).* `|W_v(n)| ≤ 2ρ^n|W_v(0)| + C(γ+γ_t)pN + C/q + 2t_W`.
:::

Step 2 is complete. The coordinatewise μφ tail and the Duhamel `W_v` decay give a
`Δd` with the same Gronwall-closing structure as `ΔA`: the `O(L/N)` terms are homogeneous
in `γ, γ_t`, the `t_μ√N` term is replaced by `(1−q)/q · t_{μ,coord}`, and the remaining
inhomogeneous terms are `O(L/N²)` or `O(L t_W/N²)`.

:::theorem "ovmodel_abs_sum_gated_muPhi_sharp2" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_sum_gated_muPhi_sharp2") (uses := "ovmodel_abs_sum_gated_muPhi_le_sharp, ovmodel_abs_Wcoord_le_duhamel")
*Proved (coordinatewise μφ with Duhamel).* The μφ term is `4(1−q)/q + (1−q)/q·t_{μ,coord}` plus homogeneous `(γ+γ_t)L/(Nη)` and `O(L/(pN²η))` terms.
:::

:::theorem "ovmodel_stoppedEpochDriftControl_sharp2" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.stoppedEpochDriftControl_sharp2") (uses := "ovmodel_stoppedEpochDriftControl_sharp, ovmodel_abs_sum_gated_muPhi_sharp2, ovmodel_abs_Wcoord_le_duhamel")
*Proved (Gronwall-closing drift control).* Both components of `StoppedEpochDriftControl` hold with the sharpened `Δd`; the `O(L/N)` part is homogeneous in `γ, γ_t`, and `t_μ√N` is replaced by `(1−q)/q·t_{μ,coord}`.
:::

The last inhomogeneous `O(L/N)` term is removed. The global `E_A` residual uses the
operator norm `‖E_A‖ ≤ (γ+1/N)pN`, so it is homogeneous in `γ` plus `O(L/N²)`:
`16(1−q)(γ+1/N)L/(Nη(1−η))`. The final `Δd` is then Gronwall-closing.

:::theorem "ovmodel_abs_sum_gated_globalEA_le_sharp" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.abs_sum_gated_globalEA_le_sharp") (uses := "ovmodel_GoodGraph, ovmodel_discCard_ge_of_goodGraph_not_nearBoundary")
*Proved (sharp global `E_A` residual).* `≤ 16(1−q)(γ+1/N)L/(Nη(1−η))`.
:::

:::theorem "ovmodel_stoppedEpochDriftControl_sharp3" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.stoppedEpochDriftControl_sharp3") (uses := "ovmodel_stoppedEpochDriftControl_sharp2, ovmodel_abs_sum_gated_globalEA_le_sharp")
*Proved (final Gronwall-closing drift control).* Both components of `StoppedEpochDriftControl` hold with the sharpened `Δd`, whose `O(L/N)` part is homogeneous in `γ, γ_t` and whose `t_μ√N` is replaced by `(1−q)/q·t_{μ,coord}`.
:::

The μ-stability event now has its mass bound, including the path-prefix marginal that
turns the endpoint Freedman tail into a maximum-over-`k` bound.

:::theorem "ovmodel_massOf_pathPMF_prefix" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.massOf_pathPMF_prefix")
*Proved.* The mass of a prefix event under `pathPMF K L s0` equals its mass under `pathPMF K n s0`.
:::

:::theorem "ovmodel_sum_abs_spinVec_sub_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.sum_abs_spinVec_sub_le")
*Proved.* Along a supported voter step, `Σ_i |σ_t(i) − σ_s(i)| ≤ 4`.
:::

:::theorem "ovmodel_norm_muIncrement_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_muIncrement_le") (uses := "ovmodel_sum_abs_spinVec_sub_le")
*Proved.* The mean-spin increment is at most `4/N` in absolute value.
:::

:::theorem "ovmodel_expect_muIncrement" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.expect_muIncrement")
*Proved.* The mean-spin increment has zero conditional mean.
:::

:::theorem "ovmodel_mass_muIncrement_prefix_tail_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_muIncrement_prefix_tail_le") (uses := "ovmodel_mass_freedman_stopped_tail_le_var, ovmodel_norm_muIncrement_le")
*Proved.* The mean-spin martingale satisfies a Freedman tail with `R = 4/N`, `V = n(4/N)²`.
:::

:::theorem "ovmodel_mass_muStability_tail_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_muStability_tail_le") (uses := "ovmodel_massOf_pathPMF_prefix, ovmodel_mass_muIncrement_prefix_tail_le")
*Proved (μ-stability tail).* `mass {∃ k ≤ L, δμ ≤ |μ_k − μ_0|} ≤ (L+1)·2 exp(−δμ²/(2(L(4/N)² + (4/N)δμ/3)))`.
:::

The coordinatewise μφ martingale now has its sharp Freedman tail, with the cubic
variance `muPhiCoordConst ε η·(1−q)²L/(qN³)` instead of the crude `O(L/N²)`.

:::theorem "ovmodel_norm_sum_scaled_incMuPhi_sq_cubic_gated" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.norm_sum_scaled_incMuPhi_sq_cubic_gated") (uses := "ovmodel_norm_expectMatrix_incMuPhi_sq_le_coord")
*Proved.* The sharp coordinatewise variance bound holds for every supported path (stopped steps contribute zero).
:::

:::theorem "ovmodel_mass_muPhiCoord_tail_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_muPhiCoord_tail_le") (uses := "ovmodel_norm_sum_scaled_incMuPhi_sq_cubic_gated, ovmodel_mass_freedman_stopped_tail_le_var")
*Proved (coordinate μφ Freedman tail).* `V = muPhiCoordConst ε η·(1−q)²L/(qN³)`, `R = c_μ·14/(εη(1−η))`.
:::

The Duhamel martingale bound is uniform over all coordinates and all prefixes:
`mass {∃ v n ≤ L, t_W ≤ |M_v(n)|} ≤ N(L+1)·2 exp(−t_W²/(2(V_W + R_W t_W/3)))`.

:::theorem "ovmodel_massOf_biUnion_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.massOf_biUnion_le")
*Proved.* Finite mass is subadditive over a `biUnion`.
:::

:::theorem "ovmodel_mass_duhamel_all_tail_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_duhamel_all_tail_le") (uses := "ovmodel_mass_duhamel_tail_le, ovmodel_massOf_biUnion_le")
*Proved.* The union bound over `Fin N × Fin (L+1)` gives the uniform Duhamel event mass.
:::

The five event tails are assembled into the failure mass of the gated drift control:
`errDrift = errPhi + errMuMatrix + N·errMuCoord + errMuStab + errDuhamel`, via the
containment `Bad ∩ support ⊆ E_φ ∪ E_μ ∪ E_{μ,coord} ∪ E_{μ-stab} ∪ E_W` and the union
bound.

:::theorem "ovmodel_mass_badDrift_le" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.mass_badDrift_le") (uses := "ovmodel_mass_phiMartingale_tail_le, ovmodel_mass_muPhiMatrix_tail_le, ovmodel_mass_muPhiCoord_tail_le, ovmodel_mass_muStability_tail_le, ovmodel_mass_duhamel_all_tail_le, ovmodel_stoppedEpochDriftControl_sharp3")
*Proved (drift-failure mass).* `mass {¬StoppedEpochDriftControl ΔA Δd} ≤ errDrift`.
:::

The drift event is now wired into the epoch concentration mass bound: the five-event
teleology is replaced by the three events `(A, DegH, drift)`, with the other slots
trivial. This gives `EpochConcGoodMassBound` with `errConc = errA + errD + errDrift`.

:::theorem "ovmodel_epochConcGoodMassBound_of_drift" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.epochConcGoodMassBound_of_drift") (uses := "ovmodel_mass_badDrift_le, ovmodel_epochConcGoodMassBound_of_six, ovmodel_hTele_of_stopped_incA_incDegH")
*Proved (three-event wiring).* `EpochConcGoodMassBound` follows from the A, D and drift event masses.
:::

The operator Gronwall bridge is proved with the actual density drop `α = L/(εC(N,2))`:
the generalized step `gated_gronwall_step_gen` and the endpoint comparison
`epochGronwallStep_gen`. The diagonal `p0α` term of the `E_A` perturbation is absorbed
using `γN ≥ 1`, which follows from the `GoodGraph` diagonal.

:::theorem "ovmodel_gated_gronwall_step_gen" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.gated_gronwall_step_gen")
*Proved.* `p0 ≤ p'(1+t)`, `δ ≤ γp0Nt` ⇒ `γp0N + δ ≤ γ(1+t)²p'N`.
:::

:::theorem "ovmodel_epochGronwallStep_gen" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.epochGronwallStep_gen") (uses := "ovmodel_gated_gronwall_step_gen, ovmodel_EpochConcGood, ovmodel_EpochReachable")
*Proved (operator Gronwall bridge).* `EpochConcGood δA δd s0 s'` + `EpochReachable L s0 s'` + `ε ≤ p'` + the drift budgets ⇒ the `γ(1+α)²` endpoint comparison.
:::

The concentration mass bound and the Gronwall bridge now feed the one-epoch bootstrap.
The good-start variant `oneEpochBootstrapProp_of_epochConcGood_good` carries the epoch-start
`GoodGraph` hypothesis that `epochGronwallStep_gen` needs, and
`oneEpochBootstrapProp_of_drift` discharges it from the drift events with the relative drop
`α = L/(ε_g C(N,2))`.

:::theorem "ovmodel_oneEpochBootstrapProp_of_epochConcGood_good" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.oneEpochBootstrapProp_of_epochConcGood_good") (uses := "ovmodel_oneEpochBootstrapProp_of_epochConcGood, ovmodel_EpochConcGoodMassBound")
*Proved.* The one-epoch bootstrap with `GoodGraph s0` added to the `hGronwall` hypothesis.
:::

:::theorem "ovmodel_oneEpochBootstrapProp_of_drift" (parent := "near_boundary") (lean := "EJP.P25_EJP1465.oneEpochBootstrapProp_of_drift") (uses := "ovmodel_oneEpochBootstrapProp_of_epochConcGood_good, ovmodel_epochGronwallStep_gen, ovmodel_epochConcGoodMassBound_of_drift")
*Proved.* Drift concentration plus the schedule `γ(k+1) = γ(k)(1+α)²`, `α = L/(ε_g C(N,2))`, and the endpoint density floor give `OneEpochBootstrapProp`.
:::

The full numerical schedule is now formalized. `hMain_of_freedman` assembles the epoch schedule, the drift and Freedman concentration estimates, the near-boundary exit, and the $`\delta`-smallness bounds; it is then fed into the epoch induction. The external Matrix Freedman inequality is kept as an explicit `Prop` hypothesis, never as an axiom.

:::theorem "ovmodel_noDenseDisconnection_of_freedman" (parent := "conjectures") (lean := "EJP.P25_EJP1465.noDenseDisconnection_of_freedman") (uses := "ovmodel_conj_4_1_and_4_2_of_noDenseDisconnection, ovmodel_NoDenseDisconnection")
*Proved, conditional on `External.DiscreteMatrixFreedmanStatement`.* The `hMain` existential package is constructed explicitly ($`\eta`$ from the Part-C rate, $`\varepsilon_g = \varepsilon^{5/2}\eta(1-\eta)/1024`$, $`\gamma_{\max}=\gamma_{t,\max}=\eta/64`$, $`L=\lfloor N\sqrt N\rfloor`$, $`K=\lfloor 2\binom N2/((1-q)L)\rfloor`$), all numerical smallness conditions are discharged, and `NoDenseDisconnection q` follows.
:::

:::theorem "ovmodel_conj_4_1_and_4_2_of_freedman" (parent := "conjectures") (lean := "EJP.P25_EJP1465.conj_4_1_and_4_2_of_freedman") (uses := "ovmodel_noDenseDisconnection_of_freedman, ovmodel_conj_4_1_and_4_2_of_noDenseDisconnection")
*Proved, conditional on `External.DiscreteMatrixFreedmanStatement`.* Both Conjecture 4.1 and the corrected Conjecture 4.2 follow from no dense disconnection.
:::

Conjecture 4.1 and the corrected Conjecture 4.2 remain open *unconditionally* and are not asserted as axioms in this formalization. The two nodes above prove them from the explicit external Matrix Freedman hypothesis. Independently, the formalization contains the asymptotic lower bound of {bpref "ovmodel_theorem_3_1_all_N"}[Theorem 3.1] for all $`N`, the reduction {bpref "ovmodel_conj_4_1_and_4_2_iff_liminf_probC"}[of both conjectures to a liminf bound on $`P(C_N)`], the dense-disconnection reduction {bpref "ovmodel_conj_4_1_and_4_2_of_noDenseDisconnection"}[of both conjectures to `NoDenseDisconnection`], {bpref "ovmodel_mass_epochDrift_le_deltaP"}[the L7 epoch drift bound replacing Lemma B.2], and {bpref "ovmodel_literal_conj_4_2_false"}[the refutation of the printed Conjecture 4.2].
