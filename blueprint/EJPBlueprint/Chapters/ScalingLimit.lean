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

:::group "scaling_limit"
Diffusive scaling limit of the midpoint survival probability by dominated convergence.
:::

:::definition "ejp_lib_limitTerm" (parent := "scaling_limit") (lean := "EJP.Lib.RandomWalk.limitTerm")
The limiting term of mode $`2j+1` is $`(4/\pi)(-1)^j/(2j+1)\exp(-(1-\alpha)\pi^2(2j+1)^2x/2)`.
:::

:::theorem "ejp_lib_tendsto_spectralCoeff_odd" (parent := "scaling_limit") (lean := "EJP.Lib.RandomWalk.tendsto_spectralCoeff_odd")
{uses "ejp_lib_spectralCoeff_odd"}[] For fixed odd mode $`2j+1`, the coefficient $`c_{2j+1}` tends to $`4/((2j+1)\pi)` as $`M\to\infty`.
:::

:::proof "ejp_lib_tendsto_spectralCoeff_odd"
Write the coefficient as $`(4/((2j+1)\pi))\cos\theta\cdot\theta/\sin\theta` with $`\theta=(2j+1)\pi/(4M)\to0` and use Dirichlet's $`\sin\theta/\theta\to1`.
:::

:::theorem "ejp_lib_tendsto_eigval_pow_floor" (parent := "scaling_limit") (lean := "EJP.Lib.RandomWalk.tendsto_eigval_pow_floor")
{uses "ejp_lib_step_sinMode"}[] For $`0<\alpha<1` and $`x>0`, $`(\alpha+(1-\alpha)\cos((2j+1)\pi/(2M)))^{\lfloor 4M^2x\rfloor}` tends to $`\exp(-(1-\alpha)\pi^2(2j+1)^2x/2)`.
:::

:::proof "ejp_lib_tendsto_eigval_pow_floor"
Rewrite the eigenvalue as $`1-u` with $`u=2(1-\alpha)\sin^2\theta`, use $`\log(1-u)/u\to-1` and $`4M^2u\to(1-\alpha)(2j+1)^2\pi^2/2`, then exponentiate.
:::

:::theorem "ejp_lib_abs_spectralCoeff_odd_le" (parent := "scaling_limit") (lean := "EJP.Lib.RandomWalk.abs_spectralCoeff_odd_le")
{uses "ejp_lib_spectralCoeff_odd"}[] Uniformly in $`M>j`, $`|c_{2j+1}|\le2/(2j+1)`.
:::

:::proof "ejp_lib_abs_spectralCoeff_odd_le"
Use $`0\le\cos\theta\le1` and Jordan's inequality $`\sin\theta\ge(2/\pi)\theta`.
:::

:::theorem "ejp_lib_abs_eigval_odd_le_exp" (parent := "scaling_limit") (lean := "EJP.Lib.RandomWalk.abs_eigval_odd_le_exp")
{uses "ejp_lib_step_sinMode"}[] With $`c=\min(2(1-\alpha),2\alpha)>0` and $`t=(2j+1)/(2M)`, $`|\mathrm{eigval}|\le\exp(-ct^2)` uniformly in $`M>j`.
:::

:::proof "ejp_lib_abs_eigval_odd_le_exp"
Bound $`\mathrm{eigval}\le1-2(1-\alpha)t^2` above by $`\exp(-2(1-\alpha)t^2)` via Jordan, and $`-\mathrm{eigval}\le1-2\alpha` below by $`\exp(-2\alpha t^2)`.
:::

:::theorem "ejp_lib_tendsto_survProb_midpoint_even" (parent := "scaling_limit") (lean := "EJP.Lib.RandomWalk.tendsto_survProb_midpoint_even")
{uses "ejp_lib_survProb_midpoint_even"}[] {uses "ejp_lib_limitTerm"}[] {uses "ejp_lib_tendsto_spectralCoeff_odd"}[] {uses "ejp_lib_tendsto_eigval_pow_floor"}[] {uses "ejp_lib_abs_spectralCoeff_odd_le"}[] {uses "ejp_lib_abs_eigval_odd_le_exp"}[] For $`0<\alpha<1` and $`x>0`, $`\mathrm{survProb}(2M,\alpha,\lfloor4M^2x\rfloor,M)` converges to $`\sum_j \mathrm{limitTerm}(\alpha,x,j)`.
:::

:::proof "ejp_lib_tendsto_survProb_midpoint_even"
Rewrite the finite midpoint sum as a $`\mathbb N`-indexed $`\mathrm{tsum}` and apply dominated convergence with a summable geometric majorant obtained from the two uniform bounds.
:::

:::group "paper_limit"
Paper-layer identification of the scaling limit with the corrected survival series.
:::

:::theorem "ovmodel_tsum_limitTerm_eq_S" (parent := "paper_limit") (lean := "EJP.P25_EJP1465.tsum_limitTerm_eq_S")
{uses "ejp_lib_limitTerm"}[] {uses "ovmodel_S"}[] Setting $`\alpha=1-q` makes the library limit series equal $`S(qx)`, the corrected survival series of Conjecture 4.2 and Theorem 3.1.
:::

:::proof "ovmodel_tsum_limitTerm_eq_S"
Substitute $`\alpha=1-q` in $`\mathrm{limitTerm}`; the exponential factor becomes that of $`\mathrm{sTerm}(qx)`, and `tsum_mul_left` pulls out $`4/\pi`.
:::

:::theorem "ovmodel_tendsto_survProb_midpoint_S" (parent := "paper_limit") (lean := "EJP.P25_EJP1465.tendsto_survProb_midpoint_S")
{uses "ejp_lib_tendsto_survProb_midpoint_even"}[] {uses "ovmodel_tsum_limitTerm_eq_S"}[] For $`0<q<1` and $`x>0`, $`\mathrm{survProb}(2M,1-q,\lfloor4M^2x\rfloor,M)\to S(qx)`.
:::

:::proof "ovmodel_tendsto_survProb_midpoint_S"
Instantiate the library limit at $`\alpha=1-q` and rewrite its limit with the series identity.
:::

:::theorem "ovmodel_tendsto_survProb_midpoint_S_rescaled" (parent := "paper_limit") (lean := "EJP.P25_EJP1465.tendsto_survProb_midpoint_S_rescaled")
{uses "ovmodel_tendsto_survProb_midpoint_S"}[] Rescaling time to $`\lfloor4M^2(x/q)\rfloor` gives convergence to $`S(x)`.
:::

:::proof "ovmodel_tendsto_survProb_midpoint_S_rescaled"
Specialize the previous theorem at $`x/q` and use $`q(x/q)=x`.
:::


:::group "binomial"
Finite binomial tails and interval monotonicity of the killed walk.
:::

:::definition "ejp_lib_binomProb" (parent := "binomial") (lean := "EJP.Lib.Probability.binomProb")
The binomial mass $`\binom nk p^k(1-p)^{n-k}`.
:::

:::theorem "ejp_lib_binom_variance" (parent := "binomial") (lean := "EJP.Lib.Probability.binom_variance")
{uses "ejp_lib_binomProb"}[] The variance of the binomial law is $`np(1-p)`.
:::

:::proof "ejp_lib_binom_variance"
Use the factorial second moment, the identity $`k(k-1)\binom nk=n(n-1)\binom{n-2}{k-2}` and the binomial theorem.
:::

:::theorem "ejp_lib_binom_lower_tail_le" (parent := "binomial") (lean := "EJP.Lib.Probability.binom_lower_tail_le")
{uses "ejp_lib_binom_variance"}[] For $`m<np`, $`\sum_{k<m}\mathbb P(k)\le np(1-p)/(np-m)^2`.
:::

:::proof "ejp_lib_binom_lower_tail_le"
Finite Chebyshev: on $`k<m` we have $`(np-m)^2\le(np-k)^2`, and the full sum of $`(np-k)^2\mathbb P(k)` is the variance.
:::

:::theorem "ejp_lib_survProb_mono_N" (parent := "binomial") (lean := "EJP.Lib.RandomWalk.survProb_mono_N")
The killed-walk survival probability is monotone in the interval size.
:::

:::proof "ejp_lib_survProb_mono_N"
An interior step keeps the same formula in the larger interval; outside the smaller interior the step is zero.
:::

:::theorem "ejp_lib_survProb_reflect" (parent := "binomial") (lean := "EJP.Lib.RandomWalk.survProb_reflect")
The killed walk is symmetric under $`x\mapsto N-x`.
:::

:::group "partial_results"
Theorem 3.1 in even-$`N` form and the failure of the literal printed Conjecture 4.2; the open conjectures themselves are not part of the blueprint's proved statements.
:::

:::theorem "ovmodel_theorem_3_1_eventually_ge" (parent := "partial_results") (lean := "EJP.P25_EJP1465.theorem_3_1_eventually_ge")
{uses "ovmodel_probA_ge_survProb_sub_binom"}[] {uses "ovmodel_tendsto_survProb_midpoint_S"}[] {uses "ejp_lib_binom_lower_tail_le"}[] {uses "ovmodel_S"}[] For $`0<q<1` and $`\varepsilon>0`, eventually $`S(q/(2(1-q)))-\varepsilon\le P(A_{2M})`.
:::

:::proof "ovmodel_theorem_3_1_eventually_ge"
By continuity of $`S` pick $`x_1>1/(2(1-q))` with $`S(qx_1)\ge S(x_0)-\varepsilon/4`. Apply the clock lower bound with $`n=\lfloor4M^2x_1\rfloor`; the survival term tends to $`S(qx_1)`, and finite Chebyshev bounds the binomial tail by $`O(1/M^2)`.
:::

:::theorem "ovmodel_theorem_3_1" (parent := "partial_results") (lean := "EJP.P25_EJP1465.theorem_3_1")
{uses "ovmodel_theorem_3_1_eventually_ge"}[] $`S(q/(2(1-q)))\le\liminf_M P(A_{2M})`.
:::

:::proof "ovmodel_theorem_3_1"
Apply the eventual bound for every $`\varepsilon>0`; $`P(A_N)\le1` makes the liminf well behaved.
:::

:::theorem "ovmodel_literal_conj_4_2_false" (parent := "partial_results") (lean := "EJP.P25_EJP1465.literal_conj_4_2_false")
{uses "ovmodel_theorem_3_1_eventually_ge"}[] {uses "ovmodel_S_half_gt_b_half"}[] The literal printed Conjecture 4.2 with the series $`b` is false: $`P(A_{2M})` at $`q=1/2` does not converge to $`b(1/2)`.
:::

:::proof "ovmodel_literal_conj_4_2_false"
Take $`\varepsilon=(S(1/2)-b(1/2))/2`. Convergence to $`b(1/2)` would force $`P(A_{2M})<b(1/2)+\varepsilon`, contradicting $`P(A_{2M})\ge S(1/2)-\varepsilon=b(1/2)+\varepsilon`.
:::
