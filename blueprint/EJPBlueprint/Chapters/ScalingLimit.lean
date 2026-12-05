import Verso
import VersoManual
import VersoBlueprint
import EJP.Lib.RandomWalk.SpectralLimit
import EJP.P25_EJP1465.Series
import EJP.P25_EJP1465.Spectral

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
