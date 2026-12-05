import Verso
import VersoManual
import VersoBlueprint
import EJP.Lib.FinGraph.Cut
import EJP.Lib.RandomWalk.LazySSRW
import EJP.Lib.RandomWalk.Spectral
import EJP.Lib.RandomWalk.SpectralLimit
import EJP.P25_EJP1465.State
import EJP.P25_EJP1465.Events
import EJP.P25_EJP1465.Series

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The finite layer" =>

:::group "states"
States, absorption, and final events.
:::

:::definition "ovmodel_state" (parent := "states") (lean := "EJP.P25_EJP1465.State")
A state on $`\Lambda_N = \{1,\dots,N\}` consists of the set $`Z` of vertices holding opinion 1 and the set $`E` of edges still present (a subset of the edges of the complete graph $`E_N`, without loops).
:::

:::definition "ovmodel_zmin" (parent := "states") (lean := "EJP.P25_EJP1465.State.zMin")
The minority count is
$$`Z^{\min}_n = \min(Z_n, N - Z_n).`$$
Here $`Z_n = |Z \cap \Lambda_N|` is the number of vertices holding opinion 1.
:::

:::definition "ovmodel_absorbed" (parent := "states") (lean := "EJP.P25_EJP1465.State.IsAbsorbed")
A state is absorbed when no discordant edge remains: there is no $`\{x,y\} \in E` with $`x \in Z` and $`y \notin Z`.
:::

:::definition "ovmodel_events" (parent := "states") (lean := "EJP.P25_EJP1465.EventA, EJP.P25_EJP1465.EventB, EJP.P25_EJP1465.EventC")
Definition 2.1 of the paper gives three mutually exclusive final states. Segregation $`A_N`: the final graph is disconnected and $`Z^{\min}_\infty > 0`. Disconnected consensus $`B_N`: the final graph is disconnected and $`Z^{\min}_\infty = 0`. Connected consensus $`C_N`: the final graph is connected and $`Z^{\min}_\infty = 0`.
:::

:::theorem "ovmodel_cut" (parent := "states") (lean := "EJP.Lib.FinGraph.exists_adj_crossing_of_connected")
In a connected graph, if some vertex satisfies a predicate $`p` and another does not, some edge joins a vertex satisfying $`p` to one that does not. This is a generic lemma, independent of the voter model.
:::

:::proof "ovmodel_cut"
Take a walk between the two vertices and stop at the first step where $`p` fails.
:::

:::theorem "ovmodel_absorbed_disconnected" (parent := "states") (lean := "EJP.P25_EJP1465.not_connected_of_absorbed_of_zMin_pos")
{uses "ovmodel_cut"}[] An absorbed state with both opinions present is disconnected.
:::

:::proof "ovmodel_absorbed_disconnected"
Otherwise the cut lemma applied to the set of opinion-1 vertices yields a discordant edge, contradicting absorption.
:::

:::theorem "ovmodel_partition" (parent := "states") (lean := "EJP.P25_EJP1465.absorbed_partition")
{uses "ovmodel_absorbed_disconnected"}[] Every absorbed state lies in $`A_N`, $`B_N` or $`C_N`.
:::

:::proof "ovmodel_partition"
Split on whether $`Z^{\min}=0` and on connectivity.
:::

:::theorem "ovmodel_disjoint" (parent := "states") (lean := "EJP.P25_EJP1465.events_pairwise_disjoint")
The events $`A_N`, $`B_N`, $`C_N` are pairwise disjoint.
:::

:::proof "ovmodel_disjoint"
They differ in $`Z^{\min}` being positive or zero, or in connectivity.
:::

:::group "series"
Survival series and the published typo.
:::

:::definition "ovmodel_S" (parent := "series") (lean := "EJP.P25_EJP1465.S")
The intended survival function of Conjecture 4.2 is
$$`S(x) = \frac4\pi\sum_{j\ge0}\frac{(-1)^j}{2j+1}e^{-\frac{\pi^2}{2}(2j+1)^2x}.`$$
Only odd Dirichlet modes survive at the midpoint.
:::

:::definition "ovmodel_b" (parent := "series") (lean := "EJP.P25_EJP1465.b")
The series printed in equation (3.1) replaces $`(2j+1)^2` with $`(j+1)^2`.
:::

:::theorem "ovmodel_S_half_gt_b_half" (parent := "series") (lean := "EJP.P25_EJP1465.S_half_gt_b_half")
{uses "ovmodel_S"}[] {uses "ovmodel_b"}[] At $`x = 1/2` the corrected series strictly exceeds the printed one: $`b(1/2) < S(1/2)`.
:::

:::proof "ovmodel_S_half_gt_b_half"
Compare the two-term lower bound for $`S` with the three-term upper bound for $`b`; the common
$`j=0` terms cancel, and the remaining gap follows from $`\pi > 3`.
:::

:::group "killed_ssrw"
Killed lazy walk and sine eigenmodes.
:::

:::definition "ejp_lib_step" (parent := "killed_ssrw") (lean := "EJP.Lib.RandomWalk.step")
One step of the walk on $`\{1,\dots,N-1\}` with laziness $`\alpha`: stay with probability
$`\alpha`, move to either neighbour with probability $`(1-\alpha)/2`, and be killed at $`0` or
$`N`.
:::

:::definition "ejp_lib_survProb" (parent := "killed_ssrw") (lean := "EJP.Lib.RandomWalk.survProb")
{uses "ejp_lib_step"}[] $`\mathrm{survProb}(N,\alpha,n,x)` is the probability that the walk started at $`x` is still in
the interior after $`n` steps.
:::

:::theorem "ejp_lib_survProb_antitone" (parent := "killed_ssrw") (lean := "EJP.Lib.RandomWalk.survProb_antitone")
{uses "ejp_lib_survProb"}[] For $`0 \le \alpha \le 1`, $`n \mapsto \mathrm{survProb}(N,\alpha,n,x)` is antitone: survival
probabilities decrease with time.
:::

:::proof "ejp_lib_survProb_antitone"
The step operator is monotone and sends the interior indicator below itself; induction on $`n`
gives the claim.
:::

:::theorem "ejp_lib_step_sinMode" (parent := "killed_ssrw") (lean := "EJP.Lib.RandomWalk.step_sinMode")
{uses "ejp_lib_step"}[] The discrete Dirichlet sine mode is an eigenvector of $`\mathrm{step}` with eigenvalue
$`\alpha + (1-\alpha)\cos(k\pi/N)`.
:::

:::proof "ejp_lib_step_sinMode"
With $`\theta = k\pi/N`, use $`\sin(\theta(x-1))+\sin(\theta(x+1)) = 2\cos\theta\sin(\theta x)`
and the boundary values $`\sin 0 = 0` and $`\sin(k\pi) = 0`.
:::

:::theorem "ejp_lib_step_iterate_sinMode" (parent := "killed_ssrw") (lean := "EJP.Lib.RandomWalk.step_iterate_sinMode")
{uses "ejp_lib_step_sinMode"}[] Iterating $`n` steps multiplies the sine mode by $`(\alpha + (1-\alpha)\cos(k\pi/N))^n`.
:::

:::proof "ejp_lib_step_iterate_sinMode"
Induct on $`n`, using linearity of $`\mathrm{step}` and the eigenvector identity.
:::

:::group "spectral_expansion"
Finite sine expansion of the survival probability.
:::

:::theorem "ejp_lib_sum_sinMode_mul_sinMode" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.sum_sinMode_mul_sinMode")
{uses "ejp_lib_step_sinMode"}[] The discrete Dirichlet sine modes are orthogonal on $`\{1,\dots,N-1\}`: $`\sum_x\sin(k\pi x/N)\sin(l\pi x/N)` equals $`N/2` when $`k=l` and $`0` otherwise.
:::

:::proof "ejp_lib_sum_sinMode_mul_sinMode"
Use $`\sin a\sin b=(\cos(a-b)-\cos(a+b))/2` and the Dirichlet cosine sums. Symmetry of the sine in $`k` and $`x` gives the same orthogonal family along the mode index.
:::

:::definition "ejp_lib_spectralCoeff" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.spectralCoeff")
The coefficient of mode $`k` in the sine expansion of the interior indicator is $`(2/N)\sum_{y=1}^{N-1}\sin(k\pi y/N)`.
:::

:::theorem "ejp_lib_spectralCoeff_even" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.spectralCoeff_even")
{uses "ejp_lib_spectralCoeff"}[] Even modes have coefficient $`0`.
:::

:::proof "ejp_lib_spectralCoeff_even"
Pair $`y` with $`N-y`: for even $`k` the two sine values cancel.
:::

:::theorem "ejp_lib_spectralCoeff_odd" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.spectralCoeff_odd")
{uses "ejp_lib_spectralCoeff"}[] Odd modes have coefficient $`(2/N)\tan((N-k)\pi/(2N))`.
:::

:::proof "ejp_lib_spectralCoeff_odd"
Dirichlet's sine sum gives $`\cot(k\pi/(2N))=\tan((N-k)\pi/(2N))` for odd $`k`.
:::

:::theorem "ejp_lib_interiorIndicator_eq_sum_sinMode" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.interiorIndicator_eq_sum_sinMode")
{uses "ejp_lib_spectralCoeff"}[] {uses "ejp_lib_sum_sinMode_mul_sinMode"}[] The interior indicator is the finite sum $`\sum_{k=1}^{N-1}c_k\sin(k\pi x/N)`.
:::

:::proof "ejp_lib_interiorIndicator_eq_sum_sinMode"
Insert the coefficients, interchange the two finite sums, and apply orthogonality along the mode index. Only the term $`y=x` survives.
:::

:::theorem "ejp_lib_survProb_eq_spectral_sum" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.survProb_eq_spectral_sum")
{uses "ejp_lib_survProb"}[] {uses "ejp_lib_step_iterate_sinMode"}[] {uses "ejp_lib_interiorIndicator_eq_sum_sinMode"}[] Iterating $`\mathrm{step}` multiplies each mode by its eigenvalue power: $`\mathrm{survProb}(N,\alpha,n,x)=\sum_k c_k(\alpha+(1-\alpha)\cos(k\pi/N))^n\sin(k\pi x/N)`.
:::

:::proof "ejp_lib_survProb_eq_spectral_sum"
Expand the initial indicator, use linearity of the iterate over finite sums and scalar multiplication, then apply the eigenvector identity.
:::

:::theorem "ejp_lib_survProb_midpoint_even" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.survProb_midpoint_even")
{uses "ejp_lib_survProb_eq_spectral_sum"}[] At $`N=2M` and $`x=M`, only odd modes survive, with sign $`(-1)^j` on mode $`2j+1`.
:::

:::proof "ejp_lib_survProb_midpoint_even"
Even modes vanish because $`\sin(i\pi)=0`; the odd mode $`2j+1` gives $`\sin((2j+1)\pi/2)=(-1)^j`. Reindex the odd sites of $`\{0,\dots,2M-1\}` by $`j\in\{0,\dots,M-1\}`.
:::

:::definition "ejp_lib_limitTerm" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.limitTerm")
The limiting term of mode $`2j+1` is $`(4/\pi)(-1)^j/(2j+1)\exp(-(1-\alpha)\pi^2(2j+1)^2x/2)`.
:::

:::theorem "ejp_lib_tendsto_spectralCoeff_odd" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.tendsto_spectralCoeff_odd")
{uses "ejp_lib_spectralCoeff_odd"}[] For fixed odd mode $`2j+1`, the coefficient $`c_{2j+1}` tends to $`4/((2j+1)\pi)` as $`M\to\infty`.
:::

:::proof "ejp_lib_tendsto_spectralCoeff_odd"
Write the coefficient as $`(4/((2j+1)\pi))\cos\theta\cdot\theta/\sin\theta` with $`\theta=(2j+1)\pi/(4M)\to0` and use Dirichlet's $`\sin\theta/\theta\to1`.
:::

:::theorem "ejp_lib_tendsto_eigval_pow_floor" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.tendsto_eigval_pow_floor")
{uses "ejp_lib_step_sinMode"}[] For $`0<\alpha<1` and $`x>0`, $`(\alpha+(1-\alpha)\cos((2j+1)\pi/(2M)))^{\lfloor 4M^2x\rfloor}` tends to $`\exp(-(1-\alpha)\pi^2(2j+1)^2x/2)`.
:::

:::proof "ejp_lib_tendsto_eigval_pow_floor"
Rewrite the eigenvalue as $`1-u` with $`u=2(1-\alpha)\sin^2\theta`, use $`\log(1-u)/u\to-1` and $`4M^2u\to(1-\alpha)(2j+1)^2\pi^2/2`, then exponentiate.
:::

:::theorem "ejp_lib_abs_spectralCoeff_odd_le" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.abs_spectralCoeff_odd_le")
{uses "ejp_lib_spectralCoeff_odd"}[] Uniformly in $`M>j`, $`|c_{2j+1}|\le2/(2j+1)`.
:::

:::proof "ejp_lib_abs_spectralCoeff_odd_le"
Use $`0\le\cos\theta\le1` and Jordan's inequality $`\sin\theta\ge(2/\pi)\theta`.
:::

:::theorem "ejp_lib_abs_eigval_odd_le_exp" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.abs_eigval_odd_le_exp")
{uses "ejp_lib_step_sinMode"}[] With $`c=\min(2(1-\alpha),2\alpha)>0` and $`t=(2j+1)/(2M)`, $`|\mathrm{eigval}|\le\exp(-ct^2)` uniformly in $`M>j`.
:::

:::proof "ejp_lib_abs_eigval_odd_le_exp"
Bound $`\mathrm{eigval}\le1-2(1-\alpha)t^2` above by $`\exp(-2(1-\alpha)t^2)` via Jordan, and $`-\mathrm{eigval}\le1-2\alpha` below by $`\exp(-2\alpha t^2)`.
:::

:::theorem "ejp_lib_tendsto_survProb_midpoint_even" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.tendsto_survProb_midpoint_even")
{uses "ejp_lib_survProb_midpoint_even"}[] {uses "ejp_lib_limitTerm"}[] {uses "ejp_lib_tendsto_spectralCoeff_odd"}[] {uses "ejp_lib_tendsto_eigval_pow_floor"}[] {uses "ejp_lib_abs_spectralCoeff_odd_le"}[] {uses "ejp_lib_abs_eigval_odd_le_exp"}[] For $`0<\alpha<1` and $`x>0`, $`\mathrm{survProb}(2M,\alpha,\lfloor4M^2x\rfloor,M)` converges to $`\sum_j \mathrm{limitTerm}(\alpha,x,j)`.
:::

:::proof "ejp_lib_tendsto_survProb_midpoint_even"
Rewrite the finite midpoint sum as a $`\mathbb N`-indexed $`\mathrm{tsum}` and apply dominated convergence with a summable geometric majorant obtained from the two uniform bounds.
:::
