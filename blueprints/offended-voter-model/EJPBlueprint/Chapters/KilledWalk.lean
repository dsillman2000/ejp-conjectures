import Verso
import VersoManual
import VersoBlueprint
import EJP.Lib.RandomWalk.LazySSRW
import EJP.Lib.RandomWalk.Spectral

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The killed lazy walk: finite spectral theory" =>
%%%
tag := "ch-killed-walk"
%%%

This chapter develops the finite spectral theory of the killed lazy walk. The walk is the shadow process of the coupling in {ref "ch-states"}[the states and absorption chapter]; its survival probability supplies the term that lower-bounds $`P(A_N)`. The odd modes isolated here are precisely those that survive at the midpoint, explaining the summation index $`2j+1` in {ref "ch-series"}[the survival-series chapter].

:::group "killed_ssrw"
Lazy walk and modes.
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

The step operator is diagonal on the discrete Dirichlet sine modes, but this is useful only because those modes are orthogonal. The next group expands the interior indicator in this basis and iterates the operator term by term, giving an explicit finite formula for {bpref "ejp_lib_survProb"}[the survival probability] — the formula passed to the limit in {ref "ch-scaling-limit"}[the scaling-limit chapter].

:::group "spectral_expansion"
Sine expansion.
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

The midpoint case is the one the paper needs: at $`N=2M` and $`x=M`, only odd modes survive and they carry the alternating sign $`(-1)^j` — exactly the pattern of {bpref "ovmodel_S"}[the corrected survival series]. Taking $`M\to\infty` is the subject of {ref "ch-scaling-limit"}[the diffusive scaling limit].
