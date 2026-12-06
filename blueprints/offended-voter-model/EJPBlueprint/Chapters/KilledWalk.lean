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

How can we express the finite-time survival probability of the shadow lazy walk from {ref "ch-states"}[the states and absorption chapter] in a form that passes cleanly to the diffusive limit? This chapter develops the finite spectral theory of the killed lazy walk on $`\{1,\dots,N-1\}`. Diagonalizing the step operator in the discrete Dirichlet sine basis yields an exact finite sum for the survival probability; at the midpoint $`N = 2M`, $`x = M`, only odd modes survive, explaining the summation index $`2j+1` in {ref "ch-series"}[the survival-series chapter].

:::group "killed_ssrw"
Lazy walk and modes.
:::

:::definition "ejp_lib_step" (parent := "killed_ssrw") (lean := "EJP.Lib.RandomWalk.step")
One step of the lazy walk on $`\{1,\dots,N-1\}` with laziness $`\alpha`: stay put with probability $`\alpha`, move to either neighbour with probability $`(1-\alpha)/2`, and kill the walk upon hitting $`0` or $`N`.
:::

:::definition "ejp_lib_survProb" (parent := "killed_ssrw") (lean := "EJP.Lib.RandomWalk.survProb")
For the lazy walk with one-step operator {uses "ejp_lib_step"}[$`\mathrm{step}`], $`\mathrm{survProb}(N,\alpha,n,x)` is the probability that the walk started at $`x` remains in the interior $`\{1,\dots,N-1\}` after $`n` steps.
:::

:::theorem "ejp_lib_survProb_antitone" (parent := "killed_ssrw") (lean := "EJP.Lib.RandomWalk.survProb_antitone")
For $`0 \le \alpha \le 1`, the map $`n \mapsto \mathrm{survProb}(N,\alpha,n,x)` given by {uses "ejp_lib_survProb"}[the survival probability] is antitone: survival probabilities decrease with time.
:::

:::proof "ejp_lib_survProb_antitone"
The step operator preserves pointwise order and maps the interior indicator below itself; induction on $`n` yields the antitone bound.
:::

:::theorem "ejp_lib_step_sinMode" (parent := "killed_ssrw") (lean := "EJP.Lib.RandomWalk.step_sinMode")
Each discrete Dirichlet sine mode $`x \mapsto \sin(k\pi x/N)` is an eigenvector of {uses "ejp_lib_step"}[the lazy-walk step operator] with eigenvalue $`\alpha + (1-\alpha)\cos(k\pi/N)`.
:::

:::proof "ejp_lib_step_sinMode"
With $`\theta = k\pi/N`, apply the angle-addition identity $`\sin(\theta(x-1)) + \sin(\theta(x+1)) = 2\cos\theta\sin(\theta x)` together with the boundary conditions $`\sin 0 = 0` and $`\sin(k\pi) = 0`.
:::

:::theorem "ejp_lib_step_iterate_sinMode" (parent := "killed_ssrw") (lean := "EJP.Lib.RandomWalk.step_iterate_sinMode")
By {uses "ejp_lib_step_sinMode"}[the eigenvector identity], iterating $`\mathrm{step}` $`n` times multiplies the $`k`-th sine mode by $`(\alpha + (1-\alpha)\cos(k\pi/N))^n`.
:::

:::proof "ejp_lib_step_iterate_sinMode"
Induct on $`n`, using linearity of $`\mathrm{step}` and the single-step eigenvector identity.
:::

Knowing the eigenvectors of $`\mathrm{step}` is useful only once we can expand the interior indicator in that basis. The sine-expansion results below establish orthogonality of the Dirichlet modes, compute the mode coefficients, and iterate the operator term by term to obtain an explicit finite formula for {bpref "ejp_lib_survProb"}[the survival probability].

:::group "spectral_expansion"
Sine expansion.
:::

:::theorem "ejp_lib_sum_sinMode_mul_sinMode" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.sum_sinMode_mul_sinMode")
The discrete Dirichlet sine modes of {uses "ejp_lib_step_sinMode"}[the step operator] are orthogonal on $`\{1,\dots,N-1\}`: $`\sum_{x=1}^{N-1} \sin(k\pi x/N)\sin(l\pi x/N)` equals $`N/2` when $`k = l` and $`0` otherwise.
:::

:::proof "ejp_lib_sum_sinMode_mul_sinMode"
Apply $`\sin a\sin b = (\cos(a-b) - \cos(a+b))/2` and evaluate the resulting Dirichlet cosine sums. Symmetry of $`\sin(k\pi x/N)` in $`k` and $`x` gives the same orthogonality along the mode index.
:::

:::definition "ejp_lib_spectralCoeff" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.spectralCoeff")
The coefficient of mode $`k` in the sine expansion of the interior indicator is $`c_k = (2/N)\sum_{y=1}^{N-1}\sin(k\pi y/N)`.
:::

:::theorem "ejp_lib_spectralCoeff_even" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.spectralCoeff_even")
Even modes have coefficient $`c_k = 0` in {uses "ejp_lib_spectralCoeff"}[the sine expansion of the interior indicator].
:::

:::proof "ejp_lib_spectralCoeff_even"
Pair $`y` with $`N - y`: for even $`k`, the two sine values are negatives of each other and cancel.
:::

:::theorem "ejp_lib_spectralCoeff_odd" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.spectralCoeff_odd")
Odd modes have coefficient $`c_k = (2/N)\tan((N-k)\pi/(2N))` in {uses "ejp_lib_spectralCoeff"}[the sine expansion of the interior indicator].
:::

:::proof "ejp_lib_spectralCoeff_odd"
Dirichlet's sine sum evaluates the sum to $`\cot(k\pi/(2N)) = \tan((N-k)\pi/(2N))` for odd $`k`.
:::

:::theorem "ejp_lib_interiorIndicator_eq_sum_sinMode" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.interiorIndicator_eq_sum_sinMode")
On $`\{1,\dots,N-1\}`, the interior indicator equals $`\sum_{k=1}^{N-1} c_k \sin(k\pi x/N)` with coefficients {uses "ejp_lib_spectralCoeff"}[$`c_k`], by {uses "ejp_lib_sum_sinMode_mul_sinMode"}[orthogonality of the sine modes].
:::

:::proof "ejp_lib_interiorIndicator_eq_sum_sinMode"
Substitute the definition of $`c_k`, interchange the two finite sums, and apply orthogonality along the mode index so that only the $`y = x` term survives.
:::

:::theorem "ejp_lib_survProb_eq_spectral_sum" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.survProb_eq_spectral_sum")
Iterating $`\mathrm{step}` multiplies each mode by its eigenvalue power, so {uses "ejp_lib_survProb"}[the survival probability] is $`\mathrm{survProb}(N,\alpha,n,x) = \sum_{k=1}^{N-1} c_k (\alpha + (1-\alpha)\cos(k\pi/N))^n \sin(k\pi x/N)`, using {uses "ejp_lib_interiorIndicator_eq_sum_sinMode"}[the interior-indicator expansion] and {uses "ejp_lib_step_iterate_sinMode"}[the iterated eigenvector identity].
:::

:::proof "ejp_lib_survProb_eq_spectral_sum"
Expand the initial interior indicator in the sine basis, use linearity of the $`n`-fold iterate over finite sums and scalar multiples, and apply the iterated eigenvector identity.
:::

:::theorem "ejp_lib_survProb_midpoint_even" (parent := "spectral_expansion") (lean := "EJP.Lib.RandomWalk.survProb_midpoint_even")
Specializing {uses "ejp_lib_survProb_eq_spectral_sum"}[the spectral expansion] to $`N = 2M` and $`x = M`, only odd modes survive, with alternating sign $`(-1)^j` on mode $`2j+1`.
:::

:::proof "ejp_lib_survProb_midpoint_even"
Even modes vanish because $`\sin(i\pi) = 0`, while the odd mode $`2j+1` evaluates to $`\sin((2j+1)\pi/2) = (-1)^j`. Reindex the odd modes in $`\{1,\dots,2M-1\}` by $`j \in \{0,\dots,M-1\}`.
:::

We now have an exact finite alternating sum over odd modes for the midpoint survival probability at $`N = 2M` — matching the structure of {bpref "ovmodel_S"}[the corrected survival series $`S`]. Passing this sum to the limit $`M \to \infty` is the task of {ref "ch-scaling-limit"}[the diffusive scaling limit].
