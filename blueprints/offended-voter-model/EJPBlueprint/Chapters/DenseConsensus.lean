import Verso
import VersoManual
import VersoBlueprint
import EJP.Lib.Probability.Expect
import EJP.Lib.FinGraph.ErdosRenyi
import EJP.Lib.FinGraph.MinDegree
import EJP.P25_EJP1465.ErdosRenyiDegrees
import EJP.P25_EJP1465.Delayed
import EJP.P25_EJP1465.DenseConsensus
import EJP.P25_EJP1465.PartialResults

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Dense connected consensus" =>
%%%
tag := "ch-dense-consensus"
%%%

When $`1 - q_N = O(N^{-\delta})` for some $`\delta > 0`, edge deletions are rare on the quadratic timescale $`N^2`. Does the offended voter model reach consensus on a dense, connected graph with high probability? This chapter develops the finite-expectation and Erdős–Rényi degree infrastructure, introduces the delayed chain coupled to its dynamical deletion graph, and combines them with a variance supermartingale to prove Proposition 3.3 and Theorem 3.4 for every $`\kappa \in (0, 1)`.

:::group "erdos_renyi"
Erdős–Rényi.
:::

:::definition "ejp_lib_expect" (parent := "erdos_renyi") (lean := "EJP.Lib.Probability.expect")
For a `PMF` $`p` on a finite type $`\alpha` and a real-valued function $`f : \alpha \to \mathbb{R}`, the expectation is $`\mathbb{E}_p[f] = \sum_a p(a) f(a)`.
:::

:::theorem "ejp_lib_massOf_ge_le_expect_div" (parent := "erdos_renyi") (lean := "EJP.Lib.Probability.massOf_ge_le_expect_div")
For any nonnegative function $`f \ge 0` and $`c > 0`, Markov's inequality gives $`p\{f \ge c\} \le \mathbb{E}_p[f] / c`, using {uses "ejp_lib_expect"}[finite expectation].
:::

:::proof "ejp_lib_massOf_ge_le_expect_div"
Rewrite the event mass as the expectation of its indicator and bound $`c \cdot \mathbf{1}_{f \ge c} \le f` pointwise.
:::

:::definition "ejp_lib_erPMF" (parent := "erdos_renyi") (lean := "EJP.Lib.FinGraph.bernPMF, EJP.Lib.FinGraph.erPMF")
The Bernoulli distribution `bernPMF` on `Bool` with parameter $`p \in [0, 1]` induces the product measure `erPMF` on subsets of a finite set $`s`, constructed recursively over `s.toList`.
:::

:::theorem "ejp_lib_connected_of_card_lt_two_mul_degree" (parent := "erdos_renyi") (lean := "EJP.Lib.FinGraph.connected_of_card_lt_two_mul_degree")
If a nonempty finite simple graph $`G` satisfies $`|V| < 2 \deg_G(v)` for every vertex $`v`, then $`G` is connected.
:::

:::proof "ejp_lib_connected_of_card_lt_two_mul_degree"
Any two distinct vertices $`u, w` have neighbourhoods of total size exceeding $`|V|`, so their neighbourhoods intersect and give a path of length $`2`.
:::

:::theorem "ovmodel_erPMF_min_degree_ge_tendsto" (parent := "erdos_renyi") (lean := "EJP.P25_EJP1465.erPMF_min_degree_ge_tendsto")
For fixed $`p \in (0, 1)` and $`\varepsilon > 0`, the minimum degree of {uses "ejp_lib_erPMF"}[the Erdős–Rényi graph $`G(N, p)`] is at least $`(p - \varepsilon)N` with probability tending to $`1` as $`N \to \infty` (Lemma 6.5).
:::

:::proof "ovmodel_erPMF_min_degree_ge_tendsto"
Each vertex degree in $`G(N, p)` has law $`\mathrm{Bin}(N - 1, p)`, so a Chernoff lower-tail bound and a union bound over the $`N` vertices yield an error of at most $`N e^{\ell - \ell^2 N / 2} \to 0`.
:::

Rather than tracking the random clock of discordant edges directly, it is cleaner to draw a uniform pair from all edges of $`K_N` at every step and delete it in a coupled auxiliary graph regardless of discordance.

:::group "delayed"
Delayed coupling.
:::

:::definition "ovmodel_delayedChain" (parent := "delayed") (lean := "EJP.P25_EJP1465.delayedStep, EJP.P25_EJP1465.delayedChain")
The delayed step `delayedStep` draws a uniform pair $`e` from $`K_N` and applies the usual update of {uses "ovmodel_stepPMF"}[the offended voter step] only when $`e` is a present discordant edge; `delayedChain` iterates this kernel.
:::

:::definition "ovmodel_deletionGraphChain" (parent := "delayed") (lean := "EJP.P25_EJP1465.deletionGraphStep, EJP.P25_EJP1465.deletionGraphChain, EJP.P25_EJP1465.horizon")
The dynamical deletion graph `deletionGraphChain` iterates `deletionGraphStep`, deleting each drawn pair with probability $`1 - q` irrespective of discordance, up to the horizon $`n_2(N) = \lfloor \log(1/(\kappa + \varepsilon)) N^2 / (2(1 - q_N)) \rfloor`.
:::

:::definition "ovmodel_coupledDelayedChain" (parent := "delayed") (lean := "EJP.P25_EJP1465.coupledDelayedChain")
The joint chain `coupledDelayedChain` samples the pair and outcome once per step to drive both {uses "ovmodel_delayedChain"}[the delayed chain] and {uses "ovmodel_deletionGraphChain"}[the deletion graph].
:::

:::theorem "ovmodel_deletionGraph_subset_state" (parent := "delayed") (lean := "EJP.P25_EJP1465.deletionGraph_subset_state")
Along {uses "ovmodel_coupledDelayedChain"}[the coupled delayed chain] started from $`E_0 \subseteq s_0.\mathrm{edges}`, every state $`(s_n, E_n)` in the support satisfies $`E_n \subseteq s_n.\mathrm{edges}`.
:::

:::proof "ovmodel_deletionGraph_subset_state"
By induction on $`n`: the delayed update only deletes an edge when outcome $`2` occurs, in which case the same edge is erased from $`E_n`.
:::

:::theorem "ovmodel_deletionGraph_min_degree_uniform" (parent := "delayed") (lean := "EJP.P25_EJP1465.deletionGraph_min_degree_uniform")
For $`\kappa \in (0, 1)`, $`\varepsilon > 0` with $`\kappa + \varepsilon < 1`, and any $`0 \le q_N < 1`, there exists $`\ell > 0` such that for all large $`N` and all times $`n \le n_2(N)` below {uses "ovmodel_deletionGraphChain"}[the horizon], every vertex of the deletion graph has degree at least $`\kappa N` with probability at least $`1 - N e^{\ell(1 - \varepsilon N / 2)}`.
:::

:::proof "ovmodel_deletionGraph_min_degree_uniform"
Bound the exponential moment of each vertex degree by induction on the step, compare $`(1 - r(1 + \ell)/\binom{N}{2})^n` against $`\kappa + \varepsilon/2` up to $`n_2(N)`, and apply Markov's inequality with a union bound over the $`N` vertices.
:::

:::theorem "ovmodel_delayed_min_degree_tendsto" (parent := "delayed") (lean := "EJP.P25_EJP1465.delayed_min_degree_tendsto")
Along {uses "ovmodel_delayedChain"}[the delayed chain] started from $`K_N`, for any times $`n_N \le n_2(N)`, the minimum degree is at least $`\kappa N` with probability tending to $`1` (Lemma 6.6).
:::

:::proof "ovmodel_delayed_min_degree_tendsto"
Combine {uses "ovmodel_deletionGraph_min_degree_uniform"}[the uniform deletion-graph degree bound] with {uses "ovmodel_deletionGraph_subset_state"}[the containment invariant] along {uses "ovmodel_coupledDelayedChain"}[the coupled chain].
:::

:::theorem "ovmodel_delayed_connected_tendsto" (parent := "delayed") (lean := "EJP.P25_EJP1465.delayed_connected_tendsto")
When $`\kappa > 1/2`, the graph of {uses "ovmodel_delayedChain"}[the delayed chain] at any times $`n_N \le n_2(N)` is connected with probability tending to $`1`.
:::

:::proof "ovmodel_delayed_connected_tendsto"
On the event of {uses "ovmodel_delayed_min_degree_tendsto"}[minimum degree at least $`\kappa N`], every vertex degree exceeds $`N/2`, so {uses "ejp_lib_connected_of_card_lt_two_mul_degree"}[the degree-connectivity criterion] forces connectivity.
:::

We now turn to consensus results: first the fixed-$`q` $`\varepsilon`-consensus lower bound (Proposition 3.3), and then the dense connected consensus theorem (Theorem 3.4) when $`1 - q_N = O(N^{-\delta})`.

:::group "dense_consensus"
Dense consensus.
:::

:::theorem "ovmodel_prop_3_3" (parent := "dense_consensus") (lean := "EJP.P25_EJP1465.prop_3_3")
For fixed $`q \in (0, 1)`, $`\varepsilon \in (0, 1/2)`, and arbitrary initial opinions on $`K_N`, the $`\varepsilon`-consensus probability satisfies $`1 - S\!\left(\frac{q}{1 - q}\varepsilon(1 - \varepsilon)\right) \le \liminf_N \mathbb{P}(C_N^\varepsilon)` (Proposition 3.3), using {uses "ovmodel_S"}[the corrected survival series] and {uses "ovmodel_tendsto_survProb_midpoint_S_rescaled"}[the rescaled midpoint limit].
:::

:::proof "ovmodel_prop_3_3"
Apply {uses "ovmodel_probA_ge_survProb_sub_binom"}[the walk–deletion lower bound] to the minority count and compare the exit probability at level $`\lfloor \varepsilon N \rfloor` with {uses "ejp_lib_survProb_mono_N"}[monotonicity] and {uses "ejp_lib_survProb_reflect"}[reflection] of the killed lazy walk.
:::

:::theorem "ovmodel_probCDense_ge_delayedChain" (parent := "dense_consensus") (lean := "EJP.P25_EJP1465.probCDense_ge_delayedChain")
The dense connected consensus probability `probCDense` is at least the mass of absorbed dense connected consensus states `absCDense` under {uses "ovmodel_delayedChain"}[the delayed chain] at any finite time $`n`.
:::

:::proof "ovmodel_probCDense_ge_delayedChain"
Show that the absorption distribution `terminalStatePMF` is harmonic for both `stepPMF` and `delayedStep`, equate `probCDense` to the delayed expectation, and drop non-absorbed states.
:::

:::definition "ovmodel_varPot" (parent := "dense_consensus") (lean := "EJP.P25_EJP1465.varPot, EJP.P25_EJP1465.denseVarPot")
The opinion variance potential is $`\mathrm{varPot}(s) = |Z(s)|(N - |Z(s)|)`, and `denseVarPot` truncates `varPot` to $`0` outside the dense-degree event `goodEdges`.
:::

:::theorem "ovmodel_expect_delayedStep_varPot_le_of_goodEdges" (parent := "dense_consensus") (lean := "EJP.P25_EJP1465.expect_delayedStep_varPot_le_of_goodEdges")
Whenever $`E \subseteq s.\mathrm{edges}` has minimum degree at least $`\kappa' N` with $`\kappa' > 1/2`, one step of {uses "ovmodel_delayedChain"}[the delayed chain] contracts {uses "ovmodel_varPot"}[the variance potential] by a factor of $`1 - 2q(\kappa' - 1/2)/N^2`.
:::

:::proof "ovmodel_expect_delayedStep_varPot_le_of_goodEdges"
Compute the exact one-step drift $`\mathbb{E}[\mathrm{varPot}(s')] = \mathrm{varPot}(s) - q |E_{\mathrm{disc}}(s)| / \binom{N}{2}` and bound the discordant edge count from below using $`\delta(s) - Z^{\min}(s) \ge (\kappa' - 1/2) N`.
:::

:::theorem "ovmodel_massOf_goodEdges_and_zMin_pos_le" (parent := "dense_consensus") (lean := "EJP.P25_EJP1465.massOf_goodEdges_and_zMin_pos_le")
Along {uses "ovmodel_coupledDelayedChain"}[the coupled delayed chain], the probability that `goodEdges` holds while $`Z^{\min}(s_n) \ge 1` is at most $`\frac{N^2}{4(N - 1)} \exp\!\left(-n \cdot \frac{2q(\kappa' - 1/2)}{N^2}\right)`.
:::

:::proof "ovmodel_massOf_goodEdges_and_zMin_pos_le"
Iterate {uses "ovmodel_expect_delayedStep_varPot_le_of_goodEdges"}[the one-step contraction] into a supermartingale bound for `denseVarPot`, use $`N - 1 \le \mathrm{varPot}(s)` whenever $`Z^{\min}(s) \ge 1`, and apply {uses "ejp_lib_massOf_ge_le_expect_div"}[Markov's inequality].
:::

:::theorem "ovmodel_theorem_3_4" (parent := "dense_consensus") (lean := "EJP.P25_EJP1465.theorem_3_4")
For $`\kappa \in (0, 1)`, $`\delta > 0`, $`1 - q_N = O(N^{-\delta})`, and any initial opinion sets on $`K_N`, the dense connected consensus probability satisfies $`\lim_{N \to \infty} \mathbb{P}(C_N \cap \{\text{connected, } \delta \ge \kappa N\}) = 1` (Theorem 3.4).
:::

:::proof "ovmodel_theorem_3_4"
Set $`\kappa' = \max(\kappa, 2/3)` and $`n_N = \lceil (2/(\kappa' - 1/2)) N^2 \log N \rceil`. Since $`1 - q_N = O(N^{-\delta})`, $`n_N` eventually lies below {uses "ovmodel_deletionGraphChain"}[the horizon $`n_2(N)`], so {uses "ovmodel_delayed_min_degree_tendsto"}[the deletion-graph degree bound] gives `goodEdges` with probability $`\to 1`. Meanwhile {uses "ovmodel_massOf_goodEdges_and_zMin_pos_le"}[the supermartingale bound] forces $`Z^{\min}(s_{n_N}) = 0` with probability $`\to 1`, placing $`s_{n_N}` in `absCDense` by {uses "ejp_lib_connected_of_card_lt_two_mul_degree"}[degree connectivity], and {uses "ovmodel_probCDense_ge_delayedChain"}[the delayed lower bound] concludes.
:::

Together with {ref "ch-scaling-limit"}[the diffusive scaling limit] for Theorem 3.1, this completes all currently formalized results in the paper. Conjecture 4.1 (disconnected-consensus probability tends to zero) and the corrected Conjecture 4.2 (convergence to {bpref "ovmodel_S"}[$`S`]) remain open.
