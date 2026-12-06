import Verso
import VersoManual
import VersoBlueprint
import EJP.Lib.FinGraph.Cut
import EJP.P25_EJP1465.State
import EJP.P25_EJP1465.Events
import EJP.Lib.Probability.PMF
import EJP.P25_EJP1465.Dynamics
import EJP.P25_EJP1465.Clock

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "States and absorption" =>
%%%
tag := "ch-states"
%%%

This chapter builds the finite-state foundation of the formalization. It defines a state as an opinion set together with the surviving edges, records the three terminal events of Definition 2.1, and proves that every absorbed state lies in exactly one of them. Those results drive the finite dynamics below and, through {bpref "ovmodel_probA_ge_survProb_sub_binom"}[the coupling lower bound], feed into Theorem 3.1 in {ref "ch-scaling-limit"}[the diffusive scaling limit].

:::group "states"
States and events.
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

Identifying the final events is not enough: we must also know that the chain reaches one of them. The dynamics group answers this for $`0<q<1`. It starts from a geometric-decay lemma for finite kernels, applies it to {bpref "ovmodel_stepPMF"}[one step of the chain], and obtains {bpref "ovmodel_nonAbsorbed_tendsto_zero"}[almost-sure absorption] and the partition of unity {bpref "ovmodel_prob_partition"}[for the terminal probabilities].


:::group "dynamics"
Finite-state dynamics.
:::

:::definition "ejp_lib_iterateKernel" (parent := "dynamics") (lean := "EJP.Lib.Probability.iterateKernel")
The `n`-fold iterate of a finite `PMF` kernel, used to describe the chain after $`n` steps.
:::

:::theorem "ejp_lib_prob_not_absorbed_tendsto_zero" (parent := "dynamics") (lean := "EJP.Lib.Probability.prob_not_absorbed_tendsto_zero")
{uses "ejp_lib_iterateKernel"}[] If every non-absorbed state has uniformly positive one-step chance of absorption, the non-absorbed mass decays to zero geometrically.
:::

:::proof "ejp_lib_prob_not_absorbed_tendsto_zero"
Condition on the state at each step; the absorbed mass grows by at least $`r` times the non-absorbed mass, giving a geometric bound.
:::

:::definition "ovmodel_stepPMF" (parent := "dynamics") (lean := "EJP.P25_EJP1465.stepPMF")
One step of the offended voter chain: on a discordant edge, vote with probability $`q/2` for each opinion or delete the edge with probability $`1-q`.
:::

:::theorem "ovmodel_nonAbsorbed_tendsto_zero" (parent := "dynamics") (lean := "EJP.P25_EJP1465.nonAbsorbed_tendsto_zero")
{uses "ejp_lib_prob_not_absorbed_tendsto_zero"}[] {uses "ovmodel_stepPMF"}[] For $`0<q<1`, the probability that the chain has not yet absorbed tends to zero.
:::

:::proof "ovmodel_nonAbsorbed_tendsto_zero"
Every deletion lowers the edge count by one; within $`\binom N2+1` steps a full deletion sequence absorbs with probability $`(1-q)^{\binom N2+1}>0`. Apply the generic geometric decay lemma to this macro step.
:::

:::definition "ovmodel_probA" (parent := "dynamics") (lean := "EJP.P25_EJP1465.probA")
The terminal probability of segregation $`A_N`, as a finite sum of limiting masses at absorbed states.
:::

:::theorem "ovmodel_probA_ge_chain" (parent := "dynamics") (lean := "EJP.P25_EJP1465.probA_ge_chain")
{uses "ovmodel_probA"}[] {uses "ovmodel_stepPMF"}[] The chain's mass on absorbed $`A_N` states at any finite time is at most $`P(A_N)`.
:::

:::proof "ovmodel_probA_ge_chain"
Absorbed states are fixed, so their mass is monotone and bounded by its supremum.
:::

:::theorem "ovmodel_prob_partition" (parent := "dynamics") (lean := "EJP.P25_EJP1465.prob_partition")
{uses "ovmodel_probA"}[] {uses "ovmodel_nonAbsorbed_tendsto_zero"}[] The terminal probabilities satisfy $`P(A_N)+P(B_N)+P(C_N)=1`.
:::

:::proof "ovmodel_prob_partition"
The three final-event classes partition the absorbed states; take limits of the finite sums using monotone convergence and the vanishing non-absorbed mass.
:::

The partition gives $`P(A_N)+P(B_N)+P(C_N)=1` but no numerical bound on $`P(A_N)`. The clock group supplies the missing ingredient: it couples the voter chain to a shadow lazy walk, so that a walk path which stays interior and deletes enough edges must end in $`A_N`. Its output, {bpref "ovmodel_probA_ge_survProb_sub_binom"}[the lower bound on the segregation probability], is the bridge to {ref "ch-scaling-limit"}[the scaling-limit chapter].


:::group "clock"
Walk–deletion coupling.
:::

:::definition "ovmodel_coupledChain" (parent := "clock") (lean := "EJP.P25_EJP1465.coupledChain")
A finite coupling of the voter chain with a shadow lazy walk and a deletion counter.
:::

:::theorem "ovmodel_coupled_support_invariant" (parent := "clock") (lean := "EJP.P25_EJP1465.coupled_support_invariant")
{uses "ovmodel_coupledChain"}[] Along every support state, the shadow walk equals the minority count before absorption, $`\mathrm{edges}+d=\binom N2`, and an absorbed state with an interior shadow lies in $`A_N`.
:::

:::proof "ovmodel_coupled_support_invariant"
Induct on the number of steps using the support characterisation of `bind`; the three outcomes are the adopt-one, adopt-zero and delete moves.
:::

:::theorem "ovmodel_probA_ge_survProb_sub_binom" (parent := "clock") (lean := "EJP.P25_EJP1465.probA_ge_survProb_sub_binom")
{uses "ovmodel_coupled_support_invariant"}[] {uses "ovmodel_probA"}[] For every $`n`, $`P(A_N)\ge \mathrm{survProb}(N,1-q,n,N/2)-\sum_{k<\binom N2}\mathrm{Bin}(n,1-q,k)`.
:::

:::proof "ovmodel_probA_ge_survProb_sub_binom"
A walk path that stays interior and deletes at least $`\binom N2` edges ends in $`A_N`; bound the complement of the latter by the finite binomial tail.
:::

This completes the finite-state layer. The shadow walk introduced here is analysed spectrally in {ref "ch-killed-walk"}[the killed lazy walk chapter], while the series it converges to is defined in {ref "ch-series"}[the survival-series chapter].
