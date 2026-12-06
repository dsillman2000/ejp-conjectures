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

What are the possible terminal outcomes of the offended voter model on $`\Lambda_N`, and how can we bound the probability of segregation $`P(A_N)` from below? This chapter builds the finite-state layer that answers both questions: it formalizes states and the three terminal events of Definition 2.1, proves almost-sure absorption for $`0 < q < 1`, and couples the voter chain to a shadow lazy walk. The resulting {bpref "ovmodel_probA_ge_survProb_sub_binom"}[segregation lower bound] feeds directly into Theorem 3.1 in {ref "ch-scaling-limit"}[the diffusive scaling limit].

:::group "states"
States and events.
:::

:::definition "ovmodel_state" (parent := "states") (lean := "EJP.P25_EJP1465.State")
A state on $`\Lambda_N = \{1,\dots,N\}` consists of the set $`Z` of vertices holding opinion 1 and the set $`E` of surviving edges (a loopless subset of the complete graph $`E_N`).
:::

:::definition "ovmodel_zmin" (parent := "states") (lean := "EJP.P25_EJP1465.State.zMin")
The minority count is
$$`Z^{\min}_n = \min(Z_n, N - Z_n),`
where $`Z_n = |Z \cap \Lambda_N|` is the number of vertices holding opinion 1.
:::

:::definition "ovmodel_absorbed" (parent := "states") (lean := "EJP.P25_EJP1465.State.IsAbsorbed")
A state is absorbed when no discordant edge remains: there is no $`\{x,y\} \in E` with $`x \in Z` and $`y \notin Z`.
:::

:::definition "ovmodel_events" (parent := "states") (lean := "EJP.P25_EJP1465.EventA, EJP.P25_EJP1465.EventB, EJP.P25_EJP1465.EventC")
Definition 2.1 of the paper classifies terminal states into three mutually exclusive events: segregation $`A_N` (final graph disconnected and $`Z^{\min}_\infty > 0`), disconnected consensus $`B_N` (final graph disconnected and $`Z^{\min}_\infty = 0`), and connected consensus $`C_N` (final graph connected and $`Z^{\min}_\infty = 0`).
:::

:::theorem "ovmodel_cut" (parent := "states") (lean := "EJP.Lib.FinGraph.exists_adj_crossing_of_connected")
In a connected graph, if some vertex satisfies a predicate $`p` and another does not, then some edge joins a vertex satisfying $`p` to one that does not. This is a reusable graph lemma independent of the voter model.
:::

:::proof "ovmodel_cut"
Take a walk between the two vertices and stop at the first step where $`p` fails.
:::

:::theorem "ovmodel_absorbed_disconnected" (parent := "states") (lean := "EJP.P25_EJP1465.not_connected_of_absorbed_of_zMin_pos")
By the cut lemma {uses "ovmodel_cut"}[for connected graphs], an absorbed state with both opinions present is disconnected.
:::

:::proof "ovmodel_absorbed_disconnected"
If the surviving graph were connected, applying the cut lemma to the opinion-1 set would produce a discordant edge, contradicting absorption.
:::

:::theorem "ovmodel_partition" (parent := "states") (lean := "EJP.P25_EJP1465.absorbed_partition")
Every absorbed state lies in $`A_N`, $`B_N`, or $`C_N`; the case with both opinions present is covered by {uses "ovmodel_absorbed_disconnected"}[disconnectedness of absorbed states].
:::

:::proof "ovmodel_partition"
Split on whether $`Z^{\min} = 0` and on whether the surviving graph is connected; an absorbed state with $`Z^{\min} > 0` is disconnected by the previous result.
:::

:::theorem "ovmodel_disjoint" (parent := "states") (lean := "EJP.P25_EJP1465.events_pairwise_disjoint")
The events $`A_N`, $`B_N`, and $`C_N` are pairwise disjoint.
:::

:::proof "ovmodel_disjoint"
Any two of the three events disagree either on whether $`Z^{\min} = 0` or on connectivity.
:::

Classifying the absorbed states is only half the story: we must also show that the chain actually reaches an absorbed state. For $`0 < q < 1`, the dynamics layer establishes this by proving a general geometric-decay lemma for finite kernels, applying it to {bpref "ovmodel_stepPMF"}[one step of the chain], and deducing {bpref "ovmodel_nonAbsorbed_tendsto_zero"}[almost-sure absorption] together with {bpref "ovmodel_prob_partition"}[the partition of unity for terminal probabilities].

:::group "dynamics"
Finite-state dynamics.
:::

:::definition "ejp_lib_iterateKernel" (parent := "dynamics") (lean := "EJP.Lib.Probability.iterateKernel")
The $`n`-fold iterate of a finite `PMF` kernel, giving the distribution of the chain after $`n` steps.
:::

:::theorem "ejp_lib_prob_not_absorbed_tendsto_zero" (parent := "dynamics") (lean := "EJP.Lib.Probability.prob_not_absorbed_tendsto_zero")
Writing the distribution after $`n` steps with the kernel {uses "ejp_lib_iterateKernel"}[iterate], if every non-absorbed state has a uniformly positive one-step probability $`r > 0` of absorption, the non-absorbed mass decays to zero geometrically.
:::

:::proof "ejp_lib_prob_not_absorbed_tendsto_zero"
Condition on the state at each step: the absorbed mass grows by at least $`r` times the remaining non-absorbed mass, so the non-absorbed mass shrinks by at least a factor of $`1-r` per step.
:::

:::definition "ovmodel_stepPMF" (parent := "dynamics") (lean := "EJP.P25_EJP1465.stepPMF")
One step of the offended voter chain: choose a discordant edge uniformly at random, adopt either endpoint's opinion with probability $`q/2` each, or delete the edge with probability $`1-q`. The one-step absorption estimates hold for every discordant edge, so they survive averaging over this uniform choice.
:::

:::theorem "ovmodel_nonAbsorbed_tendsto_zero" (parent := "dynamics") (lean := "EJP.P25_EJP1465.nonAbsorbed_tendsto_zero")
For $`0 < q < 1`, applying the geometric-decay lemma {uses "ejp_lib_prob_not_absorbed_tendsto_zero"}[for finite kernels] to one step of the voter chain {uses "ovmodel_stepPMF"}[the transition step] shows that the probability of not having absorbed tends to zero as the step count grows.
:::

:::proof "ovmodel_nonAbsorbed_tendsto_zero"
Each deletion removes one edge, so within $`\binom N2 + 1` steps a sequence of consecutive deletions forces absorption with probability at least $`(1-q)^{\binom N2 + 1} > 0`. Apply the generic geometric-decay lemma to this macro step.
:::

:::definition "ovmodel_probA" (parent := "dynamics") (lean := "EJP.P25_EJP1465.probA")
The terminal probability of segregation $`P(A_N)`, defined as the finite sum of limiting masses at absorbed states in $`A_N`.
:::

:::theorem "ovmodel_probA_ge_chain" (parent := "dynamics") (lean := "EJP.P25_EJP1465.probA_ge_chain")
At any finite time, the mass of {uses "ovmodel_stepPMF"}[the voter chain] on absorbed $`A_N` states is at most the terminal segregation probability {uses "ovmodel_probA"}[$`P(A_N)`].
:::

:::proof "ovmodel_probA_ge_chain"
Absorbed states are fixed by the transition kernel, so their mass is nondecreasing in time and bounded by its supremum.
:::

:::theorem "ovmodel_prob_partition" (parent := "dynamics") (lean := "EJP.P25_EJP1465.prob_partition")
The terminal probabilities satisfy $`P(A_N) + P(B_N) + P(C_N) = 1`, where {uses "ovmodel_probA"}[$`P(A_N)`] is the segregation probability and {uses "ovmodel_nonAbsorbed_tendsto_zero"}[the non-absorbed mass] vanishes in the limit.
:::

:::proof "ovmodel_prob_partition"
Because $`A_N`, $`B_N`, and $`C_N` partition the absorbed states, taking the limit of the finite-time masses using monotone convergence and the vanishing non-absorbed mass yields total probability $`1`.
:::

The identity $`P(A_N) + P(B_N) + P(C_N) = 1` confirms that absorption occurs, but it does not bound $`P(A_N)` away from zero. To obtain a quantitative lower bound, the walk–deletion coupling below pairs the voter chain with a shadow lazy walk and a deletion counter: if the walk stays in the interior long enough for all $`\binom N2` edges to be deleted, the chain must end in $`A_N`. Its main output, {bpref "ovmodel_probA_ge_survProb_sub_binom"}[the segregation lower bound], is the bridge to {ref "ch-scaling-limit"}[the diffusive scaling limit].

:::group "clock"
Walk–deletion coupling.
:::

:::definition "ovmodel_coupledChain" (parent := "clock") (lean := "EJP.P25_EJP1465.coupledChain")
A finite coupling of the voter chain with a shadow lazy walk on $`\{0,\dots,N\}` and a deletion counter.
:::

:::theorem "ovmodel_coupled_support_invariant" (parent := "clock") (lean := "EJP.P25_EJP1465.coupled_support_invariant")
Along every state in the support of {uses "ovmodel_coupledChain"}[the coupled chain], the shadow walk agrees with the minority count prior to absorption, the surviving edge count plus the deletion counter $`d` equals $`\binom N2`, and any absorbed state with an interior shadow lies in $`A_N`.
:::

:::proof "ovmodel_coupled_support_invariant"
Induct on the step count using the support characterization of `bind`, checking the three transition outcomes: adopt opinion 1, adopt opinion 0, and delete an edge.
:::

:::theorem "ovmodel_probA_ge_survProb_sub_binom" (parent := "clock") (lean := "EJP.P25_EJP1465.probA_ge_survProb_sub_binom")
For every $`n`, the segregation probability {uses "ovmodel_probA"}[$`P(A_N)`] satisfies $`P(A_N) \ge \mathrm{survProb}(N, 1-q, n, N/2) - \sum_{k < \binom N2} \mathrm{Bin}(n, 1-q, k)`, by {uses "ovmodel_coupled_support_invariant"}[the support invariant of the coupled chain].
:::

:::proof "ovmodel_probA_ge_survProb_sub_binom"
If the shadow walk stays in the interior for $`n` steps and at least $`\binom N2` deletions occur, the invariant forces the chain to have absorbed in $`A_N`; subtracting the finite binomial lower tail bounds the probability that fewer than $`\binom N2` deletions occur.
:::

With the finite-state layer complete, two analytic tasks remain: expressing the shadow walk's survival probability spectrally in {ref "ch-killed-walk"}[the killed lazy walk chapter], and defining the limiting survival series in {ref "ch-series"}[the survival-series chapter].
