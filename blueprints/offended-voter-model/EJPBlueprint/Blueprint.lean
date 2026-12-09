import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import EJPBlueprint.Chapters.States
import EJPBlueprint.Chapters.SurvivalSeries
import EJPBlueprint.Chapters.KilledWalk
import EJPBlueprint.Chapters.ScalingLimit
import EJPBlueprint.Chapters.DenseConsensus

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The offended voter model (Eichhorn–Hermann–Seiler, 2026)" =>

This blueprint documents a Lean 4.36 + mathlib formalization of Eichhorn, Hermann, and Seiler, *The offended voter model*, Electronic Journal of Probability 31 (2026), paper 4 ([arXiv:2502.18619](https://arxiv.org/abs/2502.18619)). Reusable probability, graph, and random-walk infrastructure lives in `EJP.Lib` under the `ejp_lib_*` prefix, while paper-specific declarations use `ovmodel_*`. The formalized results now cover all five tiers, through Theorem 3.4 and the dense-disconnection reduction of the conjectures, and are `sorry`-free, verified with Lean 4.36 and mathlib v4.36.0 via `make build`, `make smoke`, and `make blueprint "offended-voter-model"`.

*Notation and dynamics.* On $`\Lambda_N = \{1,\dots,N\}`, a state $`(Z,E)` records the opinion-1 vertex set $`Z \subseteq \Lambda_N` and the surviving edge set $`E \subseteq E_N`. The minority count is $`Z^{\min}_n = \min(|Z_n|, N - |Z_n|)`. At each step, a discordant edge is chosen uniformly at random: with probability $`q/2` each endpoint copies the other's opinion, and with probability $`1-q` the edge is deleted. The corrected survival series is {bpref "ovmodel_S"}[$`S(x)`] (exponent $`(2j+1)^2`); equation (3.1) of the paper prints {bpref "ovmodel_b"}[$`b(x)`] with exponent $`(j+1)^2`, a typo that we keep strictly distinct.

*Conjecture status.* Conjecture 4.1 and the corrected Conjecture 4.2 (with $`S`) remain open: neither is proved nor asserted here. The epoch-bootstrap chain now gives a **conditional** reduction of `NoDenseDisconnection`: the good-graph cut bound, the nested multi-epoch induction, the finite-horizon first-entry comparison, the stopped-kernel tail, and the binomial lower-tail bridge are proved, and {bpref "ovmodel_noDenseDisconnection_of_epoch_and_boundary"}[the final assembly] reduces `NoDenseDisconnection` to two explicit hypotheses (`hSplit`, the terminal-to-finite-horizon decomposition, and `hMain`, the numerical smallness of the finite-horizon bound). The measure-theoretic glue (`hSplit`) is now eliminated: the terminal dense-disconnected mass is bounded directly by the uniform epoch bound via monotone convergence. The final theorem takes the explicit one-epoch bootstrap, near-boundary exit, schedule/envelope/initial-state hypotheses, and the numerical smallness of the proved bound. Those two Props are not yet discharged, so the conjectures are **not** proved. both are recorded as `Prop`-valued definitions and reduced to a single lower bound on $`\liminf_N P(C_N)` by {bpref "ovmodel_conj_4_1_and_4_2_iff_liminf_probC"}[the conjecture reduction]. A second, purely graph-dynamical reduction is now available: {bpref "ovmodel_conj_4_1_and_4_2_of_noDenseDisconnection"}[both conjectures follow from no dense disconnection], the input that disconnecting the surviving graph forces its edge count to be $`o(\binom N2)`; that input is stated as {bpref "ovmodel_NoDenseDisconnection"}[`NoDenseDisconnection`] and is not proved. The deterministic core of the near-boundary exit is formalized as {bpref "ovmodel_nearBoundary_connected_of_deletions"}[the cut-margin connectivity theorem]; the probabilistic estimate that its hypothesis holds with probability $`1-o(1)`$ remains open. The literal printed Conjecture 4.2 (with $`b`) is refuted at $`q = 1/2` by {bpref "ovmodel_literal_conj_4_2_false"}[the printed-conjecture refutation], because {bpref "ovmodel_theorem_3_1_all_N"}[the all-$`N` Theorem 3.1] gives $`\liminf_N P(A_N) \ge S(1/2) > b(1/2)`.

*Paper-to-node map.*
- Definition 2.1 — final events $`A_N, B_N, C_N` and their partition: {bpref "ovmodel_events"}[event definitions] and {bpref "ovmodel_partition"}[the absorbed-state partition] (proved).
- Equation (3.1) — corrected $`S` versus printed $`b`, and $`b(1/2) < S(1/2)`: {bpref "ovmodel_S"}[the corrected series $`S`], {bpref "ovmodel_b"}[the printed series $`b`], and {bpref "ovmodel_S_half_gt_b_half"}[the strict gap at $`x = 1/2`] (proved).
- Section 6 / Lemma 6.4 — coupled walk–deletion lower bound: {bpref "ovmodel_coupled_support_invariant"}[the coupling support invariant] and {bpref "ovmodel_probA_ge_survProb_sub_binom"}[the segregation lower bound] (proved).
- Theorem 3.1 — $`S(q/(2(1-q))) \le \liminf_N P(A_N)`: {bpref "ovmodel_theorem_3_1_all_N"}[Theorem 3.1 for all $`N`], with the even-$`N` specializations {bpref "ovmodel_theorem_3_1_eventually_ge"}[eventual form] and {bpref "ovmodel_theorem_3_1"}[liminf form] (proved).
- Proposition 3.3 — $`1 - S(\frac{q}{1-q}\varepsilon(1-\varepsilon)) \le \liminf_N P(C_N^\varepsilon)`: {bpref "ovmodel_prop_3_3"}[Proposition 3.3] (proved).
- Lemma 6.5 — minimum degree of $`G(N,p)` is at least $`(p-\varepsilon)N`: {bpref "ovmodel_erPMF_min_degree_ge_tendsto"}[Erdős–Rényi minimum degree] (proved).
- Section 5 / Lemma 6.6 — delayed chain and deletion graph coupling: {bpref "ovmodel_delayed_min_degree_tendsto"}[delayed minimum degree] and {bpref "ovmodel_delayed_connected_tendsto"}[delayed connectivity] (proved).
- Theorem 3.4 — dense connected consensus under $`1 - q_N = O(N^{-\delta})` and $`\kappa \in (0, 1)`: {bpref "ovmodel_theorem_3_4"}[Theorem 3.4] (proved).
- Conjecture 4.2 (printed) — $`P(A_{2M}) \to b(1/2)` at $`q = 1/2`: {bpref "ovmodel_literal_conj_4_2_false"}[refutation of the printed conjecture] (refuted).
- Conjecture 4.1 — $`P(B_N) \to 0`: {bpref "ovmodel_Conjecture_4_1"}[stated as a proposition], open.
- Conjecture 4.2 (corrected) — convergence of $`P(A_N)` to $`S(q/(2(1-q)))`: {bpref "ovmodel_Conjecture_4_2_corrected"}[stated as a proposition], open.
- Dense-disconnection reduction — terminal mass of $`A_N \cup B_N` equals $`P(A_N)+P(B_N)`: {bpref "ovmodel_probA_add_probB_eq_probDisconnected"}[the terminal-mass identity] (proved).
- Dense-disconnection reduction — the finite-`n` split {bpref "ovmodel_probDisconnected_le_dense_add_binom_tail"}[dense part + binomial deletion tail + survival], the deletion-tail bound {bpref "ovmodel_massOf_coupledChain_delGe_le"}[coupled deletion tail], the `limsup` bound {bpref "ovmodel_limsup_probA_add_probB_le_S"}[limsup under no dense disconnection], and {bpref "ovmodel_conj_4_1_and_4_2_of_noDenseDisconnection"}[the final reduction] (proved, conditional on the open {bpref "ovmodel_NoDenseDisconnection"}[`NoDenseDisconnection`]).
- Good-graph cut bounds and epoch induction — {bpref "ovmodel_cut_card_ge_of_goodGraph"}[the cut lower bound], {bpref "ovmodel_connected_of_goodGraph_dense"}[connectivity of good dense graphs], {bpref "ovmodel_massOf_iterate_le_stopped"}[the first-entry comparison], {bpref "ovmodel_massOf_bad_le_epochs"}[the multi-epoch bound], and {bpref "ovmodel_chain_dense_le_epoch_bound"}[the finite-horizon dense-disconnection bound] are proved.
- Epoch bootstrap interfaces — {bpref "ovmodel_GoodGraph"}[the good-graph invariant], {bpref "ovmodel_bootstrapStop"}[the stopping region], and the two open inputs {bpref "ovmodel_OneEpochBootstrapProp"}[one-epoch bootstrap] and {bpref "ovmodel_NearBoundaryExitProp"}[near-boundary exit] (interfaces stated, not proved).
- External matrix inputs — Matrix Freedman, Lieb concavity, and the general Schur multiplier are recorded as explicit `Prop` interfaces, not axioms: {bpref "ovmodel_MatrixFreedmanStatement"}[Matrix Freedman], {bpref "ovmodel_LiebConcavityStatement"}[Lieb concavity], {bpref "ovmodel_SchurOperatorNormStatement"}[general Schur bound].
- Spin-product algebra — {bpref "ovmodel_Bphi"}[the weighted `B_φ` decomposition] and {bpref "ovmodel_BQ_eq_Bphi_add"}[`B_Q = B_φ + 1Ψᵀ + Ψ1ᵀ`] support the direct Part B route (proved).
- Near-boundary exit — {bpref "ovmodel_NearBoundaryRegular"}[near-boundary regularity], the cut-margin theorem {bpref "ovmodel_connected_of_cut_card_gt_deleted"}[cut margin vs. deletions], {bpref "ovmodel_nearBoundary_connected_of_deletions"}[the deterministic Part C core], and {bpref "ovmodel_eventC_of_nearBoundary_absorbed"}[the terminal `C_N` corollary] (proved); the probabilistic exit estimate is open.
- Section 4 reduction — both conjectures together are equivalent to $`1 - S(q/(2(1-q))) \le \liminf_N P(C_N)`: {bpref "ovmodel_conj_4_1_and_4_2_iff_liminf_probC"}[the `liminf` reduction] and {bpref "ovmodel_conj_4_1_and_4_2_of_eventually_ge_probC"}[its eventual form] (proved).

*Chapter overview.* The five chapters follow the structure of the proof: {ref "ch-states"}[finite-state dynamics and absorption], {ref "ch-series"}[the survival series and the published typo], {ref "ch-killed-walk"}[finite spectral theory for the killed lazy walk], {ref "ch-scaling-limit"}[the diffusive scaling limit], and {ref "ch-dense-consensus"}[dense connected consensus].

*Reading the dependency graph.* Clusters correspond to the topic groups (`states`, `dynamics`, `clock`, `series`, `killed_ssrw`, `spectral_expansion`, `scaling_limit`, `paper_limit`, `binomial`, `partial_results`, `conjectures`, `erdos_renyi`, `delayed`, `dense_consensus`, `near_boundary`). Read from top to bottom along two main branches — the finite-state coupling (`states` → `dynamics` → `clock`) and the spectral scaling limit (`killed_ssrw` → `spectral_expansion` → `scaling_limit` → `paper_limit`) — which meet in `partial_results` at {bpref "ovmodel_theorem_3_1"}[Theorem 3.1] and {bpref "ovmodel_literal_conj_4_2_false"}[the printed-conjecture refutation], while the third branch (`erdos_renyi` → `delayed` → `dense_consensus`) combines with `dynamics` and `paper_limit` to yield {bpref "ovmodel_prop_3_3"}[Proposition 3.3] and {bpref "ovmodel_theorem_3_4"}[Theorem 3.4]. Finally, `partial_results` feeds the `conjectures` group, where {bpref "ovmodel_theorem_3_1_all_N"}[the all-N Theorem 3.1] and {bpref "ovmodel_prob_partition"}[the probability partition] reduce the two open conjectures to {bpref "ovmodel_conj_4_1_and_4_2_iff_liminf_probC"}[the liminf bound on $`P(C_N)`].

{include 0 EJPBlueprint.Chapters.States}
{include 0 EJPBlueprint.Chapters.SurvivalSeries}
{include 0 EJPBlueprint.Chapters.KilledWalk}
{include 0 EJPBlueprint.Chapters.ScalingLimit}
{include 0 EJPBlueprint.Chapters.DenseConsensus}

{blueprint_graph}
{blueprint_summary}
