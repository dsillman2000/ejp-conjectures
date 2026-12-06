import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import EJPBlueprint.Chapters.States
import EJPBlueprint.Chapters.SurvivalSeries
import EJPBlueprint.Chapters.KilledWalk
import EJPBlueprint.Chapters.ScalingLimit

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The offended voter model (Eichhorn–Hermann–Seiler, 2026)" =>

This blueprint documents a Lean 4.36 + mathlib formalization of Eichhorn, Hermann, and Seiler, *The offended voter model*, Electronic Journal of Probability 31 (2026), paper 4 ([arXiv:2502.18619](https://arxiv.org/abs/2502.18619)). Reusable probability, graph, and random-walk infrastructure lives in `EJP.Lib` under the `ejp_lib_*` prefix, while paper-specific declarations use `ovmodel_*`. All four formalization tiers are complete and `sorry`-free, verified with Lean 4.36 and mathlib v4.36.0 via `make build`, `make smoke`, and `make blueprint "offended-voter-model"`.

*Notation and dynamics.* On $`\Lambda_N = \{1,\dots,N\}`, a state $`(Z,E)` records the opinion-1 vertex set $`Z \subseteq \Lambda_N` and the surviving edge set $`E \subseteq E_N`. The minority count is $`Z^{\min}_n = \min(|Z_n|, N - |Z_n|)`. At each step, a discordant edge is chosen uniformly at random: with probability $`q/2` each endpoint copies the other's opinion, and with probability $`1-q` the edge is deleted. The corrected survival series is {bpref "ovmodel_S"}[$`S(x)`] (exponent $`(2j+1)^2`); equation (3.1) of the paper prints {bpref "ovmodel_b"}[$`b(x)`] with exponent $`(j+1)^2`, a typo that we keep strictly distinct.

*Conjecture status.* Conjecture 4.1 and the corrected Conjecture 4.2 (with $`S`) remain open: neither is proved nor asserted here. The literal printed Conjecture 4.2 (with $`b`) is refuted at $`q = 1/2` by {bpref "ovmodel_literal_conj_4_2_false"}[the printed-conjecture refutation], because {bpref "ovmodel_theorem_3_1"}[Theorem 3.1] gives $`\liminf_M P(A_{2M}) \ge S(1/2) > b(1/2)`.

*Paper-to-node map.*
- Definition 2.1 — final events $`A_N, B_N, C_N` and their partition: {bpref "ovmodel_events"}[event definitions] and {bpref "ovmodel_partition"}[the absorbed-state partition] (proved).
- Equation (3.1) — corrected $`S` versus printed $`b`, and $`b(1/2) < S(1/2)`: {bpref "ovmodel_S"}[the corrected series $`S`], {bpref "ovmodel_b"}[the printed series $`b`], and {bpref "ovmodel_S_half_gt_b_half"}[the strict gap at $`x = 1/2`] (proved).
- Section 6 / Lemma 6.4 — coupled walk–deletion lower bound: {bpref "ovmodel_coupled_support_invariant"}[the coupling support invariant] and {bpref "ovmodel_probA_ge_survProb_sub_binom"}[the segregation lower bound] (proved).
- Theorem 3.1 — $`S(q/(2(1-q))) \le \liminf_M P(A_{2M})`: {bpref "ovmodel_theorem_3_1"}[Theorem 3.1] (proved for even $`N`).
- Conjecture 4.2 (printed) — $`P(A_{2M}) \to b(1/2)` at $`q = 1/2`: {bpref "ovmodel_literal_conj_4_2_false"}[refutation of the printed conjecture] (refuted).
- Conjectures 4.1 and 4.2 (corrected) — sharpness and convergence to $`S`: open.

*Chapter overview.* The four chapters follow the structure of the proof: {ref "ch-states"}[finite-state dynamics and absorption], {ref "ch-series"}[the survival series and the published typo], {ref "ch-killed-walk"}[finite spectral theory for the killed lazy walk], and {ref "ch-scaling-limit"}[the diffusive scaling limit].

*Reading the dependency graph.* Clusters correspond to the topic groups (`states`, `dynamics`, `clock`, `series`, `killed_ssrw`, `spectral_expansion`, `scaling_limit`, `paper_limit`, `binomial`, `partial_results`). Read from top to bottom along two branches — the finite-state coupling (`states` → `dynamics` → `clock`) and the spectral scaling limit (`killed_ssrw` → `spectral_expansion` → `scaling_limit` → `paper_limit`) — which meet in `partial_results` at {bpref "ovmodel_theorem_3_1"}[Theorem 3.1] and {bpref "ovmodel_literal_conj_4_2_false"}[the printed-conjecture refutation].

{include 0 EJPBlueprint.Chapters.States}
{include 0 EJPBlueprint.Chapters.SurvivalSeries}
{include 0 EJPBlueprint.Chapters.KilledWalk}
{include 0 EJPBlueprint.Chapters.ScalingLimit}

{blueprint_graph}
{blueprint_summary}
