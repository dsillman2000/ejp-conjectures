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

Formalization of Eichhorn, Hermann and Seiler, *The offended voter model*, Electronic Journal of Probability 31 (2026), paper 4 ([arXiv:2502.18619](https://arxiv.org/abs/2502.18619)). Reusable probability, graph and random-walk infrastructure lives in `EJP.Lib` and is labelled `ejp_lib_*`; paper-specific formalizations use the `ovmodel_*` prefix. Formalization tiers 1–4 are complete and sorry-free. Verified with Lean 4.36 and mathlib v4.36.0 via `make build`, `make smoke` and `make blueprint "offended-voter-model"`.

Reading guide. On $`\Lambda_N = \{1,\dots,N\}` a state $`(Z,E)` records the opinion-1 set $`Z \subseteq \Lambda_N` and the surviving edges $`E \subseteq E_N`; the minority count is $`Z^{\min}_n = \min(|Z_n|, N - |Z_n|)`. At each step a discordant edge is chosen: with probability $`q/2` each endpoint copies the other's opinion, and with probability $`1-q` the edge is deleted. The corrected survival series is $`S(x)` (exponent $`(2j+1)^2`); equation (3.1) of the paper prints $`b(x)` with exponent $`(j+1)^2`, a typo which we keep distinct.

Conjecture status. Conjectures 4.1 and the corrected Conjecture 4.2 (with $`S`) are open: neither is proved nor asserted here. The literal printed Conjecture 4.2 (with $`b`) is refuted at $`q = 1/2` by `ovmodel_literal_conj_4_2_false`, since Theorem 3.1 gives $`\liminf_M P(A_{2M}) \ge S(1/2) > b(1/2)`.

Paper-to-node map.
- Definition 2.1 — final events $`A_N, B_N, C_N` and their partition: `ovmodel_events`, `ovmodel_partition` (proved).
- Equation (3.1) — corrected $`S` versus printed $`b`, and $`b(1/2) < S(1/2)`: `ovmodel_S`, `ovmodel_b`, `ovmodel_S_half_gt_b_half` (proved).
- Section 6 / Lemma 6.4 — coupled walk–deletion lower bound: `ovmodel_coupled_support_invariant`, `ovmodel_probA_ge_survProb_sub_binom` (proved).
- Theorem 3.1 — $`S(q/(2(1-q))) \le \liminf_M P(A_{2M})`: `ovmodel_theorem_3_1` (proved for even $`N`).
- Conjecture 4.2, printed — $`P(A_{2M}) \to b(1/2)` at $`q=1/2`: `ovmodel_literal_conj_4_2_false` (refuted).
- Conjectures 4.1 and 4.2, corrected — sharpness and convergence to $`S`: open.

The four sections below follow the formalization tiers: {ref "ch-states"}[finite-state dynamics and absorption], {ref "ch-series"}[the survival series and the typo], {ref "ch-killed-walk"}[finite spectral theory for the killed lazy walk], and {ref "ch-scaling-limit"}[the diffusive scaling limit].

Reading the dependency graph. Clusters correspond to topic groups (`states`, `dynamics`, `clock`, `series`, `killed_ssrw`, `spectral_expansion`, `scaling_limit`, `paper_limit`, `binomial`, `partial_results`). Read from top to bottom along two branches — finite-state coupling (`states` → `dynamics` → `clock`) and the spectral scaling limit (`killed_ssrw` → `spectral_expansion` → `scaling_limit` → `paper_limit`) — which meet at `partial_results` in `ovmodel_theorem_3_1` and `ovmodel_literal_conj_4_2_false`.

{include 0 EJPBlueprint.Chapters.States}
{include 0 EJPBlueprint.Chapters.SurvivalSeries}
{include 0 EJPBlueprint.Chapters.KilledWalk}
{include 0 EJPBlueprint.Chapters.ScalingLimit}

{blueprint_graph}
{blueprint_summary}
