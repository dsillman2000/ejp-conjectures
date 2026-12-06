import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import EJPBlueprint.Papers.P25_EJP1465

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Electronic Journal of Probability, volume 31 (2026)" =>

This blueprint collects Lean 4 formalizations of results from the Electronic Journal of Probability, volume 31 (2026), grouped by paper. Reusable probability, graph and random-walk infrastructure lives in `EJP.Lib` and is labelled `ejp_lib_*`; paper-specific formalizations use article-specific prefixes such as `ovmodel_*`.

Papers. Offended voter model — Eichhorn, Hermann and Seiler, EJP 31 (2026), paper 4 ([arXiv:2502.18619](https://arxiv.org/abs/2502.18619)). Scope: Definition 2.1, equation (3.1), Theorem 3.1 and the printed Conjecture 4.2. Status: formalization tiers 1–4 complete and sorry-free; Conjectures 4.1 and corrected 4.2 remain open.

Verified with Lean 4.36 and mathlib v4.36.0 via `make build`, `make smoke` and `make blueprint "<Paper>"`.

Reading the dependency graph. Clusters correspond to topic groups (`states`, `dynamics`, `clock`, `series`, `killed_ssrw`, `spectral_expansion`, `scaling_limit`, `paper_limit`, `binomial`, `partial_results`). Read from top to bottom along two branches — finite-state coupling (`states` → `dynamics` → `clock`) and the spectral scaling limit (`killed_ssrw` → `spectral_expansion` → `scaling_limit` → `paper_limit`) — which meet at `partial_results` in `ovmodel_theorem_3_1` and `ovmodel_literal_conj_4_2_false`.

{include 0 EJPBlueprint.Papers.P25_EJP1465}

{blueprint_graph}
{blueprint_summary}
