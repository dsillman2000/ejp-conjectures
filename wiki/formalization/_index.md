---
name: formalization
desc: 'How the Lean formalization is organized: reusable library, paper modules, and the Verso Blueprint.'
tags: []
sources: []
created: 2026-12-11T01:04:18Z
updated: 2026-12-11T01:12:56Z
---

# formalization

[[_index|..]]

[[formalization/proof-status/_index|proof-status/]]: Proof frontier: Parts B and C committed (epoch bootstrap and near-boundary exit); schedule instantiation and NoDenseDisconnection remain.

[[formalization/repository-map/_index|repository-map/]]: Repository map: modules, blueprint chapters, and the make commands for building and checking.

[[formalization/schedule-estimate/_index|schedule-estimate/]]: Paper-level derivation of the schedule smallness estimate K*err + binomial tail + C sqrt(eta) + err < delta for hMain.

***

# Formalization layout

EJP/Lib/** is reusable library code and must not import EJP/P25_EJP1465/** or mention paper-specific constants. Paper modules import Lib only, and keep imports tight.

EJP/P25_EJP1465/ holds the paper formalization: State, Dynamics, Events, Series, Spectral, the scaling-limit chapters, Conjectures.lean (the two conjecture statements and the reduction), the Epoch* epoch-bootstrap development, DeletionGraphCut, NearBoundary/NearBoundaryExit, and Smoke.

The Verso Blueprint under blueprints/offended-voter-model/ is the human-facing record of what is formalized: chapters States, KilledWalk, SurvivalSeries, ScalingLimit, DenseConsensus. Every proved paper-level result added or changed in Lean needs a corresponding blueprint node ({uses}/{bpref} links, lean attachment, chapter prose) in the same change, verified with make blueprint.
