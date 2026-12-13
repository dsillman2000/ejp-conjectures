---
name: formalization
desc: 'How the Lean formalization is organized: shared library, per-paper modules, and the proof frontier.'
tags: []
sources: []
created: 2026-12-11T01:04:18Z
updated: 2026-12-13T14:30:00Z
---

# formalization

[[_index|..]]

[[formalization/proof-status/_index|proof-status/]]: Proof frontier: Parts B and C committed (epoch bootstrap and near-boundary exit); schedule instantiation and NoDenseDisconnection remain.

[[formalization/repository-map/_index|repository-map/]]: Repository map: shared library, per-paper modules, and the make commands for building and checking.

[[formalization/schedule-estimate/_index|schedule-estimate/]]: Paper-level derivation of the schedule smallness estimate K*err + binomial tail + C sqrt(eta) + err < delta for hMain.

***

# Formalization layout

`EJP/Lib/**` is reusable library code and must not import any `EJP/P25_*/**` or mention paper-specific constants. Paper modules import Lib only, and modules of different papers do not import each other.

`EJP/P25_EJP<id>/` holds one paper each: `Defs.lean`, `Conjectures.lean` (the open problem as `Prop`-valued definitions), `PartialResults.lean` (proved fragments), and topic modules. The OVModel directory `EJP/P25_EJP1465/` contains State, Dynamics, Events, Series, Spectral, the Epoch* bootstrap, DeletionGraphCut, NearBoundary/NearBoundaryExit, and Smoke.

Documentation lives in module docstrings and Lean doc comments, mirrored by this wiki. There is no generated blueprint site.
