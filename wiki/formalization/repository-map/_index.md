---
name: formalization/repository-map
desc: 'Repository map: modules, blueprint chapters, and the make commands for building and checking.'
tags: []
sources: []
created: 2026-12-11T01:04:18Z
updated: 2026-12-11T01:04:18Z
---

# formalization/repository-map

[[formalization/_index|..]]

***

# Repository map

- EJP/Lib/ — reusable Lean library (no paper imports).
- EJP/P25_EJP1465/ — paper modules. Core modelling in State.lean, Dynamics.lean, Events.lean, Series.lean, Spectral.lean; conjectures and reduction in Conjectures.lean; the epoch bootstrap in the Epoch* files (EpochBootstrap, EpochBootstrapDrift, EpochStopped, EpochMartingales, EpochDriftMassSharp, EpochInduction, and related drift/Freedman/Duhamel files); Part C ingredients in DeletionGraphCut.lean, NearBoundary.lean, NearBoundaryExit.lean; executable checks in Smoke.lean.
- blueprints/offended-voter-model/ — Verso Blueprint: Chapters/States, KilledWalk, SurvivalSeries, ScalingLimit, DenseConsensus.

Commands (see README.md): make build (lake build EJP; must be warning-free and sorry-free), make smoke (expects (2,0,0,2,true), (6,2,2,2,true), (28,12,8,8,true), (216,88,52,76,true)), make blueprint / make blueprint-serve / make blueprint-url / make blueprint-export, make docs, make clean. Lean sources use the module system (module, public import, public section; @[expose] for declarations imported elsewhere).
