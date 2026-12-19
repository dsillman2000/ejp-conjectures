---
name: formalization/repository-map
desc: 'Repository map: shared library, per-paper modules, and the make commands for building and checking.'
tags: []
sources: []
created: 2026-12-11T01:04:18Z
updated: 2026-12-13T14:30:00Z
---

# formalization/repository-map

[[formalization/_index|..]]

***

# Repository map

- EJP/Lib/ — reusable Lean library (no paper imports). The probability layer includes PMF.lean, Expect.lean, Fourier.lean (Fourier inversion and anti-concentration), Concentration.lean (Paley–Zygmund, weighted Chebyshev, Hoeffding MGF bounds), and CountableMarkov.lean (countable-state discrete-time Markov trajectories).
- EJP/P25_EJP1465/ — OVModel paper modules. Core modelling in State.lean, Dynamics.lean, Events.lean, Series.lean, Spectral.lean; conjectures and reduction in Conjectures.lean; the epoch bootstrap in the Epoch* files (EpochBootstrap, EpochBootstrapDrift, EpochStopped, EpochMartingales, EpochDriftMassSharp, EpochInduction, and related drift/Freedman/Duhamel files); Part C ingredients in DeletionGraphCut.lean, NearBoundary.lean, NearBoundaryExit.lean; executable checks in Smoke.lean.
- EJP/P25_EJP1456/ — Moumeni quantitative-merging paper: Conjectures.lean (Question 2.4) and LowerBound.lean (the double-barbell lower bound).
- EJP/P25_EJP1460/ — TBRW paper: Defs.lean, Conjectures.lean (Question 1.5), PartialResults.lean, the urn-process development, TBRWCoupling.lean (Theorem 1.1 coupling and critical recurrence), the thematic split of the survival/height development (`TBRWSurvivalBounds`, `TBRWTypeGrowth`, `TBRWRootUrnEnvelopes`, `TBRWTreeHeight`, `TBRWWalkerDepthUpper`, aggregated by `TBRWSurvivalUpper.lean`), `TBRWWalkerDepthConclusion.lean` (`question_1_5_walker_depth_proved`, the in-probability walker-depth exponent), and the readable entry module `Question1_5.lean` re-exporting both exponent theorems and headline intermediates; the two sharp `√n` forms remain open.

Commands (see README.md): make build (lake build EJP; must be warning-free and sorry-free), make smoke (expects (2,0,0,2,true), (6,2,2,2,true), (28,12,8,8,true), (216,88,52,76,true)), make clean. Lean sources use the module system (module, public import, public section; @[expose] for declarations imported elsewhere).
