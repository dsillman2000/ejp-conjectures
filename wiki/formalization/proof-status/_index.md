---
name: formalization/proof-status
desc: 'Proof frontier: Parts B and C committed (epoch bootstrap and near-boundary exit); schedule instantiation and NoDenseDisconnection remain.'
tags: []
sources: []
created: 2026-12-11T01:04:18Z
updated: 2026-12-11T01:04:18Z
---

# formalization/proof-status

[[formalization/_index|..]]

***

# Proof status (frontier)

Committed frontier at HEAD 051415e (NearBoundaryExitProp interface, hnotstop-aware epoch bootstrap), on ef0c6ea (Part C near-boundary exit via the half-stopped chain), 230806e (deletion-graph cut tails and entropy potential), building on fa5b6ed (one-epoch bootstrap):

- Part B (epoch bootstrap): done. mass_badDrift_le (EpochDriftMassSharp.lean) assembles five event tails into EpochConcGoodMassBound; oneEpochBootstrapProp_of_drift (EpochBootstrapDrift.lean) proves OneEpochBootstrapProp from the drift concentration bound. No real sorry in EJP/P25_EJP1465.
- Assembly: noDenseDisconnection_of_epoch_and_boundary (EpochInduction.lean:881) reduces NoDenseDisconnection to OneEpochBootstrapProp plus NearBoundaryExitProp plus numerical rate conditions.
- Part C (near-boundary exit): done and committed (ef0c6ea, NearBoundaryExit.lean, plus the ScalingLimit blueprint chapter). Ingredients: the deletion-graph cut/min-degree tails (DeletionGraphCut.lean, both err exponents /32), the entropy potential logPot with its second-difference bound, and the half-stopped chain (exitStop/exitStep/exitChain, second marginal = deletionGraphChain, E_t subset X_t.edges, absorbing stop, harmonicity, four-term mu_T bound), proving NearBoundaryExitProp. Constants checked in Radio discussion: kappa = epsilon/32, T = ceil(N^2/8), drift q*kappa/(6N), giving the 768 in C = 2 + 768/(q*epsilon). Follow-up 051415e adds the NearBoundaryExitProp interface and makes the epoch bootstrap hnotstop-aware (EpochBootstrapDrift.lean).

Still open: the schedule/numerical instantiation (eta as a min involving C, epsilon, q, delta; L and K choices; the hMain hypotheses), then NoDenseDisconnection, then Conjectures 4.1 and corrected 4.2 themselves. Blueprint .lean work is actively in flight in the same tree — re-verify against git log and make build before relying on this page.
