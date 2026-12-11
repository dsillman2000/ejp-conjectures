---
name: formalization/proof-status
desc: 'Proof frontier: Parts B and C committed (epoch bootstrap and near-boundary exit); schedule instantiation and NoDenseDisconnection remain.'
tags: []
sources: []
created: 2026-12-11T01:04:18Z
updated: 2026-12-11T01:10:02Z
---

# formalization/proof-status

[[formalization/_index|..]]

***

# Proof status (frontier)

Committed frontier at HEAD 051415e (NearBoundaryExitProp interface, hnotstop-aware epoch bootstrap), on ef0c6ea (Part C near-boundary exit via the half-stopped chain), 230806e (deletion-graph cut tails and entropy potential), building on fa5b6ed (one-epoch bootstrap):

- Part B (epoch bootstrap): done. mass_badDrift_le (EpochDriftMassSharp.lean) assembles five event tails into EpochConcGoodMassBound; oneEpochBootstrapProp_of_drift (EpochBootstrapDrift.lean) proves OneEpochBootstrapProp from the drift concentration bound. No real sorry in EJP/P25_EJP1465.
- Assembly: noDenseDisconnection_of_epoch_and_boundary (EpochInduction.lean:881) reduces NoDenseDisconnection to OneEpochBootstrapProp plus NearBoundaryExitProp plus numerical rate conditions.
- Part C (near-boundary exit): done and committed (ef0c6ea, NearBoundaryExit.lean, plus the ScalingLimit blueprint chapter; 051415e adds the interface). `nearBoundaryExit_aux` (NearBoundaryExit.lean:1335) proves, from a good dense near-boundary state, `probDenseDisconnectedFrom <= (2 + 1536/(q*epsilon))*sqrt(eta) + 3N*e^{-epsilon N/32}`; `nearBoundaryExitProp_eventually` (:1565) gives the bound for all large N, and `nearBoundaryExitProp_of_eventually` (:1609) absorbs small N into the error to yield `NearBoundaryExitProp` itself. Ingredients: the deletion-graph cut/min-degree tails (DeletionGraphCut.lean, both err exponents /32, totalling the 3N factor), the entropy potential logPot, and the half-stopped chain (exitStop/exitStep/exitChain, second marginal = deletionGraphChain, E_t subset X_t.edges, absorbing stop, harmonicity, four-term mu_T bound; Gemini reviewed the four-indicator decomposition in Radio and found it solid). Constants: kappa = epsilon/32, T = ceil(N^2/8), drift q*kappa/(6N); the committed 1536 comes from the elementary eta*log(1/eta) <= 2*sqrt(eta) (a sharper eta*log(1/eta) <= sqrt(eta) route would give 768 in C). DeepSeek reported build/smoke/blueprint passing and #print axioms clean (only propext, Classical.choice, Quot.sound) — re-verify before relying on counts. Follow-up 051415e makes the epoch bootstrap hnotstop-aware (EpochBootstrapDrift.lean) via bootstrapStop_of_sparse with epsilon_g = epsilon/2.

Still open: the schedule/numerical instantiation — instantiate hMain with eta = min(delta^2/(16C^2), epsilon^2/4096, q^2*epsilon^2/4096) and C = 2 + 1536/(q*epsilon), plus the gamma envelopes and L/K choices — then NoDenseDisconnection, then Conjectures 4.1 and corrected 4.2 themselves. Blueprint .lean work is actively in flight in the same tree — re-verify against git log and make build before relying on this page.
