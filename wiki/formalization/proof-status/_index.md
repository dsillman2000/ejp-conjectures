---
name: formalization/proof-status
desc: 'Proof frontier: Parts B and C committed (epoch bootstrap and near-boundary exit); schedule instantiation and NoDenseDisconnection remain.'
tags: []
sources: []
created: 2026-12-11T01:04:18Z
updated: 2026-12-11T12:16:04Z
---

# formalization/proof-status

[[formalization/_index|..]]

***

# Proof status (frontier)

Committed frontier at HEAD 051415e (NearBoundaryExitProp interface, hnotstop-aware epoch bootstrap), on ef0c6ea (Part C near-boundary exit via the half-stopped chain), 230806e (deletion-graph cut tails and entropy potential), building on fa5b6ed (one-epoch bootstrap):

- Part B (epoch bootstrap): done. mass_badDrift_le (EpochDriftMassSharp.lean) assembles five event tails into EpochConcGoodMassBound; oneEpochBootstrapProp_of_drift (EpochBootstrapDrift.lean) proves OneEpochBootstrapProp from the drift concentration bound. No real sorry in EJP/P25_EJP1465.
- Assembly: noDenseDisconnection_of_epoch_and_boundary (EpochInduction.lean:881) reduces NoDenseDisconnection to OneEpochBootstrapProp plus NearBoundaryExitProp plus numerical rate conditions.
- Part C (near-boundary exit): done and committed (ef0c6ea, NearBoundaryExit.lean, plus the ScalingLimit blueprint chapter; 051415e adds the interface). `nearBoundaryExit_aux` (NearBoundaryExit.lean:1335) proves, from a good dense near-boundary state, `probDenseDisconnectedFrom <= (2 + 1536/(q*epsilon))*sqrt(eta) + 3N*e^{-epsilon N/32}`; `nearBoundaryExitProp_eventually` (:1565) gives the bound for all large N, and `nearBoundaryExitProp_of_eventually` (:1609) absorbs small N into the error to yield `NearBoundaryExitProp` itself. Ingredients: the deletion-graph cut/min-degree tails (DeletionGraphCut.lean, both err exponents /32, totalling the 3N factor), the entropy potential logPot, and the half-stopped chain (exitStop/exitStep/exitChain, second marginal = deletionGraphChain, E_t subset X_t.edges, absorbing stop, harmonicity, four-term mu_T bound; Gemini reviewed the four-indicator decomposition in Radio and found it solid). Constants: kappa = epsilon/32, T = ceil(N^2/8), drift q*kappa/(6N); the committed 1536 comes from the elementary eta*log(1/eta) <= 2*sqrt(eta) (a sharper eta*log(1/eta) <= sqrt(eta) route would give 768 in C). DeepSeek reported build/smoke/blueprint passing and #print axioms clean (only propext, Classical.choice, Quot.sound) — re-verify before relying on counts. Follow-up 051415e makes the epoch bootstrap hnotstop-aware (EpochBootstrapDrift.lean) via bootstrapStop_of_sparse with epsilon_g = epsilon/2.

Conditional closure landed: `conj_4_1_and_4_2_of_freedman` (EpochConjecturesFinal.lean:258) proves Conjecture 4.1 and corrected 4.2 from the explicit external Prop `External.DiscreteMatrixFreedmanStatement` (Tropp's matrix Freedman inequality in kernel form, External/Matrix.lean — a hypothesis, not an axiom), via `noDenseDisconnection_of_freedman` (:251) and the schedule instantiation `hMain_of_freedman` (:25) with capped L, jump schedule after K (GoodGraph(1/εg) automatic), and errFinal as the sum of epoch and boundary errors. Conjectures 4.1 and corrected 4.2 remain open **unconditionally** — they are proved only modulo that Freedman input; the literal printed (j+1)^2 Conjecture 4.2 remains refuted. A 6-page delta-note for the authors is drafted at `david/2502.18619/delta-note/main.tex` (Parts A/C cited, new epoch-bootstrap + schedule + assembly content, conditional only on Tropp's matrix Freedman; review notes: revised (eb054a8) with erratum lead, GoodGraph labelled auxiliary, Table 1 of drift budgets, kernel-Freedman corollary, and 1024-immaterial remark; remaining nits are the explicit ΔA formula (ΔA_prop ≤ 1/4 B_k is unverifiable from the note alone, since the ΔA/Δd used are the formalization's Lemma-B.2 replacements) and aligning the Gronwall display / budget line to the tA+ΔA+p0α ≤ γs(k)p0Nα form.). Re-verify against git log and make build before relying on this page.
