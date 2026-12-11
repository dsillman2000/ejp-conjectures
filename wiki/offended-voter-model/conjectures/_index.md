---
name: offended-voter-model/conjectures
desc: 'Conjectures 4.1 and corrected 4.2: the NoDenseDisconnection reduction, and what remains to prove it.'
tags: []
sources: []
created: 2026-12-11T01:04:18Z
updated: 2026-12-11T01:04:18Z
---

# offended-voter-model/conjectures

[[offended-voter-model/_index|..]]

***

# Conjectures 4.1 and corrected 4.2

EJP/P25_EJP1465/Conjectures.lean states both conjectures (corrected) as Prop-valued definitions, with no axioms and no sorries, and proves the reduction:

(Conjecture 4.1 and Conjecture 4.2) if and only if 1 - S(q/(2(1-q))) <= liminf_N P(C_N),

together with its eventual epsilon-form counterpart.

Current route (see the proof-status page): both conjectures follow from NoDenseDisconnection — for fixed q in (0,1) and every epsilon > 0, the terminal probability of an absorbed, disconnected graph with at least epsilon*C(N,2) surviving edges tends to 0. The final assembly noDenseDisconnection_of_epoch_and_boundary (EpochInduction.lean) takes exactly two analytic inputs, OneEpochBootstrapProp (Part B, epoch bootstrap) and NearBoundaryExitProp (Part C, near-boundary exit), plus numerical rate conditions.

Never assert a proof of Conjectures 4.1/4.2 in prose or Lean: mark them open. The published (j+1)^2 exponent is a typo; only the literal printed Conjecture 4.2 is refuted.
