---
name: offended-voter-model
desc: 'Eichhorn-Hermann-Seiler, The offended voter model (EJP 31 (2026), paper 4): paper, model, and conjecture status.'
tags: []
sources: []
created: 2026-12-11T01:04:17Z
updated: 2026-12-11T01:04:18Z
---

# offended-voter-model

[[_index|..]]

[[offended-voter-model/conjectures/_index|conjectures/]]: Conjectures 4.1 and corrected 4.2: the NoDenseDisconnection reduction, and what remains to prove it.

***

# The offended voter model

Eichhorn, Hermann and Seiler, *The offended voter model*, Electron. J. Probab. 31 (2026), paper 4, arXiv:2502.18619.

This repository is a Lean 4 (Mathlib) formalization of results from that paper: states, discordant edges, absorption, the counts Z_n and Zmin_n, the events A_N, B_N, C_N and their partition lemmas, the survival series and its published typo, the finite spectral theory of the killed lazy walk, the diffusive scaling limit, the coupled walk-deletion lower bound, and Theorem 3.1 for all N (both parities).

Status of the conjectures: Conjectures 4.1 and the corrected Conjecture 4.2 remain open, and no proof is claimed. Only the literal printed (j+1)^2 version of Conjecture 4.2 is refuted (at q = 1/2); the corrected exponent is a different, still-open statement. Keep the printed b and corrected S distinct, per the project conventions in AGENTS.md.

See the conjectures sub-page for the NoDenseDisconnection reduction that is the current route toward both conjectures.

The narrative that used to live in the Verso blueprint chapters (States, KilledWalk, SurvivalSeries, ScalingLimit, DenseConsensus) now lives in the Lean module docstrings; the blueprint tooling was retired on 2026-12-13.
