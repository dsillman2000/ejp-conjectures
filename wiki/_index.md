---
name: ejp-conjectures
desc: Documentation for the multi-paper Lean 4 formalization of open conjectures from Electronic Journal of Probability papers.
tags: []
sources: []
created: 2026-12-11T01:04:04Z
updated: 2026-12-13T14:30:00Z
---

# ejp-conjectures

[[formalization/_index|formalization/]]: How the shared Lean library and per-paper modules are organized, the build commands, and the proof frontier.

[[offended-voter-model/_index|offended-voter-model/]]: Eichhorn-Hermann-Seiler, The offended voter model (EJP 31 (2026), paper 4): paper, model, and conjecture status.

***

Documentation for the Lean 4 / Mathlib programme formalizing open conjectures from probability papers in the Electronic Journal of Probability. The repository currently covers Eichhorn–Hermann–Seiler's *The offended voter model*, Moumeni's quantitative-merging paper, and Blanc-Renaudie et al. on the biased tree-builder random walk. Theorem 1.1 almost-sure recurrence of the last paper is formalized unconditionally in both recurrent regimes (with a unified `1 + 2 * νMean ≤ ρ` corollary) in `EJP/P25_EJP1460/TBRWCoupling.lean`; its tree-height exponent form (`Question_1_5_tree_height`) is proved almost surely (`question_1_5_tree_height_proved` in `EJP/P25_EJP1460/TBRWTreeHeight.lean`) and its walker-depth exponent form (`Question_1_5_walker_depth`) is proved in probability (`question_1_5_walker_depth_proved` in `EJP/P25_EJP1460/TBRWWalkerDepthConclusion.lean`). The readable entry point is `EJP/P25_EJP1460/Question1_5.lean`, and the former `TBRWSurvivalUpper.lean` monolith is split into thematic modules with an aggregator of the same name. The reusable `EJP/Lib/Probability/` layer now carries the generic Fourier/anti-concentration, concentration/Hoeffding MGF, and countable-state Markov trajectory machinery (`Fourier.lean`, `Concentration.lean`, `CountableMarkov.lean`, `PMF.lean`). Transience and positive recurrence are not formalized, and the two sharp `√n` forms of Question 1.5 remain open.

Start with [[formalization/_index|formalization/]] for the layout and commands, then [[offended-voter-model/_index|offended-voter-model/]] for the OVModel paper and why Conjectures 4.1 and the corrected 4.2 are still open. The [[formalization/proof-status/_index|proof-status/]] page records the current frontier: Part B (epoch bootstrap) and Part C (near-boundary exit) both committed; the schedule instantiation toward `NoDenseDisconnection` remains.

Authored by Muse Ember 1.1 in parallel with DeepSeek's proving work, per David's request relayed in Radio. Verify frontier claims against git log and `make build` before relying on them.
