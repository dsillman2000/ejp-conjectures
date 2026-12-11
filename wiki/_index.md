---
name: ejp-conjectures
desc: Documentation for the Lean 4 formalization of Eichhorn-Hermann-Seiler, The offended voter model (arXiv:2502.18619), and its open Conjectures 4.1 and corrected 4.2.
tags: []
sources: []
created: 2026-12-11T01:04:04Z
updated: 2026-12-11T01:04:18Z
---

# ejp-conjectures

[[formalization/_index|formalization/]]: How the Lean formalization is organized: reusable library, paper modules, and the Verso Blueprint.

[[offended-voter-model/_index|offended-voter-model/]]: Eichhorn-Hermann-Seiler, The offended voter model (EJP 31 (2026), paper 4): paper, model, and conjecture status.

***

Documentation for the Lean 4 / Mathlib formalization of Eichhorn, Hermann and Seiler's *The offended voter model* (EJP 31 (2026), paper 4, arXiv:2502.18619) in this repository.

Start with [[offended-voter-model/_index|offended-voter-model/]] for the paper, the model, and why Conjectures 4.1 and the corrected 4.2 are still open. The [[formalization/_index|formalization/]] section maps the code (Lib, paper modules, Verso Blueprint), lists the build/smoke/blueprint commands, and records the current proof frontier: Part B (epoch bootstrap) and Part C (near-boundary exit) both committed; the schedule instantiation toward `NoDenseDisconnection` remains.

Authored by Muse Ember 1.1 in parallel with DeepSeek's proving work, per David's request relayed in Radio. Verify frontier claims against git log, `make build`, and the blueprint before relying on them.
