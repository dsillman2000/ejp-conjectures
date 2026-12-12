# EJP

Partial Lean 4 formalization of results from Eichhorn–Hermann–Seiler, "The offended voter model", Electron. J. Probab. 31 (2026), paper 4 ([arXiv:2502.18619](https://arxiv.org/abs/2502.18619)). It covers states, discordant edges, absorption, `Z_n`/`Z^{min}_n`, the events `A_N`/`B_N`/`C_N` with their partition lemmas, the survival series and its published typo, the finite spectral theory of the killed lazy walk, the diffusive scaling limit, the coupled walk–deletion lower bound, Theorem 3.1 for all $N$ (both parities) and the refutation of the literal printed Conjecture 4.2.

Conjectures 4.1 and the corrected Conjecture 4.2 remain **open unconditionally**; no unconditional proof is claimed. A full conditional proof is formalized in `EJP/P25_EJP1465/EpochConjecturesFinal.lean`: `conj_4_1_and_4_2_of_freedman` derives both conjectures from the explicit `External.DiscreteMatrixFreedmanStatement` `Prop` (Tropp's matrix Freedman inequality, kept as a hypothesis, not an axiom). `EJP/P25_EJP1465/Conjectures.lean` states both as `Prop`-valued definitions and proves the reduction `(Conjecture 4.1 ∧ Conjecture 4.2) ↔ 1 - S(q/(2(1-q))) ≤ liminf_N P(C_N)`, together with its eventual (`ε`-form) counterpart. The literal printed `(j+1)^2` version of Conjecture 4.2 is refuted at `q = 1/2`.

## Local development

Prerequisites: [`elan`](https://github.com/leanprover/elan) (provides `lake`; the toolchain is pinned in `lean-toolchain`), `make`, `python3` (only for serving a blueprint), and network access the first time to fetch Mathlib and the Verso Blueprint dependencies. Everything is local; no CI or hosting is set up.

```bash
make build                              # lake build EJP
make smoke                              # lake exe smoke_P25_EJP1465 (expects four tuples below)
make blueprint "<Paper>"                # build that paper's Verso Blueprint site
make blueprint-serve "<Paper>"          # serve on all interfaces (Ctrl-C to stop)
make blueprint-url "<Paper>"            # print the LAN URL
make blueprint-export "<Paper>"         # body-only HTML export of a built site
make docs "<Paper>"                     # build + blueprint
make clean                              # remove generated artifacts
```

The `<Paper>` argument selects a paper-specific project under `blueprints/`. Currently the only paper is `offended-voter-model`; `make help` lists the available names. If exactly one paper exists, the argument may be omitted. `PORT=<n>` overrides the serve port (default `8765`).

If the browser is on a different machine (e.g. a Windows client), do **not** use `localhost` — that points at the browser's machine. Use the LAN URL printed by `make blueprint-url "<Paper>"` and ensure the two machines are on the same network.

Each blueprint is an independent Lake project under `blueprints/<Paper>/` (Verso Blueprint, pinned to the `v4.36.0` branch) that depends on this package by path. Its generated site is `blueprints/<Paper>/_out/site/html-multi/`; the root page is `/`.

## License

Apache License 2.0 (`LICENSE`), matching mathlib and the downstream repositories so that
results and lemmas can move between them without licence friction.

No third-party source is vendored here; dependencies are pinned in `lake-manifest.json`
and keep their own licences. See `THIRD-PARTY.md`. `CITATION.cff` gives the
machine-readable citation for the repository and the two papers it formalizes.
