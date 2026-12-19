# EJP conjectures

Lean 4 + mathlib formalizations of open conjectures from probability papers in the
*Electronic Journal of Probability* (EJP), with a secondary goal of closing some of them —
unconditionally, or through a clearly stated reduction to an external hypothesis.

The programme is multi-paper. Each article gets a directory `EJP/P25_EJP<id>/` holding its
definitions, its `Prop`-valued conjecture statements, and whatever has been proved toward
them. `david/ejparticles.md` is the running catalogue of EJP articles considered;
`david/<paper>/` holds the literature reviews, issue drafts and formalization plans.

## Papers

| Paper | Lean directory | Target | Status |
| --- | --- | --- | --- |
| Eichhorn–Hermann–Seiler, *The offended voter model*, EJP 31 (2026), paper 4, [arXiv:2502.18619](https://arxiv.org/abs/2502.18619) | `EJP/P25_EJP1465` | Conjectures 4.1 and corrected 4.2 | **Open**; conditional proof from `External.DiscreteMatrixFreedmanStatement` (`conj_4_1_and_4_2_of_freedman`); the literal printed 4.2 is refuted (`literal_conj_4_2_false`) |
| Moumeni, *Quantitative merging for time inhomogeneous Markov chains in non-decreasing environments via functional inequalities*, EJP 31 (2026), paper 6, [DOI 10.1214/25-EJP1456](https://doi.org/10.1214/25-EJP1456) | `EJP/P25_EJP1456` | Question 2.4 (sharp spatial exponent) | Lower bound proved for the repaired normalization at `η = 1/4` (`question_2_4_sharp`); the printed `η → 0` dependence remains open |
| Blanc-Renaudie–Cazaux–Conchon-Kerjan–Lions–Singh, *A phase transition for the biased tree-builder random walk*, EJP 31 (2026), article 23, [arXiv:2412.20852](https://arxiv.org/abs/2412.20852) | `EJP/P25_EJP1460` | Question 1.5 (critical exponent `1/2`) | **Partially resolved** (Question 1.5): tree-height exponent proved almost surely (`question_1_5_tree_height_proved`, `TBRWTreeHeight.lean`) and walker-depth exponent proved in probability (`question_1_5_walker_depth_proved`, `TBRWWalkerDepthConclusion.lean`); both sharp `√n` forms remain open. Entry module `Question1_5.lean`; the former `TBRWSurvivalUpper.lean` monolith is split into thematic modules (`TBRWSurvivalBounds`, `TBRWTypeGrowth`, `TBRWRootUrnEnvelopes`, `TBRWTreeHeight`, `TBRWWalkerDepthUpper`) with `TBRWSurvivalUpper.lean` kept as an aggregator. Theorem 1.1 almost-sure recurrence formalized unconditionally in both recurrent regimes (`*_of_critical`, `*_of_subcritical`, unified `*_of_ge`); transience and positive recurrence not formalized; statements `Question_1_5_*` in `Conjectures.lean` |

For paper 1465 specifically: Conjectures 4.1 and the corrected 4.2 remain **open
unconditionally**; no unconditional proof is claimed. The export
`conj_4_1_and_4_2_of_freedman` derives both from the explicit
`External.DiscreteMatrixFreedmanStatement` `Prop` (Tropp's matrix Freedman inequality,
kept as a hypothesis, not an axiom). `Conjectures.lean` states both as `Prop`-valued
definitions and proves the reduction
`(Conjecture 4.1 ∧ Conjecture 4.2) ↔ 1 - S(q/(2(1-q))) ≤ liminf_N P(C_N)`, together with
its eventual (`ε`-form) counterpart. The literal printed `(j+1)^2` version is refuted at
`q = 1/2`.

## Local development

Prerequisites: [`elan`](https://github.com/leanprover/elan) (provides `lake`; the
toolchain is pinned in `lean-toolchain`), `make`, and network access the first time to
fetch Mathlib.

```bash
lake exe cache get      # once, after a fresh clone
make check              # whole library + every smoke test (the default)
make build              # lake build EJP
make build-lib          # only EJP.Lib
make build-1460         # one paper's modules
make smoke              # every paper's smoke executable
make smoke-1465         # one paper's smoke executable
make check-1456         # build + smoke one paper (build only if it has no smoke exe)
make clean              # lake clean
```

`make help` lists the targets and the paper ids discovered from `EJP/P25_EJP*/`. The
current ids are `1456`, `1460`, and `1465`. Only paper 1465 has a smoke executable:
`make check-1465` is its full check, while `make check-1456` and `make check-1460` build
that paper and report that no smoke executable exists. `make build-<id>` builds every
module in the paper directory, including modules not yet imported by `EJP.lean`.

`make build` must be warning-free and `sorry`-free. `make smoke` prints four tuples and
expects `(2,0,0,2,true)`, `(6,2,2,2,true)`, `(28,12,8,8,true)`, `(216,88,52,76,true)`.
CI runs `lean-action` on push and pull request.

For a single module, use Lake directly, for example
`lake build EJP.P25_EJP1456.LowerBound`. Adding `EJP/P25_EJP<id>/` automatically registers
`build-<id>` and `check-<id>`; a new smoke executable also needs a `[[lean_exe]]` entry in
`lakefile.toml` and its id in `SMOKE_PAPERS` in the `Makefile`.

## Layout

- `EJP/Lib/` — reusable finite-graph, probability and random-walk library; imports no
  paper module and mentions no paper-specific constants. The probability layer includes
  `PMF.lean`, `Expect.lean`, `Fourier.lean` (Fourier inversion and anti-concentration),
  `Concentration.lean` (Paley–Zygmund, weighted Chebyshev, Hoeffding MGF bounds), and
  `CountableMarkov.lean` (countable-state discrete-time Markov trajectories).
- `EJP/P25_EJP<id>/` — one directory per paper: `Defs.lean`, `Conjectures.lean` (the
  open problem as `Prop`-valued definitions), `PartialResults.lean` (proved fragments),
  and topic modules for the development.
- `david/` — article catalogue, literature reviews, issue drafts and formalization plans.
- `wiki/` — Obsidian notes on the formalization layout, proof frontier and individual
  papers.

## Documentation

Module docstrings and Lean doc comments are the human-facing record of what is
formalized: they name the paper result and the declaration that carries it. `wiki/`
mirrors the high-level state of the programme. No generated documentation site is part of
the build; do not reintroduce one without an explicit decision.

## License

Apache License 2.0 (`LICENSE`), matching mathlib and the downstream repositories so that
results and lemmas can move between them without licence friction.

No third-party source is vendored here; dependencies are pinned in `lake-manifest.json`
and keep their own licences. See `THIRD-PARTY.md`. `CITATION.cff` gives the
machine-readable citation for the repository and the papers it formalizes.
