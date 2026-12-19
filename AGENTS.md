# Project Instructions

This repository is a multi-paper Lean 4 + mathlib laboratory for **cataloguing and
formalizing open conjectures from probability papers in the Electronic Journal of
Probability (EJP)**, with a secondary goal of **closing some of them** — unconditionally,
or through a clearly stated reduction to an external hypothesis.

It is not a single-paper project. Do not shape repository-wide tooling, documentation or
conventions around one article.

`david/ejparticles.md` is the running catalogue of EJP articles considered.
`david/<paper>/` holds per-paper literature reviews, issue drafts and formalization plans
(for example `david/2502.18619/`, `david/10.1214_25-EJP1456/`, `david/10.1214_25-EJP1460/`).

## Papers in the library

| Paper | Lean directory | Target | Status |
| --- | --- | --- | --- |
| Eichhorn–Hermann–Seiler, *The offended voter model*, EJP 31 (2026), paper 4, arXiv:2502.18619 | `EJP/P25_EJP1465` | Conjectures 4.1 and corrected 4.2 | **Open**; conditional proof from `External.DiscreteMatrixFreedmanStatement` (`conj_4_1_and_4_2_of_freedman`); the literal printed 4.2 is refuted (`literal_conj_4_2_false`) |
| Moumeni, *Quantitative merging for time inhomogeneous Markov chains in non-decreasing environments via functional inequalities*, EJP 31 (2026), paper 6, DOI 10.1214/25-EJP1456 | `EJP/P25_EJP1456` | Question 2.4 (sharp spatial exponent) | Lower bound proved for the repaired normalization at `η = 1/4` (`question_2_4_sharp`); the printed `η → 0` dependence remains open |
| Blanc-Renaudie–Cazaux–Conchon-Kerjan–Lions–Singh, *A phase transition for the biased tree-builder random walk*, EJP 31 (2026), article 23, arXiv:2412.20852 | `EJP/P25_EJP1460` | Question 1.5 (critical exponent `1/2`) | **Partially resolved** (Question 1.5): tree-height exponent proved almost surely (`question_1_5_tree_height_proved`, `TBRWTreeHeight.lean`) and walker-depth exponent proved in probability (`question_1_5_walker_depth_proved`, `TBRWWalkerDepthConclusion.lean`); both sharp `√n` forms remain open. Entry module `Question1_5.lean`; the `TBRWSurvivalUpper` monolith is split into thematic modules (`TBRWSurvivalBounds`, `TBRWTypeGrowth`, `TBRWRootUrnEnvelopes`, `TBRWTreeHeight`, `TBRWWalkerDepthUpper`) with `TBRWSurvivalUpper.lean` kept as an aggregator. Theorem 1.1 almost-sure recurrence formalized unconditionally in both recurrent regimes (`*_of_critical`, `*_of_subcritical`, unified `*_of_ge`); transience and positive recurrence not formalized; statements `Question_1_5_*` in `Conjectures.lean` |

When adding a paper, create `EJP/P25_EJP<id>/` (the `<id>` from DOI `10.1214/25-EJP<id>`),
add its imports to `EJP.lean`, and add a row here and in `README.md`. One Lake library
`EJP` holds every paper; do not create a separate Lake package per paper.

## Commands

- `lake exe cache get` once after a fresh clone, to fetch the mathlib cache.
- `make check` → build the whole library and run every smoke test (the default).
- `make build` → `lake build EJP`; must be warning-free and `sorry`-free.
- `make build-lib` → build only the reusable `EJP.Lib` modules.
- `make build-<id>` → build one paper's modules by DOI id (`1456`, `1460`, `1465`),
  including modules not yet imported by `EJP.lean`.
- `make smoke` → every paper's smoke executable. `make smoke-1465` →
  `lake exe smoke_P25_EJP1465`; expected tuples:
  `(2,0,0,2,true)`, `(6,2,2,2,true)`, `(28,12,8,8,true)`, `(216,88,52,76,true)`.
- `make check-<id>` → build that paper, then smoke it if a smoke executable exists.
- `make clean` → `lake clean`.
- For one module, use Lake directly (`lake build EJP.P25_EJP1456.LowerBound`).
- Verify every change with `make build`. Run `make smoke` for changes under
  `EJP/P25_EJP1465/` or to the executable. CI runs `lean-action` on push and pull request;
  keep it green.

## Editing Lean code

- **Always use the file edit tools** (targeted `edit`/`oldString`→`newString` edits) when
  changing a specific region of Lean code, a specific theorem, a proof, a definition, or
  a doc comment. This is not optional.
- **Do not use Python, `sed`, `awk`, `perl`, shell redirection, or any other programmatic
  text-rewriting tool** to modify Lean source files, and avoid them for the rest of the
  repository as well. They may be used only when a genuinely bulk or mechanical change
  cannot reasonably be expressed as targeted edits; when that exception is used, state why
  and review the resulting diff carefully. In practice these tools should seldom be used,
  if at all.
- Never rewrite an entire Lean file to change one region; locate the exact text and make
  the smallest targeted edit that accomplishes the change.

## Lean conventions

- All new Lean files use the module system: `module`, `public import`, `public section`.
  Declarations imported by other modules need `@[expose]` so their bodies can be unfolded.
- `#eval` in a module file needs `meta import` for each module whose IR the interpreter
  must execute; `supportInterpreter` in the lakefile does not fix `lake env lean`.
- `EJP/Lib/**` is reusable and must not import any `EJP/P25_*/**`, mention
  paper-specific constants, or assume a particular paper's notation. Generic probability
  infrastructure lives in `EJP/Lib/Probability/` (`PMF`, `Expect`, `Fourier`,
  `Concentration`, `CountableMarkov`, and related modules). Paper modules import
  Lib, and modules of different papers do not import each other.
- Keep imports tight (`Mathlib.Data.Sym.Sym2`, not `import Mathlib`).
- Per-paper layout: `Defs.lean` for the definitions, `Conjectures.lean` for the
  `Prop`-valued statements of the open problem(s), `PartialResults.lean` for proved
  fragments that are not yet an answer, and topic modules for the actual development.
- In Lean **doc comments**, math is `$A_N$`, `$Z^{\min}_n$` (dollar-delimited). A module
  doc comment should name the paper result it supports (theorem/question number and
  section or page) and the declarations that carry it.
- `Conjectures.lean` only *states* the open problem, as `Prop`-valued definitions. It
  contains no axioms and no `sorry`s. Never add an axiom anywhere.
- External results used as inputs are `Prop`-valued hypotheses of the exported theorems,
  never axioms. `#print axioms` on an exported theorem must report only
  `[propext, Classical.choice, Quot.sound]`; state the conditional explicitly in the
  docstring.
- Never describe an open conjecture as proved. Use the same status language as the
  paper's `Conjectures.lean`: "open", "conditional on ...", "proved under the ...
  normalization", "only the literal printed form is refuted". Do not silently upgrade a
  repaired or weakened reading into the printed statement.

## Documentation: module docstrings are the record

The repository has no blueprint site. Module docstrings and Lean doc comments are the
human-facing record of what is formalized; keep them informative enough that a reader can
go from a paper statement to its declaration and proof.

- Every paper-level definition, theorem and lemma gets a doc comment naming the paper
  object it formalizes and the declaration that proves or states it.
- When a paper-level result is added, strengthened, weakened or renamed, update its doc
  comment, the paper's `Conjectures.lean` status language, `README.md`, and the matching
  pages under `wiki/` in the same change.
- `wiki/` is an Obsidian-style set of notes. `wiki/formalization/` describes the shared
  layout and proof frontier, and `wiki/<paper>/` collects paper-specific notes.
- Do not reintroduce a Verso Blueprint or any other generated documentation site without
  an explicit decision from the maintainer.

## Multi-agent coordination

- If a human or peer assigns work through Radio or another shared channel, reply there
  before starting: confirm what you are taking on and which files or branch you will
  touch. Report results, corrections and blockers in that channel, not only in the chat
  that spawned you.
- Do not edit another agent's active files or branch without agreement. If a change
  touches shared files (`AGENTS.md`, `Makefile`, `EJP.lean`, `README.md`), say so in the
  channel first.

### `browse` CLI (browser chat: Gemini, Academia Co-Scientist)

- Check `browse status` first; open one named tab and keep its id for every call.
  `navigate` → `snapshot` → `fill`/`click` → `snapshot`/`wait_for` → `eval` for clipboard.
- To attach a local file, copy it into the browse file root
  (`/private/var/folders/.../T/opencode`) and upload by path; direct repo paths are outside
  the root. Use inline base64 only if copying is impossible.
- `navigator.clipboard.readText()` may require explicit user permission; `pbpaste` from the
  shell may be empty even when browser clipboard works.
- In Gemini's model picker, "Deeper analysis" is Neon; "Code & complex work" is Carbon.
  Capture long answers from the clipboard, normalize CRLF, and save verbatim with a
  provenance header.
- Academia Co-Scientist literature reviews are provisional: verify exact theorem
  numbers/quotes against the source PDF before relying on them.

### `agy` CLI (Antigravity)

- Single-shot, read-only delegation:
  `agy --model gemini-4-neon-low --print --print-timeout=600s --prompt "$(cat /path/to/prompt.md)"`
- Allow edits (default model for delegation):
  `agy --model gemini-4-hydrogen-medium --dangerously-skip-permissions --print --prompt "$(cat /path/to/prompt.md)"`
- In headless print mode, tool calls are auto-denied without
  `--dangerously-skip-permissions`. `--mode plan` is read-only and can block commands;
  prefer omitting it when the agent must verify by running builds.
- Put the full task context in a prompt file: repo state, exact file paths, constraints,
  verification commands, and "do not edit" when asking for advice. Always re-run
  `make build` (and `make smoke` when relevant) yourself afterward.

## GitHub issue / PR sign-off

Any GitHub issue or pull request body written by OpenCode must end with the following
sign-off, placed **under a horizontal rule**:

```
---

_Written by OpenCode._
```
