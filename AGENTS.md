# Project Instructions

Lean 4.36 + mathlib formalization of Eichhorn–Hermann–Seiler, *The offended voter model* (EJP 31 (2026), paper 4, arXiv:2502.18619). See `README.md` for local commands and `david/2502.18619/` for the literature review and formalization plans.

## Commands

- `make build` → `lake build EJP` (must be warning-free and `sorry`-free).
- `make smoke` → `lake exe smoke_P25_EJP1465`; expected tuples: `(2,0,0,2,true)`, `(6,2,2,2,true)`, `(28,12,8,8,true)`, `(216,88,52,76,true)`.
- `make blueprint` / `make blueprint-serve` → generate/serve the local Verso Blueprint site. No CI or public publishing; keep it local.
- Verify doc changes with both `make build` and `make blueprint`.

## Lean conventions

- All new Lean files use the module system: `module`, `public import`, `public section`. Declarations imported by other modules need `@[expose]` so their bodies can be unfolded.
- `#eval` in a module file needs `meta import` for each module whose IR the interpreter must execute; `supportInterpreter` in the lakefile does not fix `lake env lean`.
- `EJP/Lib/**` is reusable and must not import `EJP/P25_EJP1465/**` or mention paper-specific constants. Paper modules import Lib only.
- Keep imports tight (`Mathlib.Data.Sym.Sym2`, not `import Mathlib`).
- In Lean **doc comments**, math is `$A_N$`, `$Z^{\min}_n$` (dollar-delimited). In **blueprint prose** (`.lean` under `blueprint/`), math is ``$`A_N` `` (dollar + backtick). Using the wrong form renders raw backslashes.
- Blueprint node labels use the article-specific `ovmodel_` prefix; reserve generic `ejp_lib_*`-style names for Lib-only nodes. Group descriptions are plain-text tooltips: no LaTeX there.
- The published `(j+1)^2` exponent is a typo; keep printed `b` and corrected `S` distinct. Never assert a proof of Conjectures 4.1/4.2; mark them `OPEN_CONJECTURE` if stated.
- `EJP/P25_EJP1465/Conjectures.lean` only *states* Conjectures 4.1 and 4.2 (corrected) as `Prop`-valued definitions and proves the reduction to `1 - S(q/(2(1-q))) ≤ liminf probC`; it contains no axioms or `sorry`s and is imported at the root. Never add axioms there.

## Keeping the blueprint in sync with the Lean proofs

The Verso Blueprint is the human-facing record of what has actually been formalized. It is not optional documentation: a proved Lean theorem that has no blueprint node is invisible to readers of the site, and a stale node whose claim no longer matches its Lean declaration is worse than no node at all.

- Whenever a paper-level definition, theorem or lemma is added, strengthened, weakened or renamed, update the corresponding blueprint node in `blueprints/offended-voter-model/EJPBlueprint/` in the same change. Add a node for every new proved result worth showing; update the `lean := "..."` attachment, statement prose and proof sketch when a declaration changes.
- Add or update the surrounding prose so each chapter reads as a guided argument: an opening question, a transition before each `:::group`, and a closing pointer to the next chapter. Link related nodes with inline `{uses "label"}[descriptive text]` when there is a real dependency, or `{bpref "label"}[descriptive text]` for navigation only; link chapters with `{ref "ch-..."}[...]`.
- Keep the paper-scoped hierarchy: the root document is the EHS paper, with topic chapters directly beneath it. Extend the root's paper-to-node map and conjecture-status note whenever the proved frontier moves (for example, after Proposition 3.3 or Theorem 3.4).
- Never present an open conjecture as proved. The blueprint must use the same status language as `Conjectures.lean`: Conjectures 4.1 and the corrected 4.2 are open; only the literal printed Conjecture 4.2 is refuted.
- Group descriptions are short plain-text tooltips; blueprint math uses ``$`...` `` (dollar + backtick); Verso does not render Markdown tables here, so use bullet lists.
- Verify blueprint changes with `make blueprint "offended-voter-model"` and inspect the generated graph and links. Run `make clean-blueprint` first if the document hierarchy changed. A doc change is not done until the site builds with all new nodes reachable and no broken hrefs.

## Delegating to other agents

### `browse` CLI (browser chat: Gemini, Academia Co-Scientist)

- Check `browse status` first; open one named tab and keep its id for every call. `navigate` → `snapshot` → `fill`/`click` → `snapshot`/`wait_for` → `eval` for clipboard.
- To attach a local file, copy it into the browse file root (`/private/var/folders/.../T/opencode`) and upload by path; direct repo paths are outside the root. Use inline base64 only if copying is impossible.
- `navigator.clipboard.readText()` may require explicit user permission; `pbpaste` from the shell may be empty even when browser clipboard works.
- In Gemini's model picker, "Deeper analysis" is Neon; "Code & complex work" is Carbon. Capture long answers from the clipboard, normalize CRLF, and save verbatim with a provenance header.
- Academia Co-Scientist literature reviews are provisional: verify exact theorem numbers/quotes against the source PDF before relying on them.

### `agy` CLI (Antigravity)

- Single-shot, read-only delegation:
  `agy --model gemini-4-neon-low --print --print-timeout=600s --prompt "$(cat /path/to/prompt.md)"`
- Allow edits (default model for delegation):
  `agy --model gemini-4-hydrogen-medium --dangerously-skip-permissions --print --prompt "$(cat /path/to/prompt.md)"`
- In headless print mode, tool calls are auto-denied without `--dangerously-skip-permissions`. `--mode plan` is read-only and can block commands; prefer omitting it when the agent must verify by running builds.
- Put the full task context in a prompt file: repo state, exact file paths, constraints, verification commands, and "do not edit" when asking for advice. Always re-run `make build`/`make smoke`/`make blueprint` yourself afterward.

## GitHub issue / PR sign-off

Any GitHub issue or pull request body written by OpenCode must end with the following sign-off, placed **under a horizontal rule**:

```
---

_Written by OpenCode._
```
