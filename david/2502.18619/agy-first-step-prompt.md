You are scoping the FIRST STEP of a Lean 4 formalization project in the current repo. Do not edit any files; return a Markdown scope document only.

First read these two files in the repo:
- `david/2502.18619/cosci-lit-review-conjectures.md` — literature review and statement audit of Eichhorn–Hermann–Seiler, *The offended voter model*, EJP 31 (2026), paper 4 (arXiv:2502.18619).
- `david/2502.18619/gemini-formalization-plan.md` — the revised plan, including the split into reusable `EJP/Lib/**` and paper-specific `EJP/P25_EJP1465/**`.

Repo state: bare Lean 4.36.0 project. `EJP.lean` imports `EJP.Basic`; `EJP/Basic.lean` is just `def hello := "world"`; `lake-manifest.json` has no mathlib package yet. There is no existing formalization of the model.

Hard constraints:
- Conjectures 4.1 (`P(B_N) → 0`) and the intended Conjecture 4.2 (`P(A_N) → S(q/(2(1-q)))`) are OPEN. Never claim a proof; conjecture statements may appear only as explicitly marked `OPEN_CONJECTURE` axioms/sorry.
- The paper's printed eq. (3.1) has an exponent typo: `(j+1)^2` instead of `(2j+1)^2`. Keep the printed series `b` and the corrected `S` distinct; do not silently substitute one for the other.
- `EJP/Lib/**` must stay free of EHS-specific constants (`q`, `A_N/B_N/C_N`, `S`, `b`); paper modules only instantiate Lib lemmas. Lib never imports paper modules.
- No `sorry` or `axiom` in the modules built by `lake build EJP` for this step.

Scope the first step to the finite/combinatorial layer (T1) only:
1. Add mathlib to `lakefile.toml` pinned to `v4.36.0` and fetch cached oleans.
2. Implement the reusable `EJP/Lib/FinGraph/Cut.lean`: generic lemma that a walk from a vertex satisfying a predicate to one failing it crosses an edge whose endpoints disagree on that predicate.
3. Implement `EJP/P25_EJP1465/State.lean`: `State` struct with `ones : Finset (Fin N)` and `edges : Finset (Sym2 (Fin N))`, `toSimpleGraph`, `isDiscordant`, `discordantEdges`, `IsAbsorbed`, `zCount`, `zMin`, `balancedInit`, and the three update maps `adoptOne` / `adoptZero` / `deleteEdge`. The type-level separation of vertices and edges must make the paper's overloaded `Z \ {x,y}` notation impossible to conflate.
4. Implement `EJP/P25_EJP1465/Events.lean`: `EventA`/`EventB`/`EventC` exactly as in paper Definition 2.1, plus `absorbed_partition` and pairwise disjointness, as thin instantiations of the Lib cut lemma.
5. Add `EJP/P25_EJP1465/Smoke.lean` (unimported from `EJP.lean`) with `#check` commands and an exhaustive `#eval` sanity check of the partition for N = 1,2,3,4, enumerating all `2^N * 2^(N*(N-1)/2)` states.

Deliverables in your response:
- Exact file list and dependency order.
- For each declaration: Lean type/signature and a short proof strategy, naming the mathlib APIs you would use. Mark any API name you are not sure exists with `[CHECK]` so it can be verified locally with `#check`, and give a minimal fallback if it does not.
- Explicit acceptance criteria: `lake build EJP` succeeds with zero sorries in built modules; `#eval` results and expected counts for N=1..4; no Lib→paper imports; code compiles on toolchain v4.36.0.
- A clear "out of scope" list: PMF/dynamics layer, series `S`/`b`, spectral/clock asymptotics, Theorems 3.1/3.2/3.4, Proposition 3.3, and any proof of the open conjectures.
- Pitfalls to flag, with mitigations: `Sym2.lift`/`toFinset` API, `SimpleGraph.Walk` induction shape, `DecidableRel` instances, `Finset.exists_mem_notMem_of_card_lt_card`, `Finset.mem_powerset`, connectivity of the N=0 and N=1 graphs, and constructing `loopless` inside the `#eval` enumerator without a `sorry`.

Be concrete and concise. Prefer signatures and commands over prose. Do not attempt to prove the open conjectures or any asymptotic result.
