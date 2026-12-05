<!--
Source: Antigravity CLI (`agy --model gemini-4-neon-low --mode plan --print`), 2026-12-05.
Prompt: `agy-first-step-prompt.md` in this directory; it asked for a first-step
scope of the finite/combinatorial layer (T1) only, with no file edits (Antigravity run); the scope was subsequently implemented in the repo.
The #eval counts below were independently verified by exhaustive enumeration and used to
correct the expectations in `gemini-formalization-plan.md`.
-->

# Step 1 Scope: Finite / Combinatorial Layer (T1) — Offended Voter Model

**Target paper:** Eichhorn–Hermann–Seiler, *The offended voter model*, EJP 31 (2026), article 4 (arXiv:2502.18619).
**Toolchain:** `leanprover/lean4:v4.36.0` + `mathlib` pinned to `v4.36.0`.
**Constraint summary:** Zero `sorry` and zero `axiom` in all modules built by `lake build EJP`; strict `EJP/Lib/**` → no paper imports; open conjectures (4.1, intended 4.2) and series `S`/`b` are out of scope for this step.

---

## 1. File List and Dependency Order

```text
1. lakefile.toml                     (MODIFY: add mathlib @ v4.36.0)
2. EJP/Lib/FinGraph/Cut.lean         (NEW: imports mathlib only; no EHS vocabulary)
3. EJP/P25_EJP1465/State.lean        (NEW: imports mathlib only)
4. EJP/P25_EJP1465/Events.lean       (NEW: imports EJP.Lib.FinGraph.Cut, EJP.P25_EJP1465.State)
5. EJP.lean                          (MODIFY: import EJP.Basic, EJP.Lib.FinGraph.Cut,
                                              EJP.P25_EJP1465.State, EJP.P25_EJP1465.Events)
6. EJP/P25_EJP1465/Smoke.lean        (NEW: unimported from EJP.lean; imports EJP.P25_EJP1465.Events)
```

Bootstrap commands:
```bash
lake update mathlib
lake exe cache get
lake build EJP
```

---

## 2. Declarations, Signatures, Proof Strategies, and Mathlib APIs

### 2.1 `lakefile.toml`
Add mathlib dependency pinned to `v4.36.0`:
```toml
[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.36.0"
```

### 2.2 `EJP/Lib/FinGraph/Cut.lean`
Namespace: `EJP.Lib.FinGraph`. Imports: `Mathlib.Combinatorics.SimpleGraph.Walk` `[CHECK]` (fallback: `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected`, which transitively imports `Walk`).

- **`exists_adj_crossing_walk`**
  ```lean
  theorem exists_adj_crossing_walk {V : Type*} (G : SimpleGraph V) (p : V → Prop)
      {u v : V} (w : G.Walk u v) (hu : p u) (hv : ¬ p v) :
      ∃ x y : V, G.Adj x y ∧ p x ∧ ¬ p y
  ```
  - *Strategy:* `induction w with | nil => exact absurd hu hv | @cons x y z hxy w' ih => by_cases hy : p y; exact ih hy hv; exact ⟨x, y, hxy, hu, hy⟩`.
  - *APIs:* `SimpleGraph.Walk` (`nil`, `cons`). Uses classical `by_cases` (no `[DecidablePred p]` or `[Fintype V]` needed).
  - *Note:* Returning `∃ x y, G.Adj x y ∧ p x ∧ ¬ p y` avoids `Sym2.fst`/`Sym2.snd` (which do not exist on the unordered quotient `Sym2 V`).

- **`exists_adj_crossing_of_connected`**
  ```lean
  theorem exists_adj_crossing_of_connected {V : Type*} (G : SimpleGraph V) (p : V → Prop)
      (hconn : G.Connected) {u v : V} (hu : p u) (hv : ¬ p v) :
      ∃ x y : V, G.Adj x y ∧ p x ∧ ¬ p y
  ```
  - *Strategy:* Extract `⟨w⟩ := hconn.reachable u v` (`SimpleGraph.Connected.reachable` `[CHECK]`; fallback: `hconn.preconnected u v`), then apply `exists_adj_crossing_walk G p w hu hv`.

### 2.3 `EJP/P25_EJP1465/State.lean`
Namespace: `EJP.P25_EJP1465`. Imports: `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected`, `Mathlib.Data.Finset.Card`, `Mathlib.Data.Sym.Sym2`.

- **`State`**
  ```lean
  structure State (N : ℕ) where
    ones : Finset (Fin N)
    edges : Finset (Sym2 (Fin N))
    loopless : ∀ e ∈ edges, ¬ e.IsDiag
    deriving DecidableEq
  ```
  - *Type-level separation:* `ones : Finset (Fin N)` (vertices) vs. `edges : Finset (Sym2 (Fin N))` (undirected edges) makes the paper's overloaded `Z \ {x, y}` impossible to conflate.

- **`State.toSimpleGraph` & `DecidableRel` instance**
  ```lean
  def State.toSimpleGraph {N : ℕ} (s : State N) : SimpleGraph (Fin N) where
    Adj u v := s(u, v) ∈ s.edges
    symm u v h := by simpa [Sym2.eq_swap] using h
    loopless u h := s.loopless s(u, u) h (by simp [Sym2.isDiag_iff_proj_eq])

  instance {N : ℕ} (s : State N) : DecidableRel s.toSimpleGraph.Adj :=
    fun u v => inferInstanceAs (Decidable (s(u, v) ∈ s.edges))
  ```
  - *APIs:* `Sym2.eq_swap`, `Sym2.isDiag_iff_proj_eq` `[CHECK]` (fallback: `Sym2.mk_isDiag_iff` or `rfl`).

- **`State.isDiscordant`**
  ```lean
  def State.isDiscordant {N : ℕ} (s : State N) : Sym2 (Fin N) → Bool :=
    Sym2.lift ⟨fun u v => decide (u ∈ s.ones) != decide (v ∈ s.ones), by
      intro u v; exact Bool.bne_comm _ _⟩
  ```
  - *APIs:* `Sym2.lift`, `Bool.bne_comm` `[CHECK]` (fallback: `cases decide (u ∈ s.ones) <;> cases decide (v ∈ s.ones) <;> rfl`).
  - *Helper lemma:*
    ```lean
    lemma State.isDiscordant_mk {N : ℕ} (s : State N) (u v : Fin N) :
        s.isDiscordant s(u, v) = (decide (u ∈ s.ones) != decide (v ∈ s.ones)) := rfl
    ```

- **`State.discordantEdges`, `State.IsAbsorbed`, `State.zCount`, `State.zMin`**
  ```lean
  def State.discordantEdges {N : ℕ} (s : State N) : Finset (Sym2 (Fin N)) :=
    s.edges.filter (fun e => s.isDiscordant e)

  def State.IsAbsorbed {N : ℕ} (s : State N) : Prop :=
    s.discordantEdges = ∅

  instance {N : ℕ} (s : State N) : Decidable s.IsAbsorbed :=
    inferInstanceAs (Decidable (s.discordantEdges = ∅))

  def State.zCount {N : ℕ} (s : State N) : ℕ := s.ones.card
  def State.zMin {N : ℕ} (s : State N) : ℕ := min s.ones.card (N - s.ones.card)
  ```

- **`State.completeEdges` & `State.balancedInit`**
  ```lean
  def State.completeEdges (N : ℕ) : Finset (Sym2 (Fin N)) :=
    Finset.univ.filter (fun e => ¬ e.IsDiag)

  def State.balancedInit (N : ℕ) : State N where
    ones := Finset.univ.filter (fun i : Fin N => i.val < N / 2)
    edges := State.completeEdges N
    loopless e he := (Finset.mem_filter.mp he).2
  ```
  - *APIs:* `Finset.univ`, `Finset.filter`, `Finset.mem_filter`, `Sym2.IsDiag` (requires `DecidablePred Sym2.IsDiag` `[CHECK]`; fallback: `Classical.decPred` only if noncomputable, or `Sym2.lift ⟨(· == ·), ...⟩` to keep `completeEdges` computable for `#eval`).

- **Update maps (`adoptOne`, `adoptZero`, `deleteEdge`)**
  ```lean
  def State.adoptOne {N : ℕ} (s : State N) (e : Sym2 (Fin N)) : State N where
    ones := s.ones ∪ e.toFinset
    edges := s.edges
    loopless := s.loopless

  def State.adoptZero {N : ℕ} (s : State N) (e : Sym2 (Fin N)) : State N where
    ones := s.ones \ e.toFinset
    edges := s.edges
    loopless := s.loopless

  def State.deleteEdge {N : ℕ} (s : State N) (e : Sym2 (Fin N)) : State N where
    ones := s.ones
    edges := s.edges.erase e
    loopless e' he' := s.loopless e' (Finset.mem_of_mem_erase he')
  ```
  - *APIs:* `Sym2.toFinset` `[CHECK]` (fallback: `Sym2.lift ⟨fun u v => ({u, v} : Finset (Fin N)), fun u v => Finset.pair_comm u v⟩`), `Finset.mem_of_mem_erase`.

### 2.4 `EJP/P25_EJP1465/Events.lean`
Namespace: `EJP.P25_EJP1465`. Imports: `EJP.Lib.FinGraph.Cut`, `EJP.P25_EJP1465.State`.

- **Event definitions (Paper Definition 2.1)**
  ```lean
  def EventA {N : ℕ} (s : State N) : Prop := ¬ s.toSimpleGraph.Connected ∧ 0 < s.zMin
  def EventB {N : ℕ} (s : State N) : Prop := ¬ s.toSimpleGraph.Connected ∧ s.zMin = 0
  def EventC {N : ℕ} (s : State N) : Prop := s.toSimpleGraph.Connected ∧ s.zMin = 0
  ```

- **`not_connected_of_absorbed_of_zMin_pos`**
  ```lean
  theorem not_connected_of_absorbed_of_zMin_pos {N : ℕ} {s : State N}
      (habs : s.IsAbsorbed) (hpos : 0 < s.zMin) :
      ¬ s.toSimpleGraph.Connected
  ```
  - *Strategy:* From `hpos`, get `0 < s.ones.card` and `0 < N - s.ones.card`. Obtain `u ∈ s.ones` via `Finset.card_pos.mp` and `v ∉ s.ones` via `Finset.exists_mem_notMem_of_card_lt_card` `[CHECK]` (fallback: `Finset.card_lt_card` / `Finset.ssubset_univ_iff` + `Finset.exists_of_ssubset`). Apply `EJP.Lib.FinGraph.exists_adj_crossing_of_connected s.toSimpleGraph (· ∈ s.ones) hconn hu hv` to obtain `x, y` with `s(x, y) ∈ s.edges`, `x ∈ s.ones`, `y ∉ s.ones`. Then `s(x, y) ∈ s.discordantEdges`, contradicting `habs`.

- **`absorbed_partition`**
  ```lean
  theorem absorbed_partition {N : ℕ} {s : State N} (habs : s.IsAbsorbed) :
      EventA s ∨ EventB s ∨ EventC s
  ```
  - *Strategy:* `by_cases hz : s.zMin = 0`; if true, `by_cases hc : s.toSimpleGraph.Connected` gives `EventC` or `EventB`; if false, `Nat.pos_of_ne_zero hz` + `not_connected_of_absorbed_of_zMin_pos` gives `EventA`.

- **`events_pairwise_disjoint`**
  ```lean
  theorem events_pairwise_disjoint {N : ℕ} (s : State N) :
      ¬ (EventA s ∧ EventB s) ∧ ¬ (EventA s ∧ EventC s) ∧ ¬ (EventB s ∧ EventC s)
  ```
  - *Strategy:* Direct `rintro` + `omega` / `exact hnc hc`.

### 2.5 `EJP/P25_EJP1465/Smoke.lean` (Unimported)
Namespace: `EJP.P25_EJP1465.Smoke`. Imports: `EJP.P25_EJP1465.Events`.

- `#check @EJP.Lib.FinGraph.exists_adj_crossing_walk`
- `#check @EJP.P25_EJP1465.absorbed_partition`
- `#check @EJP.P25_EJP1465.events_pairwise_disjoint`
- `def isConnectedBool {N : ℕ} (s : State N) : Bool` — computable BFS on `Fin N` returning `false` for `N = 0` and `(bfs (N * N + 1) [0] [0]).length == N` for `N > 0`.
- `def checkPartitionExhaustive (N : ℕ) : Nat × Nat × Nat × Nat × Bool` — enumerates all `2^N * 2^(N*(N-1)/2)` states and returns `(absorbedCount, countA, countB, countC, allExactlyOne)`.
- `#eval checkPartitionExhaustive 1` through `#eval checkPartitionExhaustive 4`.

---

## 3. Acceptance Criteria

1. **Clean build on v4.36.0:** `lake build EJP` exits 0 with zero `sorry` and zero `axiom` in all built modules (`EJP.lean`, `EJP/Lib/FinGraph/Cut.lean`, `EJP/P25_EJP1465/State.lean`, `EJP/P25_EJP1465/Events.lean`).
2. **Layering invariant:** `EJP/Lib/**` contains zero imports from `EJP/P25_EJP1465/**` and zero EHS-specific identifiers.
3. **Exhaustive `#eval` verification:** `lake env lean EJP/P25_EJP1465/Smoke.lean` (or `lake exe smoke_P25_EJP1465`) exits 0 with zero `sorry` and prints:
   - `N = 1` (2 total states): `(2, 0, 0, 2, true)`
   - `N = 2` (8 total states): `(6, 2, 2, 2, true)`
   - `N = 3` (64 total states): `(28, 12, 8, 8, true)` *(corrected: the earlier `gemini-formalization-plan.md` listed 30/14; exhaustive enumeration confirms 28/12)*
   - `N = 4` (1024 total states): `(216, 88, 52, 76, true)`

---

## 4. Out of Scope (Deferred to Later Steps)

- **PMF / Markov chain dynamics:** `EJP/Lib/Probability/PMF.lean`, `EJP/P25_EJP1465/Dynamics.lean`, `EJP/Lib/RandomWalk/LazySSRW.lean`, `EJP/P25_EJP1465/Walk.lean`.
- **Analytic series `S` and `b`:** `EJP/Lib/Analysis/Alternating.lean`, `EJP/P25_EJP1465/Series.lean` (including the `S(1/2) > b(1/2)` typo refutation).
- **Spectral / clock asymptotics:** `EJP/Lib/Probability/Geometric.lean`, `EJP/Lib/RandomWalk/Spectral.lean`, `EJP/P25_EJP1465/Clock.lean`, `EJP/P25_EJP1465/Spectral.lean`.
- **Known asymptotic results:** `EJP/P25_EJP1465/PartialResults.lean` (Theorems 3.1, 3.2, 3.4; Proposition 3.3).
- **Open conjectures:** `EJP/P25_EJP1465/Conjectures.lean` and any proof attempt for Conjecture 4.1 or Conjecture 4.2.

---

## 5. Pitfalls and Mitigations

| Pitfall | Mitigation |
| --- | --- |
| **`Sym2.lift` / `toFinset` API (no `.fst`/`.snd`)** | `Sym2 V` is an unordered quotient with no `.fst`/`.snd`. State `exists_adj_crossing_walk` with `∃ x y, G.Adj x y ∧ p x ∧ ¬ p y` instead of `e.fst`/`e.snd`. If `Sym2.toFinset` is absent or noncomputable in `v4.36.0`, define `Sym2.lift ⟨fun u v => ({u, v} : Finset (Fin N)), fun u v => Finset.pair_comm u v⟩`. |
| **`SimpleGraph.Walk` induction shape** | `Walk.cons` binds `hxy : G.Adj x y` and `w' : G.Walk y z` (with `u` unified with `x`, `v` unified with `z`). Pattern-match `@cons x y z hxy w' ih` and ensure `hu : p x` is in scope (don't revert `hu` unless generalizing it). |
| **`DecidableRel` / `Decidable` instances** | Provide explicit `DecidableRel s.toSimpleGraph.Adj`, `Decidable s.IsAbsorbed`, and verify `DecidablePred Sym2.IsDiag` is computable so `completeEdges` and `discordantEdges` evaluate under `#eval`. |
| **`Finset.exists_mem_notMem_of_card_lt_card`** | Name may vary across mathlib versions (`not_mem` vs `notMem`). Verify with `#check`; fallback: `Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr ...)` using `s.ones.card < N`. |
| **`Finset.mem_powerset`** | Only needed if proving `edges ⊆ completeEdges N` from `powerset`. Avoid needing it in `Smoke.lean` (see below). |
| **Connectivity of `N = 0` and `N = 1`** | In mathlib, `SimpleGraph.Connected` is `Preconnected ∧ Nonempty V`. For `N = 0`, `Connected` is `False` and `zMin = 0` → `EventB`. For `N = 1`, `Connected` is `True` and `zMin = 0` → `EventC`. `isConnectedBool` in `Smoke.lean` explicitly handles `N = 0` (`false`) and `N = 1` (`[0].length == 1`, `true`). |
| **`loopless` in `#eval` without `sorry`** | Do **not** use `sorry` inside `checkPartitionExhaustive`. Either construct `edges' := edges.filter (fun e => ¬ e.IsDiag)` with `loopless e he := (Finset.mem_filter.mp he).2` (since `edges ⊆ completeEdges N`, filtering is a no-op), or map over `(State.completeEdges N).powerset.toList.attach` using `Finset.mem_powerset.mp (Finset.mem_toList.mp h)`. |
