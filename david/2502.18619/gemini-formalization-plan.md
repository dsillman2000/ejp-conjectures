<!--
Source: Google Gemini chat, model "Deeper analysis 4 Neon" (Gemini 4 Neon), 2026-12-05.
Prompt: attached cosci-lit-review-conjectures.md plus a request for a concrete, locally executable Lean 4 + mathlib formalization plan for the offended voter model conjectures.
Gemini's response is preserved below, revised on 2026-12-05 at the user's request to split
the module tree into reusable `EJP/Lib/**` and paper-specific `EJP/P25_EJP1465/**`.
`[CHECK]` markers are Gemini's and must be verified locally with `#check`.
-->

# Formalization Plan: The Offended Voter Model (EJP 31, 2026, Paper 4)

Formalization blueprint for Raphael Eichhorn, Felix Hermann, and Marco Seiler, *The offended voter model* (EJP **31**, 2026, article 4), incorporating the statement audit and literature status from `cosci-lit-review-conjectures.md`.

Conventions used in this document:

* `[CHECK]` marks a `mathlib` declaration name to verify locally with `#check` on toolchain `v4.36.0`.
* Open conjectures are isolated in `EJP/P25_EJP1465/Conjectures.lean` behind explicit `OPEN_CONJECTURE` markers so no unproved claim can leak into theorem dependencies.

---

## 0. Repo Bootstrap (Adding `mathlib` to a Bare `v4.36.0` Repo)

Before creating modules under `EJP/`, add `mathlib` to `lakefile.toml` (or `lakefile.lean`) pinned to `v4.36.0` and fetch prebuilt oleans.

```toml
# lakefile.toml
name = "ejp"
version = "0.1.0"
defaultTargets = ["EJP"]

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.36.0"

[[lean_lib]]
name = "EJP"

```

```bash
lake update mathlib
lake exe cache get
lake build EJP

```

---

## 1. Module Plan and Dependency Order

The library is split in two: `EJP/Lib/` holds reusable, paper-independent mathematics;
`EJP/P25_EJP1465/` holds everything tied to Eichhorn–Hermann–Seiler (state, events,
the pinned series, the conjectures). (The directory is named `P25_EJP1465` rather than
`25_EJP1465` because a Lean module component must be a valid identifier and cannot
begin with a digit; it refers to the same paper, arXiv:2502.18619 / EJP 25-EJP1465.)

```text
EJP/Lib/                                  REUSABLE (no EHS-specific constants)
├── FinGraph/
│   ├── Basic.lean                       finite SimpleGraph/Sym2 helpers, edge enumeration
│   └── Cut.lean                         generic "walk crosses a vertex subset" lemma
├── Probability/
│   ├── PMF.lean                         finite-state PMF kernels, iteration, absorption decay,
│   │                                    terminal PMF via monotone iSup
│   └── Geometric.lean                   geometric / negative-binomial tails, Chebyshev products
├── RandomWalk/
│   ├── LazySSRW.lean                    lazy simple symmetric walk on Fin (N+1), step law,
│   │                                    boundary hitting time T_N, finite-horizon paths
│   └── Spectral.lean                    killed-walk sine eigenbasis, P(T_N > N^2 x) limit
│                                         for a generic start sequence and generic time scale
└── Analysis/
    └── Alternating.lean                 alternating-tsum bounds, summability, tsum continuity

EJP/P25_EJP1465/                          PAPER-SPECIFIC (EHS 2026, paper 4)
├── State.lean                           ones/edges state, update maps, balanced init (T1)
├── Events.lean                          A_N / B_N / C_N + partition, via Lib.FinGraph.Cut (T1)
├── Dynamics.lean                        stepPMF, chainPMF, terminalPMF, probA/B/C (T1)
├── Walk.lean                            zCount projection + coupling to Lib.RandomWalk.LazySSRW (T1)
├── Series.lean                          S(x), b(x) (the typo), gap lemma, via Lib.Analysis.Alternating (T2)
├── Clock.lean                           Bernoulli tape, Lemma 6.4, probA_ge_tape_survival (T3)
├── Spectral.lean                        instantiate Lib.RandomWalk.Spectral at ⌊N/2⌋, N^2 x (T3)
├── PartialResults.lean                  Thm 3.1, Prop 3.3, Thm 3.4, literal Conj 4.2 false (T3)
├── Conjectures.lean                     Conjs 4.1 / 4.2 as explicit OPEN_CONJECTURE axioms (T3)
└── Smoke.lean                           exhaustive small-N #eval sanity checks (unimported)

EJP.lean                                  root: re-export both namespaces
```

Dependency rule: `EJP/Lib/**` never imports `EJP/P25_EJP1465/**`; paper modules import
only the `Lib` pieces they need. Namespaces mirror paths: `EJP.Lib.*` and
`EJP.P25_EJP1465.*`.

### Declarations by File

#### Reusable library (`EJP/Lib/`)

* **`EJP/Lib/FinGraph/Cut.lean`**
  * `lemma exists_edge_crossing_walk {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (p : V → Bool) {u v : V} (w : G.Walk u v) (hu : p u = true) (hv : p v = false) : ∃ e ∈ G.edgeSet, p e.fst ≠ p e.snd` (generic crossing lemma; the seed of the A/B/C partition proof).
  * `lemma connected_of_walk_between_all` and finite BFS computability helpers for `#eval`.
* **`EJP/Lib/Probability/PMF.lean`**
  * `noncomputable def iterateKernel (step : α → PMF α) : ℕ → α → PMF α`, `terminalPMF`.
  * `lemma finite_absorption_decay [Fintype α] (absorbed : α → Prop) [DecidablePred absorbed] (step : α → PMF α) (fixed : ∀ a, absorbed a → step a = PMF.pure a) (p0 : 0 < p0) (reach : ∀ a, ∀ m ≤ M, ...) : Tendsto (fun n => ∑' a, if absorbed a then 0 else iterateKernel step n a) atTop (nhds 0)` — one generic finite absorbing-chain lemma, proved once here.
* **`EJP/Lib/Probability/Geometric.lean`**
  * `def geometricPMF (p : ℝ)`, `def geometricProductPMF (M : ℕ) (p : ℝ)`; expectation/variance and Chebyshev tail bounds for `∑ i : Fin M, G_i`; no EHS constants.
* **`EJP/Lib/RandomWalk/LazySSRW.lean`**
  * `def step (N : ℕ) (q : ℝ) : Fin (N+1) → PMF (Fin (N+1))` with weights `q/2`, `q/2`, `1-q`; `def hittingTime`, `probHitGt`; killed-walk path enumeration.
* **`EJP/Lib/RandomWalk/Spectral.lean`**
  * `theorem spectral_limit (start : ℕ → ℕ) (hstart : (fun N => (start N : ℝ) / N) ⟶ 1/2) {x : ℝ} (hx : 0 < x) : Tendsto (fun N => probHitGt N (start N) ⌊N^2 x⌋) atTop (nhds (survival x))`, where `survival` is the generic killed-walk survival function proved by the sine eigenbasis. Paper-specific choices (`⌊N/2⌋`, `q/(2(1-q))`) are applied in `P25_EJP1465/Spectral.lean`.
* **`EJP/Lib/Analysis/Alternating.lean`**
  * `theorem alternating_tsum_le_even` / `alternating_odd_le_tsum` for nonnegative antitone sequences; summability and continuity-of-`tsum` helpers used by the paper's `S` and `b`.

#### Paper-specific (`EJP/P25_EJP1465/`)

The declarations below are the EHS-specific instances; wherever a generic lemma exists in `EJP/Lib/`, the paper module should contain only a thin wrapper/instantiation.

* **`EJP/P25_EJP1465/State.lean`**
* `structure State (N : ℕ)` — `ones : Finset (Fin N)`, `edges : Finset (Sym2 (Fin N))`, `loopless : ∀ e ∈ edges, ¬ e.IsDiag`.
* `def State.toSimpleGraph (s : State N) : SimpleGraph (Fin N)`
* `def State.isDiscordant (s : State N) (e : Sym2 (Fin N)) : Bool`
* `def State.discordantEdges (s : State N) : Finset (Sym2 (Fin N))`
* `def State.IsAbsorbed (s : State N) : Prop := s.discordantEdges = ∅`
* `def State.zCount (s : State N) : ℕ := s.ones.card`
* `def State.zMin (s : State N) : ℕ := min s.ones.card (N - s.ones.card)`
* `def State.completeInit (N : ℕ) (ones : Finset (Fin N)) : State N`
* `def State.balancedInit (N : ℕ) : State N` (complete graph, `ones = {i : Fin N | i.val < N / 2}`)
* `def EventA (s : State N) : Prop := ¬ s.toSimpleGraph.Connected ∧ 0 < s.zMin` (segregation $A_N$)
* `def EventB (s : State N) : Prop := ¬ s.toSimpleGraph.Connected ∧ s.zMin = 0` (disconnected consensus $B_N$)
* `def EventC (s : State N) : Prop := s.toSimpleGraph.Connected ∧ s.zMin = 0` (connected consensus $C_N$)


* **`EJP/P25_EJP1465/Events.lean`**
* `theorem not_connected_of_absorbed_of_zMin_pos {N : ℕ} {s : State N} (habs : s.IsAbsorbed) (hpos : 0 < s.zMin) : ¬ s.toSimpleGraph.Connected`
* `theorem absorbed_partition {N : ℕ} {s : State N} (habs : s.IsAbsorbed) : EventA s ∨ EventB s ∨ EventC s`
* `theorem events_pairwise_disjoint {N : ℕ} (s : State N) : ¬(EventA s ∧ EventB s) ∧ ¬(EventA s ∧ EventC s) ∧ ¬(EventB s ∧ EventC s)`


* **`EJP/P25_EJP1465/Dynamics.lean`**
* `def State.adoptOne (s : State N) (e : Sym2 (Fin N)) : State N`
* `def State.adoptZero (s : State N) (e : Sym2 (Fin N)) : State N`
* `def State.deleteEdge (s : State N) (e : Sym2 (Fin N)) : State N`
* `noncomputable def stepPMF (q : Set.Icc (0 : ℝ) 1) (s : State N) : PMF (State N)`
* `noncomputable def chainPMF (q : Set.Icc (0 : ℝ) 1) (s₀ : State N) : ℕ → PMF (State N)`
* `theorem stepPMF_of_absorbed ... : stepPMF q s = PMF.pure s`
* `theorem prob_not_absorbed_tendsto_zero (q : Set.Icc (0 : ℝ) 1) (s₀ : State N) : Filter.Tendsto (fun n => ∑' s, if s.IsAbsorbed then 0 else chainPMF q s₀ n s) Filter.atTop (nhds 0)`
* `noncomputable def terminalPMF (q : Set.Icc (0 : ℝ) 1) (s₀ : State N) : PMF (State N)`
* `def probA (N : ℕ) (q : Set.Icc (0 : ℝ) 1) : ℝ` (and `probB`, `probC`, `probEpsConsensus`)
* `theorem prob_partition (N : ℕ) (q : Set.Icc (0 : ℝ) 1) : probA N q + probB N q + probC N q = 1`


* **`EJP/P25_EJP1465/Walk.lean`**
* `theorem zCount_step_distribution ...` — conditioned on not being absorbed, `zCount` moves $+1$ with prob $q/2$, $-1$ with prob $q/2$, stays fixed with prob $1-q$.
* `theorem zCount_absorbed_at_boundary ...` — if `s.zCount = 0 ∨ s.zCount = N` then `s.IsAbsorbed`.
* `theorem zCount_lazy_ssrw_coupling ...` — finite-horizon marginal law of `zCount` up to absorption matches the lazy SSRW on `{0, ..., N}` killed at `0` and `N`.


* **`EJP/P25_EJP1465/Series.lean`**
* `noncomputable def S_term (x : ℝ) (j : ℕ) : ℝ := ((-1 : ℝ) ^ j / (2 * j + 1 : ℝ)) * Real.exp (-(Real.pi ^ 2 / 2) * ((2 * j + 1 : ℝ) ^ 2) * x)`
* `noncomputable def b_term (x : ℝ) (j : ℕ) : ℝ := ((-1 : ℝ) ^ j / (2 * j + 1 : ℝ)) * Real.exp (-(Real.pi ^ 2 / 2) * ((j + 1 : ℝ) ^ 2) * x)`
* `noncomputable def S (x : ℝ) : ℝ := (4 / Real.pi) * ∑' j : ℕ, S_term x j`
* `noncomputable def b (x : ℝ) : ℝ := (4 / Real.pi) * ∑' j : ℕ, b_term x j`
* `theorem summable_S_term {x : ℝ} (hx : 0 < x) : Summable (S_term x)`
* `theorem summable_b_term {x : ℝ} (hx : 0 < x) : Summable (b_term x)`
* `theorem alternating_tsum_le_even` / `alternating_odd_le_tsum` — re-exported from `EJP/Lib/Analysis/Alternating.lean`
* `theorem S_pos {x : ℝ} (hx : 0 < x) : 0 < S x`
* `theorem continuousOn_S : ContinuousOn S (Set.Ioi 0)`
* `theorem S_half_sub_b_half_ge : S (1 / 2) - b (1 / 2) ≥ (4 / Real.pi) * ((1 / 3 : ℝ) * Real.exp (-4 * (Real.pi ^ 2 / 4)) - (8 / 15 : ℝ) * Real.exp (-9 * (Real.pi ^ 2 / 4)))`
* `theorem S_half_gt_b_half : b (1 / 2) < S (1 / 2)`


* **`EJP/P25_EJP1465/Clock.lean`**
* `def edgeBudget (N : ℕ) : ℕ := Nat.choose N 2`
* `def TapeSpace : Type := ℕ → Bool × Bool` (event type + sign)
* `def updatesBeforeDeletions (M : ℕ) (ω : TapeSpace) : ℕ∞` ($K_N$ for $M = \binom{N}{2}$)
* `theorem lemma_6_4` — for fixed $q \in (0,1)$ and $r > 1$, $\mathbb{P}(K_N \le \lceil r q N^2 / (2(1-q)) \rceil) \to 1$; instantiates `EJP/Lib/Probability/Geometric.lean`.
* `theorem probA_ge_tape_survival` — $\mathbb{P}(A_N) \ge \mathbb{P}(T_N > K_N)$.


* **`EJP/P25_EJP1465/Spectral.lean`**
* `def hittingTime (N : ℕ) (start : ℕ) (signs : ℕ → Bool) : ℕ∞` ($T_N$)
* `theorem killed_walk_spectral_limit {x : ℝ} (hx : 0 < x) : Filter.Tendsto (fun N => probHitGt N (N / 2) (Nat.floor ((N : ℝ)^2 * x))) Filter.atTop (nhds (S x))` — instantiation of `EJP/Lib/RandomWalk/Spectral.lean`'s generic `spectral_limit`.


* **`EJP/P25_EJP1465/PartialResults.lean`**
* `theorem theorem_3_1` — $\liminf_N \mathbb{P}(A_N) \ge S(q / (2(1-q)))$ and minority-fraction version with $\frac{1}{4(c - c')^2}$.
* `theorem literal_conj_4_2_false` — $\neg \text{Tendsto } (\text{fun } N \Rightarrow \text{probA } N \; (1/2)) \text{ atTop } (\text{nhds } (b (1/2)))$.
* `theorem prop_3_3` ($\varepsilon$-consensus lower bound; stub/T3b).
* `theorem theorem_3_4` ($1 - q_N = O(N^{-\delta})$ connected consensus; stub/T3b).


* **`EJP/P25_EJP1465/Conjectures.lean`**

```lean
import EJP.P25_EJP1465.Dynamics
import EJP.P25_EJP1465.Series

namespace EJP.P25_EJP1465

/-!
## Open Conjectures from Eichhorn–Hermann–Seiler (EJP 31, 2026, paper 4)

DO NOT import this file into any theorem intended to be unconditional.
Status (per `cosci-lit-review-conjectures.md`, cutoff 2026-12-04):
- Conjecture 4.1: open (provisional; TUM June 2026 MSc thesis unchecked).
- Conjecture 4.2 (intended, with `S`): open (provisional; same caveat).
- Conjecture 4.2 (literal, with `b`): FALSE at `q = 1/2` (see `literal_conj_4_2_false`).
-/

/-- OPEN_CONJECTURE (EHS Conjecture 4.1, p. 8):
For fixed `q ∈ (0, 1)`, complete initial graph, and balanced initial opinions `⌊N/2⌋`,
the probability of disconnected consensus `B_N` vanishes as `N → ∞`. -/
axiom conjecture_4_1 (q : Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun N => probB N ⟨q.1, q.2.1.le, q.2.2.le⟩) Filter.atTop (nhds 0)

/-- OPEN_CONJECTURE (EHS Conjecture 4.2, p. 9 — INTENDED corrected survival function `S`):
For fixed `q ∈ (0, 1)`, complete initial graph, and balanced initial opinions `⌊N/2⌋`,
the segregation probability `P(A_N)` converges to `S(q / (2 * (1 - q)))`.
Note: the published eq. (3.1) / Conj 4.2 print `(j+1)^2` (`b`) instead of `(2j+1)^2` (`S`). -/
axiom conjecture_4_2_intended (q : Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun N => probA N ⟨q.1, q.2.1.le, q.2.2.le⟩)
      Filter.atTop (nhds (S (q.1 / (2 * (1 - q.1)))))

end EJP.P25_EJP1465

```

---

## 2. Proof Strategies, Mathlib APIs, and Gaps

**Placement rule.** Each generic statement is proved once under `EJP/Lib/` with no
reference to EHS constants; paper modules contain only thin instantiations. Concretely:
the walk-crossing lemma → `Lib/FinGraph/Cut.lean`; finite absorbing-chain decay →
`Lib/Probability/PMF.lean`; geometric/negative-binomial tails →
`Lib/Probability/Geometric.lean`; lazy SSRW step law and hitting time →
`Lib/RandomWalk/LazySSRW.lean`; the sine-eigenbasis spectral limit →
`Lib/RandomWalk/Spectral.lean`; alternating-tsum bounds → `Lib/Analysis/Alternating.lean`.
The bullets below name the paper-side wrapper, with the supporting Lib module in brackets.

### T1 — Finite / Combinatorial Layer

* **`not_connected_of_absorbed_of_zMin_pos`** (`EJP/P25_EJP1465/Events.lean`)
* *Strategy:* From `0 < s.zMin`, obtain `u ∈ s.ones` and `v ∉ s.ones` (`Finset.card_pos`, `Finset.Nonempty`). If `s.toSimpleGraph.Connected`, extract `w : s.toSimpleGraph.Walk u v` via `SimpleGraph.Connected.reachable` and `Nonempty.some`. Induct on `w`: at the first step where membership in `s.ones` flips, the edge `s(x, y)` lies in `s.edges` and satisfies `s.isDiscordant s(x, y) = true`, contradicting `habs`.
* *Mathlib APIs:* `SimpleGraph.Connected`, `SimpleGraph.Walk`, `SimpleGraph.Reachable`, `Sym2.mk`.


* **`absorbed_partition` & `events_pairwise_disjoint**` (`EJP/P25_EJP1465/Events.lean`)
* *Strategy:* Case split on `s.toSimpleGraph.Connected` and `s.zMin = 0`. The sole impossible case `(Connected, 0 < zMin)` is eliminated by `not_connected_of_absorbed_of_zMin_pos`.


* **`stepPMF` & `chainPMF**` (`EJP/P25_EJP1465/Dynamics.lean`)
* *Strategy:* Construct `stepPMF` using `PMF.pure` (when absorbed), `PMF.uniformOfFinset` (`[CHECK]`), and `PMF.bind` with a 3-point `PMF` over `{adoptOne, adoptZero, deleteEdge}`. Define `chainPMF q s₀` by recursion on `n` via `PMF.bind`.
* *Mathlib APIs:* `PMF`, `PMF.pure`, `PMF.bind`, `PMF.uniformOfFinset` `[CHECK]`, `ENNReal.ofReal`.
* *Note:* For finite `State N`, `PMF (State N)` is simpler than `ProbabilityTheory.Kernel` for T1; you can lift `PMF.toMeasure` when entering T3.


* **`prob_not_absorbed_tendsto_zero` & `terminalPMF**` (`EJP/P25_EJP1465/Dynamics.lean`)
* *Strategy:* Show a uniform positive lower bound `p₀ > 0` (depending on `N, q`) on reaching an absorbed state within `M = max N (Nat.choose N 2)` steps from any state `s`:
* If `q < 1`, repeatedly pick any discordant edge and delete it (`≤ Nat.choose N 2` steps, each with prob `≥ (1 - q) / Nat.choose N 2`).
* If `q = 1`, repeatedly pick any discordant edge and apply `adoptOne` (`≤ N` steps, strictly increasing `ones.card`, each with prob `≥ 1 / (2 * Nat.choose N 2)`).
Then `P(not absorbed at k * M) ≤ (1 - p₀)^k → 0` by `tendsto_pow_atTop_nhds_zero_of_lt_one`. Since absorbed states are fixed points, the sequence `chainPMF q s₀ n s` is monotone increasing for every absorbed `s`, so its `iSup` defines `terminalPMF` and sums to `1`.


* *Mathlib gap:* Mathlib has no canned "finite absorbing Markov chain hits absorption a.s." theorem. The 30-line geometric-decay proof above is self-contained and avoids importing heavy Markov-chain machinery.


* **`zCount_step_distribution` & `zCount_lazy_ssrw_coupling**` (`EJP/P25_EJP1465/Walk.lean`)
* *Strategy:* For any discordant edge `e`, `(s.adoptOne e).zCount = s.zCount + 1`, `(s.adoptZero e).zCount = s.zCount - 1`, and `(s.deleteEdge e).zCount = s.zCount`. Since this holds uniformly for every `e ∈ s.discordantEdges`, summing over `PMF.uniformOfFinset` cancels the choice of `e`.



### T2 — Analytic Series Layer (`EJP/P25_EJP1465/Series.lean`)

* **`summable_S_term` & `summable_b_term**`
* *Strategy:* Bound `‖S_term x j‖ ≤ (Real.exp (-(Real.pi^2 / 2) * x)) ^ (j + 1)` using `(2 * j + 1)^2 ≥ j + 1` and `1 / (2 * j + 1) ≤ 1`. Apply `Summable.of_norm_bounded` (`[CHECK]`) against `summable_geometric_of_lt_one`. Identical for `b_term` using `(j + 1)^2 ≥ j + 1`.
* *Mathlib APIs:* `Summable.of_norm_bounded` `[CHECK]`, `summable_geometric_of_lt_one`, `Real.exp_lt_one_iff`, `Real.exp_nat_mul`.


* **`alternating_tsum_le_even` / `alternating_odd_le_tsum**`
* *Strategy:* For `a : ℕ → ℝ` with `Antitone a`, `∀ j, 0 ≤ a j`, and `Summable a`:

$$\sum_{j=0}^{2k+1} (-1)^j a_j \;\le\; \sum_{j=0}^\infty (-1)^j a_j \;\le\; \sum_{j=0}^{2k} (-1)^j a_j.$$



Split off the first `2k+1` (or `2k+2`) terms via `Summable.sum_add_tsum_nat_add` (`[CHECK]`), then pair adjacent tail terms via `tsum_even_add_odd` (`[CHECK]`) so each pair `a (2m) - a (2m+1) ≥ 0` (or `-(a (2m+1) - a (2m+2)) ≤ 0`).
* *Mathlib APIs:* `Summable.sum_add_tsum_nat_add` `[CHECK]`, `tsum_even_add_odd` `[CHECK]`, `tsum_nonneg`. (Self-contained 20-line proof; no need to rely on Leibniz-test internals.)


* **`S_pos`**
* *Strategy:* Apply `alternating_odd_le_tsum` at `k = 0`:

$$S(x) \ge \frac{4}{\pi}\left(e^{-(\pi^2/2) x} - \frac{1}{3} e^{-9(\pi^2/2) x}\right) > 0,$$


since $9(\pi^2/2)x > (\pi^2/2)x$ implies $e^{-9(\pi^2/2)x} < e^{-(\pi^2/2)x}$.


* **`continuousOn_S`**
* *Strategy:* On every closed ray `[δ, ∞)` (`δ > 0`), `‖S_term x j‖ ≤ exp(-(π^2/2) (2j+1)^2 δ)`, which is summable. Apply `continuousOn_tsum` (`[CHECK]`) and conclude on `Ioi 0` via `isOpen_Ioi`.


* **Monotonicity (`AntitoneOn S (Set.Ioi 0)`) — Honest Flag**
* *Trap:* Termwise differentiation fails as an alternating-series argument for small `x > 0` because $(2j+1) e^{-(\pi^2/2)(2j+1)^2 x}$ is **not** antitone in $j$ when $x$ is small.
* *Options:* (a) Derive `AntitoneOn S (Set.Ioi 0)` *for free* in T3 from `killed_walk_spectral_limit` (since $x \mapsto \mathbb{P}(T_N > N^2 x)$ is antitone and pointwise limits preserve `AntitoneOn`), or (b) prove it analytically via Jacobi theta / Poisson summation (`Real.tsum_exp_neg_mul_int_sq` `[CHECK]` in `Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable`). Option (a) is far shorter.


* **`S_half_sub_b_half_ge` & `S_half_gt_b_half**` (Appendix A of `cosci-lit-review-conjectures.md`)


* *Strategy:* Set `a = Real.pi^2 / 4`.
* `S (1/2) ≥ (4/π) * (exp (-a) - (1/3) * exp (-9*a))` via `alternating_odd_le_tsum` (`k = 0`).
* `b (1/2) ≤ (4/π) * (exp (-a) - (1/3) * exp (-4*a) + (1/5) * exp (-9*a))` via `alternating_tsum_le_even` (`k = 1`).
* Subtracting gives `S (1/2) - b (1/2) ≥ (4/π) * exp (-4*a) * (1/3 - (8/15) * exp (-5*a))`.
* Positivity without numerical tactics: `Real.pi_gt_three` gives `a > 9/4`, so `5*a > 1`, so `exp (-5*a) < exp (-1) < 1/2` (from `Real.exp_one_gt_d9`), hence `(8/15) * exp (-5*a) < 4/15 < 1/3`.





### T3 — Asymptotics Layer

* **`lemma_6_4`** (`EJP/P25_EJP1465/Clock.lean`)
* *Strategy:* Represent $K_N = \sum_{i=1}^{M_N} G_i$ where $M_N = \binom{N}{2}$ and $G_i$ are i.i.d. geometric($1-q$) counts of updates between consecutive deletions, with $\mathbb{E}[G_i] = \frac{q}{1-q}$ and $\operatorname{Var}(G_i) = \frac{q}{(1-q)^2}$. Apply Chebyshev's inequality (`ProbabilityTheory.meas_ge_le_variance_div_sq` `[CHECK]`) + `ProbabilityTheory.IndepFun.variance_sum` (`[CHECK]`):



$$\mathbb{P}\!\left(K_N > r \frac{q}{2(1-q)} N^2\right) \le \frac{M_N \cdot \frac{q}{(1-q)^2}}{\left((r-1)\frac{q}{2(1-q)} N^2 + \frac{q}{2(1-q)} N\right)^2} = O(N^{-2}) \to 0.$$


* *Mathlib gap:* `MeasureTheory.Measure.infinitePi` (`[CHECK]`) exists in recent mathlib for product measures on `ℕ → α`, but defining `G_i` as stopping-time increments on the infinite tape and proving their i.i.d. geometric law requires ~150 lines of boilerplate. Alternatively, work on the finite product space `(Fin (M_N)) → ℕ` equipped with the product geometric PMF, then couple to the event tape.


* **`killed_walk_spectral_limit`** (`EJP/P25_EJP1465/Spectral.lean`)
* *Mathlib gap:* Mathlib lacks Donsker's invariance principle and Brownian motion with Dirichlet boundary conditions.
* *Provable alternative (no Brownian motion needed):* For the discrete killed SSRW on $\{1, \dots, N-1\}$, the transition matrix $P_N$ has exact orthonormal eigenvectors $v_k(i) = \sqrt{2/N}\sin(k\pi i/N)$ and eigenvalues $\lambda_k = \cos(k\pi/N)$ ($k = 1, \dots, N-1$). Thus $\mathbb{P}_{i}(T_N > m)$ is an **exact finite trigonometric sum**, and as $N \to \infty$ with $m = \lfloor N^2 x \rfloor$ and $i = \lfloor N/2 \rfloor$, $\cos(k\pi/N)^{N^2 x} \to \exp(-k^2 \pi^2 x / 2)$ with odd-mode cancellation, yielding $S(x)$ via dominated convergence (`tendsto_tsum_of_dominated_convergence` `[CHECK]`). This is entirely elementary linear algebra + real analysis, though ~300–500 lines. Keep the generic theorem in `EJP/Lib/RandomWalk/Spectral.lean` (initially as a single `sorry`/bridge axiom if you want T3's downstream results checked first); `EJP/P25_EJP1465/Spectral.lean` should contain only the instantiation at `⌊N/2⌋` and `⌊N²x⌋`.


* **`theorem_3_1` & `literal_conj_4_2_false**` (`EJP/P25_EJP1465/PartialResults.lean`)
* *Strategy:* Given `probA_ge_tape_survival`, `lemma_6_4`, `killed_walk_spectral_limit`, and `continuousOn_S`: for any $r > 1$,

$$\mathbb{P}(A_N) \ge \mathbb{P}(T_N > K_N) \ge \mathbb{P}\!\left(T_N > r \tfrac{q}{2(1-q)} N^2\right) - \mathbb{P}\!\left(K_N > r \tfrac{q}{2(1-q)} N^2\right).$$



Take $\liminf_N$ to get $\liminf_N \mathbb{P}(A_N) \ge S(r \frac{q}{2(1-q)})$, then let $r \downarrow 1$ using `continuousOn_S`. Combining with `S_half_gt_b_half` immediately proves `literal_conj_4_2_false`.



---

## 3. Honest Tier Split

| Tier | Scope (reusable → paper-specific) | Proof Status | Notes |
| --- | --- | --- | --- |
| **Lib (reusable, all tiers)** | `Lib/FinGraph/*`, `Lib/Probability/*`, `Lib/RandomWalk/*`, `Lib/Analysis/Alternating.lean` | **100% provable, zero axioms, no EHS constants** | Generic crossing lemma, finite absorbing-PMF decay, geometric tails, lazy SSRW and killed-walk spectral limit, alternating-tsum bounds. Never imports `P25_EJP1465/*`. |
| **T1 (Finite & Combinatorial)** | `P25_EJP1465/State.lean`, `Events.lean`, `Dynamics.lean`, `Walk.lean` (on top of `Lib/FinGraph/Cut`, `Lib/Probability/PMF`, `Lib/RandomWalk/LazySSRW`) | **100% provable, zero axioms** | Complete proofs of state space, `stepPMF`, `absorbed_partition`, a.s. absorption, `prob_partition`, and `zCount` lazy-SSRW coupling as instantiations of Lib lemmas. |
| **T2 (Analytic Series)** | `P25_EJP1465/Series.lean` (on top of `Lib/Analysis/Alternating.lean`) | **100% provable, zero axioms** | `S`, `b` as `tsum`, summability, `S_pos`, `continuousOn_S`, `S_half_gt_b_half` (the EHS typo check). Defer `AntitoneOn S` to T3 (free from `spectral_limit`) unless Jacobi theta is imported. |
| **T3a (Provable Asymptotics)** | `Lib/Probability/Geometric.lean`, `Lib/RandomWalk/Spectral.lean` + `P25_EJP1465/Clock.lean`, `Spectral.lean`, `PartialResults.lean` (`theorem_3_1`, `literal_conj_4_2_false`) | **Provable in mathlib; `Lib/RandomWalk/Spectral.lean` is the heaviest piece** | `lemma_6_4`, `probA_ge_tape_survival`, `theorem_3_1` reduction, and `literal_conj_4_2_false` are straightforward wrappers/instantiations. `spectral_limit` is provable via discrete sine eigenbasis (no Donsker needed), or can sit as a temporary bridge axiom while T3a is assembled. |
| **T3b (Harder Known Results)** | `P25_EJP1465/PartialResults.lean` (`prop_3_3`, `theorem_3_4`) | **Substantial engineering / optional stubs** | `prop_3_3` requires tracking discordant-edge counts before $\varepsilon$-consensus; `theorem_3_4` ($1 - q_N = O(N^{-\delta})$) needs dense-graph cut/degree concentration. |
| **T3c (Open Conjectures)** | `P25_EJP1465/Conjectures.lean` (`conjecture_4_1`, `conjecture_4_2_intended`) | **Open — must remain `axiom**` | Do not attempt proofs. Literature verdict is provisionally open.

 |

---

## 4. Concrete First PR (Smallest Useful Increment)

**Goal:** Bootstrap `mathlib`, prove the reusable walk-crossing lemma in
`EJP/Lib/FinGraph/Cut.lean`, implement `EJP/P25_EJP1465/State.lean` and
`EJP/P25_EJP1465/Events.lean` as thin paper-specific layers with zero `sorry`s, and run an
exhaustive `#eval` check of the partition lemma for $N = 1, 2, 3, 4$ (up to
$2^4 \cdot 2^6 = 1024$ states).

### Files Modified / Added

* Modify `lakefile.toml` (add `mathlib` at `v4.36.0`).
* Add `EJP/Lib/FinGraph/Cut.lean` (generic; no EHS constants).
* Add `EJP/P25_EJP1465/State.lean`.
* Add `EJP/P25_EJP1465/Events.lean`.
* Add `EJP/P25_EJP1465/Smoke.lean` (unimported scratch check with `#check` and `#eval`).
* Update `EJP.lean` to import `EJP.Lib.FinGraph.Cut`, `EJP.P25_EJP1465.State`, and `EJP.P25_EJP1465.Events`.

### `EJP/Lib/FinGraph/Cut.lean`

```lean
import Mathlib.Combinatorics.SimpleGraph.Walk
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace EJP.Lib.FinGraph

/-- Generic cut lemma: any walk from a vertex satisfying `p` to one failing `p`
crosses an edge whose endpoints disagree on `p`. No EHS-specific vocabulary. -/
theorem exists_edge_crossing_walk {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Bool)
    {u v : V} (w : G.Walk u v) (hu : p u = true) (hv : p v = false) :
    ∃ e ∈ G.edgeSet, p e.fst ≠ p e.snd := by
  induction w with
  | nil => exact absurd hu hv
  | @cons x y z hxy w' ih =>
    by_cases hy : p y = true
    · exact ih hy hv
    · refine ⟨s(x, y), G.mem_edgeSet.mpr hxy, ?_⟩
      simp [hu, hy]

end EJP.Lib.FinGraph
```

The paper-side `exists_discordant_of_walk` in `Events.lean` is then a one-line
specialization of this theorem to `p := s.isDiscordant`; the expanded body shown below
is kept only so the first PR can be checked without depending on the exact `Sym2` API.

### `EJP/P25_EJP1465/State.lean`

```lean
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2

namespace EJP.P25_EJP1465

/-- State of the offended voter model on `Λ_N = Fin N`.
Separating `ones` (vertices with opinion 1) from `edges` (present undirected edges)
avoids the paper's overloaded `Z \ {x, y}` notation. -/
structure State (N : ℕ) where
  ones : Finset (Fin N)
  edges : Finset (Sym2 (Fin N))
  loopless : ∀ e ∈ edges, ¬ e.IsDiag
  deriving DecidableEq

namespace State

variable {N : ℕ}

/-- Present graph as a Mathlib `SimpleGraph`. -/
def toSimpleGraph (s : State N) : SimpleGraph (Fin N) where
  Adj u v := s(u, v) ∈ s.edges
  symm u v h := by simpa [Sym2.eq_swap] using h
  loopless u h := s.loopless s(u, u) h rfl

instance (s : State N) : DecidableRel s.toSimpleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (s(u, v) ∈ s.edges))

/-- An edge `{u, v}` is discordant iff its endpoints have opposite opinions. -/
def isDiscordant (s : State N) : Sym2 (Fin N) → Bool :=
  Sym2.lift ⟨fun u v => (u ∈ s.ones) != (v ∈ s.ones), by
    intro u v; simp [Bool.bne_comm]⟩

/-- Set of present discordant edges. -/
def discordantEdges (s : State N) : Finset (Sym2 (Fin N)) :=
  s.edges.filter (fun e => s.isDiscordant e)

/-- Absorbed iff no discordant edges remain. -/
def IsAbsorbed (s : State N) : Prop :=
  s.discordantEdges = ∅

instance (s : State N) : Decidable s.IsAbsorbed :=
  inferInstanceAs (Decidable (s.discordantEdges = ∅))

/-- Number of opinion-1 vertices `Z_n`. -/
def zCount (s : State N) : ℕ := s.ones.card

/-- Minority opinion count `Z^{min}_n = min(Z_n, N - Z_n)`. -/
def zMin (s : State N) : ℕ := min s.ones.card (N - s.ones.card)

/-- All non-diagonal edges on `Fin N`. -/
def completeEdges (N : ℕ) : Finset (Sym2 (Fin N)) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

/-- Complete initial graph with balanced start `⌊N / 2⌋` opinion-1 vertices. -/
def balancedInit (N : ℕ) : State N where
  ones := Finset.univ.filter (fun i : Fin N => i.val < N / 2)
  edges := completeEdges N
  loopless e he := (Finset.mem_filter.mp he).2

/-- Update: both endpoints of `e` adopt opinion 1 (edge `e` remains). -/
def adoptOne (s : State N) (e : Sym2 (Fin N)) : State N where
  ones := s.ones ∪ e.toFinset
  edges := s.edges
  loopless := s.loopless

/-- Update: both endpoints of `e` adopt opinion 0 (edge `e` remains). -/
def adoptZero (s : State N) (e : Sym2 (Fin N)) : State N where
  ones := s.ones \ e.toFinset
  edges := s.edges
  loopless := s.loopless

/-- Update: delete only the edge element `e` (opinions unchanged). -/
def deleteEdge (s : State N) (e : Sym2 (Fin N)) : State N where
  ones := s.ones
  edges := s.edges.erase e
  loopless e' he' := s.loopless e' (Finset.mem_of_mem_erase he')

end State

/-- Def 2.1: Final-state classes `A_N` (segregation), `B_N` (disconnected consensus),
`C_N` (connected consensus). -/
def EventA {N : ℕ} (s : State N) : Prop :=
  ¬ s.toSimpleGraph.Connected ∧ 0 < s.zMin

def EventB {N : ℕ} (s : State N) : Prop :=
  ¬ s.toSimpleGraph.Connected ∧ s.zMin = 0

def EventC {N : ℕ} (s : State N) : Prop :=
  s.toSimpleGraph.Connected ∧ s.zMin = 0

end EJP.P25_EJP1465

```

### `EJP/P25_EJP1465/Events.lean`

```lean
import EJP.P25_EJP1465.State
import EJP.Lib.FinGraph.Cut

namespace EJP.P25_EJP1465

/-- Along any walk whose endpoints have different opinions, there is a discordant edge. -/
lemma exists_discordant_of_walk {N : ℕ} {s : State N} {u v : Fin N}
    (w : s.toSimpleGraph.Walk u v) (hu : u ∈ s.ones) (hv : v ∉ s.ones) :
    ∃ e ∈ s.discordantEdges, True := by
  induction w with
  | nil => exact absurd hu hv
  | @cons x y z hxy w' ih =>
    by_cases hy : y ∈ s.ones
    · exact ih hy hv
    · refine ⟨s(x, y), ?_, trivial⟩
      rw [State.discordantEdges, Finset.mem_filter]
      refine ⟨hxy, ?_⟩
      simp [State.isDiscordant, hu, hy]

/-- An absorbed state with both opinions present cannot be connected. -/
theorem not_connected_of_absorbed_of_zMin_pos {N : ℕ} {s : State N}
    (habs : s.IsAbsorbed) (hpos : 0 < s.zMin) :
    ¬ s.toSimpleGraph.Connected := by
  intro hconn
  have h1 : 0 < s.ones.card := lt_of_lt_of_le hpos (Nat.min_le_left _ _)
  have h2 : 0 < N - s.ones.card := lt_of_lt_of_le hpos (Nat.min_le_right _ _)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp h1
  have hlt : s.ones.card < (Finset.univ : Finset (Fin N)).card := by
    simpa [Fintype.card_fin] using Nat.lt_of_sub_pos h2
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨w⟩ := hconn.reachable u v
  obtain ⟨e, he, _⟩ := exists_discordant_of_walk w hu hv
  rw [State.IsAbsorbed] at habs
  simp [habs] at he

/-- Exhaustiveness: every absorbed state lies in `A_N`, `B_N`, or `C_N`. -/
theorem absorbed_partition {N : ℕ} {s : State N} (habs : s.IsAbsorbed) :
    EventA s ∨ EventB s ∨ EventC s := by
  by_cases hz : s.zMin = 0
  · by_cases hc : s.toSimpleGraph.Connected
    · exact Or.inr (Or.inr ⟨hc, hz⟩)
    · exact Or.inr (Or.inl ⟨hc, hz⟩)
  · have hpos : 0 < s.zMin := Nat.pos_of_ne_zero hz
    exact Or.inl ⟨not_connected_of_absorbed_of_zMin_pos habs hpos, hpos⟩

/-- Pairwise disjointness of `A_N`, `B_N`, `C_N`. -/
theorem events_pairwise_disjoint {N : ℕ} (s : State N) :
    ¬ (EventA s ∧ EventB s) ∧ ¬ (EventA s ∧ EventC s) ∧ ¬ (EventB s ∧ EventC s) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨_, hpos⟩, ⟨_, hzero⟩⟩; omega
  · rintro ⟨⟨hnc, _⟩, ⟨hc, _⟩⟩; exact hnc hc
  · rintro ⟨⟨hnc, _⟩, ⟨hc, _⟩⟩; exact hnc hc

end EJP.P25_EJP1465

```

### `EJP/P25_EJP1465/Smoke.lean` (Exhaustive Small-$N$ `#eval` + `#check`)

```lean
import EJP.P25_EJP1465.Events

namespace EJP.P25_EJP1465.Smoke

#check @EJP.P25_EJP1465.absorbed_partition
#check @EJP.P25_EJP1465.events_pairwise_disjoint

/-- Computable BFS connectivity check on `Fin N` for `#eval` sanity testing. -/
def isConnectedBool {N : ℕ} (s : State N) : Bool :=
  if h : N = 0 then false
  else
    let adj (u : Fin N) : List (Fin N) :=
      (List.finRange N).filter (fun v => s(u, v) ∈ s.edges)
    let rec bfs (fuel : ℕ) (visited : List (Fin N)) (queue : List (Fin N)) : List (Fin N) :=
      match fuel, queue with
      | 0, _ => visited
      | _, [] => visited
      | fuel + 1, u :: rest =>
        let next := (adj u).filter (fun v => !visited.contains v)
        bfs fuel (next ++ visited) (rest ++ next)
    let start : Fin N := ⟨0, Nat.pos_of_ne_zero h⟩
    (bfs (N * N + 1) [start] [start]).length == N

/-- Exhaustively enumerate all `2^N * 2^(N*(N-1)/2)` states for small `N`
and verify that every absorbed state falls into exactly one of `A_N, B_N, C_N`. -/
def checkPartitionExhaustive (N : ℕ) : Nat × Nat × Nat × Nat × Bool :=
  let allOnes := (Finset.univ : Finset (Fin N)).powerset.toList
  let allEdges := (State.completeEdges N).powerset.toList
  let init := (0, 0, 0, 0, true) -- (absorbedCount, A, B, C, allValid)
  allOnes.foldl (fun acc ones =>
    allEdges.foldl (fun (tot, cA, cB, cC, ok) edges =>
      let s : State N := {
        ones := ones
        edges := edges
        loopless := fun e he => (Finset.mem_filter.mp (Finset.mem_powerset.mp (by sorry) he)).2
      }
      if s.discordantEdges.isEmpty then
        let conn := isConnectedBool s
        let pos := decide (0 < s.zMin)
        let inA := !conn && pos
        let inB := !conn && !pos
        let inC := conn && !pos
        let hits := (if inA then 1 else 0) + (if inB then 1 else 0) + (if inC then 1 else 0)
        (tot + 1, cA + if inA then 1 else 0, cB + if inB then 1 else 0,
         cC + if inC then 1 else 0, ok && (hits == 1))
      else (tot, cA, cB, cC, ok)
    ) acc
  ) init

-- Note: replace the `by sorry` above with `Finset.mem_toList.mp` on `List.attach`
-- (or construct `loopless` via `edges.filter (fun e => !e.IsDiag)`) for pure `#eval`.
#eval checkPartitionExhaustive 1  -- expect (2, 0, 0, 2, true)
#eval checkPartitionExhaustive 2  -- expect (6, 2, 2, 2, true)
#eval checkPartitionExhaustive 3  -- expect (28, 12, 8, 8, true)
#eval checkPartitionExhaustive 4  -- 1024 total states; expect (216, 88, 52, 76, true)

end EJP.P25_EJP1465.Smoke

```

### Smoke-Test Commands

```bash
lake build EJP
lake env lean EJP/P25_EJP1465/Smoke.lean

```

*(Note on `Smoke.lean`: using `edges.filter (fun e => ¬ e.IsDiag)` instead of `by sorry` avoids any proof obligation inside the `#eval` enumerator; keep `Smoke.lean` out of `EJP.lean` so `lake build EJP` stays `sorry`-free.)*

---

## 5. Conceptual Traps to Handle

1. **Paper's $Z \setminus \{x, y\}$ notation for edge deletion vs. opinion-0 update.**
In the paper, $Z_n \subseteq \Lambda_N \cup E_N$, so removing the two vertices $x, y \in \Lambda_N$ and removing the single edge element $\{x, y\} \in E_N$ look deceptively similar on paper. Keeping `ones : Finset (Fin N)` and `edges : Finset (Sym2 (Fin N))` as separate fields in `State N` makes `adoptZero` (`s.ones \ e.toFinset`) and `deleteEdge` (`s.edges.erase e`) impossible to conflate at the type level.
2. **Uniform discordant-edge choice vs. Bernoulli event tape.**
The physical process selects a discordant edge uniformly at each step and stops at absorption. The Bernoulli event tape (Lemma 6.4 / Remark 5.1) pre-generates an infinite i.i.d. sequence of update/deletion coins and $\pm 1$ signs that **continues past physical absorption**. Do not conflate tape deletions with actual graph deletions: the coupling only gives the one-sided inclusion $\{T_N > K_N\} \subseteq A_N$, never equality.


3. **$N^2$ vs. $\binom{N}{2}$ time scaling.**
Equation (3.1) uses $N^2$ scaling: $\mathbb{P}(T_N > N^2 x) \to S(x)$, so $\mathbb{P}(T_N > x \binom{N}{2}) \to S(x/2)$. Because the edge budget is $M_N = \binom{N}{2} \sim N^2/2$, the expected number of updates before exhausting the edge budget is $\frac{q}{1-q} \binom{N}{2} \sim \frac{q}{2(1-q)} N^2$, which matches the argument $q / (2(1-q))$ in Conjecture 4.2. Keep `edgeBudget N = Nat.choose N 2` distinct from `N^2` in `EJP/P25_EJP1465/Clock.lean` and prove the asymptotic ratio `2 * (Nat.choose N 2 : ℝ) / N^2 → 1` explicitly (generic proof in `EJP/Lib/Probability/Geometric.lean`).


4. **Balanced start for odd $N$.**
For odd $N = 2k + 1$, `⌊N / 2⌋ = k`, so `zMin = k = (N - 1) / 2 < N / 2`. In Theorem 3.1, the hypothesis $Z_0^{N,\min} \ge c N$ fails at $c = 1/2$ for odd $N$; you must apply it for every $c < 1/2$ (which holds for all sufficiently large $N$) and then take $c \uparrow 1/2$ using `continuousOn_S`. In `EJP/P25_EJP1465/Spectral.lean` (instantiating `EJP/Lib/RandomWalk/Spectral.lean`), `N / 2` and `(N + 1) / 2` both satisfy `(start : ℝ) / N → 1/2`, so the spectral limit is unaffected.


5. **Connectivity of the empty ($N = 0$) and one-vertex ($N = 1$) graphs.**
In mathlib, `SimpleGraph.Connected` is `Preconnected ∧ Nonempty V`.
* For $N = 0$: `Nonempty (Fin 0)` is `False`, so `Connected` is `False`, `zMin = 0`, and the unique state lands in `EventB` (vacuously). Guard asymptotic statements or `N ≥ 1` lemmas where needed.
* For $N = 1$: `Connected` is `True` and `zMin = 0`, so both states (`ones = ∅` and `ones = {0}`) are absorbed and lie in `EventC`. `absorbed_partition` still holds unconditionally for all $N \ge 0$.


6. **Why $\varepsilon$-consensus limits (Prop 3.3) do not imply exact consensus.**
Proposition 3.3 gives $\liminf_N \mathbb{P}(C_N^\varepsilon) \ge 1 - S\!\left(\frac{q}{1-q}\varepsilon(1-\varepsilon)\right)$. As $\varepsilon \downarrow 0$, $S(\dots) \to 1$, so the right-hand side tends to $0$. Moreover, $\lim_{\varepsilon \downarrow 0} \liminf_N \mathbb{P}(C_N^\varepsilon)$ cannot be exchanged with $\liminf_N \lim_{\varepsilon \downarrow 0} \mathbb{P}(C_N^\varepsilon)$ — a $o(N)$ isolated minority component belongs to $C_N^\varepsilon$ for every fixed $\varepsilon > 0$ and large $N$, yet lies in $A_N$ (segregation), not $C_N$. Keep `probEpsConsensus` strictly separate from `probC` in `EJP/P25_EJP1465/Dynamics.lean` and `EJP/P25_EJP1465/PartialResults.lean`.

**Placement of the traps.** `EJP/Lib/**` must stay free of EHS-specific constants (`q`, `A_N/B_N/C_N`, `S`, `b`, the particular `q/(2(1-q))` argument). Traps 1 and 2 are therefore enforced in `EJP/P25_EJP1465/State.lean` and `Dynamics.lean`; traps 4–6 in the paper modules and their Lib instantiations. Trap 3's generic asymptotic `2 * Nat.choose N 2 / N^2 → 1` belongs in `EJP/Lib/Probability/Geometric.lean`; only its use in `q/(2(1-q))` belongs in `EJP/P25_EJP1465/Clock.lean`. This is the contract that keeps `Lib` reusable for a second paper.