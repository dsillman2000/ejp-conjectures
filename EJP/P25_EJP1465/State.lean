module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Sym.Sym2

public section

namespace EJP.P25_EJP1465

/-!
# States and events of the offended voter model (P25_EJP1465)

Paper-specific finite layer for Eichhorn–Hermann–Seiler, "The offended voter model",
Electron. J. Probab. 31 (2026), paper 4 (arXiv:2502.18619).

In the paper, $N$ individuals sit on the vertex set $\Lambda_N = \{1,\dots,N\}$, initially
joined by the edges $E_N$ of the complete graph; each holds opinion $0$ or $1$. Along a
discordant edge (endpoints with opposite opinions), with voting probability $q$ the endpoints
agree (here `adoptOne` / `adoptZero`), and with probability $1-q$ the edge is permanently
deleted (`deleteEdge`). The process is *absorbed* when no discordant edge remains.

We encode a configuration as a `State N` with the opinion-1 set (the paper's $Z$, with
$Z_n = |Z|$) and the present edge set kept in **separate** fields, so that the paper's
overloaded $Z \setminus \{x,y\}$ notation cannot be conflated. Derived quantities:

* `toSimpleGraph`: the current population graph $G_n = (\Lambda_N, Z_n \cap E_N)$;
* `isDiscordant` / `discordantEdges` / `IsAbsorbed`: discordance and absorption;
* `zCount`, `zMin`: $Z_n$ and $Z^{\min}_n = \min(Z_n, N - Z_n)$;
* `balancedInit`: complete graph with $\lfloor N/2 \rfloor$ opinion-1 vertices;
* `EventA` / `EventB` / `EventC`: the paper's final-state classes $A_N$ (segregation),
  $B_N$ (disconnected consensus), $C_N$ (connected consensus) of Definition 2.1.

Only this finite combinatorial layer is formalized; the stochastic dynamics and the paper's
conjectures are not. Generic graph lemmas used here live in `EJP.Lib.FinGraph`.
-/

/-- A configuration of the offended voter model on $\Lambda_N = \mathrm{Fin}\,N$. The field
`ones` is the paper's opinion-1 set $Z$ and `edges` is the set of undirected edges still
present, a subset of the complete-graph edges $E_N$ with no loops. Keeping these as separate
fields makes the paper's overloaded $Z \setminus \{x,y\}$ notation impossible to conflate. -/
structure State (N : ℕ) where
  /-- Vertices holding opinion 1: the paper's $Z$, of size $Z_n = |Z|$. -/
  ones : Finset (Fin N)
  /-- Undirected edges still present: a subset of the complete-graph edges $E_N$. -/
  edges : Finset (Sym2 (Fin N))
  /-- No present edge is a loop: every edge joins two distinct vertices of $\Lambda_N$. -/
  loopless : ∀ e ∈ edges, ¬ e.IsDiag
  deriving DecidableEq

/-- A state is determined by its two finite fields; the loopless proof is a proposition. -/
instance (N : ℕ) : Finite (State N) := by
  let f : State N → Finset (Fin N) × Finset (Sym2 (Fin N)) := fun s => (s.ones, s.edges)
  exact Finite.of_injective f (by
    intro a b h
    cases a with
    | mk ao ae al =>
      cases b with
      | mk bo be bl =>
        simp [f] at h
        rcases h with ⟨h1, h2⟩
        subst bo
        subst be
        rfl)

/-- A finite enumeration of the states. -/
noncomputable instance (N : ℕ) : Fintype (State N) := Fintype.ofFinite (State N)

namespace State

variable {N : ℕ}

/-- The present population graph $G_n = (\Lambda_N, Z_n \cap E_N)$ as a Mathlib `SimpleGraph`.
Connectivity of $G_\infty$ is what distinguishes $A_N$ and $B_N$ from $C_N$. -/
@[expose] def toSimpleGraph (s : State N) : SimpleGraph (Fin N) where
  Adj u v := s(u, v) ∈ s.edges
  symm := ⟨fun u v h => by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u h => s.loopless s(u, u) h (by simp [Sym2.mk_isDiag_iff])⟩

instance (s : State N) : DecidableRel s.toSimpleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (s(u, v) ∈ s.edges))

/-- An edge $\{x,y\}$ is *discordant* iff exactly one endpoint lies in $Z$ (equivalently
$|Z \cap \{x,y\}| = 1$). Defined on `Sym2`, so the test is independent of edge orientation. -/
@[expose] def isDiscordant (s : State N) : Sym2 (Fin N) → Bool :=
  Sym2.lift ⟨fun u v => decide (u ∈ s.ones) != decide (v ∈ s.ones), by
    intro u v
    by_cases hu : u ∈ s.ones <;> by_cases hv : v ∈ s.ones <;> simp [hu, hv]⟩

lemma isDiscordant_mk (s : State N) (u v : Fin N) :
    s.isDiscordant s(u, v) = (decide (u ∈ s.ones) != decide (v ∈ s.ones)) := by
  rw [State.isDiscordant, Sym2.lift_mk]

/-- The discordant edges that are currently present in the graph. -/
@[expose] def discordantEdges (s : State N) : Finset (Sym2 (Fin N)) :=
  s.edges.filter (fun e => s.isDiscordant e)

/-- *Absorption*: the state has no present discordant edge, so no further event can change
it (the process has reached its terminal configuration). -/
@[expose] def IsAbsorbed (s : State N) : Prop :=
  s.discordantEdges = ∅

instance (s : State N) : Decidable s.IsAbsorbed :=
  inferInstanceAs (Decidable (s.discordantEdges = ∅))

/-- Number of opinion-1 vertices, the paper's $Z_n$. -/
@[expose] def zCount (s : State N) : ℕ := s.ones.card

/-- Minority opinion count, $Z^{\min}_n = \min(Z_n, N - Z_n)$. It equals $0$ exactly when all
vertices share one opinion (consensus). -/
@[expose] def zMin (s : State N) : ℕ := min s.ones.card (N - s.ones.card)

/-- The edge set $E_N$ of the complete graph on $\Lambda_N$: all non-diagonal `Sym2` elements. -/
@[expose] def completeEdges (N : ℕ) : Finset (Sym2 (Fin N)) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

/-- The complete graph has $`\binom N2`$ edges. -/
theorem completeEdges_card (N : ℕ) : (completeEdges N).card = Nat.choose N 2 := by
  unfold completeEdges
  have hdiagset : (Finset.univ.filter (fun e : Sym2 (Fin N) => e.IsDiag)) =
      Finset.univ.image Sym2.diag := by
    ext e
    constructor
    · intro he
      have hdiag : e.IsDiag := (Finset.mem_filter.mp he).2
      exact Finset.mem_image.mpr ⟨e.diagElem hdiag, by simp, Sym2.diag_diagElem hdiag⟩
    · intro he
      rcases Finset.mem_image.mp he with ⟨a, ha, rfl⟩
      simp [Sym2.diag_isDiag]
  have hcarddiag : (Finset.univ.filter (fun e : Sym2 (Fin N) => e.IsDiag)).card = N := by
    rw [hdiagset, Finset.card_image_of_injective _ Sym2.diag_injective]
    simp
  have hall := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Sym2 (Fin N)))) (fun e => e.IsDiag)
  have hcardall : Fintype.card (Sym2 (Fin N)) = Nat.choose (N + 1) 2 := by
    rw [← Finset.card_univ]
    rw [← show (Finset.univ.sym2 : Finset (Sym2 (Fin N))) = Finset.univ by ext z; simp]
    rw [Finset.card_sym2]
    simp
  rw [hcarddiag] at hall
  rw [Finset.card_univ, hcardall] at hall
  rw [Nat.choose_succ_succ] at hall
  simp at hall
  omega

/-- Initial state: complete graph $E_N$ on $\Lambda_N$ with a balanced start, $\lfloor N/2
\rfloor$ vertices holding opinion 1 (those with index $< N/2$). -/
@[expose] def balancedInit (N : ℕ) : State N where
  ones := Finset.univ.filter (fun i : Fin N => i.val < N / 2)
  edges := completeEdges N
  loopless _e he := (Finset.mem_filter.mp he).2

/-- The balanced start has exactly $\lfloor N/2\rfloor$ opinion-1 vertices. -/
theorem balancedInit_zCount (N : ℕ) : zCount (balancedInit N) = N / 2 := by
  unfold zCount balancedInit
  rw [Fin.card_filter_val_lt]
  exact min_eq_right (Nat.div_le_self N 2)

/-- Voting step (probability $q/2$ in the paper): both endpoints of $e$ adopt opinion $1$;
the edge remains. -/
@[expose] def adoptOne (s : State N) (e : Sym2 (Fin N)) : State N where
  ones := s.ones ∪ e.toFinset
  edges := s.edges
  loopless := s.loopless

/-- Voting step (probability $q/2$ in the paper): both endpoints of $e$ adopt opinion $0$;
the edge remains. -/
@[expose] def adoptZero (s : State N) (e : Sym2 (Fin N)) : State N where
  ones := s.ones \ e.toFinset
  edges := s.edges
  loopless := s.loopless

/-- Offence step (probability $1-q$ in the paper): delete only the edge $e$; opinions are
unchanged. -/
@[expose] def deleteEdge (s : State N) (e : Sym2 (Fin N)) : State N where
  ones := s.ones
  edges := s.edges.erase e
  loopless e' he' := s.loopless e' (Finset.mem_of_mem_erase he')

/-- Deleting an edge that is present decreases the edge count by one. -/
theorem edges_card_deleteEdge (s : State N) {e : Sym2 (Fin N)} (he : e ∈ s.edges) :
    (s.deleteEdge e).edges.card = s.edges.card - 1 := by
  unfold deleteEdge
  rw [Finset.card_erase_of_mem he]

/-- Adopting opinion 1 on a discordant edge increases $Z$ by exactly one. -/
theorem zCount_adoptOne (s : State N) {e : Sym2 (Fin N)} (he : s.isDiscordant e = true) :
    (s.adoptOne e).zCount = s.zCount + 1 := by
  revert he
  refine Sym2.ind ?_ e
  intro u v he
  simp only [isDiscordant_mk] at he
  by_cases hu : u ∈ s.ones <;> by_cases hv : v ∈ s.ones <;> simp [hu, hv] at he ⊢
  · unfold adoptOne zCount
    rw [Sym2.toFinset_mk_eq]
    simp [hu, hv]
  · unfold adoptOne zCount
    rw [Sym2.toFinset_mk_eq]
    simp [hu, hv]

/-- Adopting opinion 0 on a discordant edge decreases $Z$ by exactly one. -/
theorem zCount_adoptZero (s : State N) {e : Sym2 (Fin N)} (he : s.isDiscordant e = true) :
    (s.adoptZero e).zCount = s.zCount - 1 := by
  revert he
  refine Sym2.ind ?_ e
  intro u v he
  simp only [isDiscordant_mk] at he
  by_cases hu : u ∈ s.ones <;> by_cases hv : v ∈ s.ones <;> simp [hu, hv] at he ⊢
  · unfold adoptZero zCount
    rw [Sym2.toFinset_mk_eq]
    rw [Finset.card_sdiff]
    simp [hu, hv]
  · unfold adoptZero zCount
    rw [Sym2.toFinset_mk_eq]
    rw [Finset.card_sdiff]
    simp [hu, hv]

end State

/-- Paper Definition 2.1: *segregation* $A_N$: the final graph $G_\infty$ is disconnected and
$Z^{\min}_\infty > 0$. Both opinions survive, with local consensus on each component. -/
@[expose] def EventA {N : ℕ} (s : State N) : Prop :=
  ¬ s.toSimpleGraph.Connected ∧ 0 < s.zMin

/-- Paper Definition 2.1: *disconnected consensus* $B_N$: all vertices share one opinion,
$Z^{\min}_\infty = 0$, but the final graph $G_\infty$ is disconnected. -/
@[expose] def EventB {N : ℕ} (s : State N) : Prop :=
  ¬ s.toSimpleGraph.Connected ∧ s.zMin = 0

/-- Paper Definition 2.1: *connected consensus* $C_N$: all vertices share one opinion,
$Z^{\min}_\infty = 0$, and the final graph $G_\infty$ is connected. -/
@[expose] def EventC {N : ℕ} (s : State N) : Prop :=
  s.toSimpleGraph.Connected ∧ s.zMin = 0

end EJP.P25_EJP1465
