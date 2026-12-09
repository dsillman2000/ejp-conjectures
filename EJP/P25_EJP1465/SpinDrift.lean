module

public import EJP.P25_EJP1465.EpochBootstrap
public import EJP.Lib.Probability.Expect

open scoped BigOperators

public section

namespace EJP.P25_EJP1465

/-!
# One-step conditional drift of the voter chain

Exact finite-sum expectations of the one-step voter kernel `stepPMF`. These are the
unconditional algebraic inputs to the Part B epoch estimate; no concentration is used.
-/

/-- The expected change of the surviving edge count in one voter step is `-(1-q)`. -/
theorem expect_stepPMF_edges_card {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) :
    EJP.Lib.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => (t.edges.card : ℝ) - (s.edges.card : ℝ)) = -(1 - q) := by
  unfold stepPMF
  rw [dite_eq_left hne, EJP.Lib.Probability.expect_uniformOfFinset_bind]
  trans ∑ _e ∈ s.discordantEdges, (s.discordantEdges.card : ℝ)⁻¹ * (-(1 - q))
  · apply Finset.sum_congr rfl
    intro e he
    congr 1
    have he' : e ∈ s.edges := (Finset.mem_filter.mp he).1
    rw [EJP.Lib.Probability.expect_bind, Fin.sum_univ_three,
      outcomePMF_zero, outcomePMF_one, outcomePMF_two]
    rw [EJP.Lib.Probability.expect_pure, EJP.Lib.Probability.expect_pure,
      EJP.Lib.Probability.expect_pure]
    change q / 2 * (((s.adoptOne e).edges.card : ℝ) - (s.edges.card : ℝ)) +
        q / 2 * (((s.adoptZero e).edges.card : ℝ) - (s.edges.card : ℝ)) +
        (1 - q) * (((s.deleteEdge e).edges.card : ℝ) - (s.edges.card : ℝ)) = -(1 - q)
    have h1 : (s.adoptOne e).edges.card = s.edges.card := rfl
    have h0 : (s.adoptZero e).edges.card = s.edges.card := rfl
    have h2 : (s.deleteEdge e).edges.card = s.edges.card - 1 :=
      State.edges_card_deleteEdge s he'
    have hpos : 0 < s.edges.card := Finset.card_pos.mpr ⟨e, he'⟩
    rw [h1, h0, h2, Nat.cast_sub (by omega : 1 ≤ s.edges.card)]
    push_cast
    ring
  · rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have hcard : (s.discordantEdges.card : ℝ) ≠ 0 := by
      exact_mod_cast hne.card_pos.ne'
    field_simp

/-- The `0/1` adjacency matrix of the discordant edges. -/
@[expose] noncomputable def discAdjMatrix {N : ℕ} (s : State N) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if s(i, j) ∈ s.discordantEdges then 1 else 0

private theorem adjMatrix_adoptOne {N : ℕ} (s : State N) (e : Sym2 (Fin N)) :
    adjMatrix (s.adoptOne e) = adjMatrix s := rfl

private theorem adjMatrix_adoptZero {N : ℕ} (s : State N) (e : Sym2 (Fin N)) :
    adjMatrix (s.adoptZero e) = adjMatrix s := rfl

private theorem adjMatrix_deleteEdge_apply {N : ℕ} (s : State N) {e : Sym2 (Fin N)}
    (he : e ∈ s.edges) (i j : Fin N) :
    adjMatrix (s.deleteEdge e) i j - adjMatrix s i j = if s(i, j) = e then -1 else 0 := by
  unfold adjMatrix State.deleteEdge
  dsimp only
  by_cases h : s(i, j) = e
  · subst h
    simp [he]
  · simp [Finset.mem_erase, h]

/-- Entrywise expected one-step change of the adjacency matrix. -/
theorem expect_stepPMF_adjMatrix_apply {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (i j : Fin N) :
    EJP.Lib.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => adjMatrix t i j - adjMatrix s i j) =
      -((1 - q) / (s.discordantEdges.card : ℝ)) * discAdjMatrix s i j := by
  unfold stepPMF
  rw [dite_eq_left hne, EJP.Lib.Probability.expect_uniformOfFinset_bind]
  trans ∑ e ∈ s.discordantEdges,
      (s.discordantEdges.card : ℝ)⁻¹ * ((1 - q) * (if s(i, j) = e then (-1 : ℝ) else 0))
  · apply Finset.sum_congr rfl
    intro e he
    congr 1
    have he' : e ∈ s.edges := (Finset.mem_filter.mp he).1
    rw [EJP.Lib.Probability.expect_bind, Fin.sum_univ_three,
      outcomePMF_zero, outcomePMF_one, outcomePMF_two,
      EJP.Lib.Probability.expect_pure, EJP.Lib.Probability.expect_pure,
      EJP.Lib.Probability.expect_pure]
    change q / 2 * (adjMatrix (s.adoptOne e) i j - adjMatrix s i j) +
        q / 2 * (adjMatrix (s.adoptZero e) i j - adjMatrix s i j) +
        (1 - q) * (adjMatrix (s.deleteEdge e) i j - adjMatrix s i j) = _
    rw [adjMatrix_adoptOne, adjMatrix_adoptZero, adjMatrix_deleteEdge_apply s he']
    ring
  · simp_rw [← mul_assoc, ← Finset.mul_sum]
    have hsum : ∑ e ∈ s.discordantEdges, (if s(i, j) = e then (-1 : ℝ) else 0) =
        -discAdjMatrix s i j := by
      rw [Finset.sum_ite_eq]
      unfold discAdjMatrix
      split_ifs <;> ring
    rw [hsum]
    ring

/-- The expected one-step change of the adjacency matrix (entrywise) is
`-((1 - q) / |D|) • discAdjMatrix s`. -/
theorem expect_stepPMF_adjMatrix {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) :
    (fun i j => EJP.Lib.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => adjMatrix t i j - adjMatrix s i j)) =
      -((1 - q) / (s.discordantEdges.card : ℝ)) • discAdjMatrix s := by
  ext i j
  exact expect_stepPMF_adjMatrix_apply q hq0 hq1 s hne i j

end EJP.P25_EJP1465
