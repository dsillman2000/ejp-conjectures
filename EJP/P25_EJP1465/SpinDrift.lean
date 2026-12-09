module

public import EJP.P25_EJP1465.EpochBootstrap
public import EJP.P25_EJP1465.SpinProduct
public import EJP.Lib.Probability.Expect

open scoped BigOperators Matrix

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

/-- The ±1 spin vector: +1 on `s.ones`, -1 elsewhere. -/
@[expose] noncomputable def spinVec {N : ℕ} (s : State N) : Fin N → ℝ :=
  fun i => if i ∈ s.ones then 1 else -1

/-- The spin-product matrix `s sᵀ`. -/
@[expose] noncomputable def spinProd {N : ℕ} (s : State N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => spinVec s i * spinVec s j

/-- The number of discordant edges incident to `i`. -/
@[expose] noncomputable def discDeg {N : ℕ} (s : State N) (i : Fin N) : ℝ :=
  ((s.discordantEdges.filter (fun e => i ∈ e)).card : ℝ)

private lemma spinVec_adoptOne {N : ℕ} (s : State N) (e : Sym2 (Fin N)) (i : Fin N) :
    spinVec (s.adoptOne e) i = if i ∈ e then 1 else spinVec s i := by
  unfold spinVec State.adoptOne
  by_cases hi : i ∈ e <;> simp [hi, Sym2.mem_toFinset]

private lemma spinVec_adoptZero {N : ℕ} (s : State N) (e : Sym2 (Fin N)) (i : Fin N) :
    spinVec (s.adoptZero e) i = if i ∈ e then -1 else spinVec s i := by
  unfold spinVec State.adoptZero
  by_cases hi : i ∈ e <;> simp [hi, Sym2.mem_toFinset]

private lemma spinVec_deleteEdge {N : ℕ} (s : State N) (e : Sym2 (Fin N)) (i : Fin N) :
    spinVec (s.deleteEdge e) i = spinVec s i := rfl

private lemma spinVec_mul_self {N : ℕ} (s : State N) (i : Fin N) :
    spinVec s i * spinVec s i = 1 := by
  unfold spinVec
  split_ifs <;> norm_num

private lemma spinVec_mul_of_discordant {N : ℕ} (s : State N) {i j : Fin N}
    (h : s(i, j) ∈ s.discordantEdges) :
    spinVec s i * spinVec s j = -1 := by
  have hd : s.isDiscordant s(i, j) = true := (Finset.mem_filter.mp h).2
  rw [State.isDiscordant_mk] at hd
  unfold spinVec
  by_cases hi : i ∈ s.ones <;> by_cases hj : j ∈ s.ones <;> simp [hi, hj] at hd ⊢

private lemma discDeg_eq_card_filter_neighbors {N : ℕ} (s : State N) (i : Fin N) :
    discDeg s i = ((Finset.univ.filter (fun j : Fin N => s(i, j) ∈ s.discordantEdges)).card : ℝ) := by
  unfold discDeg
  congr 1
  symm
  refine Finset.card_bij (fun j _ => s(i, j)) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.2, Sym2.mem_mk_left i j⟩
  · intro j₁ _ j₂ _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h₁, h₂⟩
    · exact h
    · exact h₂.trans h₁
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.mp he.2
    exact ⟨j, by simp [he.1], rfl⟩

/-- Key identity: `L s = 2 d_D s`. -/
lemma laplacian_mulVec_spinVec {N : ℕ} (s : State N) (i : Fin N) :
    (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i =
      2 * discDeg s i * spinVec s i := by
  have hL : (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i =
      ∑ j : Fin N, adjMatrix s i j * (spinVec s i - spinVec s j) := by
    simp only [EJP.P25_EJP1465.SpinProduct.graphLaplacian, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, Matrix.diagonal_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul, mul_sub]
  rw [hL]
  have hterm : ∀ j : Fin N,
      adjMatrix s i j * (spinVec s i - spinVec s j) =
        if s(i, j) ∈ s.discordantEdges then 2 * spinVec s i else 0 := by
    intro j
    unfold adjMatrix State.discordantEdges
    by_cases he : s(i, j) ∈ s.edges
    · simp only [he, ↓reduceIte, one_mul, Finset.mem_filter, true_and]
      rw [State.isDiscordant_mk]
      unfold spinVec
      by_cases hi : i ∈ s.ones <;> by_cases hj : j ∈ s.ones <;> simp [hi, hj] <;> ring
    · simp [he, Finset.mem_filter]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    discDeg_eq_card_filter_neighbors]
  ring

/-- One-step spin-vector drift. -/
theorem expect_stepPMF_spinVec {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (i : Fin N) :
    EJP.Lib.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => spinVec t i - spinVec s i) =
      -(q / (2 * (s.discordantEdges.card : ℝ))) *
        (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i := by
  unfold stepPMF
  rw [dite_eq_left hne, EJP.Lib.Probability.expect_uniformOfFinset_bind]
  trans ∑ e ∈ s.discordantEdges,
      (s.discordantEdges.card : ℝ)⁻¹ * (if i ∈ e then -q * spinVec s i else 0)
  · apply Finset.sum_congr rfl
    intro e _
    congr 1
    rw [EJP.Lib.Probability.expect_bind, Fin.sum_univ_three,
      outcomePMF_zero, outcomePMF_one, outcomePMF_two,
      EJP.Lib.Probability.expect_pure, EJP.Lib.Probability.expect_pure,
      EJP.Lib.Probability.expect_pure]
    change q / 2 * (spinVec (s.adoptOne e) i - spinVec s i) +
        q / 2 * (spinVec (s.adoptZero e) i - spinVec s i) +
        (1 - q) * (spinVec (s.deleteEdge e) i - spinVec s i) = _
    rw [spinVec_adoptOne, spinVec_adoptZero, spinVec_deleteEdge]
    split_ifs <;> ring
  · rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, laplacian_mulVec_spinVec]
    unfold discDeg
    ring

private lemma graphLaplacian_adjMatrix_symm {N : ℕ} (s : State N) (i j : Fin N) :
    EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix s) i j =
      EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix s) j i := by
  simp only [EJP.P25_EJP1465.SpinProduct.graphLaplacian, Matrix.sub_apply,
    Matrix.diagonal_apply, adjMatrix]
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', Sym2.eq_swap]

/-- One-step spin-product drift. -/
theorem expect_stepPMF_spinProd {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) :
    EJP.Lib.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => spinProd t - spinProd s) =
      -(q / (2 * (s.discordantEdges.card : ℝ))) •
        (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix s) * spinProd s +
          spinProd s * EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix s)) +
      ((2 * q) / (s.discordantEdges.card : ℝ)) •
        Matrix.diagonal (discDeg s) := by
  ext i j
  simp only [EJP.Lib.Probability.expectMatrix, Matrix.of_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  have hL1 : (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix s) * spinProd s) i j =
      2 * discDeg s i * spinVec s i * spinVec s j := by
    have hmul : (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix s) * spinProd s) i j =
        (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i * spinVec s j := by
      simp only [Matrix.mul_apply, spinProd, Matrix.of_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, mul_assoc]
    rw [hmul, laplacian_mulVec_spinVec]
  have hL2 : (spinProd s * EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix s)) i j =
      spinVec s i * (2 * discDeg s j * spinVec s j) := by
    have hmul : (spinProd s * EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix s)) i j =
        spinVec s i * (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) j := by
      simp only [Matrix.mul_apply, spinProd, Matrix.of_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [graphLaplacian_adjMatrix_symm s k j]
      ring
    rw [hmul, laplacian_mulVec_spinVec]
  rw [hL1, hL2]
  unfold stepPMF
  rw [dite_eq_left hne, EJP.Lib.Probability.expect_uniformOfFinset_bind]
  trans ∑ e ∈ s.discordantEdges,
      (s.discordantEdges.card : ℝ)⁻¹ *
        ((if i ∈ e then -q * spinVec s i * spinVec s j else 0) +
         (if j ∈ e then -q * spinVec s i * spinVec s j else 0) +
         (if i = j ∧ i ∈ e then 2 * q else 0))
  · apply Finset.sum_congr rfl
    intro e he
    congr 1
    rw [EJP.Lib.Probability.expect_bind, Fin.sum_univ_three,
      outcomePMF_zero, outcomePMF_one, outcomePMF_two,
      EJP.Lib.Probability.expect_pure, EJP.Lib.Probability.expect_pure,
      EJP.Lib.Probability.expect_pure]
    change q / 2 * (spinVec (s.adoptOne e) i * spinVec (s.adoptOne e) j - spinVec s i * spinVec s j) +
        q / 2 * (spinVec (s.adoptZero e) i * spinVec (s.adoptZero e) j - spinVec s i * spinVec s j) +
        (1 - q) * (spinVec (s.deleteEdge e) i * spinVec (s.deleteEdge e) j - spinVec s i * spinVec s j) = _
    rw [spinVec_adoptOne, spinVec_adoptOne, spinVec_adoptZero, spinVec_adoptZero,
      spinVec_deleteEdge, spinVec_deleteEdge]
    by_cases hi : i ∈ e <;> by_cases hj : j ∈ e
    · by_cases hij : i = j
      · subst hij
        simp only [hi, ↓reduceIte, and_self]
        have hsq := spinVec_mul_self s i
        nlinarith
      · have he_eq : e = s(i, j) := by
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Sym2.mem_iff] at hi hj
            rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
            · exact (hij rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hij rfl).elim
        have hmul : spinVec s i * spinVec s j = -1 := by
          apply spinVec_mul_of_discordant s
          rwa [← he_eq]
        simp only [hi, hj, hij, false_and, ↓reduceIte]
        nlinarith
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hi, hj, hij, false_and, ↓reduceIte]
      ring
    · have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp only [hi, hj, hij, false_and, ↓reduceIte]
      ring
    · simp only [hi, hj, and_false, ↓reduceIte]
      ring
  · rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∑ e ∈ s.discordantEdges, (if i ∈ e then -q * spinVec s i * spinVec s j else 0) =
        discDeg s i * (-q * spinVec s i * spinVec s j) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rfl
    have h2 : ∑ e ∈ s.discordantEdges, (if j ∈ e then -q * spinVec s i * spinVec s j else 0) =
        discDeg s j * (-q * spinVec s i * spinVec s j) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rfl
    have h3 : ∑ e ∈ s.discordantEdges, (if i = j ∧ i ∈ e then 2 * q else 0) =
        if i = j then discDeg s i * (2 * q) else 0 := by
      by_cases hij : i = j
      · subst hij
        simp only [true_and, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        rfl
      · simp [hij]
    rw [h1, h2, h3]
    split_ifs <;> ring

end EJP.P25_EJP1465
