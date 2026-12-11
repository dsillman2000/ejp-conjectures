module

public import EJP.P25_EJP1465.EpochScheduleAbsA
public import EJP.P25_EJP1465.EpochInitial
public import EJP.P25_EJP1465.NearBoundaryExit

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 2000000

public section

namespace EJP.P25_EJP1465

/-!
# Helpers for the final `hMain` assembly

The two structural facts used to extend the epoch schedule past the growth phase:
`edgeDensity` lies in `[0,1]`, the adjacency perturbation from `p·J` is at most `N` in
operator norm, and hence `GoodGraph` is automatic once `γ p ≥ 1` and `γt p ≥ 1`.
-/

/-- The edge density is nonnegative. -/
theorem edgeDensity_nonneg' {N : ℕ} (s : State N) : 0 ≤ edgeDensity N s := by
  unfold edgeDensity
  positivity

/-- The edge density is at most one. -/
theorem edgeDensity_le_one' {N : ℕ} (s : State N) : edgeDensity N s ≤ 1 := by
  unfold edgeDensity
  by_cases hN : 2 ≤ N
  · have hpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by exact_mod_cast Nat.choose_pos hN
    rw [div_le_one hpos]
    have hsub : s.edges ⊆ State.completeEdges N := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, s.loopless e he⟩
    calc (s.edges.card : ℝ) ≤ (State.completeEdges N).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (Nat.choose N 2 : ℝ) := by rw [State.completeEdges_card]
  · have hzero : Nat.choose N 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.cast_zero, div_zero]
    norm_num

/-- The operator norm of `adjMatrix s - p • J` is at most `N` for `p ∈ [0,1]`. -/
theorem norm_adjMatrix_sub_smul_onesMatrix_le {N : ℕ} (s : State N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖adjMatrix s - p • onesMatrix N‖ ≤ (N : ℝ) := by
  refine (l2_opNorm_le_frobenius _).trans ?_
  rw [Real.sqrt_le_left (Nat.cast_nonneg N)]
  calc ∑ i : Fin N, ∑ j : Fin N, ((adjMatrix s - p • onesMatrix N) i j) ^ 2
      ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 : adjMatrix s i j = 0 ∨ adjMatrix s i j = 1 := by
          unfold adjMatrix
          split_ifs <;> simp
        have h2 : (p • onesMatrix N) i j = p := by
          simp [onesMatrix]
        rw [Matrix.sub_apply, h2]
        rcases h1 with h | h <;> rw [h]
        · nlinarith [hp0, hp1, sq_nonneg (0 - p)]
        · nlinarith [hp0, hp1, sq_nonneg (1 - p)]
    _ = (N : ℝ) ^ 2 := by simp [sq]

/-- If `γ p ≥ 1` and `γt p ≥ 1`, then any state of density `p` satisfies the good-graph
invariant at `(γ, γt)`. -/
theorem goodGraph_of_one_le_mul_density {N : ℕ} {γ γt : ℝ} (s : State N) (hN : 0 < N)
    (hγ : 1 ≤ γ * edgeDensity N s) (hγt : 1 ≤ γt * edgeDensity N s) :
    GoodGraph N γ γt s := by
  have hp0 : 0 ≤ edgeDensity N s := edgeDensity_nonneg' s
  have hp1 : edgeDensity N s ≤ 1 := edgeDensity_le_one' s
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold GoodGraph
  dsimp only
  constructor
  · intro v
    have hdeg0 : (0 : ℝ) ≤ (s.toSimpleGraph.degree v : ℝ) := Nat.cast_nonneg _
    have hdegN : (s.toSimpleGraph.degree v : ℝ) ≤ (N : ℝ) := by
      have hsub : s.toSimpleGraph.neighborFinset v ⊆ Finset.univ.erase v := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact fun h => hw.ne h.symm
      have hcard : s.toSimpleGraph.neighborFinset v ⊆ Finset.univ.erase v := hsub
      have h1 : (s.toSimpleGraph.neighborFinset v).card ≤ (Finset.univ.erase v).card :=
        Finset.card_le_card hcard
      have h2 : (Finset.univ.erase v).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          Fintype.card_fin]
      have h3 := SimpleGraph.card_neighborFinset_eq_degree (G := s.toSimpleGraph) v
      rw [h3] at h1
      have : (s.toSimpleGraph.degree v : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
        rw [← h2]
        exact_mod_cast h1
      have h4 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.sub_le N 1
      linarith
    have hpN0 : 0 ≤ edgeDensity N s * ((N : ℝ) - 1) :=
      mul_nonneg hp0 (by linarith)
    have hpN1 : edgeDensity N s * ((N : ℝ) - 1) ≤ (N : ℝ) - 1 := by
      have h1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
      nlinarith [hp1, h1]
    have htarget : (N : ℝ) ≤ γt * edgeDensity N s * (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hγt hN0.le
      nlinarith [h]
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · have htarget : (N : ℝ) ≤ γ * edgeDensity N s * (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hγ hN0.le
      nlinarith [h]
    exact (norm_adjMatrix_sub_smul_onesMatrix_le s hp0 hp1).trans htarget

end EJP.P25_EJP1465
