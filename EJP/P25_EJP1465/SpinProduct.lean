module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

open scoped BigOperators

public section

namespace EJP.P25_EJP1465

/-!
# Spin-product algebra for the direct `P_n = s_n s_n^T` route

This module formalizes the exact linear-algebra core of the direct spin-product
telescoping in `david/2502.18619/part-b-operator-epoch-bound.md`. It contains no
probability and no matrix concentration: only the identities

* `ΔL J = 0`, `ΔL Q = w s^T` with `w = ΔL s`,
* `A ⊙ (w s^T) = diag(w) A diag(s)`,
* the resulting row-sum bound for the Hadamard commutator.

These are the deterministic lemmas used by Lemma 6.3 of the note.
-/

namespace SpinProduct

variable {N : ℕ}

/-- The all-ones matrix `J`. -/
def allOnes (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun _ _ => 1

/-- The all-ones vector. -/
def onesVec (N : ℕ) : Fin N → ℝ := fun _ => 1

/-- The spin-product matrix `s sᵀ`. -/
def spinMatrix (s : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ := fun i j => s i * s j

/-- The rank-one matrix `w sᵀ`. -/
def rankOne (w s : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ := fun i j => w i * s j

/-- The unnormalized graph Laplacian `D_A - A`. -/
def graphLaplacian (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i => ∑ j, A i j) - A

/-- The leading complete-graph operator `pN (I - J/N)`. -/
noncomputable def T0 (p : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (p * N) • ((1 : Matrix (Fin N) (Fin N) ℝ) - (N : ℝ)⁻¹ • allOnes N)

/-- `ΔL = L_A - T0`. -/
noncomputable def deltaL (A : Matrix (Fin N) (Fin N) ℝ) (p : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  graphLaplacian A - T0 p N

/-- The mean spin `μ = (1/N) Σ s_i`. -/
noncomputable def meanSpin (s : Fin N → ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ i, s i

/-- `Q = P - μ² J`. -/
noncomputable def Q (s : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  spinMatrix s - (meanSpin s)^2 • allOnes N

/-- The centered spin vector `φ = s - μ1`. -/
noncomputable def phiVec (s : Fin N → ℝ) : Fin N → ℝ :=
  s - (meanSpin s) • onesVec N

/-- The centered spin-product matrix `φ φᵀ`. -/
noncomputable def phiMatrix (s : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  rankOne (phiVec s) (phiVec s)

/-- A weighted finite average of matrices. -/
noncomputable def weightedAvg {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (M : ι → Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ i, w i • M i

/-- The weighted average of `Q_n`. -/
noncomputable def BQ {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (s : ι → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  weightedAvg w (fun i => Q (s i))

/-- The weighted average of `φ_n φ_nᵀ`. -/
noncomputable def Bphi {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (s : ι → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  weightedAvg w (fun i => phiMatrix (s i))

/-- The weighted average `Ψ = Σ w_n μ_n φ_n`. -/
noncomputable def Psi {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (s : ι → Fin N → ℝ) : Fin N → ℝ :=
  ∑ i, (w i * meanSpin (s i)) • phiVec (s i)

/-- `Q = φ φᵀ + μ (1 φᵀ + φ 1ᵀ)`. -/
theorem Q_eq_phi_add (s : Fin N → ℝ) :
    Q s = phiMatrix s + (meanSpin s) •
      (rankOne (onesVec N) (phiVec s) + rankOne (phiVec s) (onesVec N)) := by
  ext i j
  simp [Q, phiMatrix, phiVec, rankOne, spinMatrix, meanSpin, allOnes, onesVec,
    Matrix.add_apply, Matrix.smul_apply, sub_eq_add_neg]
  ring

/-- **Weighted `B_Q` decomposition.** `B_Q = B_φ + 1Ψᵀ + Ψ1ᵀ`. -/
theorem BQ_eq_Bphi_add {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (s : ι → Fin N → ℝ) :
    BQ w s = Bphi w s + rankOne (onesVec N) (Psi w s) + rankOne (Psi w s) (onesVec N) := by
  ext i j
  simp [BQ, Bphi, Psi, weightedAvg, Q_eq_phi_add, rankOne, Matrix.sum_apply,
    Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_mul]
  conv_lhs => rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  conv_rhs => rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The weighted average `B_phi = (1/L) Σ φ_n φ_nᵀ / d_n` over `n < L`. -/
noncomputable def phiAverage (L : ℕ) (d : ℕ → ℝ) (s : ℕ → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ∑ n ∈ Finset.range L, ((L : ℝ)⁻¹ * (d n)⁻¹) • phiMatrix (s n)

/-- The one-step drift of `φ_n φ_nᵀ` before the martingale increment. -/
noncomputable def phiDrift (q : ℝ) (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (s : ℕ → Fin N → ℝ) (d : ℕ → ℝ) (diagTerm : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (n : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  -(q / (2 * d n)) •
      (graphLaplacian (A n) * phiMatrix (s n) + phiMatrix (s n) * graphLaplacian (A n))
    + (2 * q / d n) • diagTerm n

/-- `T0` kills the all-ones vector. -/
theorem T0_mulVec_ones (p : ℝ) (N : ℕ) (hN : 0 < N) :
    Matrix.mulVec (T0 p N) (onesVec N) = 0 := by
  ext i
  have hsum : (∑ x : Fin N, (if i = x then (1 : ℝ) else 0)) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simpa [eq_comm] using hb
    · intro hi
      simp at hi
  change (∑ x : Fin N, T0 p N i x * onesVec N x) = 0
  simp only [onesVec, mul_one]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hN
  calc
    ∑ x, T0 p N i x
        = ∑ x, p * N * ((if i = x then (1 : ℝ) else 0) - (N : ℝ)⁻¹) := by
          apply Finset.sum_congr rfl
          intro x _
          simp [T0, allOnes, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    _ = p * N * ((∑ x : Fin N, (if i = x then (1 : ℝ) else 0)) - ∑ _ : Fin N, (N : ℝ)⁻¹) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = 0 := by
          rw [hsum]
          simp [Finset.sum_const, Finset.card_univ]
          field_simp [hN0]
          simp

/-- The Laplacian kills the all-ones vector. -/
theorem graphLaplacian_mulVec_ones (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix.mulVec (graphLaplacian A) (onesVec N) = 0 := by
  ext i
  simp [graphLaplacian, Matrix.mulVec, dotProduct, Matrix.sub_apply,
    Matrix.diagonal_apply, onesVec, Finset.sum_sub_distrib]

/-- Row sums of `T0` vanish. -/
theorem T0_row_sum (p : ℝ) (N : ℕ) (hN : 0 < N) (i : Fin N) :
    ∑ j, T0 p N i j = 0 := by
  have h := congrFun (T0_mulVec_ones p N hN) i
  simpa [Matrix.mulVec, dotProduct, onesVec] using h

/-- Row sums of the graph Laplacian vanish. -/
theorem graphLaplacian_row_sum (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∑ j, graphLaplacian A i j = 0 := by
  have h := congrFun (graphLaplacian_mulVec_ones A) i
  simpa [Matrix.mulVec, dotProduct, onesVec] using h

/-- Row sums of `ΔL = L_A - T0` vanish. -/
theorem deltaL_row_sum (A : Matrix (Fin N) (Fin N) ℝ) (p : ℝ) (hN : 0 < N) (i : Fin N) :
    ∑ j, deltaL A p i j = 0 := by
  simp [deltaL, Finset.sum_sub_distrib, graphLaplacian_row_sum, T0_row_sum p N hN]

/-- `ΔL` kills the all-ones matrix: `ΔL J = 0`. -/
theorem deltaL_mul_ones (A : Matrix (Fin N) (Fin N) ℝ) (p : ℝ) (hN : 0 < N) :
    deltaL A p * allOnes N = 0 := by
  ext i j
  simpa [Matrix.mul_apply, allOnes, mul_one] using deltaL_row_sum A p hN i

/-- `allOnes *ᵥ s = (Σ s) • 1`. -/
theorem allOnes_mulVec (s : Fin N → ℝ) :
    Matrix.mulVec (allOnes N) s = (∑ i, s i) • onesVec N := by
  ext i
  simp [allOnes, onesVec, Matrix.mulVec, dotProduct]

/-- `T_0 φ = pN φ` for a centered spin vector. -/
theorem T0_mulVec_phiVec (p : ℝ) (hN : 0 < N) (s : Fin N → ℝ) :
    Matrix.mulVec (T0 p N) (phiVec s) = (p * N) • phiVec s := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hN
  rw [T0, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, allOnes_mulVec]
  ext i
  simp [phiVec, meanSpin, onesVec]
  field_simp [hN0]
  simp

/-- `M (w sᵀ) = (M w) sᵀ`. -/
theorem mul_rankOne (M : Matrix (Fin N) (Fin N) ℝ) (w s : Fin N → ℝ) :
    M * rankOne w s = rankOne (Matrix.mulVec M w) s := by
  ext i j
  simp [Matrix.mul_apply, rankOne, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The leading operator `T_0` is symmetric. -/
theorem T0_symmetric (p : ℝ) : Matrix.transpose (T0 p N) = T0 p N := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [T0, allOnes, Matrix.sub_apply, Matrix.smul_apply]
  · simp [T0, allOnes, Matrix.sub_apply, Matrix.smul_apply, h, eq_comm]

/-- `φ φᵀ` is symmetric. -/
theorem phiMatrix_transpose (s : Fin N → ℝ) : Matrix.transpose (phiMatrix s) = phiMatrix s := by
  ext i j
  simp [phiMatrix, rankOne, mul_comm]

/-- `L_A = T_0 + ΔL`. -/
theorem graphLaplacian_eq_T0_add_deltaL (p : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    graphLaplacian A = T0 p N + deltaL A p := by
  simp [deltaL, add_sub_cancel]

/-- `T_0 (φ φᵀ) = pN (φ φᵀ)`. -/
theorem T0_mul_phiMatrix (p : ℝ) (hN : 0 < N) (s : Fin N → ℝ) :
    T0 p N * phiMatrix s = (p * N) • phiMatrix s := by
  rw [phiMatrix, mul_rankOne, T0_mulVec_phiVec p hN s]
  ext i j
  simp [rankOne, Matrix.smul_apply]
  ring

/-- `(φ φᵀ) T_0 = pN (φ φᵀ)`. -/
theorem phiMatrix_mul_T0 (p : ℝ) (hN : 0 < N) (s : Fin N → ℝ) :
    phiMatrix s * T0 p N = (p * N) • phiMatrix s := by
  rw [← Matrix.transpose_transpose (phiMatrix s * T0 p N), Matrix.transpose_mul,
    T0_symmetric, phiMatrix_transpose, T0_mul_phiMatrix p hN s,
    Matrix.transpose_smul, phiMatrix_transpose]

/-- `M (s sᵀ) = (M s) sᵀ`. -/
theorem mul_spinMatrix (M : Matrix (Fin N) (Fin N) ℝ) (s : Fin N → ℝ) :
    M * spinMatrix s = rankOne (Matrix.mulVec M s) s := by
  ext i j
  simp [Matrix.mul_apply, spinMatrix, rankOne, Matrix.mulVec, dotProduct]
  calc
    ∑ x, M i x * (s x * s j) = ∑ x, (M i x * s x) * s j := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = (∑ x, M i x * s x) * s j := by rw [Finset.sum_mul]

/-- **Rank-one factorization.** `ΔL Q = w sᵀ` with `w = ΔL s`. -/
theorem deltaL_mul_Q (A : Matrix (Fin N) (Fin N) ℝ) (p : ℝ) (hN : 0 < N)
    (s : Fin N → ℝ) :
    deltaL A p * Q s = rankOne (Matrix.mulVec (deltaL A p) s) s := by
  ext i j
  simp [Q, spinMatrix, rankOne, Matrix.mul_apply, Matrix.mulVec, dotProduct, meanSpin,
    Finset.mul_sum, Matrix.smul_apply, allOnes]
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib]
  have hzero : (∑ x, deltaL A p i x * (∑ i, (↑N)⁻¹ * s i)^2) = 0 := by
    rw [← Finset.sum_mul, deltaL_row_sum A p hN, zero_mul]
  rw [hzero, sub_zero, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- **Hadamard diagonal scaling.** `A ⊙ (w sᵀ) = diag(w) A diag(s)`. -/
theorem hadamard_rankOne (A : Matrix (Fin N) (Fin N) ℝ) (w s : Fin N → ℝ) :
    Matrix.hadamard A (rankOne w s) = Matrix.diagonal w * A * Matrix.diagonal s := by
  ext i j
  simp [rankOne, Matrix.mul_apply, Matrix.diagonal_apply]
  ring

/-- Row-sum bound for the rank-one Hadamard commutator: if `|s_j| ≤ 1`, then
the `i`-th row sum of `A ⊙ (w sᵀ)` is at most `|w_i|` times the `i`-th row sum of `|A|`. -/
theorem rowSum_hadamard_rankOne_le (A : Matrix (Fin N) (Fin N) ℝ) (w s : Fin N → ℝ)
    (hs : ∀ j, |s j| ≤ 1) (i : Fin N) :
    ∑ j, |Matrix.hadamard A (rankOne w s) i j| ≤ |w i| * ∑ j, |A i j| := by
  calc
    ∑ j, |Matrix.hadamard A (rankOne w s) i j|
        = ∑ j, |w i| * |A i j| * |s j| := by
          apply Finset.sum_congr rfl
          intro j _
          simp [Matrix.hadamard, rankOne, abs_mul, mul_comm, mul_left_comm]
    _ ≤ ∑ j, |w i| * |A i j| := by
          apply Finset.sum_le_sum
          intro j _
          have hw : 0 ≤ |w i| := abs_nonneg _
          have hA : 0 ≤ |A i j| := abs_nonneg _
          calc
            |w i| * |A i j| * |s j| ≤ |w i| * |A i j| * 1 :=
              mul_le_mul_of_nonneg_left (hs j) (mul_nonneg hw hA)
            _ = |w i| * |A i j| := by ring
    _ = |w i| * ∑ j, |A i j| := by rw [Finset.mul_sum]

/-- **`C_H` row-sum bound.** For a spin vector with `|s_j| ≤ 1`, the `i`-th row sum of
`A ⊙ (ΔL Q)` is at most `|(ΔL s)_i|` times the `i`-th row sum of `|A|`. This is the
deterministic row-level estimate used in the proposed degree closure. -/
theorem rowSum_deltaL_Q_le (A : Matrix (Fin N) (Fin N) ℝ) (p : ℝ) (hN : 0 < N)
    (s : Fin N → ℝ) (hs : ∀ j, |s j| ≤ 1) (i : Fin N) :
    ∑ j, |Matrix.hadamard A (deltaL A p * Q s) i j| ≤
      |Matrix.mulVec (deltaL A p) s i| * ∑ j, |A i j| := by
  rw [deltaL_mul_Q A p hN s]
  exact rowSum_hadamard_rankOne_le A _ s hs i

end SpinProduct

end EJP.P25_EJP1465
