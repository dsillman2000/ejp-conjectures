module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import EJP.P25_EJP1465.SpinProduct

open scoped Matrix.Norms.L2Operator

public section

namespace EJP.P25_EJP1465

/-!
# The spectral `ℓ² → ℓ²` matrix seminorm

Mathlib provides the spectral operator norm on `Matrix (Fin N) (Fin N) ℝ` through the
scoped instance `Matrix.Norms.L2Operator`, identified with continuous linear maps
`EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)`.

This file instantiates `SpinProduct.MatrixSeminorm` with that norm. The proofs are the
generic normed-ring laws:
* `norm_nonneg`,
* `norm_add_le`,
* `norm_smul` (with `Real.norm_eq_abs`),
* `Matrix.l2_opNorm_mul`.
-/

/-- The spectral operator norm as a `MatrixSeminorm`. -/
@[expose] noncomputable def matrixL2Seminorm (N : ℕ) : SpinProduct.MatrixSeminorm N where
  toFun A := ‖A‖
  nonneg := norm_nonneg
  add_le := norm_add_le
  smul_eq := by
    intro c A
    rw [norm_smul, Real.norm_eq_abs]
  mul_le := Matrix.l2_opNorm_mul

@[simp]
theorem matrixL2Seminorm_apply (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    (matrixL2Seminorm N).toFun A = ‖A‖ := rfl

/-- **Spectral-norm form of `Bphi_norm_bound`.** The conditional four-term estimate
for `B_phi`, with the abstract seminorm instantiated by the `ℓ² → ℓ²` operator norm. -/
theorem Bphi_norm_bound_l2 (p q : ℝ) (hL : 0 < L)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ) (s : ℕ → Fin N → ℝ) (d : ℕ → ℝ)
    (diagTerm mart : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hstep : ∀ n < L, SpinProduct.phiMatrix (s (n + 1)) - SpinProduct.phiMatrix (s n) =
      SpinProduct.phiDriftExpanded p q A s d diagTerm n + mart n)
    {B M D G : ℝ}
    (hB : ‖SpinProduct.phiMatrix (s L) - SpinProduct.phiMatrix (s 0)‖ ≤ B)
    (hM : ‖∑ n ∈ Finset.range L, mart n‖ ≤ M)
    (hD : ‖∑ n ∈ Finset.range L, (d n)⁻¹ • diagTerm n‖ ≤ D)
    (hG : ‖∑ n ∈ Finset.range L, (d n)⁻¹ •
      (SpinProduct.deltaL (A n) p * SpinProduct.phiMatrix (s n) +
        SpinProduct.phiMatrix (s n) * SpinProduct.deltaL (A n) p)‖ ≤ G)
    (hq : q ≠ 0) (hp : p ≠ 0) (hN : 0 < N) :
    ‖SpinProduct.phiAverage L d s‖ ≤
      (B + M + 2 * |q| * D + |q| / 2 * G) / |q * p * N * L| := by
  simpa [matrixL2Seminorm] using
    SpinProduct.Bphi_norm_bound (matrixL2Seminorm N) p q hL A s d diagTerm mart
      hstep hB hM hD hG hq hp hN

end EJP.P25_EJP1465
