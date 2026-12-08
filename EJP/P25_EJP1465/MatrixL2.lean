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
noncomputable def matrixL2Seminorm (N : ℕ) : SpinProduct.MatrixSeminorm N where
  toFun A := ‖A‖
  nonneg := norm_nonneg
  add_le := norm_add_le
  smul_eq := by
    intro c A
    rw [norm_smul, Real.norm_eq_abs]
  mul_le := Matrix.l2_opNorm_mul

end EJP.P25_EJP1465
