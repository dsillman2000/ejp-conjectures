# Matrix operator-norm survey for Lean 4.36 / mathlib v4.36

Date: 2026-12-08. Scope: unblock the spectral `ℓ² → ℓ²` operator norm and the
`MatrixSeminorm` instantiation, and identify what exists for Matrix Freedman, Lieb
concavity, and Schur-product bounds.

Local project: Lean `v4.36.0`, mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Executive summary

| Need | Status | Where |
|---|---|---|
| Spectral `ℓ²` operator norm on `Matrix (Fin n) (Fin n) ℝ` | **Available in mathlib** | `Matrix.Norms.L2Operator` scoped instances in `Mathlib/Analysis/CStarAlgebra/Matrix.lean` |
| `‖A+B‖ ≤ ‖A‖+‖B‖` | **Available** | `NormedAddCommGroup` instance from `Matrix.instL2OpNormedAddCommGroup` |
| `‖c•A‖ = |c|‖A‖` | **Available** | `NormedSpace` instance + `norm_smul` |
| `‖A*B‖ ≤ ‖A‖‖B‖` | **Available** | `Matrix.l2_opNorm_mul` |
| Instantiate our `MatrixSeminorm` | **Done and compiling** | `EJP/P25_EJP1465/MatrixL2.lean` |
| Matrix Freedman | **Not in mathlib**; external Lean 4 formalization exists on the *same* Lean/mathlib rev | `google-deepmind/formal-papers`, `PaperLib/Probability/Martingale/MatrixFreedman.lean` |
| Lieb concavity | **Not in mathlib**; external formalization exists | `PaperLib/Analysis/Matrix/LiebConcavity.lean` |
| Schur product PSD theorem | **Available** | `Matrix.PosSemidef.hadamard` |
| Schur-product operator-norm bound | **Not found**; must build | no mathlib/external hit |
| General matrix operator-norm telescoping library | **Not found**; our `Bphi_telescoping` is a local example | `EJP/P25_EJP1465/SpinProduct.lean` |

The key trap: mathlib's *default* `Matrix` norm instance is the `ℓ∞` operator norm
(max row sum), not the spectral norm. The spectral norm is only active under
`open scoped Matrix.Norms.L2Operator`.

## 1. Mathlib: spectral operator norm

### Files

- `Mathlib/Analysis/CStarAlgebra/Matrix.lean`
  <https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/CStarAlgebra/Matrix.lean>
- `Mathlib/Analysis/InnerProductSpace/PiL2.lean`
  <https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/InnerProductSpace/PiL2.lean>
- `Mathlib/Analysis/Matrix/Normed.lean`
  <https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Matrix/Normed.lean>
- `Mathlib/Analysis/Matrix/Order.lean`
  <https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Matrix/Order.lean>

### Exact declarations (local `#check` output)

```lean
Matrix.toEuclideanLin :
  Matrix m n 𝕜 ≃ₗ[𝕜] EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m

Matrix.toEuclideanCLM :
  Matrix n n 𝕜 ≃⋆ₐ[𝕜] EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n

Matrix.l2_opNorm_def (A : Matrix m n 𝕜) :
  ‖A‖ = ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A‖

Matrix.l2_opNorm_mul (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
  ‖A * B‖ ≤ ‖A‖ * ‖B‖

Matrix.l2_opNorm_mulVec (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
  ‖(EuclideanSpace.equiv m 𝕜).symm (A.mulVec x.ofLp)‖ ≤ ‖A‖ * ‖x‖

Matrix.instL2OpNormedRing :
  NormedRing (Matrix n n 𝕜)

Matrix.instL2OpNormedSpace :
  NormedSpace 𝕜 (Matrix m n 𝕜)
```

The instances are scoped:

```lean
scoped[Matrix.Norms.L2Operator] attribute [instance] Matrix.instL2OpNormedAddCommGroup
scoped[Matrix.Norms.L2Operator] attribute [instance] Matrix.instL2OpNormedSpace
scoped[Matrix.Norms.L2Operator] attribute [instance] Matrix.instL2OpNormedRing
```

so the usable idiom is:

```lean
import Mathlib.Analysis.CStarAlgebra.Matrix
open scoped Matrix.Norms.L2Operator
```

### Default vs spectral norm

`Mathlib/Analysis/Matrix/Normed.lean` defines the default `linftyOpNorm`:

```lean
Matrix.linfty_opNorm_def (A : Matrix m n α) :
  ‖A‖ = ↑(Finset.univ.sup fun i => ∑ j, ‖A i j‖₊)

Matrix.linfty_opNorm_mul (A : Matrix l m α) (B : Matrix m n α) :
  ‖A * B‖ ≤ ‖A‖ * ‖B‖
```

Without `open scoped Matrix.Norms.L2Operator`, `‖A‖` is the row-sum norm, not the
spectral norm. This must be controlled explicitly in any file that states
`‖A‖ ≤ γ p N`.

## 2. Our instantiation (compiles)

`EJP/P25_EJP1465/MatrixL2.lean`:

```lean
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import EJP.P25_EJP1465.SpinProduct

open scoped Matrix.Norms.L2Operator

public section

namespace EJP.P25_EJP1465

noncomputable def matrixL2Seminorm (N : ℕ) : SpinProduct.MatrixSeminorm N where
  toFun A := ‖A‖
  nonneg := norm_nonneg
  add_le := norm_add_le
  smul_eq := by
    intro c A
    rw [norm_smul, Real.norm_eq_abs]
  mul_le := Matrix.l2_opNorm_mul

end EJP.P25_EJP1465
```

Build evidence:

```text
$ lake build EJP.P25_EJP1465.MatrixL2
Build completed successfully (6563 jobs).
```

This is the direct replacement for the abstract `MatrixSeminorm` in
`Bphi_norm_bound`. The file also proves the spectral-norm corollary
`Bphi_norm_bound_l2`, which instantiates `Bphi_norm_bound` with `matrixL2Seminorm` and
states the conclusion with `‖·‖`.

It additionally proves the **rank-one spectral Schur bound**

```lean
theorem l2_opNorm_hadamard_rankOne_le (A : Matrix (Fin N) (Fin N) ℝ)
    (w s : Fin N → ℝ) :
    ‖Matrix.hadamard A (SpinProduct.rankOne w s)‖ ≤ ‖A‖ * ‖w‖ * ‖s‖
```

and the `C_H` corollary

```lean
theorem l2_opNorm_hadamard_deltaL_Q_le ... :
  ‖Matrix.hadamard A (SpinProduct.deltaL A p * SpinProduct.Q s)‖ ≤
    ‖A‖ * ‖Matrix.mulVec (SpinProduct.deltaL A p) s‖ * ‖s‖
```

Both are proved from `Matrix.l2_opNorm_diagonal` and `Matrix.l2_opNorm_mul`, with the
general external Schur bound cited in the doc comments. No new axioms or `sorry`s.

## 3. External GitHub: Matrix Freedman / Lieb concavity

### google-deepmind/formal-papers

Exact commit: `e40841e338ca701766205118b02a9f4339ceef94`.
It uses **Lean `v4.36.0` and mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`**,
the same versions as this project (verified from its `lean-toolchain` and
`lake-manifest.json`).

- `PaperLib/Probability/Martingale/MatrixFreedman.lean`
  <https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Probability/Martingale/MatrixFreedman.lean>

  Main declarations (from the file docstring / source):

  ```lean
  MeasureTheory.matrixPredictableQuadVar
  MeasureTheory.matrixPredictableQuadVar_def
  MeasureTheory.matrixPredictableQuadVar_zero
  MeasureTheory.matrixPredictableQuadVar_succ
  MeasureTheory.matrixPredictableQuadVar_neg
  MeasureTheory.ae_posSemidef_matrixPredictableQuadVar
  MeasureTheory.ae_isSymm_matrixPredictableQuadVar
  MeasureTheory.ae_mono_matrixPredictableQuadVar
  MeasureTheory.matrixFreedmanProcess
  MeasureTheory.supermartingale_matrixFreedmanProcess
  MeasureTheory.measureReal_exists_lambdaMax_sum_ge_and_quadVar_le
  MeasureTheory.measureReal_exists_le_lambdaMax_sum_ge_and_quadVar_le
  MeasureTheory.measureReal_exists_norm_sum_ge_and_quadVar_le
  MeasureTheory.measureReal_exists_le_norm_sum_ge_and_quadVar_le
  MeasureTheory.measureReal_exists_norm_sum_euclidean_ge_and_quadVar_le
  MeasureTheory.measureReal_exists_le_norm_sum_euclidean_ge_and_quadVar_le
  MeasureTheory.freedman_quantile_le
  ```

  The key matrix bound has the shape

  ```lean
  theorem measureReal_exists_le_norm_sum_ge_and_quadVar_le
      (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
      (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm) (hR : 0 ≤ R)
      (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R) (hD_mean : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0)
      (N : ℕ) (ht : 0 ≤ t) (hv : 0 < v) :
      μ.real {ω | ∃ k ≤ N,
          t ≤ ‖∑ j ∈ Finset.range k, D j ω‖ ∧
          ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ v} ≤
        2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + R * t / 3))
  ```

- `PaperLib/Analysis/Matrix/LiebConcavity.lean`
  <https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Analysis/Matrix/LiebConcavity.lean>

  Relevant declarations:

  ```lean
  Matrix.concaveOn_trace_exp_add_cfc_log_real
  Matrix.integral_trace_exp_add_le_real
  Matrix.exp_smul_le_one_add_add_sq
  Matrix.PosSemidef.hadamard
  ```

- `PaperLib/Probability/Concentration/MatrixBernstein/VectorDilation.lean`
  <https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Probability/Concentration/MatrixBernstein/VectorDilation.lean>

**Caveat:** the Lieb file imports `TauCeti.Analysis.Matrix.*` from
<https://github.com/TauCetiProject/TauCeti> at rev
`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`. This is an external dependency, not
mathlib. Porting `MatrixFreedman.lean` therefore means porting/vendoring a sizeable
PaperLib + TauCeti slice, or keeping Matrix Freedman as an explicit `Prop`.

### YuanheZ/lean-stat-learning-theory

- `SLT/RMT/Lieb.lean`
  <https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean>
- `SLT/MatrixInfra/MatCalc.lean` (documented as containing
  `Matrix.lieb_inequality_hdp_5_4_8`)

It uses the same scoped norm idiom:

```lean
open scoped MatrixOrder Matrix.Norms.L2Operator
```

and reduces random-matrix Lieb/Jensen to deterministic Lieb concavity.

### NLA-lib/NLAlib

- `NLAlib/ForMathlib/Probability/Martingale/OptionalStopping.lean`
  <https://github.com/NLA-lib/NLAlib/blob/e282c36b99afb13efedc1739316534864ff26277/NLAlib/ForMathlib/Probability/Martingale/OptionalStopping.lean>

Contains martingale/optional-stopping infrastructure used by matrix concentration
developments, but not a standalone Matrix Freedman theorem in mathlib.

## 4. External usage examples of the L2 norm

### yang-mills-group/OpenAI-YM-20261028

`YM/Complex/Columns.lean`:
<https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Complex/Columns.lean>

```lean
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

lemma unitary_safe (u : U ι) : ‖u.val‖ ≤ 1 := ...
lemma unitary_safe' (u : U ι) : ‖u.valᴴ‖ ≤ 1 :=
  (Matrix.l2_opNorm_conjTranspose _).trans_le (unitary_safe u)

lemma controls (A : M ι) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  ...
```

This is a clean example of `Matrix.toEuclideanCLM` + scoped L2 norm + entrywise
control `‖A i j‖ ≤ ‖A‖`.

## 5. Schur-product bounds

Mathlib has the **PSD** Schur product theorem:

```lean
-- Mathlib/Analysis/Matrix/Order.lean:225
theorem Matrix.PosSemidef.hadamard {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊙ B).PosSemidef
```

It does **not** have the operator-norm Schur multiplier bound. GitHub code search found
an external formalization in
`google-deepmind/formal-papers`:

- `PaperLib/Analysis/Matrix/HadamardProduct.lean`
  <https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Analysis/Matrix/HadamardProduct.lean>

  Key declarations:

  ```lean
  Matrix.l2_opNorm_hadamard_le {𝕜 m n} [RCLike 𝕜] [Fintype m] [Fintype n]
      [DecidableEq n] (A B : Matrix m n 𝕜) :
      ‖A ⊙ B‖ ≤ ‖A‖ * ‖B‖

  Matrix.l2_opNorm_hadamard_le_maxRowEuclideanNorm_mul_maxColEuclideanNorm
      (A B : Matrix m n 𝕜) :
      ‖A ⊙ B‖ ≤ A.maxRowEuclideanNorm * B.maxColEuclideanNorm
  ```

  It also defines `Matrix.diagSelect`, `Matrix.maxRowEuclideanNorm`,
  `Matrix.maxColEuclideanNorm`, and proves the Kronecker spectral multiplicativity
  `Matrix.l2_opNorm_kronecker`.

**Caveat:** this file imports `TauCeti.Analysis.Matrix.L2OpNorm`,
`TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm`, and
`TauCeti.LinearAlgebra.Matrix.SchurComplement`. It is not mathlib. To use
`Matrix.l2_opNorm_hadamard_le` locally, either vendor that TauCeti slice or reprove the
bound. The statement itself is exactly what the degree-closure proof needs if a Schur
multiplier bound is required.

## 6. What is feasible now vs. what must be built

### Feasible now

1. Replace the abstract `MatrixSeminorm` with `matrixL2Seminorm` in
   `EJP/P25_EJP1465/MatrixL2.lean`; it compiles.
2. Use `Matrix.l2_opNorm_mul`, `norm_add_le`, `norm_smul` for the seminorm laws.
3. Use `Matrix.toEuclideanCLM` / `toEuclideanLin` for spectral-norm arguments and
   entrywise bounds (`Matrix.norm_apply_le_l2_opNorm`).
4. Keep Matrix Freedman as a `Prop` hypothesis, matching the current no-axiom pattern.

### Must be built or ported

1. Matrix Freedman/Matrix Bernstein/Lieb concavity: not in mathlib. Porting the
   `formal-papers` module is plausible because the Lean/mathlib revisions match, but
   it pulls in PaperLib + TauCeti.
2. Schur-product operator-norm bound: not found; build.
3. A general finite-dimensional matrix telescoping library: not found; our
   `Bphi_telescoping` is a local pattern. The `formal-papers` MatrixFreedman file is
   the closest external example of matrix predictable quadratic variation and
   telescoping.

## 6a. Explicit `Prop` interfaces added

`EJP/P25_EJP1465/External/Matrix.lean` now records the external inputs as `Prop`
definitions, with source URLs in the doc comments and no axioms:

```lean
EJP.P25_EJP1465.External.MatrixFreedmanStatement
EJP.P25_EJP1465.External.LiebConcavityStatement
EJP.P25_EJP1465.External.SchurOperatorNormStatement
```

The Matrix Freedman interface mirrors
`measureReal_exists_le_norm_sum_ge_and_quadVar_le` with the predictable quadratic
variation left abstract; the Lieb interface mirrors
`Matrix.concaveOn_trace_exp_add_cfc_log_real`; the Schur interface mirrors
`Matrix.l2_opNorm_hadamard_le`. These are hypotheses for downstream work, not asserted
theorems.

## 7. Recommendation

Use `matrixL2Seminorm` immediately for the `Bphi_norm_bound` instantiation. Keep the
Matrix Freedman bound abstract until the rest of the epoch recursion is formalized;
porting the DeepMind formalization is a separate, large dependency decision. Build the
Schur-product bound only if the degree closure actually needs it; the current
pointwise Cauchy–Schwarz route avoids the general Schur multiplier.

## Evidence commands

```text
$ lake env lean check_matrix_norm.lean
Matrix.l2_opNorm_def ...
Matrix.l2_opNorm_mul ...
Matrix.instL2OpNormedRing : NormedRing (Matrix n n 𝕜)
Matrix.toEuclideanCLM : Matrix n n 𝕜 ≃⋆ₐ[𝕜] ...
Matrix.PosSemidef.hadamard ...
Matrix.linfty_opNorm_def ...

$ lake build EJP.P25_EJP1465.MatrixL2
Build completed successfully (6563 jobs).
```
