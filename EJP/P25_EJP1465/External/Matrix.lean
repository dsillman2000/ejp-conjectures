module

public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Order
public import EJP.P25_EJP1465.MatrixL2

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

public section

namespace EJP.P25_EJP1465.External

/-!
# Cited external inputs: Matrix Freedman, Lieb concavity, Schur multiplier

These are **explicit `Prop` interfaces**, not axioms and not proofs. They record the
statements we would consume from external Lean 4 developments, with links to the
sources. Nothing here asserts the propositions; downstream theorems must take them as
hypotheses.

Sources (same Lean `v4.36.0` and mathlib rev `fc4f59e...` as this project):

* Matrix Freedman:
  <https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Probability/Martingale/MatrixFreedman.lean>
* Lieb concavity:
  <https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Analysis/Matrix/LiebConcavity.lean>
* General operator-norm Schur multiplier:
  <https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Analysis/Matrix/HadamardProduct.lean>
* Alternative Lieb/random-matrix development:
  <https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean>

The external Matrix Freedman and Lieb files depend on the TauCeti library
(<https://github.com/TauCetiProject/TauCeti>), so they are not imported here.
-/

/-- **Matrix Freedman (external input).** The finite-horizon norm form of Tropp's
Matrix Freedman inequality, with the predictable quadratic variation left abstract as
`quadVar`. This mirrors
`MeasureTheory.measureReal_exists_le_norm_sum_ge_and_quadVar_le` in
`PaperLib/Probability/Martingale/MatrixFreedman.lean`; that file defines `quadVar` as
`MeasureTheory.matrixPredictableQuadVar`. -/
def MatrixFreedmanStatement : Prop :=
  ∀ {Ω : Type*} (d : ℕ) [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    (D : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (quadVar : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (R v t : ℝ) (N : ℕ),
    (∀ k, StronglyMeasurable[ℱ (k + 1)] (D k)) →
    (∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm) →
    0 ≤ R →
    (∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R) →
    (∀ k, μ[D k | ℱ k] =ᵐ[μ] 0) →
    0 ≤ t → 0 < v →
    μ.real {ω | ∃ k ≤ N,
        t ≤ ‖∑ j ∈ Finset.range k, D j ω‖ ∧ ‖quadVar k ω‖ ≤ v} ≤
      2 * (d : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + R * t / 3))

/-- **Lieb concavity (external input).** For symmetric real `H`, the map
`P ↦ trace (exp (H + P))` is concave on positive-definite matrices. This mirrors
`Matrix.concaveOn_trace_exp_add_cfc_log_real` and
`Matrix.integral_trace_exp_add_le_real` in
`PaperLib/Analysis/Matrix/LiebConcavity.lean`. -/
def LiebConcavityStatement : Prop :=
  ∀ {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ),
    H.IsSymm →
      ConcaveOn ℝ {P : Matrix n n ℝ | P.PosDef}
        (fun P => Matrix.trace (NormedSpace.exp (H + P)))

/-- **General operator-norm Schur multiplier (external input).** The spectral-norm
Hadamard bound `‖A ⊙ B‖ ≤ ‖A‖ ‖B‖`. This mirrors `Matrix.l2_opNorm_hadamard_le` in
`PaperLib/Analysis/Matrix/HadamardProduct.lean`; the rank-one case is proved locally in
`EJP/P25_EJP1465/MatrixL2.lean`. -/
def SchurOperatorNormStatement : Prop :=
  ∀ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ), ‖Matrix.hadamard A B‖ ≤ ‖A‖ * ‖B‖

end EJP.P25_EJP1465.External
