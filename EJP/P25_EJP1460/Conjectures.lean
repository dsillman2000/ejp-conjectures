module

public import EJP.P25_EJP1460.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Basic

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter Topology
open scoped ENNReal

/-!
# Question 1.5 of Blanc-Renaudie–Cazaux–Conchon-Kerjan–Lions–Singh

The paper *A phase transition for the biased tree-builder random walk*
(Electron. J. Probab. 31 (2026), article no. 23) proves a recurrence/transience
phase transition at `ρ_c = 1 + 2 * leafMean ν`. Question 1.5, p. 5, asks for the
typical height of the walker and of the tree at criticality, suggesting order `√n`
"possibly with logarithmic corrections".

Both quantities need a probability formulation. The walk is null recurrent at `ρ_c`
(Theorem 1.1), so it returns to the root infinitely often almost surely and
`walkerDepth` has no almost-sure eventual lower bound. The tree contains the
walker's path, so `treeHeight` dominates the walker's running maximum; under the
expected diffusive scaling that maximum exceeds every fixed multiple of `√n`
infinitely often almost surely, so an almost-sure two-sided `√n` bound is
unavailable as well.

The primary statements are therefore the exponent forms, which are robust to
logarithmic corrections: `log max(1, height) / log n → 1/2`, in probability for the
walker and almost surely for the tree. The almost-sure tree-height exponent form
(`Question_1_5_tree_height`) is proved in `TBRWSurvivalUpper.lean` as
`question_1_5_tree_height_proved`, and the in-probability walker-depth exponent form
(`Question_1_5_walker_depth`) is proved in `TBRWWalkerDepthConclusion.lean` as
`question_1_5_walker_depth_proved`; the two sharp `√n` bounds remain open
formalization targets. All four assume a finite second leaf moment: the paper states Question
1.5 with a finite mean only, but a heavy-tailed `ν` is expected to change the
exponent, so the literal finite-mean reading is documented separately and not
formalized here.
-/

/-- `log max(1, walkerDepth) / log n`, the height of the walker on a logarithmic scale. -/
@[expose] noncomputable def depthLogRatio (s : TBRWState) (n : ℕ) : ℝ :=
  Real.log (max 1 (walkerDepth s : ℝ)) / Real.log (n : ℝ)

/-- `log max(1, treeHeight) / log n`, the height of the tree on a logarithmic scale. -/
@[expose] noncomputable def heightLogRatio (s : TBRWState) (n : ℕ) : ℝ :=
  Real.log (max 1 (treeHeight s : ℝ)) / Real.log (n : ℝ)

/-- **Question 1.5, walker height, exponent form.** At the critical bias, the
walker's distance from the root has exponent `1/2` in probability:
`log max(1, walkerDepth) / log n → 1/2` in probability. Proved in
`TBRWWalkerDepthConclusion.lean` as `question_1_5_walker_depth_proved`. -/
@[expose] def Question_1_5_walker_depth : Prop :=
  ∀ (ν : PMF ℕ), ν 0 < 1 → leafMean ν ≠ ∞ → leafSecondMoment ν ≠ ∞ →
    ∀ (ρ : ℝ), 0 < ρ → ρ = 1 + 2 * (leafMean ν).toReal →
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ =>
          (tbrwTrajectory ρ ν
            {x | ε ≤ |depthLogRatio (x n) n - 1 / 2|}).toReal) atTop (𝓝 0)

/-- **Question 1.5, tree height, exponent form.** At the critical bias, the tree
height has exponent `1/2` almost surely: `log max(1, treeHeight) / log n → 1/2`
almost surely. Proved in `TBRWSurvivalUpper.lean` as
`question_1_5_tree_height_proved`. -/
@[expose] def Question_1_5_tree_height : Prop :=
  ∀ (ν : PMF ℕ), ν 0 < 1 → leafMean ν ≠ ∞ → leafSecondMoment ν ≠ ∞ →
    ∀ (ρ : ℝ), 0 < ρ → ρ = 1 + 2 * (leafMean ν).toReal →
      ∀ᵐ x ∂(tbrwTrajectory ρ ν),
        Tendsto (fun n : ℕ => heightLogRatio (x n) n) atTop (𝓝 (1 / 2))

/-- **Question 1.5, walker height, sharp form.** At the critical bias, the walker's
distance from the root is of order `√n` in probability. This is the stronger
companion to `Question_1_5_walker_depth`. -/
@[expose] def Question_1_5_walker_depth_sqrt : Prop :=
  ∀ (ν : PMF ℕ), ν 0 < 1 → leafMean ν ≠ ∞ → leafSecondMoment ν ≠ ∞ →
    ∀ (ρ : ℝ), 0 < ρ → ρ = 1 + 2 * (leafMean ν).toReal →
      ∀ ε : ℝ, 0 < ε →
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
          ∀ᶠ n : ℕ in atTop,
            1 - ε ≤ (tbrwTrajectory ρ ν
              {x | c₁ * Real.sqrt (n : ℝ) ≤ (walkerDepth (x n) : ℝ) ∧
                   (walkerDepth (x n) : ℝ) ≤ c₂ * Real.sqrt (n : ℝ)}).toReal

/-- **Question 1.5, tree height, sharp form.** At the critical bias, the height of
the tree is of order `√n` in probability. This is the stronger companion to
`Question_1_5_tree_height`. -/
@[expose] def Question_1_5_tree_height_sqrt : Prop :=
  ∀ (ν : PMF ℕ), ν 0 < 1 → leafMean ν ≠ ∞ → leafSecondMoment ν ≠ ∞ →
    ∀ (ρ : ℝ), 0 < ρ → ρ = 1 + 2 * (leafMean ν).toReal →
      ∀ ε : ℝ, 0 < ε →
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
          ∀ᶠ n : ℕ in atTop,
            1 - ε ≤ (tbrwTrajectory ρ ν
              {x | c₁ * Real.sqrt (n : ℝ) ≤ (treeHeight (x n) : ℝ) ∧
                   (treeHeight (x n) : ℝ) ≤ c₂ * Real.sqrt (n : ℝ)}).toReal

end EJP.P25_EJP1460
