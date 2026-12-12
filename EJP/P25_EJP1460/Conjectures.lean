module

public import EJP.P25_EJP1460.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Basic

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter
open scoped ENNReal

/-!
# Question 1.5 of Blanc-Renaudie–Cazaux–Conchon-Kerjan–Lions–Singh

The paper *A phase transition for the biased tree-builder random walk*
(Electron. J. Probab. 31 (2026), article no. 23) proves a recurrence/transience
phase transition at `ρ_c = 1 + 2 * leafMean ν`. Question 1.5, p. 5, asks for the
typical height of the walker and of the tree at criticality.

The walk is null recurrent at `ρ_c` (Theorem 1.1), so it returns to the root
infinitely often almost surely; `walkerDepth` therefore has no almost-sure eventual
lower bound. The tree contains the walker's path, so `treeHeight` dominates the
walker's running maximum; under the expected diffusive scaling that maximum has
logarithmic fluctuations above every fixed multiple of `√n` almost surely, so an
almost-sure two-sided `√n` bound is also unavailable. Both statements are therefore
formulated in probability.

Both statements are left open: the paper proves critical null recurrence but no
critical exponent or limit law.
-/

/-- **Question 1.5, walker height.** At the critical bias `ρ = 1 + 2 * leafMean ν`,
the walker's distance from the root is of order `√n` in probability: for every
`ε > 0` there are constants `0 < c₁ ≤ c₂` such that, eventually,
`ℙ(c₁√n ≤ walkerDepth(x n) ≤ c₂√n) ≥ 1 - ε`. -/
@[expose] def Question_1_5_walker_depth : Prop :=
  ∀ (ν : PMF ℕ), ν 0 < 1 → leafMean ν ≠ ∞ →
    ∀ (ρ : ℝ), 0 < ρ → ρ = 1 + 2 * (leafMean ν).toReal →
      ∀ ε : ℝ, 0 < ε →
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
          ∀ᶠ n : ℕ in atTop,
            1 - ε ≤ (tbrwTrajectory ρ ν
              {x | c₁ * Real.sqrt (n : ℝ) ≤ (walkerDepth (x n) : ℝ) ∧
                   (walkerDepth (x n) : ℝ) ≤ c₂ * Real.sqrt (n : ℝ)}).toReal

/-- **Question 1.5, tree height.** At the critical bias `ρ = 1 + 2 * leafMean ν`,
the height of the tree is of order `√n` in probability: for every `ε > 0` there are
constants `0 < c₁ ≤ c₂` such that, eventually,
`ℙ(c₁√n ≤ treeHeight(T n) ≤ c₂√n) ≥ 1 - ε`. -/
@[expose] def Question_1_5_tree_height : Prop :=
  ∀ (ν : PMF ℕ), ν 0 < 1 → leafMean ν ≠ ∞ →
    ∀ (ρ : ℝ), 0 < ρ → ρ = 1 + 2 * (leafMean ν).toReal →
      ∀ ε : ℝ, 0 < ε →
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
          ∀ᶠ n : ℕ in atTop,
            1 - ε ≤ (tbrwTrajectory ρ ν
              {x | c₁ * Real.sqrt (n : ℝ) ≤ (treeHeight (x n) : ℝ) ∧
                   (treeHeight (x n) : ℝ) ≤ c₂ * Real.sqrt (n : ℝ)}).toReal

end EJP.P25_EJP1460
