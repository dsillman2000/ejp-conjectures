module

public import EJP.P25_EJP1465.NearBoundaryExit

open scoped BigOperators

public section

namespace EJP.P25_EJP1465

/-!
# Numerical schedule for the near-boundary exit and the epoch bootstrap

This module isolates the pure arithmetic of the `hMain` schedule: the choice of `η` that
makes the Part C bound smaller than `δ/4`, and the choice of the epoch length `L` that keeps
the endpoint density above the floor `ε/2`.
-/

/-- The Part C error constant `C = 2 + 1536/(qε)`. -/
noncomputable def scheduleC (q ε : ℝ) : ℝ := 2 + 1536 / (q * ε)

theorem scheduleC_pos {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) : 0 < scheduleC q ε := by
  unfold scheduleC
  positivity

/-- **The `η` choice.** For every `δ > 0` there is `η > 0` with `η ≤ e⁻²`, `η ≤ 1/16`,
`√η ≤ ε/64`, and `C√η ≤ δ/4`, where `C = 2 + 1536/(qε)`. -/
theorem exists_eta_schedule (q ε δ : ℝ) (hq : 0 < q) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ Real.exp (-2) ∧ η ≤ 1 / 16 ∧
      Real.sqrt η ≤ ε / 64 ∧ scheduleC q ε * Real.sqrt η ≤ δ / 4 := by
  set C : ℝ := scheduleC q ε with hC
  have hCpos : 0 < C := scheduleC_pos hq hε
  set a : ℝ := min (min (Real.exp (-2)) (1 / 16)) (min ((ε / 64) ^ 2) ((δ / (4 * C)) ^ 2))
    with ha
  have ha0 : 0 < a := by
    rw [ha]
    apply lt_min
    · exact lt_min (Real.exp_pos _) (by norm_num)
    · exact lt_min (by positivity) (by positivity)
  have hae : a ≤ Real.exp (-2) := (min_le_left _ _).trans (min_le_left _ _)
  have ha16 : a ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have haε : a ≤ (ε / 64) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have haδ : a ≤ (δ / (4 * C)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hε64 : (0 : ℝ) ≤ ε / 64 := by positivity
  have hδ4 : (0 : ℝ) ≤ δ / (4 * C) := by positivity
  refine ⟨a, ha0, hae, ha16, ?_, ?_⟩
  · calc Real.sqrt a ≤ Real.sqrt ((ε / 64) ^ 2) := Real.sqrt_le_sqrt haε
      _ = ε / 64 := Real.sqrt_sq hε64
  · calc C * Real.sqrt a ≤ C * Real.sqrt ((δ / (4 * C)) ^ 2) := by
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt haδ) (le_of_lt hCpos)
      _ = C * (δ / (4 * C)) := by rw [Real.sqrt_sq hδ4]
      _ = δ / 4 := by field_simp

end EJP.P25_EJP1465
