module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

open scoped BigOperators

public section

namespace EJP.Lib.Analysis

/-!
# Monotone-weight summation bound (generic library layer)

For a nonincreasing nonnegative weight `w` and a bounded sequence `u` with
`0 <= u t <= B`, the weighted sum of the increments of `u` is at most `B * w 0`:

`sum_{t < T} w t * (u (t+1) - u t) <= B * w 0`.

The proof introduces the potential `phi t = w t * (B - u t)` and shows termwise
`w t * (u (t+1) - u t) <= phi t - phi (t+1)`, whose right side telescopes. This is
the Abel/summation-by-parts step in the double-barbell occupation bound: the
(widely negative) interior drift of the quadratic arc potential is absorbed by the
telescoping, leaving only the boundary contribution.
-/

/-- **Monotone-weight summation bound.** If `w >= 0` is nonincreasing, `0 <= u t <= B`
for all `t`, then `sum_{t < T} w t * (u (t+1) - u t) <= B * w 0`. -/
theorem sum_mul_sub_le {w u : ℕ → ℝ} {B : ℝ}
    (hw : ∀ t, 0 ≤ w t) (hwmono : ∀ t, w (t + 1) ≤ w t)
    (hu0 : ∀ t, 0 ≤ u t) (huB : ∀ t, u t ≤ B) (T : ℕ) :
    ∑ t ∈ Finset.range T, w t * (u (t + 1) - u t) ≤ B * w 0 := by
  have hterm : ∀ t : ℕ,
      w t * (u (t + 1) - u t) ≤
        w t * (B - u t) - w (t + 1) * (B - u (t + 1)) := by
    intro t
    have h1 : 0 ≤ w t - w (t + 1) := by linarith [hwmono t]
    have h2 : 0 ≤ B - u (t + 1) := by linarith [huB (t + 1)]
    nlinarith [mul_nonneg h1 h2]
  calc ∑ t ∈ Finset.range T, w t * (u (t + 1) - u t)
      ≤ ∑ t ∈ Finset.range T,
          (w t * (B - u t) - w (t + 1) * (B - u (t + 1))) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = w 0 * (B - u 0) - w T * (B - u T) := by
        have h := Finset.sum_range_sub (fun t => w t * (B - u t)) T
        have h' : ∑ t ∈ Finset.range T,
            (w t * (B - u t) - w (t + 1) * (B - u (t + 1)))
            = -(∑ t ∈ Finset.range T,
              (w (t + 1) * (B - u (t + 1)) - w t * (B - u t))) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun t _ => by rw [neg_sub]
        rw [h', h]
        linarith
    _ ≤ w 0 * (B - u 0) := by
        have h : 0 ≤ w T * (B - u T) := mul_nonneg (hw T) (by linarith [huB T])
        linarith
    _ ≤ B * w 0 := by
        have h1 : B - u 0 ≤ B := by linarith [hu0 0]
        have h2 : w 0 * (B - u 0) ≤ w 0 * B :=
          mul_le_mul_of_nonneg_left h1 (hw 0)
        linarith

end EJP.Lib.Analysis
