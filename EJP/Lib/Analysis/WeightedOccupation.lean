module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic

open scoped BigOperators

public section

namespace EJP.Lib.Analysis

/-!
# Weighted occupation comparison (generic library layer)

For a nonincreasing weight `w` and a monotone time change `T` with `T 0 = 0`, the
weighted occupation of the fine time scale up to `T n` is at most the weighted
occupation of the coarse time scale, where each coarse step is charged the whole
block of fine steps it covers.

This is the finite-sum core of the excursion argument for the double-barbell
family: with `T j` the `j`-th jump time of a trace chain and `w s = 1/(s^alpha+1)`,
it converts `sum_s 1{X_s in boundary}/(s^alpha+1)` into
`sum_j 1{Z_j in boundary} H_j/(j^alpha+1)`. No probability is involved.
-/

/-- **Weighted occupation comparison.** If `w` is nonincreasing and `T` is monotone
with `T 0 = 0`, then

`sum_{s < T n} w s <= sum_{j < n} (T (j+1) - T j) * w (T j)`.

Each block `[T j, T (j+1))` is charged at its left endpoint, where `w` is largest. -/
theorem sum_range_le_weighted {w : ℕ → ℝ} {T : ℕ → ℕ}
    (hw : ∀ a b, a ≤ b → w b ≤ w a) (hT0 : T 0 = 0) (hT : Monotone T) (n : ℕ) :
    ∑ s ∈ Finset.range (T n), w s ≤
      ∑ j ∈ Finset.range n, (((T (j + 1) - T j : ℕ)) : ℝ) * w (T j) := by
  induction n with
  | zero => simp [hT0]
  | succ n ih =>
    have hle : T n ≤ T (n + 1) := hT (Nat.le_succ n)
    have hsub : T (n + 1) = T n + (T (n + 1) - T n) := (Nat.add_sub_cancel' hle).symm
    have hblock : ∑ i ∈ Finset.range (T (n + 1) - T n), w (T n + i) ≤
        (((T (n + 1) - T n : ℕ)) : ℝ) * w (T n) := by
      calc ∑ i ∈ Finset.range (T (n + 1) - T n), w (T n + i)
          ≤ ∑ i ∈ Finset.range (T (n + 1) - T n), w (T n) := by
            refine Finset.sum_le_sum ?_
            intro i _
            exact hw (T n) (T n + i) (Nat.le_add_right _ _)
        _ = (((T (n + 1) - T n : ℕ)) : ℝ) * w (T n) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    conv_lhs => rw [hsub, Finset.sum_range_add]
    rw [Finset.sum_range_succ]
    exact add_le_add ih hblock

end EJP.Lib.Analysis
