module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

open scoped BigOperators

public section

namespace EJP.Lib.Probability

/-!
# Total variation distance on a finite type (generic library layer)

For two real-valued functions on a finite type, `tvDist` is half the $\ell^1$
distance. On probability vectors this is the total variation distance. The
definition needs no measure theory and no measurability, which keeps it usable in
statements about finite Markov chains. No paper-specific constants appear here.
-/

/-- Half the $\ell^1$ distance between two real-valued functions on a finite type. -/
@[expose] noncomputable def tvDist {α : Type*} [Fintype α] (μ ν : α → ℝ) : ℝ :=
  (∑ a, |μ a - ν a|) / 2

/-- The distance is nonnegative. -/
theorem tvDist_nonneg {α : Type*} [Fintype α] (μ ν : α → ℝ) : 0 ≤ tvDist μ ν := by
  unfold tvDist
  have h : (0 : ℝ) ≤ ∑ a, |μ a - ν a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  exact div_nonneg h two_pos.le

/-- The distance from a vector to itself vanishes. -/
theorem tvDist_self {α : Type*} [Fintype α] (μ : α → ℝ) : tvDist μ μ = 0 := by
  unfold tvDist
  simp

/-- The distance is symmetric. -/
theorem tvDist_comm {α : Type*} [Fintype α] (μ ν : α → ℝ) : tvDist μ ν = tvDist ν μ := by
  unfold tvDist
  congr 1
  exact Finset.sum_congr rfl fun a _ => abs_sub_comm (μ a) (ν a)

/-- The total variation distance between two probability vectors is at most `1`. -/
theorem tvDist_le_one {α : Type*} [Fintype α] {μ ν : α → ℝ}
    (hμ0 : ∀ a, 0 ≤ μ a) (hν0 : ∀ a, 0 ≤ ν a)
    (hμ1 : ∑ a, μ a = 1) (hν1 : ∑ a, ν a = 1) :
    tvDist μ ν ≤ 1 := by
  unfold tvDist
  have hsum : ∑ a, |μ a - ν a| ≤ 2 := by
    calc ∑ a, |μ a - ν a|
        ≤ ∑ a, (μ a + ν a) := Finset.sum_le_sum fun a _ => by
          calc |μ a - ν a| ≤ |μ a| + |ν a| := abs_sub _ _
            _ = μ a + ν a := by rw [abs_of_nonneg (hμ0 a), abs_of_nonneg (hν0 a)]
      _ = (∑ a, μ a) + ∑ a, ν a := Finset.sum_add_distrib
      _ = 2 := by rw [hμ1, hν1, one_add_one_eq_two]
  have hdiv : (∑ a, |μ a - ν a|) / 2 ≤ 2 / 2 := div_le_div_of_nonneg_right hsum zero_le_two
  simpa using hdiv

end EJP.Lib.Probability
