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
statements about finite Markov chains. No problem-specific constants appear here.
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

/-- Lower bound on total variation distance from the mass difference on an event `S`. -/
theorem tvDist_ge_sub_mem {α : Type*} [Fintype α] [DecidableEq α] {μ ν : α → ℝ}
    (hμ1 : ∑ a, μ a = 1) (hν1 : ∑ a, ν a = 1) (S : Finset α) :
    (∑ a ∈ S, μ a) - (∑ a ∈ S, ν a) ≤ tvDist μ ν := by
  unfold tvDist
  have hS : ∑ a ∈ S, (μ a - ν a) ≤ ∑ a ∈ S, |μ a - ν a| :=
    Finset.sum_le_sum fun a _ => le_abs_self _
  have hSc : ∑ a ∈ Sᶜ, (ν a - μ a) ≤ ∑ a ∈ Sᶜ, |μ a - ν a| :=
    Finset.sum_le_sum fun a _ => by rw [abs_sub_comm]; exact le_abs_self _
  have hsplit_abs : ∑ a, |μ a - ν a| =
      (∑ a ∈ S, |μ a - ν a|) + ∑ a ∈ Sᶜ, |μ a - ν a| :=
    (Finset.sum_add_sum_compl S fun a => |μ a - ν a|).symm
  have hsplit_μ : (∑ a ∈ S, μ a) + ∑ a ∈ Sᶜ, μ a = 1 := by
    rw [Finset.sum_add_sum_compl, hμ1]
  have hsplit_ν : (∑ a ∈ S, ν a) + ∑ a ∈ Sᶜ, ν a = 1 := by
    rw [Finset.sum_add_sum_compl, hν1]
  have h1 : ∑ a ∈ S, (μ a - ν a) = (∑ a ∈ S, μ a) - ∑ a ∈ S, ν a :=
    Finset.sum_sub_distrib _ _
  have h2 : ∑ a ∈ Sᶜ, (ν a - μ a) = (∑ a ∈ Sᶜ, ν a) - ∑ a ∈ Sᶜ, μ a :=
    Finset.sum_sub_distrib _ _
  have hSc_eq : (∑ a ∈ Sᶜ, ν a) - ∑ a ∈ Sᶜ, μ a = (∑ a ∈ S, μ a) - ∑ a ∈ S, ν a := by
    rw [eq_sub_of_add_eq' hsplit_ν, eq_sub_of_add_eq' hsplit_μ, sub_sub_sub_cancel_left]
  have hcomb : 2 * ((∑ a ∈ S, μ a) - (∑ a ∈ S, ν a)) ≤ ∑ a, |μ a - ν a| := by
    rw [two_mul, hsplit_abs]
    calc (∑ a ∈ S, μ a) - ∑ a ∈ S, ν a + ((∑ a ∈ S, μ a) - ∑ a ∈ S, ν a)
        = (∑ a ∈ S, (μ a - ν a)) + ∑ a ∈ Sᶜ, (ν a - μ a) := by rw [h1, h2, hSc_eq]
      _ ≤ (∑ a ∈ S, |μ a - ν a|) + ∑ a ∈ Sᶜ, |μ a - ν a| := add_le_add hS hSc
  have hdiv : 2 * ((∑ a ∈ S, μ a) - (∑ a ∈ S, ν a)) / 2 ≤ (∑ a, |μ a - ν a|) / 2 :=
    div_le_div_of_nonneg_right hcomb zero_le_two
  simpa [mul_div_cancel_left₀ _ (two_ne_zero)] using hdiv

/-- If `μ` puts at most `p` mass outside `S` and `ν` puts at most `q` mass inside `S`,
then `tvDist μ ν ≥ 1 - (p + q)`. -/
theorem tvDist_ge_one_sub_compl {α : Type*} [Fintype α] [DecidableEq α] {μ ν : α → ℝ}
    (hμ1 : ∑ a, μ a = 1) (hν1 : ∑ a, ν a = 1) (S : Finset α) {p q : ℝ}
    (hp : ∑ a ∈ Sᶜ, μ a ≤ p) (hq : ∑ a ∈ S, ν a ≤ q) :
    1 - (p + q) ≤ tvDist μ ν := by
  have hsplit_μ : (∑ a ∈ S, μ a) + ∑ a ∈ Sᶜ, μ a = 1 := by
    rw [Finset.sum_add_sum_compl, hμ1]
  have hS_μ : 1 - p ≤ ∑ a ∈ S, μ a := by
    rw [eq_sub_of_add_eq hsplit_μ]
    exact sub_le_sub_left hp 1
  have hmain := tvDist_ge_sub_mem hμ1 hν1 S
  calc 1 - (p + q) = (1 - p) - q := by rw [sub_add_eq_sub_sub]
    _ ≤ (∑ a ∈ S, μ a) - ∑ a ∈ S, ν a := sub_le_sub hS_μ hq
    _ ≤ tvDist μ ν := hmain

/-- **Expectations differ by at most twice the distance.** For an observable with values
in `[0,1]`, two vectors that are close in total variation have close expectations:

`|sum a, mu a * f a - sum a, nu a * f a| <= 2 * tvDist mu nu`.

This is the bridge from a drift/telescoping bound on a `[0,1]`-valued cut potential to a
lower bound on the total variation distance between two laws. -/
theorem abs_sum_mul_sub_le_two_tvDist {α : Type*} [Fintype α] (μ ν : α → ℝ) (f : α → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    |∑ a, μ a * f a - ∑ a, ν a * f a| ≤ 2 * tvDist μ ν := by
  have hsub : ∑ a, μ a * f a - ∑ a, ν a * f a = ∑ a, (μ a - ν a) * f a := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [sub_mul]
  have hexp : (2 : ℝ) * tvDist μ ν = ∑ a, |μ a - ν a| := by
    unfold tvDist
    rw [mul_comm]
    exact div_mul_cancel₀ _ two_ne_zero
  calc |∑ a, μ a * f a - ∑ a, ν a * f a|
      = |∑ a, (μ a - ν a) * f a| := by rw [hsub]
    _ ≤ ∑ a, |(μ a - ν a) * f a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |μ a - ν a| := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul]
        have hle : |f a| ≤ 1 := by
          rw [abs_of_nonneg (hf0 a)]
          exact hf1 a
        exact mul_le_of_le_one_right (abs_nonneg _) hle
    _ = 2 * tvDist μ ν := hexp.symm

end EJP.Lib.Probability
