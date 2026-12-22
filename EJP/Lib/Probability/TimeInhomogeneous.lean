module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

open scoped BigOperators

public section

namespace EJP.Lib.Probability

/-!
# Time-inhomogeneous kernels on a finite type (generic library layer)

A time-inhomogeneous kernel is a family `K : ℕ → V → V → ℝ` of transition
weights. `timeInhomogLaw K t x` is the law after `t` steps started at `x`. The
definition is a finite recursion over `t` and needs no measure theory.

Nothing here mentions conductances, cycles or any problem-specific object; the
cycle layer in `EJP.Lib.FinGraph.Cycle` instantiates it.
-/

/-- The law at time `t` of the chain started at `x` and driven by `(K s)_{s < t}`. -/
@[expose] noncomputable def timeInhomogLaw {V : Type*} [Fintype V] [DecidableEq V]
    (K : ℕ → V → V → ℝ) : ℕ → V → V → ℝ
  | 0, x, y => if y = x then 1 else 0
  | t + 1, x, z => ∑ y, timeInhomogLaw K t x y * K t y z

/-- If `K` is entrywise nonnegative, then `timeInhomogLaw K t x z ≥ 0`. -/
theorem timeInhomogLaw_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (K : ℕ → V → V → ℝ) (hK0 : ∀ t x y, 0 ≤ K t x y)
    (t : ℕ) (x z : V) : 0 ≤ timeInhomogLaw K t x z := by
  induction t generalizing z with
  | zero =>
    simp only [timeInhomogLaw]
    split_ifs <;> norm_num
  | succ t ih =>
    simp only [timeInhomogLaw]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (ih y) (hK0 t y z)

/-- If each row of `K` sums to `1`, then `timeInhomogLaw K t x` sums to `1`. -/
theorem timeInhomogLaw_sum {V : Type*} [Fintype V] [DecidableEq V]
    (K : ℕ → V → V → ℝ) (hK1 : ∀ t x, ∑ y, K t x y = 1)
    (t : ℕ) (x : V) : ∑ z, timeInhomogLaw K t x z = 1 := by
  induction t with
  | zero => simp [timeInhomogLaw]
  | succ t ih =>
    simp only [timeInhomogLaw]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hK1 t _, mul_one]
    exact ih

/-- Union bound for exiting a set `S : Finset V` by time `t` when starting at `x ∈ S`. -/
theorem timeInhomogLaw_exit_le {V : Type*} [Fintype V] [DecidableEq V]
    (K : ℕ → V → V → ℝ) (hK0 : ∀ t x y, 0 ≤ K t x y) (hK1 : ∀ t x, ∑ y, K t x y = 1)
    (S : Finset V) {x : V} (hx : x ∈ S) (t : ℕ) :
    ∑ z ∈ Sᶜ, timeInhomogLaw K t x z ≤
      ∑ s ∈ Finset.range t, ∑ u ∈ S, timeInhomogLaw K s x u * ∑ z ∈ Sᶜ, K s u z := by
  induction t with
  | zero =>
    simp only [timeInhomogLaw, Finset.range_zero, Finset.sum_empty]
    have hsum : ∑ z ∈ Sᶜ, (if z = x then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hne : z ≠ x := fun h => (Finset.mem_compl.mp hz) (h ▸ hx)
      simp [hne]
    exact hsum.le
  | succ t ih =>
    rw [Finset.sum_range_succ]
    simp only [timeInhomogLaw]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_add_sum_compl S (fun u => timeInhomogLaw K t x u * ∑ z ∈ Sᶜ, K t u z)]
    have hcompl : ∑ u ∈ Sᶜ, timeInhomogLaw K t x u * ∑ z ∈ Sᶜ, K t u z ≤
        ∑ u ∈ Sᶜ, timeInhomogLaw K t x u := by
      refine Finset.sum_le_sum fun u _ => ?_
      have hle1 : ∑ z ∈ Sᶜ, K t u z ≤ 1 := by
        calc ∑ z ∈ Sᶜ, K t u z ≤ ∑ z, K t u z :=
              Finset.sum_le_univ_sum_of_nonneg fun z => hK0 t u z
          _ = 1 := hK1 t u
      exact mul_le_of_le_one_right (timeInhomogLaw_nonneg K hK0 t x u) hle1
    rw [add_comm]
    exact add_le_add (le_trans hcompl ih) le_rfl

end EJP.Lib.Probability
