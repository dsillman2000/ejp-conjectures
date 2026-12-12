module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import EJP.Lib.Probability.TimeInhomogeneous
public import EJP.Lib.Probability.TotalVariation

open scoped BigOperators

open EJP.Lib.Probability

public section

namespace EJP.Lib.FinGraph.Cycle

/-!
# Time-inhomogeneous conductances on the cycle (generic library layer)

A conductance family on $V_N = \mathbb{Z}/N\mathbb{Z}$ gives, at each time $t$, an
edge weight $c_t(x,y)$. The associated reversible measure is
$\pi_t(x) = \sum_y c_t(x,y)$, and the lazy chain is
$K_t = \tfrac12(I + P_t)$ with $P_t(x,y) = c_t(x,y)/\pi_t(x)$.

This layer states nothing about any particular paper: it only provides the cycle,
its conductance families, the resulting laws and their support hypotheses. No
paper-specific constant appears here.
-/

/-- A time-indexed conductance family on the cycle $\mathbb{Z}/N\mathbb{Z}$. -/
abbrev CondFamily (N : ℕ) := ℕ → ZMod N → ZMod N → ℝ

/-- The reversible mass $\pi_t(x) = \sum_y c_t(x,y)$. -/
@[expose] def mass {N : ℕ} [NeZero N] (c : CondFamily N) (t : ℕ) (x : ZMod N) : ℝ :=
  ∑ y, c t x y

/-- The lazy kernel $K_t = \tfrac12(I + P_t)$, with $P_t(x,y) = c_t(x,y)/\pi_t(x)$. -/
@[expose] noncomputable def lazyKernel {N : ℕ} [NeZero N] (c : CondFamily N) (t : ℕ)
    (x y : ZMod N) : ℝ :=
  (if x = y then 1 / 2 else 0) + c t x y / (2 * mass c t x)

/-- The law at time $t$ of the chain started at `x`, obtained from the generic
time-inhomogeneous iteration applied to the lazy kernel. -/
@[expose] noncomputable def lawAt {N : ℕ} [NeZero N] (c : CondFamily N) :
    ℕ → ZMod N → ZMod N → ℝ :=
  timeInhomogLaw (lazyKernel c)

/-- Every conductance is nonnegative. -/
@[expose] def Nonnegative {N : ℕ} (c : CondFamily N) : Prop := ∀ t x y, 0 ≤ c t x y

/-- The masses are strictly positive, so the kernels are probability kernels. -/
@[expose] def PositiveMass {N : ℕ} [NeZero N] (c : CondFamily N) : Prop := ∀ t x, 0 < mass c t x

/-- A uniform lower bound `eps <= c_t(x,y)` on the nearest-neighbour edges. This is
what rules out disconnection and arbitrarily thin bottlenecks: without it the cycle
can be split into zero-conductance blocks. -/
@[expose] def EdgeLowerBound {N : ℕ} (c : CondFamily N) (eps : ℝ) : Prop :=
  ∀ t x y, y - x = 1 ∨ x - y = 1 → eps ≤ c t x y

/-- The conductances are symmetric in their two space arguments. -/
@[expose] def Symmetric {N : ℕ} (c : CondFamily N) : Prop := ∀ t x y, c t x y = c t y x

/-- Conductance is carried by the nearest-neighbour edges of the cycle. -/
@[expose] def EdgeSupported {N : ℕ} (c : CondFamily N) : Prop :=
  ∀ t x y, c t x y ≠ 0 → y - x = 1 ∨ x - y = 1

/-- The conductances are non-decreasing in time, edge by edge. -/
@[expose] def Nondecreasing {N : ℕ} (c : CondFamily N) : Prop := ∀ t x y, c t x y ≤ c (t + 1) x y

/-- An edge lower bound together with nonnegativity forces every vertex mass to be
positive, so the lazy kernel is a probability kernel at every time. -/
theorem mass_pos {N : ℕ} [NeZero N] (c : CondFamily N) {eps : ℝ} (heps : 0 < eps)
    (hnn : Nonnegative c) (hlow : EdgeLowerBound c eps) (t : ℕ) (x : ZMod N) :
    0 < mass c t x := by
  have hmem : x + 1 ∈ (Finset.univ : Finset (ZMod N)) := Finset.mem_univ _
  have hsum : c t x (x + 1) ≤ mass c t x :=
    Finset.single_le_sum (fun y _ => hnn t x y) hmem
  have hedge : eps ≤ c t x (x + 1) := hlow t x (x + 1) (Or.inl (by simp))
  exact lt_of_lt_of_le (lt_of_lt_of_le heps hedge) hsum

/-- Each row of the lazy kernel sums to `1` whenever the vertex mass is positive. -/
theorem lazyKernel_sum {N : ℕ} [NeZero N] (c : CondFamily N) (t : ℕ) (x : ZMod N)
    (hm : 0 < mass c t x) : ∑ y, lazyKernel c t x y = 1 := by
  simp only [lazyKernel, Finset.sum_add_distrib]
  have h1 : (∑ y : ZMod N, if x = y then (1 / 2 : ℝ) else 0) = 1 / 2 := by
    simp
  have h2 : (∑ y : ZMod N, c t x y / (2 * mass c t x)) = 1 / 2 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    change mass c t x / (2 * mass c t x) = 1 / 2
    rw [div_mul_eq_div_div_swap, div_self hm.ne', one_div]
  rw [h1, h2, add_halves]

/-- The lazy kernel is entrywise nonnegative under `Nonnegative c` and positive mass. -/
theorem lazyKernel_nonneg {N : ℕ} [NeZero N] (c : CondFamily N)
    (hnn : Nonnegative c) (t : ℕ) (x y : ZMod N) (hm : 0 < mass c t x) :
    0 ≤ lazyKernel c t x y := by
  unfold lazyKernel
  refine add_nonneg (by split_ifs <;> norm_num) ?_
  exact div_nonneg (hnn t x y) (mul_nonneg zero_le_two hm.le)

/-- The time-`t` law sums to `1` under `PositiveMass c`. -/
theorem lawAt_sum {N : ℕ} [NeZero N] (c : CondFamily N)
    (hpm : PositiveMass c) (t : ℕ) (x : ZMod N) :
    ∑ z, lawAt c t x z = 1 := by
  induction t with
  | zero =>
    simp [lawAt, timeInhomogLaw]
  | succ t ih =>
    simp only [lawAt, timeInhomogLaw]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, lazyKernel_sum c t _ (hpm t _), mul_one]
    exact ih

/-- The time-`t` law is entrywise nonnegative under `Nonnegative c` and `PositiveMass c`. -/
theorem lawAt_nonneg {N : ℕ} [NeZero N] (c : CondFamily N)
    (hnn : Nonnegative c) (hpm : PositiveMass c) (t : ℕ) (x z : ZMod N) :
    0 ≤ lawAt c t x z := by
  induction t generalizing z with
  | zero =>
    simp only [lawAt, timeInhomogLaw]
    split_ifs <;> norm_num
  | succ t ih =>
    simp only [lawAt, timeInhomogLaw]
    exact Finset.sum_nonneg fun y _ =>
      mul_nonneg (ih y) (lazyKernel_nonneg c hnn t y z (hpm t y))

/-- The total variation distance between two time-`t` laws is at most `1`. -/
theorem tvDist_lawAt_le_one {N : ℕ} [NeZero N] (c : CondFamily N)
    (hnn : Nonnegative c) (hpm : PositiveMass c) (t : ℕ) (x y : ZMod N) :
    tvDist (lawAt c t x) (lawAt c t y) ≤ 1 :=
  tvDist_le_one (lawAt_nonneg c hnn hpm t x) (lawAt_nonneg c hnn hpm t y)
    (lawAt_sum c hpm t x) (lawAt_sum c hpm t y)

end EJP.Lib.FinGraph.Cycle
