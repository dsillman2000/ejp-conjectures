module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

open scoped BigOperators

public section

namespace EJP.Lib.Probability

/-!
# Time-inhomogeneous kernels on a finite type (generic library layer)

A time-inhomogeneous kernel is a family `K : ℕ → V → V → ℝ` of transition
weights. `timeInhomogLaw K t x` is the law after `t` steps started at `x`. The
definition is a finite recursion over `t` and needs no measure theory.

Nothing here mentions conductances, cycles or any paper-specific object; the
cycle layer in `EJP.Lib.FinGraph.Cycle` instantiates it.
-/

/-- The law at time `t` of the chain started at `x` and driven by `(K s)_{s < t}`. -/
@[expose] noncomputable def timeInhomogLaw {V : Type*} [Fintype V] [DecidableEq V]
    (K : ℕ → V → V → ℝ) : ℕ → V → V → ℝ
  | 0, x, y => if y = x then 1 else 0
  | t + 1, x, z => ∑ y, timeInhomogLaw K t x y * K t y z

end EJP.Lib.Probability
