module

public import EJP.Lib.Probability.PMF
public import Mathlib.Data.Fin.Tuple.Basic

open scoped BigOperators

public section

namespace EJP.Lib.Probability

/-!
# Finite path distributions

The `L`-step path distribution of a kernel `K` on a finite type, as a `PMF` on
`Fin (L+1) → α`. This is the path-space adapter used by the discrete matrix Freedman
interface; it avoids measure-theoretic filtrations downstream.
-/

/-- The path distribution of `L` steps of `K` from `s0`. -/
@[expose] noncomputable def pathPMF {α : Type*} (K : α → PMF α) : (L : ℕ) → α → PMF (Fin (L + 1) → α)
  | 0, s0 => PMF.pure (fun _ => s0)
  | L + 1, s0 =>
      (K s0).bind (fun s1 => (pathPMF K L s1).map (fun ω => Fin.cons s0 ω))

@[simp]
theorem pathPMF_zero {α : Type*} (K : α → PMF α) (s0 : α) :
    pathPMF K 0 s0 = PMF.pure (fun _ => s0) := rfl

theorem pathPMF_succ {α : Type*} (K : α → PMF α) (L : ℕ) (s0 : α) :
    pathPMF K (L + 1) s0 =
      (K s0).bind (fun s1 => (pathPMF K L s1).map (fun ω => Fin.cons s0 ω)) := rfl

/-- The endpoint marginal of the path distribution is the iterated kernel. -/
theorem pathPMF_map_last {α : Type*} (K : α → PMF α) (L : ℕ) (s0 : α) :
    (pathPMF K L s0).map (fun ω => ω (Fin.last L)) = iterateKernel K L s0 := by
  induction L generalizing s0 with
  | zero => simp [pathPMF, iterateKernel, PMF.pure_map]
  | succ L ih =>
      rw [pathPMF_succ, PMF.map_bind]
      have hiter : iterateKernel K (L + 1) s0 = (K s0).bind (iterateKernel K L) := by
        rw [show L + 1 = 1 + L by omega, ← iterateKernel_bind_iterateKernel]
        simp [iterateKernel]
      rw [hiter]
      apply congrArg (fun f => (K s0).bind f)
      funext s1
      rw [PMF.map_comp]
      have hfun : ((fun ω => ω (Fin.last (L + 1))) ∘
          (fun ω => Fin.cons (α := fun _ => α) s0 ω)) =
          (fun ω => ω (Fin.last L)) := by
        funext ω
        exact Fin.cons_last (α := fun _ => α) s0 ω
      rw [hfun]
      exact ih s1

end EJP.Lib.Probability
