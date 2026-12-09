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

end EJP.Lib.Probability
