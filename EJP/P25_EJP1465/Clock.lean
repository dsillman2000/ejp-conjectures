module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import EJP.Lib.Probability.PMF
public import EJP.Lib.Probability.Binomial
public import EJP.Lib.RandomWalk.LazySSRW
public import EJP.P25_EJP1465.Dynamics

open scoped BigOperators ENNReal NNReal

public section

namespace EJP.P25_EJP1465

/-!
# Coupled walk–deletion lower bound (P25_EJP1465)

A shadow lazy walk (the minority count) and a deletion counter are coupled to
the voter chain on a finite state space. If the shadow walk stays in the
interior and at least $\binom N2$ deletions occur, every edge is gone and both
opinions remain, so the final state lies in $A_N$.
-/

/-- The finite coupled state: voter state, shadow walk site, deletion count. -/
abbrev Coupled (N : ℕ) := State N × Fin (N + 1) × Fin (Nat.choose N 2 + 1)

/-- Start of the coupled chain. -/
@[expose] noncomputable def coupledStart (N : ℕ) : Coupled N :=
  (State.balancedInit N, ⟨N / 2, by omega⟩, ⟨0, by omega⟩)

/-- The coupled one-step transition. -/
@[expose] noncomputable def coupledStep {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Coupled N → PMF (Coupled N)
  | (s, w, d) =>
    if hs : s.IsAbsorbed then PMF.pure (s, w, d)
    else
      let hne : s.discordantEdges.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
        simpa [State.IsAbsorbed] using hs)
      let e := Classical.choose hne
      (outcomePMF q hq0 hq1).bind (fun i =>
        PMF.pure (match i with
          | 0 => (s.adoptOne e, ⟨min N (w.1 + 1), by omega⟩, d)
          | 1 => (s.adoptZero e, ⟨w.1 - 1, by omega⟩, d)
          | _ => (s.deleteEdge e, w, ⟨min (Nat.choose N 2) (d.1 + 1), by omega⟩)))

/-- The coupled chain after `n` steps. -/
@[expose] noncomputable def coupledChain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) : PMF (Coupled N) :=
  EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n (coupledStart N)

end EJP.P25_EJP1465
