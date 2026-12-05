module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

public section

namespace EJP.Lib.FinGraph

/-!
# Walk-crossing lemmas (generic library layer)

Reusable facts about `SimpleGraph` that mention nothing about the offended voter model: if a
walk starts at a vertex satisfying a predicate $p$ and ends at one that does not, some edge on
the walk crosses from $p$ to $\neg p$.

In the EJP paper (Eichhorn–Hermann–Seiler, "The offended voter model", arXiv:2502.18619) this is
the combinatorial fact behind "an absorbed state with both opinions present is disconnected":
take $p$ to be "has opinion 1" and the crossing edge is discordant. That paper-specific
instantiation lives in `EJP.P25_EJP1465.Events`
(`not_connected_of_absorbed_of_zMin_pos`); the lemmas here are the generic **Lib** versions.
-/

/-- **Generic (Lib).** Any walk from a vertex satisfying $p$ to one failing $p$ crosses an edge
$x \sim y$ with $p(x)$ and $\neg p(y)$. Proved by induction on the walk. No EHS-specific
vocabulary; the paper's discordant edge is the special case $p = (\cdot \in Z)$. -/
theorem exists_adj_crossing_walk {V : Type*} (G : SimpleGraph V) (p : V → Prop)
    {u v : V} (w : G.Walk u v) (hu : p u) (hv : ¬ p v) :
    ∃ x y : V, G.Adj x y ∧ p x ∧ ¬ p y := by
  induction w with
  | nil => exact absurd hu hv
  | @cons x y z hxy w' ih =>
      by_cases hy : p y
      · exact ih hy hv
      · exact ⟨x, y, hxy, hu, hy⟩

/-- **Generic (Lib).** Connected-graph version of `exists_adj_crossing_walk`: if $p$ holds
somewhere and fails somewhere in a connected graph, some edge crosses the boundary of $p$.
Obtained by extracting a walk from connectivity and applying the walk lemma. -/
theorem exists_adj_crossing_of_connected {V : Type*} (G : SimpleGraph V) (p : V → Prop)
    (hconn : G.Connected) {u v : V} (hu : p u) (hv : ¬ p v) :
    ∃ x y : V, G.Adj x y ∧ p x ∧ ¬ p y := by
  obtain ⟨w⟩ := hconn.preconnected u v
  exact exists_adj_crossing_walk G p w hu hv

end EJP.Lib.FinGraph
