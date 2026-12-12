module

public import EJP.P25_EJP1460.Defs
public import Mathlib.Data.Finset.Card

public section

namespace EJP.P25_EJP1460

open scoped BigOperators

/-!
# Root loops, local times, and the urn spectrum

Definitions and first lemmas toward Proposition 2.7 and Corollary 3.5 of
Blanc-Renaudie–Cazaux–Conchon-Kerjan–Lions–Singh (EJP 31 (2026), article 23):

* `rootLoopAt x i`: the walk crosses the root loop at step `i`, i.e. the walker sits
  at the root at times `i` and `i + 1` (equation (2.10), p. 11).
* `rootLoopCount x n`: the number of root-loop crossings in the first `n` steps.
* `rootLoopTime x k`: the first time the count reaches `k` (equation (2.10)), valued in
  `WithTop ℕ` so that a transient trajectory gets `⊤`.

The deterministic identity of Proposition 2.7(c),
`τ_k = k + 2 * ∑_{v ≠ o} L(v, k)`, and the urn expectation matrix with left
eigenvector `ρ^{-i}` (Lemma 3.2, Corollary 3.5) are the next targets in this file.
-/

/-- The walk crosses the root loop at step `i` if the walker is at the root both at
time `i` and at time `i + 1`. -/
@[expose] def rootLoopAt (x : ℕ → TBRWState) (i : ℕ) : Prop :=
  (x i).2.2 = 0 ∧ (x (i + 1)).2.2 = 0

/-- Number of root-loop crossings among the first `n` steps. -/
@[expose] noncomputable def rootLoopCount (x : ℕ → TBRWState) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun i => rootLoopAt x i).card

/-- The `k`-th root-loop crossing time: the first `n` with `rootLoopCount x n = k`,
and `⊤` if there is none. -/
@[expose] noncomputable def rootLoopTime (x : ℕ → TBRWState) (k : ℕ) : WithTop ℕ := by
  classical
  exact if h : ∃ n, rootLoopCount x n = k then (Nat.find h : WithTop ℕ) else ⊤

@[simp]
theorem rootLoopCount_zero (x : ℕ → TBRWState) : rootLoopCount x 0 = 0 := by
  simp [rootLoopCount]

theorem rootLoopCount_mono (x : ℕ → TBRWState) : Monotone (rootLoopCount x) := by
  classical
  intro n m hnm
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_mono hnm))

theorem rootLoopTime_zero (x : ℕ → TBRWState) : rootLoopTime x 0 = 0 := by
  classical
  unfold rootLoopTime
  split_ifs with h
  · have hle : Nat.find h ≤ 0 := Nat.find_min' h (rootLoopCount_zero x)
    have hzero : Nat.find h = 0 := le_antisymm hle (Nat.zero_le _)
    simp [hzero]
  · exact absurd ⟨0, rootLoopCount_zero x⟩ h

/-- Number of crossings of the edge `v → father v` before the `k`-th root-loop
crossing: steps `n < τ_k` that start at the vertex labelled `v` and decrease the
depth by one (equation (2.11), p. 11). -/
@[expose] noncomputable def edgeLocalTime (x : ℕ → TBRWState) (k v : ℕ) : ℕ := by
  classical
  exact ((Finset.range ((rootLoopTime x k).untopD 0)).filter fun n =>
    (x n).2.2.val = v ∧ walkerDepth (x (n + 1)) + 1 = walkerDepth (x n)).card

@[simp]
theorem edgeLocalTime_zero (x : ℕ → TBRWState) (v : ℕ) : edgeLocalTime x 0 v = 0 := by
  simp [edgeLocalTime, rootLoopTime_zero]

end EJP.P25_EJP1460
