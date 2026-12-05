module

public import EJP.P25_EJP1465.Events
meta import Mathlib.Data.Sym.Sym2
meta import EJP.P25_EJP1465.State
meta import EJP.P25_EJP1465.Events

public section

namespace EJP.P25_EJP1465.Smoke

/-!
# Smoke tests for the finite layer (P25_EJP1465)

Executable sanity checks, not proofs. For $N = 1,\dots,4$ we enumerate **all** states on
$\Lambda_N$ (every opinion set $Z$ and every subset of the edges $E_N$, via two bitmasks),
keep the absorbed ones (no discordant edge), decide connectivity by BFS, and count how many
land in $A_N$ (segregation), $B_N$ (disconnected consensus) and $C_N$ (connected consensus).
The check also confirms each absorbed state lies in exactly one of the three events, matching
`absorbed_partition` and `events_pairwise_disjoint` from `EJP.P25_EJP1465.Events`.

Output tuples are $(|\mathrm{absorbed}|, |A_N|, |B_N|, |C_N|, \mathrm{exactlyOne})$; run with
`lake exe smoke_P25_EJP1465`. The `meta import`s are needed so `#eval` can use the compiled IR.
-/

#check @EJP.Lib.FinGraph.exists_adj_crossing_walk
#check @EJP.Lib.FinGraph.exists_adj_crossing_of_connected
#check @EJP.P25_EJP1465.absorbed_partition
#check @EJP.P25_EJP1465.events_pairwise_disjoint

/-- Computable BFS connectivity check on `Fin N` for `#eval` sanity testing. -/
def isConnectedBool {N : ℕ} (s : State N) : Bool :=
  if h : N = 0 then false
  else
    let adj (u : Fin N) : List (Fin N) :=
      (List.finRange N).filter (fun v => s(u, v) ∈ s.edges)
    let rec bfs (fuel : ℕ) (visited : List (Fin N)) (queue : List (Fin N)) : List (Fin N) :=
      match fuel, queue with
      | 0, _ => visited
      | _, [] => visited
      | fuel + 1, u :: rest =>
          let next := (adj u).filter (fun v => ! visited.contains v)
          bfs fuel (next ++ visited) (rest ++ next)
    let start : Fin N := ⟨0, Nat.pos_of_ne_zero h⟩
    (bfs (N * N + 1) [start] [start]).length == N

/-- Select list entries whose bit index is set in `m`. -/
def selectByMask {α : Type*} : List α → ℕ → List α
  | [], _ => []
  | a :: as, m =>
      if m % 2 = 1 then a :: selectByMask as (m / 2) else selectByMask as (m / 2)

/-- Computable diagonal test avoiding mathlib's external `IsDiag.decidablePred` symbol
(which is unavailable to the interpreter for module-mode imports). -/
def isDiagBool {N : ℕ} (e : Sym2 (Fin N)) : Bool := e.toFinset.card == 1

def nonDiagBool {N : ℕ} (e : Sym2 (Fin N)) : Bool := !(isDiagBool e)

lemma not_isDiag_of_nonDiagBool {N : ℕ} {e : Sym2 (Fin N)}
    (h : nonDiagBool e = true) : ¬ e.IsDiag := by
  revert h
  refine Sym2.inductionOn e ?_
  intro u v h
  by_cases huv : u = v
  · subst v
    simp [nonDiagBool, isDiagBool, Sym2.toFinset_mk_eq] at h
  · simpa [Sym2.mk_isDiag_iff] using huv

/-- Computable list of all non-diagonal undirected edges (deduplicated). -/
def edgeList (N : ℕ) : List (Sym2 (Fin N)) :=
  let pairs := (List.finRange N).flatMap (fun u => (List.finRange N).map (fun v => s(u, v)))
  (pairs.filter (fun e => nonDiagBool e = true)).dedup

/-- All $2^N \cdot 2^{N(N-1)/2} = 2^{N(N+1)/2}$ states, enumerated by two bitmasks. -/
def allStates (N : ℕ) : List (State N) :=
  let el := edgeList N
  (List.range (2 ^ N)).flatMap (fun om =>
    (List.range (2 ^ el.length)).map (fun em =>
      let ones : Finset (Fin N) :=
        ((List.finRange N).filter (fun i => om.testBit i.val)).toFinset
      let selected : List (Sym2 (Fin N)) := selectByMask el em
      let edges : Finset (Sym2 (Fin N)) :=
        selected.toFinset.filter (fun e => nonDiagBool e = true)
      { ones := ones
        edges := edges
        loopless := fun _e he => not_isDiag_of_nonDiagBool (Finset.mem_filter.mp he).2 }))

/-- Exhaustively check that every absorbed state falls into exactly one of $A_N$, $B_N$, $C_N$.
Returns $(|\mathrm{absorbed}|, |A_N|, |B_N|, |C_N|, \mathrm{exactlyOne})$. -/
def checkPartitionExhaustive (N : ℕ) : Nat × Nat × Nat × Nat × Bool :=
  (allStates N).foldl
    (fun (tot, cA, cB, cC, ok) s =>
      if s.discordantEdges = ∅ then
        let conn := isConnectedBool s
        let pos := decide (0 < s.zMin)
        let inA := !conn && pos
        let inB := !conn && !pos
        let inC := conn && !pos
        let hits := (if inA then 1 else 0) + (if inB then 1 else 0) + (if inC then 1 else 0)
        (tot + 1,
         cA + (if inA then 1 else 0),
         cB + (if inB then 1 else 0),
         cC + (if inC then 1 else 0),
         ok && (hits == 1))
      else (tot, cA, cB, cC, ok))
    (0, 0, 0, 0, true)

#eval (allStates 1).length
#eval (allStates 2).length
#eval (allStates 3).length
#eval (allStates 4).length
#eval checkPartitionExhaustive 1  -- expect (2, 0, 0, 2, true)
#eval checkPartitionExhaustive 2  -- expect (6, 2, 2, 2, true)
#eval checkPartitionExhaustive 3  -- expect (28, 12, 8, 8, true)
#eval checkPartitionExhaustive 4  -- expect (216, 88, 52, 76, true)

end EJP.P25_EJP1465.Smoke
