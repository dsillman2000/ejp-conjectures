module

public import EJP.P25_EJP1460.BranchingProcess
public import EJP.P25_EJP1460.TBRWTruncated
public import EJP.P25_EJP1460.PartialResults
public import Mathlib.Probability.ProductMeasure

/-!
# Forward Independent-Urns TBRW Coupling (Proposition 2.7 → Theorem 1.1)

Constructs the TBRW forward from an independent Ulam–Harris array of urn
trajectories `U : List ℕ → ℕ → UrnState × ℕ` under `Measure.infinitePi`,
couples `simTBRW U` pathwise to `simBP U k`, and proves recurrence
(Theorem 1.1) for the forward simulator `simTBRW`.

The forward-law identity `(urnArrayMeasure ρ hρ ν).map (fun U => simTBRW U) =
tbrwTrajectory ρ ν` is proved as `simTBRW_law` (from the finite-dimensional
prefix recursion `simTBRW_prefix_law`), so the recurrence statements hold
unconditionally for the canonical trajectory `tbrwTrajectory`. Almost-sure
recurrence is formalized in both recurrent regimes: the critical case
`ρ = 1 + 2 * νMean` and the supercritical-bias case `1 + 2 * νMean < ρ`, in which
the branching process dies out almost surely and the walk nevertheless returns to
the root infinitely often. The transient regime `ρ < 1 + 2 * νMean` and positive
recurrence are not formalized here.
-/

public section

namespace EJP.P25_EJP1460

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

/-! ### Milestone 3B-1: Deterministic simulator `simTBRW`, `simBP`, and pathwise identity -/

private lemma ite_true' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_of_eq_true _ _ (eq_true h)

private lemma ite_false' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := ite_eq_right_of_eq_false _ _ (eq_false h)

private lemma dite_true' {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α} (h : c) :
    (if h' : c then a h' else b h') = a h := dite_eq_left_of_eq_true (eq_true h)

private lemma dite_false' {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α} (h : ¬c) :
    (if h' : c then a h' else b h') = b h := dite_eq_right_of_eq_false (eq_false h)

private lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- State of the forward independent-urns TBRW simulator. -/
structure SimState where
  tbrw : TBRWState
  addr : ℕ → List ℕ
  visits : List ℕ → ℕ
  children : List ℕ → List ℕ

/-- The simulator state carries no useful measurable structure: it is only used as the
state space of an auxiliary chain whose laws are compared through countably supported
pushforwards. We therefore equip it with the discrete (top) measurable space, so that every
function out of it is measurable and every subset of it is measurable. -/
instance : MeasurableSpace SimState := ⊤

/-- Initial simulator state at `(initialState, root = [])`. -/
@[expose] def simInit : SimState where
  tbrw := initialState
  addr := fun _ => []
  visits := fun _ => 0
  children := fun _ => []

/-- One deterministic step of the forward TBRW simulator reading `U`. -/
@[expose] def simStep (U : List ℕ → ℕ → UrnState × ℕ) (st : SimState) : SimState :=
  let v := st.tbrw.2.2
  let w := st.addr v.val
  let c := st.visits w + 1
  let u' := (U w c).1
  let draw := (U w c).2
  let j := u'.colors - (U w (c - 1)).1.colors
  let s_grown := grow st.tbrw j
  let new_ch := (List.range j).map fun m => st.tbrw.1 + 1 + m
  let ch' := st.children w ++ new_ch
  let addr' : ℕ → List ℕ := fun u =>
    if u < st.tbrw.1 + 1 then st.addr u
    else w ++ [(st.children w).length + (u - (st.tbrw.1 + 1)) + 1]
  let next_v : Fin (s_grown.1 + 1) :=
    if _ : draw = 0 then s_grown.2.1.parent s_grown.2.2
    else if hlt : draw - 1 < ch'.length then
      let lbl := ch'[draw - 1]
      if hlbl : lbl < s_grown.1 + 1 then ⟨lbl, hlbl⟩
      else s_grown.2.1.parent s_grown.2.2
    else s_grown.2.1.parent s_grown.2.2
  { tbrw := ⟨s_grown.1, s_grown.2.1, next_v⟩
    addr := addr'
    visits := fun w' => if w' = w then c else st.visits w'
    children := fun w' => if w' = w then ch' else st.children w' }

/-- Full simulator trace `ℕ → SimState` driven by `U`. -/
@[expose] def simTrace (U : List ℕ → ℕ → UrnState × ℕ) : ℕ → SimState
  | 0 => simInit
  | n + 1 => simStep U (simTrace U n)

/-- Simulated TBRW trajectory `ℕ → TBRWState` driven by `U`. -/
@[expose] def simTBRW (U : List ℕ → ℕ → UrnState × ℕ) (n : ℕ) : TBRWState :=
  (simTrace U n).tbrw

/-- Deterministic branching tree at depth `d`: list of `(address, type)` pairs. -/
@[expose] noncomputable def simBPTree (U : List ℕ → ℕ → UrnState × ℕ) (k : ℕ) :
    ℕ → List (List ℕ × ℕ)
  | 0 => [([], k)]
  | d + 1 => (simBPTree U k d).flatMap fun ⟨w, type⟩ =>
      (List.range (urnColorsAtZeroTime (U w) type)).map fun m =>
        (w ++ [m + 1], urnDrawCountAtZeroTime (U w) type (m + 1))

/-- Deterministic branching process `Z_d` (list of particle types at depth `d`). -/
@[expose] noncomputable def simBP (U : List ℕ → ℕ → UrnState × ℕ) (k d : ℕ) : List ℕ :=
  (simBPTree U k d).map Prod.snd

/-- Validity predicate for an independent-urns array `U`: every urn starts at
`(initialUrn, 0)`, has nondecreasing color count and valid draws, and visits `0`
infinitely often. -/
@[expose] def ValidUrnArray (U : List ℕ → ℕ → UrnState × ℕ) : Prop :=
  ∀ w : List ℕ,
    U w 0 = (initialUrn, 0) ∧
    (∀ m : ℕ, (U w m).1.colors ≤ (U w (m + 1)).1.colors ∧
      (U w (m + 1)).2 < (U w (m + 1)).1.colors) ∧
    (∀ k : ℕ, urnZeroTime (U w) k ≠ ⊤)

/-- Number of steps `< n` that move from `w` to `w`'s parent (for `w ≠ []`). -/
private noncomputable def simReturns (U : List ℕ → ℕ → UrnState × ℕ) (w : List ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun m =>
    let st := simTrace U m
    st.addr st.tbrw.2.2.val = w ∧ (U w (st.visits w + 1)).2 = 0).card

/-- Number of steps `< n` that move into `w` from `w.dropLast` (for `w ≠ []`). -/
private noncomputable def simEntries (U : List ℕ → ℕ → UrnState × ℕ) (w : List ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun m =>
    let st := simTrace U m
    let st' := simTrace U (m + 1)
    st.addr st.tbrw.2.2.val = w.dropLast ∧ st'.addr st'.tbrw.2.2.val = w).card

/-- Structural invariants of `simTrace U n` under `ValidUrnArray U`. -/
private lemma simTrace_invariants {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) :
    ∀ n : ℕ,
      let st := simTrace U n
      (∀ u < st.tbrw.1 + 1, ∀ u' < st.tbrw.1 + 1, st.addr u = st.addr u' → u = u') ∧
      (∀ u : Fin (st.tbrw.1 + 1), u ≠ 0 →
        st.addr (st.tbrw.2.1.parent u).val = (st.addr u.val).dropLast) ∧
      st.addr 0 = [] ∧
      (∀ w : List ℕ, (st.children w).length = (U w (st.visits w)).1.colors - 1) ∧
      (∀ w : List ℕ, ∀ m (hm : m < (st.children w).length),
        (st.children w)[m] < st.tbrw.1 + 1 ∧
          st.addr (st.children w)[m] = w ++ [m + 1]) ∧
      (∀ u < st.tbrw.1 + 1, ∀ w' m', st.addr u = w' ++ [m' + 1] → m' < (st.children w').length) ∧
      (∀ w : List ℕ, st.visits w = ((Finset.range n).filter fun t =>
        (simTrace U t).addr (simTrace U t).tbrw.2.2.val = w).card) ∧
      (∀ w : List ℕ, w ≠ [] → simReturns U w n = urnZeroCount (U w) (st.visits w)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu u' hu' _
      change u < 1 at hu
      change u' < 1 at hu'
      omega
    · intro u hu
      have h0 : (simTrace U 0).tbrw.1 = 0 := rfl
      have hlt : u.val < 1 := by simpa [h0] using u.isLt
      exact absurd (Fin.ext (by omega)) hu
    · intro w
      dsimp only [simTrace, simInit]
      simp [(hU w).1, initialUrn]
    · intro w m hm
      dsimp only [simTrace, simInit] at hm
      simp at hm
    · intro u hu w' m' heq
      have h0 : (simTrace U 0).addr u = [] := rfl
      rw [h0] at heq
      simp at heq
    · intro w
      dsimp only [simTrace, simInit]
      simp
    · intro w hw
      dsimp only [simTrace, simInit]
      simp [simReturns, urnZeroCount]
  | succ n ih =>
    rcases ih with ⟨hinj, hpar, hroot, hchlen, hchspec, haddr_bd, hvis, hret⟩
    set st := simTrace U n
    set v := st.tbrw.2.2
    set w := st.addr v.val
    set c := st.visits w + 1
    set j := (U w c).1.colors - (U w (c - 1)).1.colors
    set s_grown := grow st.tbrw j
    set new_ch := (List.range j).map fun m => st.tbrw.1 + 1 + m
    set ch' := st.children w ++ new_ch
    have hst1 : simTrace U (n + 1) = simStep U st := rfl
    have hc1 : c - 1 = st.visits w := by simp [c]
    have hmono : (U w (st.visits w)).1.colors ≤ (U w c).1.colors := (hU w).2.1 (st.visits w) |>.1
    have hdraw_lt : (U w c).2 < (U w c).1.colors := (hU w).2.1 (st.visits w) |>.2
    have hch'_len : ch'.length = (U w c).1.colors - 1 := by
      rw [List.length_append, hchlen w, List.length_map, List.length_range]
      have h1 : 1 ≤ (U w (st.visits w)).1.colors := by
        have := (hU w).1
        clear hret hvis haddr_bd hchspec hchlen hroot hpar hinj
        induction st.visits w with
        | zero => simp [this, initialUrn]
        | succ m ihm => exact ihm.trans ((hU w).2.1 m).1
      dsimp only [j]
      rw [hc1]
      omega
    have hch'_spec : ∀ m (hm : m < ch'.length),
        ch'[m] < st.tbrw.1 + j + 1 ∧
          (if ch'[m] < st.tbrw.1 + 1 then st.addr ch'[m]
           else w ++ [(st.children w).length + (ch'[m] - (st.tbrw.1 + 1)) + 1]) = w ++ [m + 1] := by
      intro m hm
      by_cases hm_old : m < (st.children w).length
      · have hget : ch'[m] = (st.children w)[m] := List.getElem_append_left hm_old
        obtain ⟨hlt, had⟩ := hchspec w m hm_old
        rw [hget]
        refine ⟨by omega, ?_⟩
        rw [ite_true' hlt]
        exact had
      · have hm_new : m - (st.children w).length < new_ch.length := by
          rw [List.length_append] at hm; omega
        have hget : ch'[m] = new_ch[m - (st.children w).length] :=
          List.getElem_append_right (by omega)
        rw [hget]
        simp only [new_ch, List.getElem_map, List.getElem_range]
        have hlt_j : m - (st.children w).length < j := by
          simpa [new_ch] using hm_new
        refine ⟨by omega, ?_⟩
        rw [ite_false' (by omega)]
        congr 2
        omega
    have hstep_size : (simTrace U (n + 1)).tbrw.1 = st.tbrw.1 + j := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu u' hu' heq
      rw [hstep_size] at hu hu'
      dsimp only [simTrace, simStep] at heq
      by_cases hu_old : u < st.tbrw.1 + 1 <;> by_cases hu'_old : u' < st.tbrw.1 + 1
      · rw [ite_true' hu_old, ite_true' hu'_old] at heq
        exact hinj u hu_old u' hu'_old heq
      · exfalso
        rw [ite_true' hu_old, ite_false' hu'_old] at heq
        have hlt := haddr_bd u hu_old w ((st.children w).length + (u' - (st.tbrw.1 + 1))) heq
        change (st.children w).length + (u' - (st.tbrw.1 + 1)) < (st.children w).length at hlt
        omega
      · exfalso
        rw [ite_false' hu_old, ite_true' hu'_old] at heq
        have hlt := haddr_bd u' hu'_old w ((st.children w).length + (u - (st.tbrw.1 + 1))) heq.symm
        change (st.children w).length + (u - (st.tbrw.1 + 1)) < (st.children w).length at hlt
        omega
      · rw [ite_false' hu_old, ite_false' hu'_old] at heq
        have heq1 : (st.children w).length + (u - (st.tbrw.1 + 1)) + 1 =
            (st.children w).length + (u' - (st.tbrw.1 + 1)) + 1 := by
          simpa using List.append_cancel_left heq
        omega
    · intro u hu
      dsimp only [simTrace, simStep]
      by_cases hu_old : u.val < st.tbrw.1 + 1
      · have hp_lt : (st.tbrw.2.1.parent ⟨u.val, hu_old⟩).val < st.tbrw.1 + 1 :=
          (st.tbrw.2.1.parent ⟨u.val, hu_old⟩).isLt
        have hu0 : (⟨u.val, hu_old⟩ : Fin (st.tbrw.1 + 1)) ≠ 0 := by
          intro h0; apply hu; exact Fin.ext (by simpa using congrArg Fin.val h0)
        change (if (s_grown.2.1.parent ⟨u.val, u.isLt⟩).val < st.tbrw.1 + 1 then
              st.addr (s_grown.2.1.parent ⟨u.val, u.isLt⟩).val else _) =
            (if u.val < st.tbrw.1 + 1 then st.addr u.val else _).dropLast
        have hp_val : (s_grown.2.1.parent ⟨u.val, u.isLt⟩).val =
            (st.tbrw.2.1.parent ⟨u.val, hu_old⟩).val := by
          dsimp [s_grown, grow]
          rw [dite_true' hu_old]
          rfl
        rw [hp_val, ite_true' hp_lt, ite_true' hu_old]
        exact hpar ⟨u.val, hu_old⟩ hu0
      · have hp_val : (s_grown.2.1.parent ⟨u.val, u.isLt⟩).val = v.val := by
          dsimp [s_grown, grow]
          rw [dite_false' hu_old]
          rfl
        change (if (s_grown.2.1.parent ⟨u.val, u.isLt⟩).val < st.tbrw.1 + 1 then
              st.addr (s_grown.2.1.parent ⟨u.val, u.isLt⟩).val else _) =
            (if u.val < st.tbrw.1 + 1 then st.addr u.val else
              w ++ [(st.children w).length + (u.val - (st.tbrw.1 + 1)) + 1]).dropLast
        rw [hp_val, ite_true' v.isLt, ite_false' hu_old,
          List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
          List.dropLast_singleton, List.append_nil]
    · dsimp only [simTrace, simStep]
      rw [ite_true' (by exact Nat.zero_lt_succ _)]
      exact hroot
    · intro w'
      dsimp only [simTrace, simStep]
      by_cases hw : w' = w
      · subst hw
        rw [ite_true' rfl, ite_true' rfl]
        exact hch'_len
      · rw [ite_false' hw, ite_false' hw]
        exact hchlen w'
    · intro w' m hm
      by_cases hw : w' = w
      · subst hw
        dsimp [simTrace, simStep] at hm ⊢
        have hw_eq : (simTrace U n).addr (simTrace U n).tbrw.2.2.val =
            (simTrace U n).addr (simTrace U n).tbrw.2.2.val := rfl
        dsimp only [w, v, st] at hm ⊢
        simp only [↓reduceIte] at hm ⊢
        exact hch'_spec m hm
      · have hw_ne : w' ≠ (simTrace U n).addr (simTrace U n).tbrw.2.2.val := hw
        have hch_eq : (simTrace U (n + 1)).children w' = st.children w' := by
          dsimp [simTrace, simStep]
          exact ite_false' hw_ne
        have hm' : m < (st.children w').length := by
          rw [hch_eq] at hm
          exact hm
        obtain ⟨hlt, had⟩ := hchspec w' m hm'
        have hget : ((simTrace U (n + 1)).children w')[m] = (st.children w')[m] := by
          simp only [hch_eq]
        rw [hget]
        have hlt' : (st.children w')[m] < (simTrace U n).tbrw.1 + 1 := hlt
        refine ⟨by omega, ?_⟩
        dsimp [simTrace, simStep]
        rw [ite_true' hlt']
        exact had
    · intro u hu w' m' heq
      rw [hstep_size] at hu
      dsimp [simTrace, simStep] at heq ⊢
      by_cases hu_old : u < st.tbrw.1 + 1
      · have hu_old' : u < (simTrace U n).tbrw.1 + 1 := hu_old
        rw [ite_true' hu_old'] at heq
        have hlt := haddr_bd u hu_old w' m' heq
        by_cases hw : w' = w
        · subst hw
          have hw_eq : (simTrace U n).addr (simTrace U n).tbrw.2.2.val =
              (simTrace U n).addr (simTrace U n).tbrw.2.2.val := rfl
          dsimp only [w, v, st] at hlt ⊢
          rw [ite_true' hw_eq, List.length_append]
          omega
        · have hw_ne : w' ≠ (simTrace U n).addr (simTrace U n).tbrw.2.2.val := hw
          rw [ite_false' hw_ne]; exact hlt
      · have hu_old' : ¬ u < (simTrace U n).tbrw.1 + 1 := hu_old
        rw [ite_false' hu_old'] at heq
        have heq_w : w' = w ∧ m' = (st.children w).length + (u - (st.tbrw.1 + 1)) := by
          have hlen := congrArg List.length heq
          have hlen' : ((simTrace U n).addr (simTrace U n).tbrw.2.2.val).length = w'.length := by
            simp only [List.length_append, List.length_singleton] at hlen
            omega
          obtain ⟨h1, h2⟩ := List.append_inj heq hlen'
          simp only [List.cons.injEq, and_true] at h2
          dsimp only [w, v, st]
          exact ⟨h1.symm, by omega⟩
        rcases heq_w with ⟨rfl, rfl⟩
        have hw_eq : (simTrace U n).addr (simTrace U n).tbrw.2.2.val =
            (simTrace U n).addr (simTrace U n).tbrw.2.2.val := rfl
        have hlen_rhs : ((simTrace U (n + 1)).children w).length = (st.children w).length + j := by
          dsimp [simTrace, simStep]
          split_ifs with h
          · rw [List.length_append, List.length_map, List.length_range]
            rfl
          · exact absurd (rfl : w = (simTrace U n).addr (simTrace U n).tbrw.2.2.val) h
        change (st.children w).length + (u - (st.tbrw.1 + 1)) < ((simTrace U (n + 1)).children w).length
        rw [hlen_rhs]
        omega
    · intro w'
      rw [Finset.range_add_one, Finset.filter_insert]
      dsimp [simTrace, simStep]
      by_cases hw : w' = w
      · subst hw
        have hmem : n ∉ (Finset.range n).filter fun t =>
            (simTrace U t).addr (simTrace U t).tbrw.2.2.val = w := by
          simp
        have hw_eq : (simTrace U n).addr (simTrace U n).tbrw.2.2.val =
            (simTrace U n).addr (simTrace U n).tbrw.2.2.val := rfl
        dsimp only [w, v, st] at hmem ⊢
        simp only [↓reduceIte, Finset.card_insert_of_notMem hmem,
          ← hvis ((simTrace U n).addr (simTrace U n).tbrw.2.2.val), add_comm]
        rfl
      · have hne : (simTrace U n).addr (simTrace U n).tbrw.2.2.val ≠ w' := Ne.symm hw
        have hw_ne : w' ≠ (simTrace U n).addr (simTrace U n).tbrw.2.2.val := hw
        simp only [ite_false' hne, ite_false' hw_ne]
        exact hvis w'
    · intro w' hw'
      unfold simReturns at hret ⊢
      rw [Finset.range_add_one, Finset.filter_insert]
      dsimp [simTrace, simStep]
      by_cases hw : w' = w
      · subst hw
        by_cases hd0 : (U w (st.visits w + 1)).2 = 0
        · have hmem : n ∉ (Finset.range n).filter fun m =>
              (simTrace U m).addr (simTrace U m).tbrw.2.2.val = w ∧
                (U w ((simTrace U m).visits w + 1)).2 = 0 := by simp
          have hw_eq : (simTrace U n).addr (simTrace U n).tbrw.2.2.val =
              (simTrace U n).addr (simTrace U n).tbrw.2.2.val := rfl
          dsimp only [w, v, st] at hmem hd0 ⊢
          have hcond : (simTrace U n).addr (simTrace U n).tbrw.2.2.val =
                (simTrace U n).addr (simTrace U n).tbrw.2.2.val ∧
              (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
                ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) + 1)).2 = 0 :=
            ⟨rfl, hd0⟩
          have hcond_eq : (if (simTrace U n).addr (simTrace U n).tbrw.2.2.val =
                  (simTrace U n).addr (simTrace U n).tbrw.2.2.val ∧
                (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
                  ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) + 1)).2 = 0
              then insert n ((Finset.range n).filter fun m =>
                (simTrace U m).addr (simTrace U m).tbrw.2.2.val =
                  (simTrace U n).addr (simTrace U n).tbrw.2.2.val ∧
                  (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
                    ((simTrace U m).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) + 1)).2 = 0)
              else (Finset.range n).filter fun m =>
                (simTrace U m).addr (simTrace U m).tbrw.2.2.val =
                  (simTrace U n).addr (simTrace U n).tbrw.2.2.val ∧
                  (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
                    ((simTrace U m).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) + 1)).2 = 0) =
              insert n ((Finset.range n).filter fun m =>
                (simTrace U m).addr (simTrace U m).tbrw.2.2.val =
                  (simTrace U n).addr (simTrace U n).tbrw.2.2.val ∧
                  (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
                    ((simTrace U m).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) + 1)).2 = 0) :=
            ite_true' hcond
          have hret_w : ((Finset.range n).filter fun m =>
                (simTrace U m).addr (simTrace U m).tbrw.2.2.val =
                  (simTrace U n).addr (simTrace U n).tbrw.2.2.val ∧
                (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
                  ((simTrace U m).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) + 1)).2 = 0).card =
              urnZeroCount (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val))
                ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)) :=
            hret _ hw'
          simp only [↓reduceIte, true_and, Finset.card_insert_of_notMem hmem,
            hret_w, urnZeroCount_succ, ite_true' hd0]
        · have hw_eq : (simTrace U n).addr (simTrace U n).tbrw.2.2.val =
              (simTrace U n).addr (simTrace U n).tbrw.2.2.val := rfl
          dsimp only [w, v, st] at hd0 ⊢
          have hcond : ¬ ((simTrace U n).addr (simTrace U n).tbrw.2.2.val =
                (simTrace U n).addr (simTrace U n).tbrw.2.2.val ∧
              (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
                ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) + 1)).2 = 0) :=
            fun h => hd0 h.2
          have hret_w : ((Finset.range n).filter fun m =>
                (simTrace U m).addr (simTrace U m).tbrw.2.2.val =
                  (simTrace U n).addr (simTrace U n).tbrw.2.2.val ∧
                (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
                  ((simTrace U m).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) + 1)).2 = 0).card =
              urnZeroCount (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val))
                ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)) :=
            hret _ hw'
          simp only [↓reduceIte, true_and, hret_w, urnZeroCount_succ, ite_false' hd0, add_zero]
      · have hcond : ¬ ((simTrace U n).addr (simTrace U n).tbrw.2.2.val = w' ∧
            (U w' ((simTrace U n).visits w' + 1)).2 = 0) := fun h => hw h.1.symm
        have hw_ne : w' ≠ (simTrace U n).addr (simTrace U n).tbrw.2.2.val := hw
        have hret_w : ((Finset.range n).filter fun m =>
              (simTrace U m).addr (simTrace U m).tbrw.2.2.val = w' ∧
                (U w' ((simTrace U m).visits w' + 1)).2 = 0).card =
            urnZeroCount (U w') ((simTrace U n).visits w') := hret w' hw'
        simp only [ite_false' hcond, hret_w, ite_false' hw_ne]

private lemma grow_walker (s : TBRWState) (j : ℕ) :
    (grow s j).2.2 = s.2.2.castLE (by dsimp [grow]; omega) := by
  apply Fin.ext
  dsimp [grow]
  rfl

private lemma grow_parent_castLE (s : TBRWState) (j : ℕ) :
    (grow s j).2.1.parent (s.2.2.castLE (by dsimp [grow]; omega)) =
      (s.2.1.parent s.2.2).castLE (by dsimp [grow]; omega) := by
  apply Fin.ext
  dsimp [grow]
  split_ifs with h
  · rfl
  · exact absurd s.2.2.isLt h

private lemma simTrace_step_addr {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U)
    (n : ℕ) :
    let st := simTrace U n
    let w_n := st.addr st.tbrw.2.2.val
    let draw := (U w_n (st.visits w_n + 1)).2
    let w' := (simTrace U (n + 1)).addr (simTrace U (n + 1)).tbrw.2.2.val
    (draw = 0 ∧ w' = w_n.dropLast) ∨ (draw ≠ 0 ∧ w' = w_n ++ [draw]) := by
  intro st w_n draw w'
  obtain ⟨hinj, hpar, hroot, hchlen, hchspec, haddr_bd, hvis, hret⟩ := simTrace_invariants hU n
  set v := st.tbrw.2.2
  set c := st.visits w_n + 1
  set st' := simTrace U (n + 1)
  have hdraw_lt : draw < (U w_n c).1.colors := (hU w_n).2.1 (st.visits w_n) |>.2
  by_cases hd0 : draw = 0
  · refine Or.inl ⟨hd0, ?_⟩
    have hd0' : (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
        ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) + 1)).2 = 0 := hd0
    have hv' : st'.tbrw.2.2 =
        (grow st.tbrw ((U w_n c).1.colors - (U w_n (c - 1)).1.colors)).2.1.parent
          (grow st.tbrw ((U w_n c).1.colors - (U w_n (c - 1)).1.colors)).2.2 := by
      dsimp [st', simTrace, simStep]
      split_ifs with h
      · rfl
      · exact absurd hd0' h
    by_cases hv0 : v = 0
    · have hv0' : v.val = 0 := congrArg Fin.val hv0
      have hw0 : w_n = [] := by simp [w_n, v, hv0']; exact hroot
      have hp0 : st'.tbrw.2.2 = 0 := by
        rw [hv', grow_walker, grow_parent_castLE]
        apply Fin.ext
        simpa [RootedTree.parent_zero] using congrArg Fin.val (congrArg st.tbrw.2.1.parent hv0)
      have ha0 : st'.addr 0 = [] := (simTrace_invariants hU (n + 1)).2.2.1
      have hp0_val : st'.tbrw.2.2.val = 0 := congrArg Fin.val hp0
      rw [← hp0_val] at ha0
      dsimp only [w']
      rw [ha0, hw0]
      rfl
    · have hp_lt : (st.tbrw.2.1.parent v).val < (simTrace U n).tbrw.1 + 1 :=
        (st.tbrw.2.1.parent v).isLt
      have hp_eq : st'.tbrw.2.2.val = (st.tbrw.2.1.parent v).val := by
        rw [hv', grow_walker, grow_parent_castLE]
        rfl
      have had : st'.addr (st.tbrw.2.1.parent v).val = st.addr (st.tbrw.2.1.parent v).val := by
        dsimp [st', simTrace, simStep]
        exact ite_true' hp_lt
      dsimp only [w']
      rw [hp_eq, had]
      exact hpar v hv0
  · refine Or.inr ⟨hd0, ?_⟩
    have hd0' : (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
        ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) + 1)).2 ≠ 0 := hd0
    have hw_eq : (simTrace U n).addr (simTrace U n).tbrw.2.2.val =
        (simTrace U n).addr (simTrace U n).tbrw.2.2.val := rfl
    have hch'_len : (st'.children w_n).length = (U w_n c).1.colors - 1 := by
      have h1 := (simTrace_invariants hU (n + 1)).2.2.2.1 w_n
      dsimp [st', simTrace, simStep, w_n, v, st] at h1 ⊢
      split_ifs at h1 ⊢ with h
      · simpa [c] using h1
      · exact absurd rfl h
    have hlt_ch : draw - 1 < (st.children w_n ++
        (List.range ((U w_n c).1.colors - (U w_n (c - 1)).1.colors)).map
          fun m => st.tbrw.1 + 1 + m).length := by
      have h2 : (st'.children w_n).length = (st.children w_n ++
          (List.range ((U w_n c).1.colors - (U w_n (c - 1)).1.colors)).map
            fun m => st.tbrw.1 + 1 + m).length := by
        dsimp [st', simTrace, simStep, w_n, v, st]
        split_ifs with h
        · rfl
        · exact absurd rfl h
      rw [← h2, hch'_len]
      omega
    have hspec_ch := (simTrace_invariants hU (n + 1)).2.2.2.2.1 w_n (draw - 1) (by
      rw [hch'_len]; omega)
    dsimp [st', simTrace, simStep, w_n, v, st] at hspec_ch
    split_ifs at hspec_ch with h
    · have hlbl_lt : (st.children w_n ++
          (List.range ((U w_n c).1.colors - (U w_n (c - 1)).1.colors)).map
            fun m => st.tbrw.1 + 1 + m)[draw - 1] <
          (grow st.tbrw ((U w_n c).1.colors - (U w_n (c - 1)).1.colors)).1 + 1 :=
        hspec_ch.1
      have hv' : st'.tbrw.2.2.val = (st.children w_n ++
          (List.range ((U w_n c).1.colors - (U w_n (c - 1)).1.colors)).map
            fun m => st.tbrw.1 + 1 + m)[draw - 1] := by
        dsimp [st', simTrace, simStep]
        split_ifs with h1 h2 h3
        · exact absurd h1 hd0'
        · rfl
        · exact absurd hlbl_lt h3
        · exact absurd hlt_ch h2
      have haddr' : st'.addr st'.tbrw.2.2.val = w_n ++ [draw - 1 + 1] := by
        rw [hv']
        dsimp [st', simTrace, simStep]
        exact hspec_ch.2
      dsimp only [w']
      rw [haddr', Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)]
    · exact absurd rfl h

/-- Tree-prefix balance for `simReturns` and `simEntries`: for any `w ≠ []`,
`simReturns U w n ≤ simEntries U w n`, and if the walker at step `n` is in the
subtree of `w` (`w <+: addr`), then `simReturns U w n + 1 ≤ simEntries U w n`. -/
private lemma simReturns_le_simEntries {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U)
    {w : List ℕ} (hw : w ≠ []) :
    ∀ n : ℕ,
      simReturns U w n ≤ simEntries U w n ∧
        (w <+: (simTrace U n).addr (simTrace U n).tbrw.2.2.val →
          simReturns U w n + 1 ≤ simEntries U w n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [simReturns, simEntries], fun hpref => ?_⟩
    have h0 : (simTrace U 0).addr (simTrace U 0).tbrw.2.2.val = [] := rfl
    rw [h0] at hpref
    exact absurd (List.prefix_nil.mp hpref) hw
  | succ n ih =>
    rcases ih with ⟨hle, hsub⟩
    obtain ⟨hinj, hpar, hroot, hchlen, hchspec, haddr_bd, hvis, hret⟩ := simTrace_invariants hU n
    set st := simTrace U n
    set v := st.tbrw.2.2
    set w_n := st.addr v.val
    set c := st.visits w_n + 1
    set draw := (U w_n c).2
    set st' := simTrace U (n + 1)
    set w' := st'.addr st'.tbrw.2.2.val
    have hdraw_lt : draw < (U w_n c).1.colors := (hU w_n).2.1 (st.visits w_n) |>.2
    have hw'_cases :
        (draw = 0 ∧ w' = w_n.dropLast) ∨
        (draw ≠ 0 ∧ w' = w_n ++ [draw]) := simTrace_step_addr hU n
    have hret_step : simReturns U w (n + 1) =
        simReturns U w n + if w_n = w ∧ draw = 0 then 1 else 0 := by
      unfold simReturns at hret ⊢
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hcond : w_n = w ∧ draw = 0
      · have hmem : n ∉ (Finset.range n).filter fun m =>
            (simTrace U m).addr (simTrace U m).tbrw.2.2.val = w ∧
              (U w ((simTrace U m).visits w + 1)).2 = 0 := by simp
        have hc1 : (simTrace U n).addr (simTrace U n).tbrw.2.2.val = w := hcond.1
        have hc2 : (U w ((simTrace U n).visits w + 1)).2 = 0 := by
          have h2 : (U (st.addr v.val) (st.visits (st.addr v.val) + 1)).2 = 0 := hcond.2
          rwa [show st.addr v.val = w from hc1] at h2
        rw [ite_true' (⟨hc1, hc2⟩ : (simTrace U n).addr (simTrace U n).tbrw.2.2.val = w ∧
            (U w ((simTrace U n).visits w + 1)).2 = 0),
          Finset.card_insert_of_notMem hmem, ite_true' hcond, add_comm]
      · have hcond' : ¬ ((simTrace U n).addr (simTrace U n).tbrw.2.2.val = w ∧
            (U w ((simTrace U n).visits w + 1)).2 = 0) := by
          rintro ⟨hc1, hc2⟩
          apply hcond
          refine ⟨hc1, ?_⟩
          have h2 : (U (st.addr v.val) (st.visits (st.addr v.val) + 1)).2 = 0 := by
            rwa [show st.addr v.val = w from hc1]
          exact h2
        rw [ite_false' hcond', ite_false' hcond, add_zero]
    have hent_step : simEntries U w (n + 1) =
        simEntries U w n + if w_n = w.dropLast ∧ w' = w then 1 else 0 := by
      unfold simEntries
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hcond : w_n = w.dropLast ∧ w' = w
      · have hmem : n ∉ (Finset.range n).filter fun m =>
            (simTrace U m).addr (simTrace U m).tbrw.2.2.val = w.dropLast ∧
              (simTrace U (m + 1)).addr (simTrace U (m + 1)).tbrw.2.2.val = w := by simp
        have hcond' : (simTrace U n).addr (simTrace U n).tbrw.2.2.val = w.dropLast ∧
            (simTrace U (n + 1)).addr (simTrace U (n + 1)).tbrw.2.2.val = w := hcond
        rw [ite_true' hcond', Finset.card_insert_of_notMem hmem, ite_true' hcond, add_comm]
      · have hcond' : ¬ ((simTrace U n).addr (simTrace U n).tbrw.2.2.val = w.dropLast ∧
            (simTrace U (n + 1)).addr (simTrace U (n + 1)).tbrw.2.2.val = w) := hcond
        rw [ite_false' hcond', ite_false' hcond, add_zero]
    rw [hret_step, hent_step]
    rcases hw'_cases with ⟨hd0, hw'_eq⟩ | ⟨hd0, hw'_eq⟩
    · have hnot_ent : ¬ (w_n = w.dropLast ∧ w' = w) := by
        intro ⟨h1, h2⟩
        rw [hw'_eq, h1] at h2
        have hlen := congrArg List.length h2
        simp only [List.length_dropLast] at hlen
        have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw
        omega
      rw [ite_false' hnot_ent, add_zero]
      by_cases hwwn : w_n = w
      · subst hwwn
        rw [ite_true' ⟨rfl, hd0⟩]
        have hpref : w_n <+: w_n := List.prefix_refl _
        have hnot_pref : ¬ w_n <+: w' := by
          rw [hw'_eq]
          intro hle_len
          have := hle_len.length_le
          simp only [List.length_dropLast] at this
          have hw_pos : 0 < w_n.length := List.length_pos_of_ne_nil hw
          omega
        refine ⟨hsub hpref, fun h => absurd h hnot_pref⟩
      · rw [ite_false' (fun h => hwwn h.1), add_zero]
        refine ⟨hle, fun hpref' => hsub ?_⟩
        rw [hw'_eq] at hpref'
        exact hpref'.trans (List.dropLast_prefix w_n)
    · have hnot_ret : ¬ (w_n = w ∧ draw = 0) := fun h => hd0 h.2
      rw [ite_false' hnot_ret, add_zero]
      by_cases hpref' : w <+: w'
      · rw [hw'_eq] at hpref'
        by_cases hlen_eq : w.length = w_n.length + 1
        · have heq : w = w_n ++ [draw] := by
            have := hpref'.eq_of_length (by simp [hlen_eq])
            exact this
          have hdrop : w_n = w.dropLast := by
            rw [heq, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
              List.append_nil]
          rw [ite_true' ⟨hdrop, hw'_eq.trans heq.symm⟩]
          exact ⟨by omega, fun _ => by omega⟩
        · have hpref_wn : w <+: w_n := by
            rcases hpref' with ⟨t, ht⟩
            have ht_ne : t ≠ [] := by
              intro ht0; subst ht0
              have := congrArg List.length ht
              simp at this
              omega
            have hdrop := congrArg List.dropLast ht
            rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
              List.append_nil, List.dropLast_append_of_ne_nil ht_ne] at hdrop
            exact ⟨t.dropLast, hdrop⟩
          have hnot_ent : ¬ (w_n = w.dropLast ∧ w' = w) := by
            intro ⟨_, h2⟩
            rw [hw'_eq] at h2
            have := congrArg List.length h2
            simp at this
            omega
          rw [ite_false' hnot_ent, add_zero]
          exact ⟨hle, fun _ => hsub hpref_wn⟩
      · by_cases hnot_ent : w_n = w.dropLast ∧ w' = w
        · exfalso; apply hpref'; rw [hnot_ent.2]
        · rw [ite_false' hnot_ent, add_zero]
          exact ⟨hle, fun h => absurd h hpref'⟩

private lemma simEntries_le_urnColorCount {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U)
    (w' : List ℕ) (m : ℕ) :
    ∀ n : ℕ, simEntries U (w' ++ [m + 1]) n ≤
      urnColorCount (U w') ((simTrace U n).visits w') (m + 1) := by
  intro n
  induction n with
  | zero => simp [simEntries, urnColorCount]
  | succ n ih =>
    obtain ⟨hinj, hpar, hroot, hchlen, hchspec, haddr_bd, hvis, hret⟩ := simTrace_invariants hU n
    set st := simTrace U n
    set v := st.tbrw.2.2
    set w_n := st.addr v.val
    set c := st.visits w_n + 1
    set draw := (U w_n c).2
    set st' := simTrace U (n + 1)
    set w_next := st'.addr st'.tbrw.2.2.val
    have hdrop : (w' ++ [m + 1]).dropLast = w' := by
      rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
    have hent_step : simEntries U (w' ++ [m + 1]) (n + 1) =
        simEntries U (w' ++ [m + 1]) n +
          if w_n = w' ∧ w_next = w' ++ [m + 1] then 1 else 0 := by
      unfold simEntries
      rw [Finset.range_add_one, Finset.filter_insert, hdrop]
      by_cases hcond : w_n = w' ∧ w_next = w' ++ [m + 1]
      · have hmem : n ∉ (Finset.range n).filter fun t =>
            (simTrace U t).addr (simTrace U t).tbrw.2.2.val = w' ∧
              (simTrace U (t + 1)).addr (simTrace U (t + 1)).tbrw.2.2.val = w' ++ [m + 1] := by
          simp
        have hcond' : (simTrace U n).addr (simTrace U n).tbrw.2.2.val = w' ∧
            (simTrace U (n + 1)).addr (simTrace U (n + 1)).tbrw.2.2.val = w' ++ [m + 1] := hcond
        rw [ite_true' hcond', Finset.card_insert_of_notMem hmem, ite_true' hcond]
      · have hcond' : ¬ ((simTrace U n).addr (simTrace U n).tbrw.2.2.val = w' ∧
            (simTrace U (n + 1)).addr (simTrace U (n + 1)).tbrw.2.2.val = w' ++ [m + 1]) := hcond
        rw [ite_false' hcond', ite_false' hcond, add_zero]
    have hvis_step : st'.visits w' = st.visits w' + if w_n = w' then 1 else 0 := by
      dsimp [st', simTrace, simStep]
      by_cases hw : w' = w_n
      · have hw1 : w' = (simTrace U n).addr (simTrace U n).tbrw.2.2.val := hw
        have hw2 : w_n = w' := hw.symm
        simp only [ite_true' hw1, ite_true' hw2]
        rw [← hw1]
      · have hw1 : w' ≠ (simTrace U n).addr (simTrace U n).tbrw.2.2.val := hw
        have hw2 : w_n ≠ w' := Ne.symm hw
        simp only [ite_false' hw1, ite_false' hw2, add_zero]; rfl
    rw [hent_step, hvis_step]
    by_cases hw : w_n = w'
    · subst hw
      have hw_eq : w_n = w_n := rfl
      rw [ite_true' hw_eq]
      unfold urnColorCount at ih ⊢
      have hIcc : Finset.Icc 1 (st.visits w_n + 1) =
          insert (st.visits w_n + 1) (Finset.Icc 1 (st.visits w_n)) := by
        ext x; simp; omega
      rw [hIcc, Finset.filter_insert]
      by_cases hd : draw = m + 1
      · have hmem : st.visits w_n + 1 ∉ (Finset.Icc 1 (st.visits w_n)).filter fun c' =>
            (U w_n c').2 = m + 1 := by simp
        have hd' : (U w_n (st.visits w_n + 1)).2 = m + 1 := hd
        rw [ite_true' hd', Finset.card_insert_of_notMem hmem]
        have hle_if : (if w_n = w_n ∧ w_next = w_n ++ [m + 1] then 1 else 0) ≤ 1 := by
          by_cases h : w_n = w_n ∧ w_next = w_n ++ [m + 1]
          · rw [ite_true' h]
          · rw [ite_false' h]; omega
        omega
      · have hnot : ¬ (w_n = w_n ∧ w_next = w_n ++ [m + 1]) := by
          intro ⟨_, heq⟩
          rcases simTrace_step_addr hU n with ⟨_, hdrop⟩ | ⟨hd0, happ⟩
          · have hlen_lt : w_next.length ≤ w_n.length := by
              rw [show w_next = w_n.dropLast from hdrop, List.length_dropLast]
              omega
            rw [heq] at hlen_lt
            simp at hlen_lt
          · have haddr' : w_next = w_n ++ [draw] := happ
            rw [haddr'] at heq
            have hcons := List.append_cancel_left heq
            simp only [List.cons.injEq, and_true] at hcons
            exact hd hcons
        have hd' : (U w_n (st.visits w_n + 1)).2 ≠ m + 1 := hd
        rw [ite_false' hnot, ite_false' hd', add_zero]
        exact ih
    · rw [ite_false' (fun h => hw h.1), ite_false' hw, add_zero, add_zero]
      exact ih

private lemma simTBRW_rootLoopCount_eq {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) :
    ∀ n : ℕ, rootLoopCount (simTBRW U) n = urnZeroCount (U []) ((simTrace U n).visits []) := by
  intro n
  induction n with
  | zero => simp [rootLoopCount, urnZeroCount, simTrace, simInit]
  | succ n ih =>
    obtain ⟨hinj, hpar, hroot, hchlen, hchspec, haddr_bd, hvis, hret⟩ := simTrace_invariants hU n
    set st := simTrace U n
    set v := st.tbrw.2.2
    set w := st.addr v.val
    set c := st.visits w + 1
    set draw := (U w c).2
    set st' := simTrace U (n + 1)
    have hrl_step : rootLoopCount (simTBRW U) (n + 1) =
        rootLoopCount (simTBRW U) n + if rootLoopAt (simTBRW U) n then 1 else 0 := by
      unfold rootLoopCount
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hrl : rootLoopAt (simTBRW U) n
      · have hmem : n ∉ (Finset.range n).filter fun m => rootLoopAt (simTBRW U) m := by simp
        rw [ite_true' hrl, Finset.card_insert_of_notMem hmem, ite_true' hrl]
      · rw [ite_false' hrl, ite_false' hrl, add_zero]
    have hvis_root : st'.visits [] = st.visits [] + if w = [] then 1 else 0 := by
      dsimp [st', simTrace, simStep]
      by_cases hw : [] = w
      · have hw1 : [] = (simTrace U n).addr (simTrace U n).tbrw.2.2.val := hw
        have hw2 : w = [] := hw.symm
        simp only [ite_true' hw1, ite_true' hw2]
        rw [← hw1]
      · have hw1 : [] ≠ (simTrace U n).addr (simTrace U n).tbrw.2.2.val := hw
        have hw2 : w ≠ [] := Ne.symm hw
        simp only [ite_false' hw1, ite_false' hw2, add_zero]; rfl
    have hrl_iff : rootLoopAt (simTBRW U) n ↔ (w = [] ∧ draw = 0) := by
      unfold rootLoopAt simTBRW
      change (v.val = 0 ∧ st'.tbrw.2.2.val = 0) ↔ (w = [] ∧ draw = 0)
      constructor
      · rintro ⟨hv0, hv0'⟩
        have hw0 : w = [] := by
          have : v = 0 := Fin.ext hv0
          simp [w, this, hroot]
        refine ⟨hw0, ?_⟩
        by_contra hd0
        rcases simTrace_step_addr hU n with ⟨hd0', _⟩ | ⟨_, happ⟩
        · exact hd0 hd0'
        · have ha0 : st'.addr 0 = [] := (simTrace_invariants hU (n + 1)).2.2.1
          have haddr' : st'.addr st'.tbrw.2.2.val = w ++ [draw] := happ
          rw [hv0', ha0, hw0] at haddr'
          simp at haddr'
      · rintro ⟨hw0, hd0⟩
        have hv0 : v.val = 0 := by
          have h0 : st.addr 0 = st.addr v.val := by rw [hroot, ← hw0]
          exact (hinj 0 (by omega) v.val v.isLt h0).symm
        refine ⟨hv0, ?_⟩
        dsimp [st', simTrace, simStep]
        have hd0' : (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
            ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) + 1)).2 = 0 :=
          hd0
        split_ifs with h
        · rw [grow_walker]
          have hcast : (v.castLE (by dsimp [grow]; omega) :
              Fin ((grow st.tbrw ((U w c).1.colors - (U w (c - 1)).1.colors)).1 + 1)) = 0 :=
            Fin.ext hv0
          rw [hcast, RootedTree.parent_zero]
          rfl
        · exact absurd hd0' h
    rw [hrl_step, ih, hvis_root]
    by_cases hw : w = []
    · rw [ite_true' hw, urnZeroCount_succ]
      by_cases hd0 : draw = 0
      · have hrl : rootLoopAt (simTBRW U) n := hrl_iff.mpr ⟨hw, hd0⟩
        have hd0' : (U [] (st.visits [] + 1)).2 = 0 := by simpa [draw, c, hw] using hd0
        rw [ite_true' hrl, ite_true' hd0']
      · have hrl : ¬ rootLoopAt (simTBRW U) n := fun h => hd0 (hrl_iff.mp h).2
        have hd0' : (U [] (st.visits [] + 1)).2 ≠ 0 := by simpa [draw, c, hw] using hd0
        rw [ite_false' hrl, ite_false' hd0']
    · have hrl : ¬ rootLoopAt (simTBRW U) n := fun h => hw (hrl_iff.mp h).1
      rw [ite_false' hrl, ite_false' hw, add_zero, add_zero]

/-- On a valid urn array, the number of root loops by time `n` is at most the number
of zero draws of the root urn in its first `n` steps. -/
theorem simTBRW_rootLoopCount_le_urnZeroCount
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) (n : ℕ) :
    rootLoopCount (simTBRW U) n ≤ urnZeroCount (U []) n := by
  rw [simTBRW_rootLoopCount_eq hU n]
  refine urnZeroCount_mono (U []) ?_
  have hvis := (simTrace_invariants hU n).2.2.2.2.2.2.1 []
  rw [hvis]
  calc ((Finset.range n).filter fun t =>
        (simTrace U t).addr (simTrace U t).tbrw.2.2.val = []).card
      ≤ (Finset.range n).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := Finset.card_range n

private lemma simBPTree_mem_length (U : List ℕ → ℕ → UrnState × ℕ) (k d : ℕ) :
    ∀ p ∈ simBPTree U k d, p.1.length = d := by
  induction d with
  | zero =>
    intro p hp
    simp [simBPTree] at hp
    rw [hp]
    rfl
  | succ d ih =>
    intro p hp
    simp only [simBPTree, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨w, type⟩, hmem, m, _, rfl⟩
    simp [ih _ hmem]

private lemma simBPTree_nodup (U : List ℕ → ℕ → UrnState × ℕ) (k d : ℕ) :
    ((simBPTree U k d).map Prod.fst).Nodup := by
  induction d with
  | zero => simp [simBPTree]
  | succ d ih =>
    rw [simBPTree]
    have hmap : ((simBPTree U k d).flatMap fun ⟨w, type⟩ =>
          (List.range (urnColorsAtZeroTime (U w) type)).map fun m =>
            (w ++ [m + 1], urnDrawCountAtZeroTime (U w) type (m + 1))).map Prod.fst =
        (simBPTree U k d).flatMap fun ⟨w, type⟩ =>
          (List.range (urnColorsAtZeroTime (U w) type)).map fun m => w ++ [m + 1] := by
      simp [List.map_flatMap, Function.comp_def]
    rw [hmap, List.nodup_flatMap]
    refine ⟨fun ⟨w, type⟩ _ => ?_, ?_⟩
    · refine List.Nodup.map (fun m₁ m₂ heq => ?_) List.nodup_range
      have := List.append_cancel_left heq
      simp only [List.cons.injEq, and_true] at this
      omega
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx1 hx2
      simp only [List.mem_map, List.mem_range] at hx1 hx2
      rcases hx1 with ⟨m₁, _, rfl⟩
      rcases hx2 with ⟨m₂, _, heq⟩
      have hlen1 := simBPTree_mem_length U k d _ (List.getElem_mem hi)
      have hlen2 := simBPTree_mem_length U k d _ (List.getElem_mem hj)
      have hdrop := congrArg List.dropLast heq
      simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
        List.append_nil] at hdrop
      have hget_eq : ((simBPTree U k d).map Prod.fst)[i]'(by simpa using hi) =
          ((simBPTree U k d).map Prod.fst)[j]'(by simpa using hj) := by
        simpa using hdrop.symm
      have hinj := ih.getElem_inj_iff.mp hget_eq
      omega

private lemma urnZeroTime_untopD_eq {u : ℕ → UrnState × ℕ}
    (_hu0 : u 0 = (initialUrn, 0))
    (hu_step : ∀ n, (u (n + 1)).1.colors ≥ (u n).1.colors ∧ (u (n + 1)).2 < (u (n + 1)).1.colors)
    (hu_fin : ∀ c, urnZeroTime u c ≠ ⊤) (type : ℕ) :
    (urnZeroTime u type).untopD 0 =
      type + ∑ m ∈ Finset.range (urnColorsAtZeroTime u type),
        urnDrawCountAtZeroTime u type (m + 1) := by
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp (hu_fin type)
  have huntop : (urnZeroTime u type).untopD 0 = T := by rw [← hT]; rfl
  have hzc : urnZeroCount u T = type := ((urnZeroTime_eq_coe_iff u).mp hT.symm).1
  have hcol_mono : ∀ ⦃a b : ℕ⦄, a ≤ b → (u a).1.colors ≤ (u b).1.colors := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hu_step _).1
  have hcolors_eq : urnColorsAtZeroTime u type = (u T).1.colors - 1 := by
    simp [urnColorsAtZeroTime, huntop]
  rw [huntop, hcolors_eq]
  let zeroSet := (Finset.Icc 1 T).filter fun n => (u n).2 = 0
  let drawSet (m : ℕ) := (Finset.Icc 1 T).filter fun n => (u n).2 = m + 1
  have hpart : Finset.Icc 1 T =
      zeroSet ∪ (Finset.range ((u T).1.colors - 1)).biUnion drawSet := by
    ext n
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, zeroSet, drawSet,
      Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hn
      by_cases h0 : (u n).2 = 0
      · exact Or.inl ⟨hn, h0⟩
      · refine Or.inr ⟨(u n).2 - 1, ?_, hn, ?_⟩
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n from hn.1)
          rw [Nat.add_comm] at hk
          have hlt := (hu_step k).2
          rw [← hk] at hlt
          have hle := hcol_mono hn.2
          omega
        · omega
    · rintro (⟨hn, _⟩ | ⟨_, _, hn, _⟩) <;> exact hn
  have hdisj_zd : Disjoint zeroSet ((Finset.range ((u T).1.colors - 1)).biUnion drawSet) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [zeroSet, drawSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range] at hn1 hn2
    rcases hn2 with ⟨_, _, _, h2⟩
    omega
  have hdisj_draw : Set.PairwiseDisjoint ↑(Finset.range ((u T).1.colors - 1)) drawSet := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [drawSet, Finset.mem_filter] at hn1 hn2
    omega
  have hT_eq : T = zeroSet.card + ∑ m ∈ Finset.range ((u T).1.colors - 1), (drawSet m).card := by
    calc T = (Finset.Icc 1 T).card := by simp
      _ = (zeroSet ∪ (Finset.range ((u T).1.colors - 1)).biUnion drawSet).card := by rw [hpart]
      _ = zeroSet.card + ((Finset.range ((u T).1.colors - 1)).biUnion drawSet).card :=
          Finset.card_union_of_disjoint hdisj_zd
      _ = zeroSet.card + ∑ m ∈ Finset.range ((u T).1.colors - 1), (drawSet m).card := by
          rw [Finset.card_biUnion hdisj_draw]
  have h1 : zeroSet.card = type := by simpa [urnZeroCount, zeroSet] using hzc
  have h2 : ∑ m ∈ Finset.range ((u T).1.colors - 1), (drawSet m).card =
      ∑ m ∈ Finset.range ((u T).1.colors - 1), urnDrawCountAtZeroTime u type (m + 1) :=
    Finset.sum_congr rfl fun m _ => by
      simp [urnDrawCountAtZeroTime, urnColorCount, huntop, drawSet]
  conv_lhs => rw [hT_eq]
  exact congrArg₂ (· + ·) h1 h2

private lemma simBPTree_eq_nil_of_le (U : List ℕ → ℕ → UrnState × ℕ) (k D : ℕ)
    (hD : simBPTree U k D = []) : ∀ d, D ≤ d → simBPTree U k d = [] := by
  intro d hd
  induction hd with
  | refl => exact hD
  | step _ ih => simp [simBPTree, ih]

private lemma rootLoopCount_step_le (x : ℕ → TBRWState) (n : ℕ) :
    rootLoopCount x (n + 1) ≤ rootLoopCount x n + 1 := by
  unfold rootLoopCount
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : rootLoopAt x n
  · rw [ite_true' h]
    have hmem : n ∉ (Finset.range n).filter fun m => rootLoopAt x m := by simp
    rw [Finset.card_insert_of_notMem hmem]
  · rw [ite_false' h]
    omega

private lemma exists_rootLoopCount_eq_of_le (x : ℕ → TBRWState) (B k : ℕ)
    (hk : k ≤ rootLoopCount x B) : ∃ n ≤ B, rootLoopCount x n = k := by
  induction B with
  | zero =>
    simp [rootLoopCount] at hk
    exact ⟨0, le_rfl, by simp [rootLoopCount, hk]⟩
  | succ B ih =>
    by_cases hk' : k ≤ rootLoopCount x B
    · obtain ⟨n, hnB, hnk⟩ := ih hk'
      exact ⟨n, Nat.le_succ_of_le hnB, hnk⟩
    · have hstep := rootLoopCount_step_le x B
      have heq : rootLoopCount x (B + 1) = k := by omega
      exact ⟨B + 1, le_rfl, heq⟩

private lemma urnZeroTime_untopD_spec
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) (w : List ℕ) (c : ℕ) :
    urnZeroCount (U w) ((urnZeroTime (U w) c).untopD 0) = c ∧
      (∀ m < (urnZeroTime (U w) c).untopD 0, urnZeroCount (U w) m ≠ c) := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ((hU w).2.2 c)
  have huntop : (urnZeroTime (U w) c).untopD 0 = t := by rw [← ht]; rfl
  rw [huntop]
  exact (urnZeroTime_eq_coe_iff (U w)).mp ht.symm

private lemma simTBRW_rootLoop_visits_bound
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) (k : ℕ) :
    ∀ n : ℕ, rootLoopCount (simTBRW U) n < k →
      (simTrace U n).visits [] < (urnZeroTime (U []) k).untopD 0 ∧
      ∀ d : ℕ,
        (∀ p ∈ simBPTree U k d,
          (simTrace U n).visits p.1 ≤ (urnZeroTime (U p.1) p.2).untopD 0) ∧
        (∀ w : List ℕ, w.length = d → w ∉ (simBPTree U k d).map Prod.fst →
          (simTrace U n).visits w = 0) := by
  have hzt_spec := urnZeroTime_untopD_spec hU
  intro n hn
  have hroot_lt : (simTrace U n).visits [] < (urnZeroTime (U []) k).untopD 0 := by
    rw [simTBRW_rootLoopCount_eq hU n] at hn
    by_contra hge
    push Not at hge
    have hle : k ≤ urnZeroCount (U []) ((simTrace U n).visits []) := by
      rw [← (hzt_spec [] k).1]
      exact urnZeroCount_mono (U []) hge
    omega
  refine ⟨hroot_lt, fun d => ?_⟩
  induction d with
  | zero =>
    refine ⟨fun p hp => ?_, fun w hlen hnot => ?_⟩
    · simp [simBPTree] at hp
      rw [hp]
      exact hroot_lt.le
    · exfalso; apply hnot
      have : w = [] := List.length_eq_zero_iff.mp hlen
      subst this
      simp [simBPTree]
  | succ d ih =>
    rcases ih with ⟨ih_in, ih_out⟩
    have hent_le : ∀ w' type' m, (w', type') ∈ simBPTree U k d →
        m < urnColorsAtZeroTime (U w') type' →
        simEntries U (w' ++ [m + 1]) n ≤ urnDrawCountAtZeroTime (U w') type' (m + 1) := by
      intro w' type' m hmem hm
      have hvis_le := ih_in (w', type') hmem
      have h1 := simEntries_le_urnColorCount hU w' m n
      have h2 : urnColorCount (U w') ((simTrace U n).visits w') (m + 1) ≤
          urnColorCount (U w') ((urnZeroTime (U w') type').untopD 0) (m + 1) := by
        unfold urnColorCount
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hvis_le))
      exact h1.trans h2
    have hzero_out : ∀ w : List ℕ, w.length = d + 1 →
        w ∉ (simBPTree U k (d + 1)).map Prod.fst → (simTrace U n).visits w = 0 := by
      intro w hlen hnot
      have hw_ne : w ≠ [] := by intro h; subst h; simp at hlen
      have hdrop_len : w.dropLast.length = d := by simp [hlen]
      by_contra hvis0
      have hvis_pos : 0 < (simTrace U n).visits w := Nat.pos_of_ne_zero hvis0
      have hent_pos : 0 < simEntries U w n := by
        have hvis_eq := (simTrace_invariants hU n).2.2.2.2.2.2.1 w
        rw [hvis_eq, Finset.card_pos] at hvis_pos
        rcases hvis_pos with ⟨t, ht⟩
        rw [Finset.mem_filter, Finset.mem_range] at ht
        have hsub_t := (simReturns_le_simEntries hU hw_ne t).2 (by
          rw [ht.2])
        have hmono_ent : simEntries U w t ≤ simEntries U w n := by
          unfold simEntries
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono ht.1.le))
        omega
      unfold simEntries at hent_pos
      rw [Finset.card_pos] at hent_pos
      rcases hent_pos with ⟨t, ht⟩
      rw [Finset.mem_filter, Finset.mem_range] at ht
      have hw_drop_in : w.dropLast ∈ (simBPTree U k d).map Prod.fst := by
        by_contra hnot_drop
        have hvis_t : (simTrace U t).visits w.dropLast = 0 := by
          have hle_t : (simTrace U t).visits w.dropLast ≤ (simTrace U n).visits w.dropLast := by
            rw [(simTrace_invariants hU t).2.2.2.2.2.2.1 w.dropLast,
              (simTrace_invariants hU n).2.2.2.2.2.2.1 w.dropLast]
            exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono ht.1.le))
          have h0 := ih_out w.dropLast hdrop_len hnot_drop
          omega
        have hvis_t1 : (simTrace U (t + 1)).visits w.dropLast = 1 := by
          have := (simTrace_invariants hU (t + 1)).2.2.2.2.2.2.1 w.dropLast
          rw [this, Finset.range_add_one, Finset.filter_insert, ite_true' ht.2.1]
          have hmem : t ∉ (Finset.range t).filter fun t' =>
              (simTrace U t').addr (simTrace U t').tbrw.2.2.val = w.dropLast := by simp
          rw [Finset.card_insert_of_notMem hmem]
          have h0 : ((Finset.range t).filter fun t' =>
              (simTrace U t').addr (simTrace U t').tbrw.2.2.val = w.dropLast).card = 0 := by
            rw [← (simTrace_invariants hU t).2.2.2.2.2.2.1 w.dropLast]
            have hle_t : (simTrace U t).visits w.dropLast ≤ (simTrace U n).visits w.dropLast := by
              rw [(simTrace_invariants hU t).2.2.2.2.2.2.1 w.dropLast,
                (simTrace_invariants hU n).2.2.2.2.2.2.1 w.dropLast]
              exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono ht.1.le))
            have h0' := ih_out w.dropLast hdrop_len hnot_drop
            omega
          rw [h0]
        have hle_n : (simTrace U (t + 1)).visits w.dropLast ≤ (simTrace U n).visits w.dropLast := by
          rw [(simTrace_invariants hU (t + 1)).2.2.2.2.2.2.1 w.dropLast,
            (simTrace_invariants hU n).2.2.2.2.2.2.1 w.dropLast]
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono ht.1))
        have h0' := ih_out w.dropLast hdrop_len hnot_drop
        omega
      rw [List.mem_map] at hw_drop_in
      rcases hw_drop_in with ⟨⟨w', type'⟩, hmem_d, hw'_eq⟩
      dsimp only at hw'_eq
      rw [hw'_eq] at hmem_d
      have hlast : ∃ m < urnColorsAtZeroTime (U w.dropLast) type', w = w.dropLast ++ [m + 1] := by
        have hstep_addr := simTrace_step_addr hU t
        dsimp only at hstep_addr
        rw [ht.2.1, ht.2.2] at hstep_addr
        rcases hstep_addr with ⟨_, heq_drop⟩ | ⟨hd_ne0, heq_app⟩
        · exfalso
          have hlen_le : w.length ≤ w.dropLast.dropLast.length := by rw [← heq_drop]
          simp only [List.length_dropLast, hlen] at hlen_le
          omega
        · set c_t := (simTrace U t).visits w.dropLast + 1
          set draw_t := (U w.dropLast c_t).2
          have hdraw_lt : draw_t < (U w.dropLast c_t).1.colors :=
            ((hU w.dropLast).2.1 ((simTrace U t).visits w.dropLast)).2
          have hvis_le_t : (simTrace U t).visits w.dropLast + 1 ≤
              (simTrace U n).visits w.dropLast := by
            rw [(simTrace_invariants hU t).2.2.2.2.2.2.1 w.dropLast,
              (simTrace_invariants hU n).2.2.2.2.2.2.1 w.dropLast]
            have hss : insert t ((Finset.range t).filter fun t' =>
                  (simTrace U t').addr (simTrace U t').tbrw.2.2.val = w.dropLast) ⊆
                (Finset.range n).filter fun t' =>
                  (simTrace U t').addr (simTrace U t').tbrw.2.2.val = w.dropLast := by
              intro x hx
              rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hx
              rw [Finset.mem_filter, Finset.mem_range]
              rcases hx with rfl | ⟨hx1, hx2⟩
              · exact ⟨ht.1, ht.2.1⟩
              · exact ⟨hx1.trans ht.1, hx2⟩
            have hmem : t ∉ (Finset.range t).filter fun t' =>
                (simTrace U t').addr (simTrace U t').tbrw.2.2.val = w.dropLast := by simp
            rw [← Finset.card_insert_of_notMem hmem]
            exact Finset.card_le_card hss
          have hvis_le_zt : c_t ≤ (urnZeroTime (U w.dropLast) type').untopD 0 :=
            hvis_le_t.trans (ih_in (w.dropLast, type') hmem_d)
          have hcol_mono : ∀ ⦃a b : ℕ⦄, a ≤ b →
              (U w.dropLast a).1.colors ≤ (U w.dropLast b).1.colors := by
            intro a b hab
            induction hab with
            | refl => exact le_rfl
            | step _ ih => exact ih.trans ((hU w.dropLast).2.1 _).1
          have hcol_le : (U w.dropLast c_t).1.colors ≤
              (U w.dropLast ((urnZeroTime (U w.dropLast) type').untopD 0)).1.colors :=
            hcol_mono hvis_le_zt
          have hcolors_eq : urnColorsAtZeroTime (U w.dropLast) type' =
              (U w.dropLast ((urnZeroTime (U w.dropLast) type').untopD 0)).1.colors - 1 := by
            simp [urnColorsAtZeroTime]
          refine ⟨draw_t - 1, by omega, ?_⟩
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hd_ne0)]
          exact heq_app
      rcases hlast with ⟨m, hm_lt, hm_eq⟩
      apply hnot
      rw [List.mem_map]
      refine ⟨(w.dropLast ++ [m + 1], urnDrawCountAtZeroTime (U w.dropLast) type' (m + 1)), ?_,
        hm_eq.symm⟩
      rw [simBPTree, List.mem_flatMap]
      refine ⟨(w.dropLast, type'), hmem_d, ?_⟩
      rw [List.mem_map]
      exact ⟨m, List.mem_range.mpr hm_lt, rfl⟩
    refine ⟨fun p hp => ?_, hzero_out⟩
    rcases p with ⟨w, type⟩
    rw [simBPTree, List.mem_flatMap] at hp
    rcases hp with ⟨⟨w', type'⟩, hmem_d, hp'⟩
    simp only [List.mem_map, List.mem_range] at hp'
    rcases hp' with ⟨m, hm_lt, heq⟩
    cases heq
    have hent := hent_le w' type' m hmem_d hm_lt
    by_contra hvis_gt
    push Not at hvis_gt
    dsimp only at hvis_gt
    have h_occ : ∃ t < n,
        (simTrace U t).addr (simTrace U t).tbrw.2.2.val = w' ++ [m + 1] ∧
        (simTrace U t).visits (w' ++ [m + 1]) = (urnZeroTime (U (w' ++ [m + 1]))
          (urnDrawCountAtZeroTime (U w') type' (m + 1))).untopD 0 := by
      clear hzero_out hent hn hroot_lt ih_in ih_out hent_le
      induction n with
      | zero =>
        simp [simTrace, simInit] at hvis_gt
      | succ n' ihn' =>
        by_cases hgt' : (urnZeroTime (U (w' ++ [m + 1]))
            (urnDrawCountAtZeroTime (U w') type' (m + 1))).untopD 0 < (simTrace U n').visits (w' ++ [m + 1])
        · obtain ⟨t, ht_lt, ht_addr, ht_vis⟩ := ihn' hgt'
          exact ⟨t, Nat.lt_succ_of_lt ht_lt, ht_addr, ht_vis⟩
        · have hvis_step : (simTrace U (n' + 1)).visits (w' ++ [m + 1]) =
              (simTrace U n').visits (w' ++ [m + 1]) +
                if (simTrace U n').addr (simTrace U n').tbrw.2.2.val = w' ++ [m + 1] then 1 else 0 := by
            dsimp [simTrace, simStep]
            by_cases hw : w' ++ [m + 1] = (simTrace U n').addr (simTrace U n').tbrw.2.2.val
            · simp only [ite_true' hw, ite_true' hw.symm]
              rw [hw]
            · simp only [ite_false' hw, ite_false' (Ne.symm hw), add_zero]
          have hle' : (simTrace U n').visits (w' ++ [m + 1]) ≤
              (urnZeroTime (U (w' ++ [m + 1]))
                (urnDrawCountAtZeroTime (U w') type' (m + 1))).untopD 0 := by omega
          have heq_addr : (simTrace U n').addr (simTrace U n').tbrw.2.2.val = w' ++ [m + 1] := by
            by_contra hne
            rw [ite_false' hne, add_zero] at hvis_step
            omega
          rw [ite_true' heq_addr] at hvis_step
          exact ⟨n', Nat.lt_succ_self n', heq_addr, by omega⟩
    rcases h_occ with ⟨t, ht_lt, ht_addr, ht_vis⟩
    have hret_t := (simTrace_invariants hU t).2.2.2.2.2.2.2 (w' ++ [m + 1]) (by simp)
    rw [ht_vis, (hzt_spec (w' ++ [m + 1]) _).1] at hret_t
    have hsub_t := (simReturns_le_simEntries hU (by simp : w' ++ [m + 1] ≠ []) t).2 (by
      rw [ht_addr])
    have hmono_ent : simEntries U (w' ++ [m + 1]) t ≤ simEntries U (w' ++ [m + 1]) n := by
      unfold simEntries
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono ht_lt.le))
    omega

/-- Under a valid urn array, every non-root vertex has an address of the form
`w ++ [m + 1]`. -/
private lemma simTrace_addr_nonroot_append (U : List ℕ → ℕ → UrnState × ℕ) :
    ∀ n : ℕ, ∀ u : ℕ, u < (simTrace U n).tbrw.1 + 1 → u ≠ 0 →
      ∃ w : List ℕ, ∃ m : ℕ, (simTrace U n).addr u = w ++ [m + 1] := by
  intro n
  induction n with
  | zero =>
    intro u hu hu0
    simp [simTrace, simInit, initialState] at hu
    omega
  | succ n ih =>
    intro u hu hu0
    by_cases huold : u < (simTrace U n).tbrw.1 + 1
    · have haddr : (simTrace U (n + 1)).addr u = (simTrace U n).addr u := by
        dsimp [simTrace, simStep]
        exact ite_true' huold
      rw [haddr]
      exact ih u huold hu0
    · refine ⟨(simTrace U n).addr (simTrace U n).tbrw.2.2.val,
        ((simTrace U n).children ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)).length +
          (u - ((simTrace U n).tbrw.1 + 1)), ?_⟩
      dsimp [simTrace, simStep]
      exact ite_false' huold

/-- Under a valid urn array, the depth of every vertex equals the length of its
Ulam–Harris address. -/
private lemma depthAux_eq_addr_length {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (n : ℕ) :
    ∀ u : Fin ((simTrace U n).tbrw.1 + 1),
      depthAux (simTrace U n).tbrw.2.1 u = ((simTrace U n).addr u.val).length := by
  rcases simTrace_invariants hU n with
    ⟨hinj, hpar, hroot, hchlen, hchspec, haddr_bd, hvis, hret⟩
  intro u
  suffices H : ∀ m (hm : m < (simTrace U n).tbrw.1 + 1),
      depthAux (simTrace U n).tbrw.2.1 ⟨m, hm⟩ =
        ((simTrace U n).addr m).length from H u.val u.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst m
      simp [hroot]
    · let T := (simTrace U n).tbrw.2.1
      let u : Fin ((simTrace U n).tbrw.1 + 1) := ⟨m, hm⟩
      have hne : u ≠ 0 := fun h => hm0 (congrArg Fin.val h)
      have hne' : (⟨m, hm⟩ : Fin ((simTrace U n).tbrw.1 + 1)) ≠ 0 := hne
      have hp_fin : T.parent u < u := T.parent_lt u (Fin.pos_iff_ne_zero.mpr hne)
      have hp_lt : (T.parent u).val < m := by
        rw [Fin.lt_def] at hp_fin
        simpa [u] using hp_fin
      have haddr_ne : (simTrace U n).addr m ≠ [] := by
        intro hempty
        have h0 : (simTrace U n).addr 0 = [] := hroot
        have heq := hinj m hm 0 (by omega) (by simp [hempty, h0])
        exact hm0 heq
      have hdrop_len : ((simTrace U n).addr m).dropLast.length + 1 =
          ((simTrace U n).addr m).length := by
        have hpos : 0 < ((simTrace U n).addr m).length := by
          cases h : (simTrace U n).addr m with
          | nil => exact (haddr_ne h).elim
          | cons a l => simp
        rw [List.length_dropLast]
        omega
      have hpar_val : (simTrace U n).addr (T.parent u).val =
          ((simTrace U n).addr m).dropLast := hpar u hne
      have hdp := ih (T.parent u).val hp_lt (T.parent u).isLt
      rw [depthAux.eq_def]
      simp only [hne', ↓reduceDIte]
      rw [hdp, hpar_val, hdrop_len]

/-- Every vertex present at a time with fewer than `k` root loops occurs in the
corresponding generation of the coupled branching tree `simBPTree U k`. -/
private lemma simTBRW_vertices_mem_simBPTree
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) (k n : ℕ)
    (hn : rootLoopCount (simTBRW U) n < k) :
    ∀ u : Fin ((simTrace U n).tbrw.1 + 1),
      (simTrace U n).addr u.val ∈
        (simBPTree U k ((simTrace U n).addr u.val).length).map Prod.fst := by
  intro u
  rcases simTrace_invariants hU n with
    ⟨hinj, hpar, hroot, hchlen, hchspec, haddr_bd, hvis, hret⟩
  have hbound := simTBRW_rootLoop_visits_bound hU k n hn
  by_cases hu0 : u.val = 0
  · have hu : u = 0 := Fin.ext (by simpa using hu0)
    subst hu
    simp [simBPTree, hroot]
  · obtain ⟨w, m, hw⟩ := simTrace_addr_nonroot_append U n u.val u.isLt hu0
    have hm_lt : m < ((simTrace U n).children w).length :=
      haddr_bd u.val u.isLt w m hw
    have hlen_pos : 0 < ((simTrace U n).children w).length := by omega
    have hvis_pos : 0 < (simTrace U n).visits w := by
      by_contra hnot
      have hv0 : (simTrace U n).visits w = 0 := Nat.eq_zero_of_not_pos hnot
      have hlen0 : ((simTrace U n).children w).length = 0 := by
        rw [hchlen w, hv0]
        have hvalid0 := (hU w).1
        simp [hvalid0, initialUrn]
      omega
    have hw_mem : w ∈ (simBPTree U k w.length).map Prod.fst := by
      by_contra hnot
      have hzero := (hbound.2 w.length).2 w rfl hnot
      omega
    rw [List.mem_map] at hw_mem
    rcases hw_mem with ⟨⟨w', type⟩, hmem, hweq⟩
    dsimp only at hweq
    subst w'
    rw [hw]
    have hlen : (w ++ [m + 1]).length = w.length + 1 := by simp
    rw [hlen]
    rw [simBPTree]
    rw [List.mem_map]
    refine ⟨(w ++ [m + 1], urnDrawCountAtZeroTime (U w) type (m + 1)), ?_, rfl⟩
    rw [List.mem_flatMap]
    refine ⟨(w, type), hmem, ?_⟩
    have hvis_le : (simTrace U n).visits w ≤ (urnZeroTime (U w) type).untopD 0 :=
      (hbound.2 w.length).1 (w, type) hmem
    have hmono : ∀ a b : ℕ, a ≤ b →
        (U w a).1.colors ≤ (U w b).1.colors := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans ((hU w).2.1 _).1
    have hch_le : ((simTrace U n).children w).length ≤ urnColorsAtZeroTime (U w) type := by
      rw [hchlen w]
      unfold urnColorsAtZeroTime
      exact Nat.sub_le_sub_right (hmono _ _ hvis_le) 1
    have hm_col : m < urnColorsAtZeroTime (U w) type := by omega
    rw [List.mem_map]
    exact ⟨m, List.mem_range.mpr hm_col, rfl⟩

/-- **Pathwise height bound from branching-process extinction.** If the coupled
branching process started at type `k` is extinct by generation `D`, then before the
`k`-th root-loop crossing the TBRW tree has height `< D` (and the walker depth is
`< D`). -/
theorem simTBRW_height_lt_of_simBP_eq_nil
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) {k D n : ℕ}
    (hD : simBP U k D = []) (hn : rootLoopCount (simTBRW U) n < k) :
    treeHeight (simTBRW U n) < D ∧ walkerDepth (simTBRW U n) < D := by
  have htree_nil : simBPTree U k D = [] := by
    unfold simBP at hD
    exact List.map_eq_nil_iff.mp hD
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with hD0 | h
    · subst hD0
      simp [simBP, simBPTree] at hD
    · exact h
  have hmem := simTBRW_vertices_mem_simBPTree hU k n hn
  have haddr_lt : ∀ u : Fin ((simTrace U n).tbrw.1 + 1),
      ((simTrace U n).addr u.val).length < D := by
    intro u
    by_contra hge
    push Not at hge
    have hnil : simBPTree U k ((simTrace U n).addr u.val).length = [] :=
      simBPTree_eq_nil_of_le U k D htree_nil _ hge
    have hmem_u := hmem u
    rw [hnil] at hmem_u
    simp at hmem_u
  have hdepth_lt : ∀ u : Fin ((simTrace U n).tbrw.1 + 1),
      depthAux (simTrace U n).tbrw.2.1 u < D := by
    intro u
    rw [depthAux_eq_addr_length hU n u]
    exact haddr_lt u
  constructor
  · unfold simTBRW treeHeight
    have hle : (Finset.univ : Finset (Fin ((simTrace U n).tbrw.1 + 1))).sup
        (depthAux (simTrace U n).tbrw.2.1) ≤ D - 1 := by
      exact Finset.sup_le fun u _ => Nat.le_sub_one_of_lt (hdepth_lt u)
    omega
  · simpa [simTBRW, walkerDepth] using hdepth_lt (simTrace U n).tbrw.2.2

/-- Core pathwise coupling bound: on a valid urn array `U`, if `simBP U k D = []`
for some depth `D`, then `rootLoopTime (simTBRW U) k < ⊤` and its time is bounded by
`k + 2 * ∑ d ∈ Finset.range D, (simBP U k d).sum`. -/
theorem simTBRW_rootLoopTime_le_of_simBP_eq_nil
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) (k D : ℕ)
    (hD : simBP U k D = []) :
    rootLoopTime (simTBRW U) k ≠ ⊤ ∧
      (rootLoopTime (simTBRW U) k).untopD 0 ≤
        k + 2 * ∑ d ∈ Finset.range D, (simBP U k d).sum := by
  have htree_nil : simBPTree U k D = [] := by
    unfold simBP at hD
    exact List.map_eq_nil_iff.mp hD
  have hzt_spec := urnZeroTime_untopD_spec hU
  have hbound := simTBRW_rootLoop_visits_bound hU k
  set B := k + 2 * ∑ d ∈ Finset.range D, (simBP U k d).sum
  have hsum_zt :
      ∑ d ∈ Finset.range D, ((simBPTree U k d).map fun p => (urnZeroTime (U p.1) p.2).untopD 0).sum ≤
        B := by
    have h_untop : ∀ d,
        ((simBPTree U k d).map fun p => (urnZeroTime (U p.1) p.2).untopD 0).sum =
          (simBP U k d).sum + (simBP U k (d + 1)).sum := by
      intro d
      have h_eq : (simBPTree U k d).map (fun p => (urnZeroTime (U p.1) p.2).untopD 0) =
          (simBPTree U k d).map (fun p => p.2 +
            ((List.range (urnColorsAtZeroTime (U p.1) p.2)).map
              fun m => urnDrawCountAtZeroTime (U p.1) p.2 (m + 1)).sum) := by
        refine List.map_congr_left fun p _ => ?_
        rw [urnZeroTime_untopD_eq (hU p.1).1 (hU p.1).2.1 (hU p.1).2.2 p.2]
        rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      rw [h_eq, List.sum_map_add]
      congr 1
      have hbp_next : simBP U k (d + 1) =
          ((simBPTree U k d).map fun p =>
            (List.range (urnColorsAtZeroTime (U p.1) p.2)).map
              fun m => urnDrawCountAtZeroTime (U p.1) p.2 (m + 1)).flatten := by
        simp [simBP, simBPTree, List.flatMap_def, Function.comp_def]
      rw [hbp_next, List.sum_flatten, List.map_map]
      rfl
    have hsum_eq :
        ∑ d ∈ Finset.range D, ((simBPTree U k d).map fun p => (urnZeroTime (U p.1) p.2).untopD 0).sum =
          (∑ d ∈ Finset.range D, (simBP U k d).sum) +
            ∑ d ∈ Finset.range D, (simBP U k (d + 1)).sum := by
      simp_rw [h_untop, Finset.sum_add_distrib]
    have hshift : ∑ d ∈ Finset.range D, (simBP U k (d + 1)).sum ≤
        ∑ d ∈ Finset.range D, (simBP U k d).sum := by
      by_cases hD0 : D = 0
      · subst hD0; simp
      · have h1 : ∑ d ∈ Finset.range D, (simBP U k (d + 1)).sum + (simBP U k 0).sum =
            ∑ d ∈ Finset.range D, (simBP U k d).sum + (simBP U k D).sum := by
          rw [← Finset.sum_range_succ, Finset.sum_range_succ']
        rw [hD, List.sum_nil, add_zero] at h1
        omega
    omega
  have hk_le : k ≤ rootLoopCount (simTBRW U) B := by
    by_contra hlt
    push Not at hlt
    obtain ⟨hroot_lt, hbd_all⟩ := hbound B hlt
    let S : Finset (List ℕ) :=
      (Finset.range D).biUnion fun d => ((simBPTree U k d).map Prod.fst).toFinset
    have hmem_S : ∀ t ∈ Finset.range B,
        (simTrace U t).addr (simTrace U t).tbrw.2.2.val ∈ S := by
      intro t ht
      rw [Finset.mem_range] at ht
      set wt := (simTrace U t).addr (simTrace U t).tbrw.2.2.val
      have hvis_pos : 0 < (simTrace U B).visits wt := by
        rw [(simTrace_invariants hU B).2.2.2.2.2.2.1 wt, Finset.card_pos]
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, rfl⟩⟩
      have hmem_len : wt ∈ (simBPTree U k wt.length).map Prod.fst := by
        by_contra hnot
        have := (hbd_all wt.length).2 wt rfl hnot
        omega
      have hlen_lt : wt.length < D := by
        by_contra hge
        push Not at hge
        rw [simBPTree_eq_nil_of_le U k D htree_nil wt.length hge] at hmem_len
        simp at hmem_len
      rw [Finset.mem_biUnion]
      exact ⟨wt.length, Finset.mem_range.mpr hlen_lt, List.mem_toFinset.mpr hmem_len⟩
    have hB_eq : B = ∑ w ∈ S, (simTrace U B).visits w := by
      calc B = (Finset.range B).card := (Finset.card_range B).symm
        _ = ∑ w ∈ S, ((Finset.range B).filter fun t =>
              (simTrace U t).addr (simTrace U t).tbrw.2.2.val = w).card := by
            rw [Finset.card_eq_sum_card_fiberwise hmem_S]
        _ = ∑ w ∈ S, (simTrace U B).visits w := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [(simTrace_invariants hU B).2.2.2.2.2.2.1 w]
    have hdisj : Set.PairwiseDisjoint ↑(Finset.range D)
        (fun d => ((simBPTree U k d).map Prod.fst).toFinset) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [List.mem_toFinset, List.mem_map] at hw1 hw2
      rcases hw1 with ⟨p₁, hp₁, rfl⟩
      rcases hw2 with ⟨p₂, hp₂, heq⟩
      have := simBPTree_mem_length U k d₁ p₁ hp₁
      have := simBPTree_mem_length U k d₂ p₂ hp₂
      rw [heq] at *
      omega
    have hS_sum : ∑ w ∈ S, (simTrace U B).visits w =
        ∑ d ∈ Finset.range D, ((simBPTree U k d).map fun p => (simTrace U B).visits p.1).sum := by
      dsimp only [S]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hnd : ((simBPTree U k d).map Prod.fst).Nodup := simBPTree_nodup U k d
        rw [List.sum_toFinset _ hnd, List.map_map]
        rfl
      · intro d₁ hd₁ d₂ hd₂ hne
        exact hdisj (Finset.mem_coe.mpr hd₁) (Finset.mem_coe.mpr hd₂) hne
    have hB_lt : B < ∑ d ∈ Finset.range D,
        ((simBPTree U k d).map fun p => (urnZeroTime (U p.1) p.2).untopD 0).sum := by
      rw [hB_eq, hS_sum]
      by_cases hD0 : D = 0
      · subst hD0; simp [simBPTree] at htree_nil
      · have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hDpos)]
        have h_erase : ∑ d ∈ (Finset.range D).erase 0,
              ((simBPTree U k d).map fun p => (simTrace U B).visits p.1).sum ≤
            ∑ d ∈ (Finset.range D).erase 0,
              ((simBPTree U k d).map fun p => (urnZeroTime (U p.1) p.2).untopD 0).sum := by
          refine Finset.sum_le_sum fun d _ => list_sum_map_le _ _ _ fun p hp => ?_
          exact (hbd_all d).1 p hp
        have h0_lt : ((simBPTree U k 0).map fun p => (simTrace U B).visits p.1).sum <
            ((simBPTree U k 0).map fun p => (urnZeroTime (U p.1) p.2).untopD 0).sum := by
          simp only [simBPTree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          exact hroot_lt
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hDpos)]
        omega
    omega
  obtain ⟨n_hit, hnB, hnk⟩ := exists_rootLoopCount_eq_of_le (simTBRW U) B k hk_le
  have hex : ∃ n, rootLoopCount (simTBRW U) n = k := ⟨n_hit, hnk⟩
  have hle_wt : rootLoopTime (simTBRW U) k ≤ (B : WithTop ℕ) := by
    classical
    unfold rootLoopTime
    rw [dite_true' hex]
    exact_mod_cast (Nat.find_min' hex hnk).trans hnB
  have hne_top : rootLoopTime (simTBRW U) k ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hle_wt
  refine ⟨hne_top, ?_⟩
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne_top
  rw [← ht] at hle_wt ⊢
  simp only [WithTop.untopD_coe]
  exact WithTop.coe_le_coe.mp hle_wt

/-! ### Milestone 3B-2: Forward independent-urns law, `simTBRW_law`, `simBP_law`, and Theorem 1.1 -/

instance (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) : IsProbabilityMeasure (urnTrajectory ρ hρ ν) := by
  unfold urnTrajectory urnTrajectoryFrom
  infer_instance

/-- Product measure on the Ulam–Harris array of independent urn trajectories. -/
@[expose] noncomputable def urnArrayMeasure (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    Measure (List ℕ → ℕ → UrnState × ℕ) :=
  Measure.infinitePi fun _ : List ℕ => urnTrajectory ρ hρ ν

instance (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) : IsProbabilityMeasure (urnArrayMeasure ρ hρ ν) := by
  unfold urnArrayMeasure
  infer_instance

/-- Under `νMean < ρ`, `ValidUrnArray U` holds `urnArrayMeasure`-almost surely. -/
theorem ae_validUrnArray {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∀ᵐ U ∂(urnArrayMeasure ρ hρ ν), ValidUrnArray U := by
  unfold ValidUrnArray
  rw [ae_all_iff]
  intro w
  have hmap : (urnArrayMeasure ρ hρ ν).map (fun U : List ℕ → ℕ → UrnState × ℕ => U w) =
      urnTrajectory ρ hρ ν := by
    unfold urnArrayMeasure
    exact Measure.infinitePi_map_eval (fun _ : List ℕ => urnTrajectory ρ hρ ν) w
  have hae : ∀ᵐ x ∂(urnTrajectory ρ hρ ν),
      x 0 = (initialUrn, 0) ∧
      (∀ m : ℕ, (x m).1.colors ≤ (x (m + 1)).1.colors ∧
        (x (m + 1)).2 < (x (m + 1)).1.colors) ∧
      (∀ k : ℕ, urnZeroTime x k ≠ ⊤) := by
    refine (urnTrajectory_ae_zero ρ hρ ν).and
      ((urnTrajectory_ae_step ρ hρ ν).and ?_)
    rw [ae_all_iff]
    intro k
    exact urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν k initialUrn 0
  rw [← hmap] at hae
  exact ae_of_ae_map (measurable_pi_apply w).aemeasurable hae

private lemma infinitePi_split {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : ι → Prop) [DecidablePred P] :
    (Measure.infinitePi fun _ : ι => μ).map
        (fun U : ι → Ω =>
          ((fun w : {w : ι // P w} => U w.1),
           (fun w : {w : ι // ¬ P w} => U w.1))) =
      (Measure.infinitePi fun _ : {w : ι // P w} => μ).prod
        (Measure.infinitePi fun _ : {w : ι // ¬ P w} => μ) := by
  let e : (Σ b : Bool, {w : ι // decide (P w) = b}) ≃ ι :=
    { toFun := fun p => p.2.1
      invFun := fun w => ⟨decide (P w), ⟨w, rfl⟩⟩
      left_inv := by
        rintro ⟨b, w, hb⟩
        subst hb
        rfl
      right_inv := fun _ => rfl }
  let eT : {w : ι // P w} ≃ {w : ι // decide (P w) = true} :=
    { toFun := fun w => ⟨w.1, decide_eq_true w.2⟩
      invFun := fun w => ⟨w.1, of_decide_eq_true w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eF : {w : ι // ¬ P w} ≃ {w : ι // decide (P w) = false} :=
    { toFun := fun w => ⟨w.1, decide_eq_false w.2⟩
      invFun := fun w => ⟨w.1, of_decide_eq_false w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let m1 : (ι → Ω) ≃ᵐ ((b : Bool) → {w : ι // decide (P w) = b} → Ω) :=
    (MeasurableEquiv.piCongrLeft (fun _ => Ω) e).symm.trans
      (MeasurableEquiv.piCurry (fun _ _ => Ω))
  let m2 : ((b : Bool) → {w : ι // decide (P w) = b} → Ω) →
      (({w : ι // P w} → Ω) × ({w : ι // ¬ P w} → Ω)) :=
    fun f => (fun w => f true ⟨w.1, decide_eq_true w.2⟩,
              fun w => f false ⟨w.1, decide_eq_false w.2⟩)
  have hm2_meas : Measurable m2 :=
    (Measurable.of_eval fun w =>
      (measurable_pi_apply (⟨w.1, decide_eq_true w.2⟩ :
        {w : ι // decide (P w) = true})).comp (measurable_pi_apply true)).prodMk
    (Measurable.of_eval fun w =>
      (measurable_pi_apply (⟨w.1, decide_eq_false w.2⟩ :
        {w : ι // decide (P w) = false})).comp (measurable_pi_apply false))
  have hfun : (fun U : ι → Ω =>
      ((fun w : {w : ι // P w} => U w.1),
       (fun w : {w : ι // ¬ P w} => U w.1))) = m2 ∘ m1 := by
    ext U <;> rfl
  rw [hfun, ← Measure.map_map hm2_meas m1.measurable]
  have hm1 : (Measure.infinitePi fun _ : ι => μ).map m1 =
      Measure.infinitePi fun b : Bool =>
        Measure.infinitePi fun _ : {w : ι // decide (P w) = b} => μ := by
    change (Measure.infinitePi fun _ : ι => μ).map
        (MeasurableEquiv.piCurry (fun _ _ => Ω) ∘
          (MeasurableEquiv.piCongrLeft (fun _ => Ω) e).symm) = _
    rw [← Measure.map_map (MeasurableEquiv.piCurry (fun _ _ => Ω)).measurable
      (MeasurableEquiv.piCongrLeft (fun _ => Ω) e).symm.measurable]
    have ha : (Measure.infinitePi fun _ : ι => μ).map
        (MeasurableEquiv.piCongrLeft (fun _ => Ω) e).symm =
        Measure.infinitePi fun _ : (Σ b : Bool, {w : ι // decide (P w) = b}) => μ := by
      rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq, MeasurableEquiv.symm_symm]
      exact (Measure.infinitePi_map_piCongrLeft (fun _ => μ) e).symm
    rw [ha]
    exact Measure.infinitePi_map_piCurry (fun _ _ => μ)
  rw [hm1]
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hm2_meas (hs.prod ht)]
  let s' : Set ({w : ι // decide (P w) = true} → Ω) :=
    (MeasurableEquiv.piCongrLeft (fun _ => Ω) eT.symm) ⁻¹' s
  let t' : Set ({w : ι // decide (P w) = false} → Ω) :=
    (MeasurableEquiv.piCongrLeft (fun _ => Ω) eF.symm) ⁻¹' t
  have hs' : MeasurableSet s' :=
    (MeasurableEquiv.piCongrLeft (fun _ => Ω) eT.symm).measurable hs
  have ht' : MeasurableSet t' :=
    (MeasurableEquiv.piCongrLeft (fun _ => Ω) eF.symm).measurable ht
  have hpre : m2 ⁻¹' (s ×ˢ t) = Set.pi Set.univ (Bool.rec t' s') := by
    ext f
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
      Bool.forall_bool, s', t', MeasurableEquiv.piCongrLeft]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  rw [hpre, Measure.infinitePi_eq_pi, Measure.pi_pi, Fintype.prod_bool]
  have heT : (Measure.infinitePi fun _ : {w : ι // decide (P w) = true} => μ) s' =
      (Measure.infinitePi fun _ : {w : ι // P w} => μ) s := by
    have hmap := Measure.infinitePi_map_piCongrLeft (fun _ : {w : ι // P w} => μ) eT.symm
    rw [← hmap, Measure.map_apply (MeasurableEquiv.piCongrLeft (fun _ => Ω) eT.symm).measurable hs]
  have heF : (Measure.infinitePi fun _ : {w : ι // decide (P w) = false} => μ) t' =
      (Measure.infinitePi fun _ : {w : ι // ¬ P w} => μ) t := by
    have hmap := Measure.infinitePi_map_piCongrLeft (fun _ : {w : ι // ¬ P w} => μ) eF.symm
    rw [← hmap, Measure.map_apply (MeasurableEquiv.piCongrLeft (fun _ => Ω) eF.symm).measurable ht]
  dsimp only
  exact congrArg₂ (· * ·) heT heF

private lemma infinitePi_splitAt {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w₀ : ι) :
    (Measure.infinitePi fun _ : ι => μ).map
        (fun U : ι → Ω => (U w₀, (fun w : {w : ι // w ≠ w₀} => U w.1))) =
      μ.prod (Measure.infinitePi fun _ : {w : ι // w ≠ w₀} => μ) := by
  let eval0 : ({w : ι // w = w₀} → Ω) → Ω := fun f => f ⟨w₀, rfl⟩
  let m : (({w : ι // w = w₀} → Ω) × ({w : ι // w ≠ w₀} → Ω)) →
      (Ω × ({w : ι // w ≠ w₀} → Ω)) :=
    Prod.map eval0 id
  have hm_meas : Measurable m :=
    (measurable_pi_apply (⟨w₀, rfl⟩ : {w : ι // w = w₀})).prodMap measurable_id
  have hfun : (fun U : ι → Ω =>
      (U w₀, (fun w : {w : ι // w ≠ w₀} => U w.1))) =
      m ∘ (fun U : ι → Ω =>
        ((fun w : {w : ι // w = w₀} => U w.1),
         (fun w : {w : ι // w ≠ w₀} => U w.1))) := by
    ext U <;> rfl
  rw [hfun, ← Measure.map_map hm_meas, infinitePi_split μ (fun w => w = w₀)]
  · refine (Measure.prod_eq fun s t hs ht => ?_).symm
    rw [Measure.map_apply hm_meas (hs.prod ht)]
    have hpre : m ⁻¹' (s ×ˢ t) = (eval0 ⁻¹' s) ×ˢ t := by
      ext ⟨f, g⟩; rfl
    rw [hpre, Measure.prod_prod]
    congr 1
    have hm_eval0 : (Measure.infinitePi fun _ : {w : ι // w = w₀} => μ).map eval0 = μ :=
      Measure.infinitePi_map_eval (fun _ : {w : ι // w = w₀} => μ) ⟨w₀, rfl⟩
    conv_rhs =>
      rw [← hm_eval0, Measure.map_apply (measurable_pi_apply (⟨w₀, rfl⟩ : {w : ι // w = w₀})) hs]
  · exact (Measurable.of_eval fun w => measurable_pi_apply w.1).prodMk
      (Measurable.of_eval fun w => measurable_pi_apply w.1)

private lemma eq_trajMeasure_of_map_frestrictLe {S : Type*} [MeasurableSpace S]
    (s₀ : S) (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, S) S) [∀ n, IsMarkovKernel (κ n)]
    {μ : Measure (ℕ → S)} [IsProbabilityMeasure μ]
    (h : ∀ n : ℕ, μ.map (Preorder.frestrictLe n) =
      (Kernel.trajMeasure (X := fun _ => S) (Measure.dirac s₀) κ).map (Preorder.frestrictLe n)) :
    μ = Kernel.trajMeasure (X := fun _ => S) (Measure.dirac s₀) κ := by
  have htraj : Kernel.trajMeasure (X := fun _ => S) (Measure.dirac s₀) κ =
      Kernel.traj κ 0 (fun _ : Finset.Iic 0 => s₀) := by
    rw [Kernel.trajMeasure, Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable,
      Measure.dirac_bind (Kernel.measurable _)]
    rfl
  rw [htraj]
  have : ∀ n : ℕ, IsFiniteMeasure
      (Kernel.partialTraj (X := fun _ => S) κ 0 n (fun _ : Finset.Iic 0 => s₀)) :=
    fun n => inferInstance
  have : ∀ i : Finset ℕ, IsFiniteMeasure
      (inducedFamily (X := fun _ => S)
        (fun n => Kernel.partialTraj (X := fun _ => S) κ 0 n (fun _ : Finset.Iic 0 => s₀)) i) :=
    fun i => by rw [inducedFamily]; infer_instance
  refine ((Kernel.isProjectiveLimit_trajFun (X := fun _ => S) κ 0
    (fun _ : Finset.Iic 0 => s₀)).unique ?_).symm
  rw [isProjectiveLimit_nat_iff (Kernel.isProjectiveMeasureFamily_partialTraj (X := fun _ => S) κ _)]
  intro n
  rw [inducedFamily_Iic, h n, htraj, Kernel.traj_map_frestrictLe_apply]

/-! #### Law of `simBP` -/

private lemma measurableSet_urnZeroTime_eq_top'' (k : ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ | urnZeroTime x k = ⊤} := by
  have hset : {x : ℕ → UrnState × ℕ | urnZeroTime x k = ⊤} =
      ⋂ n : ℕ, {x : ℕ → UrnState × ℕ | urnZeroTime x k = (n : WithTop ℕ)}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · intro htop n hne; rw [htop] at hne; exact WithTop.top_ne_coe hne
    · intro h; by_contra hne
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
      exact h n hn.symm
  rw [hset]
  exact MeasurableSet.iInter fun n => (measurableSet_urnZeroTime_eq k n).compl

private lemma measurable_urnZeroTime_untopD'' (r : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => (urnZeroTime x r).untopD 0) := by
  refine measurable_to_countable' fun m => ?_
  by_cases hm : m = 0
  · subst hm
    have hset : {x : ℕ → UrnState × ℕ | (urnZeroTime x r).untopD 0 = 0} =
        {x | urnZeroTime x r = ((0 : ℕ) : WithTop ℕ)} ∪ {x | urnZeroTime x r = ⊤} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      rcases eq_or_ne (urnZeroTime x r) ⊤ with htop | hfin
      · simp [htop]
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
        rw [← hn]
        change n = 0 ↔ (n : WithTop ℕ) = 0 ∨ (n : WithTop ℕ) = ⊤
        simp [Nat.cast_eq_zero]
    change MeasurableSet {x : ℕ → UrnState × ℕ | (urnZeroTime x r).untopD 0 = 0}
    rw [hset]
    exact (measurableSet_urnZeroTime_eq r 0).union (measurableSet_urnZeroTime_eq_top'' r)
  · have hset : {x : ℕ → UrnState × ℕ | (urnZeroTime x r).untopD 0 = m} =
        {x | urnZeroTime x r = (m : WithTop ℕ)} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      rcases eq_or_ne (urnZeroTime x r) ⊤ with htop | hfin
      · simp [htop, Ne.symm hm]
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
        rw [← hn]
        change n = m ↔ (n : WithTop ℕ) = (m : WithTop ℕ)
        simp
    change MeasurableSet {x : ℕ → UrnState × ℕ | (urnZeroTime x r).untopD 0 = m}
    rw [hset]
    exact measurableSet_urnZeroTime_eq r m

private lemma measurable_urnColorsAtZeroTime'' (r : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => urnColorsAtZeroTime x r) := by
  refine measurable_to_countable' fun m => ?_
  have hset : {x : ℕ → UrnState × ℕ | urnColorsAtZeroTime x r = m} =
      ⋃ t : ℕ, ({x | (urnZeroTime x r).untopD 0 = t} ∩ {x | (x t).1.colors - 1 = m}) := by
    ext x; simp [urnColorsAtZeroTime]
  change MeasurableSet {x : ℕ → UrnState × ℕ | urnColorsAtZeroTime x r = m}
  rw [hset]
  refine MeasurableSet.iUnion fun t => MeasurableSet.inter ?_ ?_
  · exact (measurable_urnZeroTime_untopD'' r) (measurableSet_singleton t)
  · have hm : Measurable fun x : ℕ → UrnState × ℕ => (x t).1.colors - 1 :=
      (measurable_from_top (f := fun u : UrnState => u.colors - 1)).comp
        (measurable_fst.comp (measurable_pi_apply t))
    exact hm (measurableSet_singleton m)

private lemma measurable_urnDrawCountAtZeroTime'' (n ℓ : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => urnDrawCountAtZeroTime x n ℓ) := by
  refine measurable_to_countable' fun m => ?_
  have hset : {x : ℕ → UrnState × ℕ | urnDrawCountAtZeroTime x n ℓ = m} =
      ⋃ t : ℕ, ({x | (urnZeroTime x n).untopD 0 = t} ∩ {x | urnColorCount x t ℓ = m}) := by
    ext x; simp [urnDrawCountAtZeroTime]
  change MeasurableSet {x : ℕ → UrnState × ℕ | urnDrawCountAtZeroTime x n ℓ = m}
  rw [hset]
  refine MeasurableSet.iUnion fun t => MeasurableSet.inter ?_ ?_
  · exact (measurable_urnZeroTime_untopD'' n) (measurableSet_singleton t)
  · exact (measurable_urnColorCount t ℓ) (measurableSet_singleton m)

private lemma measurableSet_simBPTree_eq (k d : ℕ) (L : List (List ℕ × ℕ)) :
    MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ | simBPTree U k d = L} := by
  induction d generalizing L with
  | zero =>
    by_cases hL : [([], k)] = L
    · subst hL
      have heq : {U : List ℕ → ℕ → UrnState × ℕ | simBPTree U k 0 = [([], k)]} = Set.univ := by
        ext U; simp [simBPTree]
      rw [heq]; exact MeasurableSet.univ
    · have heq : {U : List ℕ → ℕ → UrnState × ℕ | simBPTree U k 0 = L} = ∅ := by
        ext U; simp [simBPTree, hL]
      rw [heq]; exact MeasurableSet.empty
  | succ d ih =>
    let _ : MeasurableSpace (List (List ℕ × ℕ)) := ⊤
    let stepFn : (List (List ℕ × ℕ)) → (List ℕ → ℕ → UrnState × ℕ) → List (List ℕ × ℕ) :=
      fun L₀ U => L₀.flatMap fun ⟨w, type⟩ =>
        (List.range (urnColorsAtZeroTime (U w) type)).map fun m =>
          (w ++ [m + 1], urnDrawCountAtZeroTime (U w) type (m + 1))
    have hstep_meas : ∀ L₀, Measurable (stepFn L₀) := by
      intro L₀
      induction L₀ with
      | nil =>
        change Measurable (fun _ : List ℕ → ℕ → UrnState × ℕ => ([] : List (List ℕ × ℕ)))
        exact measurable_const
      | cons p rest ih_L =>
        rcases p with ⟨w, type⟩
        have hhead : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
            (List.range (urnColorsAtZeroTime (U w) type)).map fun m =>
              (w ++ [m + 1], urnDrawCountAtZeroTime (U w) type (m + 1)) := by
          refine measurable_to_countable' fun M => ?_
          have hset : {U : List ℕ → ℕ → UrnState × ℕ |
              ((List.range (urnColorsAtZeroTime (U w) type)).map fun m =>
                (w ++ [m + 1], urnDrawCountAtZeroTime (U w) type (m + 1))) = M} =
              {U | urnColorsAtZeroTime (U w) type = M.length} ∩
                ⋂ j : Fin M.length,
                  {U | (w ++ [j.1 + 1], urnDrawCountAtZeroTime (U w) type (j.1 + 1)) = M[j]} := by
            ext U
            simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
            constructor
            · intro h
              have hlen : urnColorsAtZeroTime (U w) type = M.length := by
                have := congrArg List.length h
                simpa using this
              refine ⟨hlen, fun j => ?_⟩
              have hj : j.1 < urnColorsAtZeroTime (U w) type := by omega
              have helem := congrArg (fun K : List (List ℕ × ℕ) => K[j.1]?) h
              rw [List.getElem?_map, List.getElem?_range hj, Option.map_some,
                List.getElem?_eq_getElem j.isLt] at helem
              exact Option.some.inj helem
            · rintro ⟨hlen, hj⟩
              refine List.ext_getElem (by simp [hlen]) fun m hm1 hm2 => ?_
              simp only [List.getElem_map, List.getElem_range]
              simpa using hj ⟨m, hm2⟩
          change MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ | _ = M}
          rw [hset]
          refine MeasurableSet.inter
            (((measurable_urnColorsAtZeroTime'' type).comp (measurable_pi_apply w))
              (measurableSet_singleton M.length))
            (MeasurableSet.iInter fun j => ?_)
          by_cases hfst : w ++ [j.1 + 1] = M[j].1
          · have hdraw : {U : List ℕ → ℕ → UrnState × ℕ |
                (w ++ [j.1 + 1], urnDrawCountAtZeroTime (U w) type (j.1 + 1)) = M[j]} =
                {U | urnDrawCountAtZeroTime (U w) type (j.1 + 1) = M[j].2} := by
              ext U; simp [Prod.ext_iff, hfst]
            rw [hdraw]
            exact ((measurable_urnDrawCountAtZeroTime'' (j.1 + 1) |> fun _ =>
              measurable_urnDrawCountAtZeroTime'' type (j.1 + 1)).comp (measurable_pi_apply w))
              (measurableSet_singleton M[j].2)
          · have hempty : {U : List ℕ → ℕ → UrnState × ℕ |
                (w ++ [j.1 + 1], urnDrawCountAtZeroTime (U w) type (j.1 + 1)) = M[j]} = ∅ := by
              ext U
              simp only [Set.mem_ofPred_eq, Prod.ext_iff, Set.mem_empty_iff_false, iff_false,
                not_and]
              intro h
              exact absurd h hfst
            rw [hempty]
            exact MeasurableSet.empty
        have hcomb : Measurable fun p : List (List ℕ × ℕ) × List (List ℕ × ℕ) => p.1 ++ p.2 :=
          Measurable.of_discrete
        exact hcomb.comp (hhead.prodMk ih_L)
    have hset : {U : List ℕ → ℕ → UrnState × ℕ | simBPTree U k (d + 1) = L} =
        ⋃ L₀ : List (List ℕ × ℕ),
          {U | simBPTree U k d = L₀} ∩ {U | stepFn L₀ U = L} := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨simBPTree U k d, rfl, h⟩
      · rintro ⟨L₀, h1, h2⟩; simpa [simBPTree, stepFn, h1] using h2
    rw [hset]
    exact MeasurableSet.iUnion fun L₀ => (ih L₀).inter ((hstep_meas L₀) (measurableSet_singleton L))

lemma measurable_simBP (k : ℕ) :
    Measurable fun U : List ℕ → ℕ → UrnState × ℕ => simBP U k := by
  refine Measurable.of_eval fun d => ?_
  refine measurable_to_countable' fun ys => ?_
  have hset : {U : List ℕ → ℕ → UrnState × ℕ | simBP U k d = ys} =
      ⋃ L ∈ {L : List (List ℕ × ℕ) | L.map Prod.snd = ys},
        {U | simBPTree U k d = L} := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, simBP]
    constructor
    · intro h; exact ⟨simBPTree U k d, h, rfl⟩
    · rintro ⟨L, hL, hU⟩; rw [hU, hL]
  change MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ | simBP U k d = ys}
  rw [hset]
  exact MeasurableSet.biUnion (Set.to_countable _) fun L _ => measurableSet_simBPTree_eq k d L

private lemma simBPTree_eq_of_eq_lt (U₁ U₂ : List ℕ → ℕ → UrnState × ℕ) (k d : ℕ)
    (heq : ∀ w : List ℕ, w.length < d → U₁ w = U₂ w) :
    simBPTree U₁ k d = simBPTree U₂ k d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have ih' := ih fun w hw => heq w (Nat.lt_succ_of_lt hw)
    simp only [simBPTree, ih']
    refine List.flatMap_congr fun p hp => ?_
    have hlen : p.1.length = d := by
      rw [← ih'] at hp
      exact simBPTree_mem_length U₁ k d p hp
    have hu : U₁ p.1 = U₂ p.1 := heq p.1 (by omega)
    rw [hu]

private lemma infinitePi_flatMap_offspringList_aux (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    ∀ (n : ℕ) {ι : Type} [DecidableEq ι]
      (L : List (ι × ℕ)), L.length = n → (L.map Prod.fst).Nodup → ∀ (ys : List ℕ),
      (Measure.infinitePi fun _ : ι => urnTrajectory ρ hρ ν)
          {U : ι → ℕ → UrnState × ℕ |
            (L.flatMap fun ⟨w, type⟩ => offspringList (U w) type) = ys} =
        bpStepPMF ρ hρ ν (L.map Prod.snd) ys := by
  intro n
  induction n with
  | zero =>
    intro ι _ L hlen _ ys
    obtain rfl : L = [] := List.length_eq_zero_iff.mp hlen
    simp only [List.flatMap_nil, List.map_nil, bpStepPMF, PMF.pure_apply]
    by_cases hys : [] = ys
    · subst hys; simp
    · have hempty : {U : ι → ℕ → UrnState × ℕ | ([] : List ℕ) = ys} = ∅ := by
        ext _; simp [hys]
      rw [hempty, measure_empty]
      simp [Ne.symm hys]
  | succ n ih =>
    intro ι _ L hlen hnodup ys
    rcases L with _ | ⟨⟨w₀, t₀⟩, rest⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hw₀_not_mem, hnodup_rest⟩
      let φ : (ι → ℕ → UrnState × ℕ) →
          ((ℕ → UrnState × ℕ) × ({w : ι // w ≠ w₀} → ℕ → UrnState × ℕ)) :=
        fun U => (U w₀, fun w => U w.1)
      have hφ_meas : Measurable φ :=
        (measurable_pi_apply w₀).prodMk (Measurable.of_eval fun w => measurable_pi_apply w.1)
      have hsplit := infinitePi_splitAt (urnTrajectory ρ hρ ν) w₀
      let rest' : List ({w : ι // w ≠ w₀} × ℕ) :=
        rest.attach.map fun ⟨q, hq⟩ =>
          (⟨q.1, fun heq => hw₀_not_mem (heq ▸ List.mem_map_of_mem hq)⟩, q.2)
      have hlen_rest' : rest'.length = n := by simp [rest', hlen]
      have hnodup_rest' : (rest'.map Prod.fst).Nodup := by
        have hmap : (rest'.map Prod.fst).map Subtype.val = rest.map Prod.fst := by
          simp [rest', List.map_map, Function.comp_def, List.attach_map_val]
        exact List.Nodup.of_map Subtype.val (hmap ▸ hnodup_rest)
      have hsnd_rest' : rest'.map Prod.snd = rest.map Prod.snd := by
        have h_snd : ∀ (R : List (ι × ℕ)) (hR : ∀ q ∈ R, q.1 ≠ w₀),
            (R.attach.map fun ⟨q, hq⟩ =>
              ((⟨q.1, hR q hq⟩ : {w : ι // w ≠ w₀}), q.2)).map Prod.snd = R.map Prod.snd := by
          intro R hR
          induction R with
          | nil => rfl
          | cons q R' ih_R =>
            simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
            congr 1
            have h := ih_R fun r hr => hR r (List.mem_cons_of_mem _ hr)
            simpa [List.map_map, Function.comp_def] using h
        exact h_snd rest fun q hq heq => hw₀_not_mem (heq ▸ List.mem_map_of_mem hq)
      let S_prod : Set ((ℕ → UrnState × ℕ) × ({w : ι // w ≠ w₀} → ℕ → UrnState × ℕ)) :=
        {q | offspringList q.1 t₀ ++
          (rest'.flatMap fun ⟨w, type⟩ => offspringList (q.2 w) type) = ys}
      have hpre : φ ⁻¹' S_prod =
          {U : ι → ℕ → UrnState × ℕ |
            (((w₀, t₀) :: rest).flatMap fun ⟨w, type⟩ => offspringList (U w) type) = ys} := by
        ext U
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_prod, φ, List.flatMap_cons,
          rest', List.flatMap_map]
        have h_att : ∀ R : List (ι × ℕ),
            R.attach.flatMap (fun a => offspringList (U a.1.1) a.1.2) =
            R.flatMap (fun x => offspringList (U x.1) x.2) := by
          intro R
          induction R with
          | nil => rfl
          | cons q R' ih_R =>
            simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
            simpa [Function.comp_def] using ih_R
        rw [h_att rest]
      have hS_meas : MeasurableSet S_prod := by
        have hm1 : Measurable fun q : (ℕ → UrnState × ℕ) × ({w : ι // w ≠ w₀} → ℕ → UrnState × ℕ) =>
            offspringList q.1 t₀ :=
          (measurable_offspringList t₀).comp measurable_fst
        have hm2 : ∀ R : List ({w : ι // w ≠ w₀} × ℕ),
            Measurable fun q : (ℕ → UrnState × ℕ) × ({w : ι // w ≠ w₀} → ℕ → UrnState × ℕ) =>
              R.flatMap fun ⟨w, type⟩ => offspringList (q.2 w) type := by
          intro R
          induction R with
          | nil => exact measurable_const
          | cons q R' ih_R =>
            simp only [List.flatMap_cons]
            have hq : Measurable fun x : (ℕ → UrnState × ℕ) × ({w : ι // w ≠ w₀} → ℕ → UrnState × ℕ) =>
                offspringList (x.2 q.1) q.2 :=
              (measurable_offspringList q.2).comp ((measurable_pi_apply q.1).comp measurable_snd)
            exact (Measurable.of_discrete (f := fun p : List ℕ × List ℕ => p.1 ++ p.2)).comp
              (hq.prodMk ih_R)
        exact (Measurable.of_discrete (f := fun p : List ℕ × List ℕ => p.1 ++ p.2)).comp
          (hm1.prodMk (hm2 rest')) (measurableSet_singleton ys)
      rw [← hpre, ← Measure.map_apply hφ_meas hS_meas, hsplit, Measure.prod_apply hS_meas]
      have hinner : ∀ x : ℕ → UrnState × ℕ,
          (Measure.infinitePi fun _ : {w : ι // w ≠ w₀} => urnTrajectory ρ hρ ν)
            (Prod.mk x ⁻¹' S_prod) =
            ((bpStepPMF ρ hρ ν (rest.map Prod.snd)).map fun rs => offspringList x t₀ ++ rs) ys := by
        intro x
        have hset : Prod.mk x ⁻¹' S_prod =
            ⋃ rs ∈ {rs : List ℕ | offspringList x t₀ ++ rs = ys},
              {U' : {w : ι // w ≠ w₀} → ℕ → UrnState × ℕ |
                (rest'.flatMap fun ⟨w, type⟩ => offspringList (U' w) type) = rs} := by
          ext U'
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_prod, Set.mem_iUnion, exists_prop]
          exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨rs, hrs, hU'⟩ => by rw [hU', hrs]⟩
        rw [hset, measure_biUnion (Set.to_countable _) _ _]
        · simp_rw [ih rest' hlen_rest' hnodup_rest', hsnd_rest']
          rw [tsum_subtype {rs : List ℕ | offspringList x t₀ ++ rs = ys}
            (fun rs => bpStepPMF ρ hρ ν (rest.map Prod.snd) rs), PMF.map_apply]
          refine tsum_congr fun rs => ?_
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          by_cases h1 : offspringList x t₀ ++ rs = ys
          · simp [h1]
          · simp [h1, eq_comm (a := ys)]
        · intro r1 _ r2 _ hne
          dsimp only [Function.onFun]
          rw [Set.disjoint_left]
          intro U' h1 h2
          exact hne (h1.symm.trans h2)
        · intro rs _
          have hm_rest' : ∀ R : List ({w : ι // w ≠ w₀} × ℕ),
              Measurable fun U' : {w : ι // w ≠ w₀} → ℕ → UrnState × ℕ =>
                R.flatMap fun ⟨w, type⟩ => offspringList (U' w) type := by
            intro R
            induction R with
            | nil => exact measurable_const
            | cons q R' ih_R =>
              simp only [List.flatMap_cons]
              exact (Measurable.of_discrete (f := fun p : List ℕ × List ℕ => p.1 ++ p.2)).comp
                (((measurable_offspringList q.2).comp (measurable_pi_apply q.1)).prodMk ih_R)
          exact (hm_rest' rest') (measurableSet_singleton rs)
      simp_rw [hinner]
      have hmap_off : (urnTrajectory ρ hρ ν).map (fun x => offspringList x t₀) =
          (offspringPMF ρ hρ ν t₀).toMeasure := by
        unfold offspringPMF
        simp
      have hm_f : Measurable fun cs : List ℕ =>
          ((bpStepPMF ρ hρ ν (rest.map Prod.snd)).map fun rs => cs ++ rs) ys :=
        Measurable.of_discrete
      have hlint : ∫⁻ x, ((bpStepPMF ρ hρ ν (rest.map Prod.snd)).map
            (fun rs => offspringList x t₀ ++ rs)) ys ∂(urnTrajectory ρ hρ ν) =
          ∫⁻ cs, ((bpStepPMF ρ hρ ν (rest.map Prod.snd)).map (fun rs => cs ++ rs)) ys
            ∂((urnTrajectory ρ hρ ν).map (fun x => offspringList x t₀)) :=
        (lintegral_map hm_f (measurable_offspringList t₀)).symm
      rw [hlint, hmap_off, lintegral_countable']
      simp only [List.map_cons, bpStepPMF, PMF.bind_apply]
      refine tsum_congr fun cs => ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton cs), mul_comm]

private lemma infinitePi_flatMap_offspringList {ι : Type} [DecidableEq ι]
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (L : List (ι × ℕ)) (hnodup : (L.map Prod.fst).Nodup) (ys : List ℕ) :
    (Measure.infinitePi fun _ : ι => urnTrajectory ρ hρ ν)
        {U : ι → ℕ → UrnState × ℕ |
          (L.flatMap fun ⟨w, type⟩ => offspringList (U w) type) = ys} =
      bpStepPMF ρ hρ ν (L.map Prod.snd) ys :=
  infinitePi_flatMap_offspringList_aux ρ hρ ν L.length L rfl hnodup ys

/-- The simulated branching process `simBP U k` has the exact law `bpTrajectory ρ hρ ν k`. -/
theorem simBP_law (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (k : ℕ) :
    (urnArrayMeasure ρ hρ ν).map (fun U => simBP U k) = bpTrajectory ρ hρ ν k := by
  unfold bpTrajectory trajFrom
  refine eq_trajMeasure_of_map_frestrictLe [k] (mcFamily (bpStepPMF ρ hρ ν)) fun D => ?_
  induction D with
  | zero =>
    have hL : ((urnArrayMeasure ρ hρ ν).map (fun U => simBP U k)).map (Preorder.frestrictLe 0) =
        Measure.dirac (fun _ : Finset.Iic 0 => [k]) := by
      rw [Measure.map_map (Preorder.measurable_frestrictLe 0) (measurable_simBP k)]
      have hconst : (Preorder.frestrictLe 0 ∘ fun U : List ℕ → ℕ → UrnState × ℕ => simBP U k) =
          fun _ => (fun _ : Finset.Iic 0 => [k]) := by
        ext U i
        rcases i with ⟨i, hi⟩
        have hi0 : i = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hi)
        subst hi0
        simp [simBP, simBPTree]
      rw [hconst, Measure.map_const, measure_univ, one_smul]
    have hR : (Kernel.trajMeasure (X := fun _ => List ℕ) (Measure.dirac [k])
          (mcFamily (bpStepPMF ρ hρ ν))).map (Preorder.frestrictLe 0) =
        Measure.dirac (fun _ : Finset.Iic 0 => [k]) := by
      rw [Kernel.trajMeasure, Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable,
        Measure.dirac_bind (Kernel.measurable _), Kernel.traj_map_frestrictLe_apply,
        Kernel.partialTraj_self, Kernel.id_apply]
      rfl
    rw [hL, hR]
  | succ D ih =>
    let combine : (Π _ : Finset.Iic D, List ℕ) × List ℕ → Π _ : Finset.Iic (D + 1), List ℕ :=
      fun p i => if h : i.1 ≤ D then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2
    have hcomb_meas : Measurable combine :=
      Measurable.of_eval fun i => by
        by_cases h : i.1 ≤ D
        · simp only [combine, dite_true' h]
          exact (measurable_pi_apply (⟨i.1, Finset.mem_Iic.mpr h⟩ : Finset.Iic D)).comp measurable_fst
        · simp only [combine, dite_false' h]
          exact measurable_snd
    have hfrestrict : ∀ Z : ℕ → List ℕ,
        combine (Preorder.frestrictLe D Z, Z (D + 1)) = Preorder.frestrictLe (D + 1) Z := by
      intro Z; funext ⟨i, hi⟩
      rw [Finset.mem_Iic] at hi
      by_cases h : i ≤ D
      · simp [combine, h]
      · have hiD : i = D + 1 := by omega
        subst hiD; simp [combine, h]
    have hR : (Kernel.trajMeasure (X := fun _ => List ℕ) (Measure.dirac [k])
          (mcFamily (bpStepPMF ρ hρ ν))).map (Preorder.frestrictLe (D + 1)) =
        (((Kernel.trajMeasure (X := fun _ => List ℕ) (Measure.dirac [k])
          (mcFamily (bpStepPMF ρ hρ ν))).map (Preorder.frestrictLe D)) ⊗ₘ
            mcFamily (bpStepPMF ρ hρ ν) D).map combine := by
      rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        Measure.map_map hcomb_meas ((Preorder.measurable_frestrictLe D).prodMk (measurable_pi_apply (D + 1)))]
      congr 1; funext Z; exact (hfrestrict Z).symm
    let pairFn : (List ℕ → ℕ → UrnState × ℕ) → (Π _ : Finset.Iic D, List ℕ) × List ℕ :=
      fun U => (Preorder.frestrictLe D (simBP U k), simBP U k (D + 1))
    have hm_pair : Measurable pairFn :=
      ((Preorder.measurable_frestrictLe D).comp (measurable_simBP k)).prodMk
        ((measurable_pi_apply (D + 1)).comp (measurable_simBP k))
    have hL : ((urnArrayMeasure ρ hρ ν).map (fun U => simBP U k)).map (Preorder.frestrictLe (D + 1)) =
        ((urnArrayMeasure ρ hρ ν).map pairFn).map combine := by
      rw [Measure.map_map (Preorder.measurable_frestrictLe (D + 1)) (measurable_simBP k),
        Measure.map_map hcomb_meas hm_pair]
      congr 1; funext U; exact (hfrestrict (simBP U k)).symm
    have hpair : (urnArrayMeasure ρ hρ ν).map pairFn =
        (((urnArrayMeasure ρ hρ ν).map (fun U => simBP U k)).map (Preorder.frestrictLe D)) ⊗ₘ
          mcFamily (bpStepPMF ρ hρ ν) D := by
      refine Measure.ext_of_singleton fun ⟨f, ys⟩ => ?_
      rw [Measure.map_apply hm_pair (measurableSet_singleton (f, ys))]
      have hcomp_apply :
          ((((urnArrayMeasure ρ hρ ν).map (fun U => simBP U k)).map (Preorder.frestrictLe D)) ⊗ₘ
            mcFamily (bpStepPMF ρ hρ ν) D) {(f, ys)} =
          (urnArrayMeasure ρ hρ ν) {U | Preorder.frestrictLe D (simBP U k) = f} *
            bpStepPMF ρ hρ ν (f ⟨D, Finset.mem_Iic.mpr le_rfl⟩) ys := by
        rw [Measure.compProd_apply (measurableSet_singleton (f, ys))]
        have hsing : ∀ x : Π _ : Finset.Iic D, List ℕ,
            mcFamily (bpStepPMF ρ hρ ν) D x (Prod.mk x ⁻¹' {(f, ys)}) =
              Set.indicator {f} (fun _ => bpStepPMF ρ hρ ν (f ⟨D, Finset.mem_Iic.mpr le_rfl⟩) ys) x := by
          intro x
          by_cases hx : x = f
          · subst hx
            have hpre : Prod.mk x ⁻¹' ({(x, ys)} : Set _) = {ys} := by ext y; simp
            rw [hpre, Set.indicator_of_mem rfl, mcFamily, Kernel.comap_apply, mcKernel]
            change (bpStepPMF ρ hρ ν (x ⟨D, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure {ys} = _
            rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ys)]
          · have hpre : Prod.mk x ⁻¹' ({(f, ys)} : Set _) = ∅ := by ext y; simp [hx]
            rw [hpre, Set.indicator_of_notMem hx, measure_empty]
        simp_rw [hsing]
        rw [lintegral_indicator (measurableSet_singleton f), lintegral_singleton,
          Measure.map_map (Preorder.measurable_frestrictLe D) (measurable_simBP k),
          Measure.map_apply ((Preorder.measurable_frestrictLe D).comp (measurable_simBP k))
            (measurableSet_singleton f), mul_comm]
        rfl
      rw [hcomp_apply]
      let φ : (List ℕ → ℕ → UrnState × ℕ) →
          (({w : List ℕ // w.length < D} → ℕ → UrnState × ℕ) ×
           ({w : List ℕ // ¬ w.length < D} → ℕ → UrnState × ℕ)) :=
        fun U => (fun w => U w.1, fun w => U w.1)
      let ψ : ({w : List ℕ // w.length < D} → ℕ → UrnState × ℕ) ×
          ({w : List ℕ // ¬ w.length < D} → ℕ → UrnState × ℕ) →
          (List ℕ → ℕ → UrnState × ℕ) :=
        fun p w => if h : w.length < D then p.1 ⟨w, h⟩ else p.2 ⟨w, h⟩
      have hψφ : ∀ U, ψ (φ U) = U := fun U => by
        funext w; by_cases h : w.length < D <;> simp [ψ, φ, h]
      have hm_φ : Measurable φ :=
        (Measurable.of_eval fun w => measurable_pi_apply w.1).prodMk
          (Measurable.of_eval fun w => measurable_pi_apply w.1)
      have hm_ψ : Measurable ψ :=
        Measurable.of_eval fun w => by
          by_cases h : w.length < D
          · simp only [ψ, dite_true' h]
            exact (measurable_pi_apply (⟨w, h⟩ : {w : List ℕ // w.length < D})).comp measurable_fst
          · simp only [ψ, dite_false' h]
            exact (measurable_pi_apply (⟨w, h⟩ : {w : List ℕ // ¬ w.length < D})).comp measurable_snd
      let dummy : ℕ → UrnState × ℕ := fun _ => (initialUrn, 0)
      let U_of_lt : ({w : List ℕ // w.length < D} → ℕ → UrnState × ℕ) →
          (List ℕ → ℕ → UrnState × ℕ) :=
        fun u_lt => ψ (u_lt, fun _ => dummy)
      have hm_U_of_lt : Measurable U_of_lt :=
        hm_ψ.comp (measurable_id.prodMk measurable_const)
      have hsimBP_lt : ∀ p d, d ≤ D → simBPTree (ψ p) k d = simBPTree (U_of_lt p.1) k d := by
        intro p d hd
        refine simBPTree_eq_of_eq_lt _ _ k d fun w hw => ?_
        have hwD : w.length < D := lt_of_lt_of_le hw hd
        simp [U_of_lt, ψ, dite_true' hwD]
      let A_lt : Set ({w : List ℕ // w.length < D} → ℕ → UrnState × ℕ) :=
        {u_lt | Preorder.frestrictLe D (simBP (U_of_lt u_lt) k) = f}
      have hm_A_lt : MeasurableSet A_lt :=
        ((Preorder.measurable_frestrictLe D).comp ((measurable_simBP k).comp hm_U_of_lt))
          (measurableSet_singleton f)
      have hpre_f : {U : List ℕ → ℕ → UrnState × ℕ | Preorder.frestrictLe D (simBP U k) = f} =
          φ ⁻¹' (A_lt ×ˢ Set.univ) := by
        ext U
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq, A_lt]
        have heq : Preorder.frestrictLe D (simBP U k) =
            Preorder.frestrictLe D (simBP (U_of_lt (φ U).1) k) := by
          funext ⟨d, hd⟩
          rw [Finset.mem_Iic] at hd
          simp only [Preorder.frestrictLe_apply, simBP]
          conv_lhs => rw [← hψφ U, hsimBP_lt (φ U) d hd]
        rw [heq]
      have hA_lt_eq : (urnArrayMeasure ρ hρ ν) {U | Preorder.frestrictLe D (simBP U k) = f} =
          (Measure.infinitePi fun _ : {w : List ℕ // w.length < D} => urnTrajectory ρ hρ ν) A_lt := by
        rw [hpre_f, ← Measure.map_apply hm_φ (hm_A_lt.prod MeasurableSet.univ)]
        unfold urnArrayMeasure
        rw [infinitePi_split (urnTrajectory ρ hρ ν) (fun w : List ℕ => w.length < D),
          Measure.prod_prod, measure_univ, mul_one]
      let S_split : Set (({w : List ℕ // w.length < D} → ℕ → UrnState × ℕ) ×
          ({w : List ℕ // ¬ w.length < D} → ℕ → UrnState × ℕ)) :=
        ψ ⁻¹' (pairFn ⁻¹' {(f, ys)})
      have hS_split_meas : MeasurableSet S_split :=
        hm_ψ (hm_pair (measurableSet_singleton (f, ys)))
      have hpre_pair : pairFn ⁻¹' {(f, ys)} = φ ⁻¹' S_split := by
        ext U; simp [S_split, hψφ]
      rw [hpre_pair, ← Measure.map_apply hm_φ hS_split_meas, hA_lt_eq]
      unfold urnArrayMeasure
      rw [infinitePi_split (urnTrajectory ρ hρ ν) (fun w : List ℕ => w.length < D),
        Measure.prod_apply hS_split_meas]
      have hsec : ∀ u_lt : {w : List ℕ // w.length < D} → ℕ → UrnState × ℕ,
          (Measure.infinitePi fun _ : {w : List ℕ // ¬ w.length < D} => urnTrajectory ρ hρ ν)
            (Prod.mk u_lt ⁻¹' S_split) =
          A_lt.indicator (fun _ => bpStepPMF ρ hρ ν (f ⟨D, Finset.mem_Iic.mpr le_rfl⟩) ys) u_lt := by
        intro u_lt
        by_cases hu : u_lt ∈ A_lt
        · rw [Set.indicator_of_mem hu]
          let L := simBPTree (U_of_lt u_lt) k D
          have hL_snd : L.map Prod.snd = f ⟨D, Finset.mem_Iic.mpr le_rfl⟩ := by
            have := congrArg (fun g : Π _ : Finset.Iic D, List ℕ =>
              g ⟨D, Finset.mem_Iic.mpr le_rfl⟩) hu
            simpa [A_lt, simBP, L] using this
          have hL_nodup : (L.map Prod.fst).Nodup := simBPTree_nodup (U_of_lt u_lt) k D
          have hL_len : ∀ q ∈ L, ¬ q.1.length < D := fun q hq => by
            have := simBPTree_mem_length (U_of_lt u_lt) k D q hq
            omega
          let L' : List ({w : List ℕ // ¬ w.length < D} × ℕ) :=
            L.attach.map fun ⟨q, hq⟩ => (⟨q.1, hL_len q hq⟩, q.2)
          have hL'_nodup : (L'.map Prod.fst).Nodup := by
            have hmap : (L'.map Prod.fst).map Subtype.val = L.map Prod.fst := by
              have h_fst : ∀ (R : List (List ℕ × ℕ)) (hR : ∀ q ∈ R, ¬ q.1.length < D),
                  ((R.attach.map fun ⟨q, hq⟩ =>
                    ((⟨q.1, hR q hq⟩ : {w : List ℕ // ¬ w.length < D}), q.2)).map Prod.fst).map
                    Subtype.val = R.map Prod.fst := by
                intro R hR
                induction R with
                | nil => rfl
                | cons q R' ih_R =>
                  simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
                  congr 1
                  have h := ih_R fun r hr => hR r (List.mem_cons_of_mem _ hr)
                  simpa [List.map_map, Function.comp_def] using h
              exact h_fst L hL_len
            exact List.Nodup.of_map Subtype.val (hmap ▸ hL_nodup)
          have hL'_snd : L'.map Prod.snd = L.map Prod.snd := by
            have h_snd : ∀ (R : List (List ℕ × ℕ)) (hR : ∀ q ∈ R, ¬ q.1.length < D),
                (R.attach.map fun ⟨q, hq⟩ =>
                  ((⟨q.1, hR q hq⟩ : {w : List ℕ // ¬ w.length < D}), q.2)).map Prod.snd =
                  R.map Prod.snd := by
              intro R hR
              induction R with
              | nil => rfl
              | cons q R' ih_R =>
                simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
                congr 1
                have h := ih_R fun r hr => hR r (List.mem_cons_of_mem _ hr)
                simpa [List.map_map, Function.comp_def] using h
            exact h_snd L hL_len
          have hpre_sec : Prod.mk u_lt ⁻¹' S_split =
              {u_ge : {w : List ℕ // ¬ w.length < D} → ℕ → UrnState × ℕ |
                (L'.flatMap fun ⟨w, type⟩ => offspringList (u_ge w) type) = ys} := by
            ext u_ge
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, S_split,
              Set.mem_ofPred_eq]
            have hf_eq : Preorder.frestrictLe D (simBP (ψ (u_lt, u_ge)) k) = f := by
              funext ⟨d, hd⟩
              rw [Finset.mem_Iic] at hd
              simp only [Preorder.frestrictLe_apply, simBP]
              rw [hsimBP_lt (u_lt, u_ge) d hd]
              exact congrArg (fun g : Π _ : Finset.Iic D, List ℕ => g ⟨d, Finset.mem_Iic.mpr hd⟩) hu
            have hnext_eq : simBP (ψ (u_lt, u_ge)) k (D + 1) =
                L'.flatMap fun ⟨w, type⟩ => offspringList (u_ge w) type := by
              simp only [simBP, simBPTree, hsimBP_lt (u_lt, u_ge) D le_rfl]
              change ((L.flatMap fun ⟨w, type⟩ =>
                  (List.range (urnColorsAtZeroTime (ψ (u_lt, u_ge) w) type)).map fun m =>
                    (w ++ [m + 1], urnDrawCountAtZeroTime (ψ (u_lt, u_ge) w) type (m + 1))).map
                  Prod.snd) = _
              rw [List.map_flatMap]
              simp only [Function.comp_def, List.map_map]
              have h_att : ∀ (R : List (List ℕ × ℕ)) (hR : ∀ q ∈ R, ¬ q.1.length < D),
                  (R.flatMap fun a => (List.range (urnColorsAtZeroTime (ψ (u_lt, u_ge) a.1) a.2)).map
                    fun x => urnDrawCountAtZeroTime (ψ (u_lt, u_ge) a.1) a.2 (x + 1)) =
                  (R.attach.map fun ⟨q, hq⟩ =>
                    ((⟨q.1, hR q hq⟩ : {w : List ℕ // ¬ w.length < D}), q.2)).flatMap
                    fun x => offspringList (u_ge x.1) x.2 := by
                intro R hR
                induction R with
                | nil => rfl
                | cons q R' ih_R =>
                  simp only [List.flatMap_cons, List.attach_cons, List.map_cons, List.map_map,
                    Function.comp_def]
                  congr 1
                  · have hq_ge : ¬ q.1.length < D := hR q List.mem_cons_self
                    simp [ψ, dite_false' hq_ge, offspringList]
                  · have h := ih_R fun r hr => hR r (List.mem_cons_of_mem _ hr)
                    simpa [List.map_map, Function.comp_def] using h
              exact h_att L hL_len
            simp only [pairFn, hf_eq, true_and, hnext_eq]
          rw [hpre_sec, infinitePi_flatMap_offspringList ρ hρ ν L' hL'_nodup ys, hL'_snd, hL_snd]
        · rw [Set.indicator_of_notMem hu]
          have hempty : Prod.mk u_lt ⁻¹' S_split = ∅ := by
            ext u_ge
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, S_split,
              Set.mem_empty_iff_false, iff_false, not_and]
            intro hf_eq _
            apply hu
            change Preorder.frestrictLe D (simBP (U_of_lt u_lt) k) = f
            rw [← hf_eq]
            funext ⟨d, hd⟩
            rw [Finset.mem_Iic] at hd
            simp only [Preorder.frestrictLe_apply, simBP]
            exact congrArg (List.map Prod.snd) (hsimBP_lt (u_lt, u_ge) d hd).symm
          rw [hempty, measure_empty]
      simp_rw [hsec]
      rw [lintegral_indicator hm_A_lt, lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, mul_comm]
    rw [hL, hpair, ih, ← hR]

/-! #### Law of `simTBRW` -/

private def UrnPrefixOK (U : List ℕ → ℕ → UrnState × ℕ) : Prop :=
  ∀ w : List ℕ,
    U w 0 = (initialUrn, 0) ∧
    (∀ m : ℕ, (U w m).1.colors ≤ (U w (m + 1)).1.colors ∧
      (U w (m + 1)).2 < (U w (m + 1)).1.colors)

private lemma ae_urnPrefixOK (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    ∀ᵐ U ∂(urnArrayMeasure ρ hρ ν), UrnPrefixOK U := by
  unfold UrnPrefixOK
  rw [ae_all_iff]
  intro w
  have hmap : (urnArrayMeasure ρ hρ ν).map (fun U : List ℕ → ℕ → UrnState × ℕ => U w) =
      urnTrajectory ρ hρ ν := by
    unfold urnArrayMeasure
    exact Measure.infinitePi_map_eval (fun _ : List ℕ => urnTrajectory ρ hρ ν) w
  have hae : ∀ᵐ x ∂(urnTrajectory ρ hρ ν),
      x 0 = (initialUrn, 0) ∧
      (∀ m : ℕ, (x m).1.colors ≤ (x (m + 1)).1.colors ∧
        (x (m + 1)).2 < (x (m + 1)).1.colors) :=
    (urnTrajectory_ae_zero ρ hρ ν).and (urnTrajectory_ae_step ρ hρ ν)
  rw [← hmap] at hae
  exact ae_of_ae_map (measurable_pi_apply w).aemeasurable hae

private def truncUrnArray (U : List ℕ → ℕ → UrnState × ℕ) (M : ℕ) :
    List ℕ → ℕ → UrnState × ℕ :=
  fun w m => if m ≤ M then U w m else ((U w M).1, 0)

private lemma validUrnArray_truncUrnArray {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : UrnPrefixOK U) (M : ℕ) : ValidUrnArray (truncUrnArray U M) := by
  intro w
  refine ⟨by simp [truncUrnArray, (hU w).1], ?_, ?_⟩
  · intro m
    by_cases hm1 : m + 1 ≤ M
    · have hm0 : m ≤ M := by omega
      simp only [truncUrnArray, ite_true' hm0, ite_true' hm1]
      exact (hU w).2 m
    · by_cases hm0 : m ≤ M
      · have hmM : m = M := by omega
        subst hmM
        simp only [truncUrnArray, ite_true' le_rfl, ite_false' hm1]
        exact ⟨le_rfl, (U w m).1.one_le⟩
      · simp only [truncUrnArray, ite_false' hm0, ite_false' hm1]
        exact ⟨le_rfl, (U w M).1.one_le⟩
  · intro k
    have hge : k ≤ urnZeroCount (truncUrnArray U M w) (M + k) := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        rw [← Nat.add_assoc, urnZeroCount_succ]
        have h0 : (truncUrnArray U M w (M + k + 1)).2 = 0 := by
          simp [truncUrnArray, show ¬ (M + k + 1 ≤ M) by omega]
        rw [ite_true' h0]
        omega
    obtain ⟨t, _, ht⟩ := urnZeroCount_exists_le (truncUrnArray U M w) hge
    have hex : ∃ n, urnZeroCount (truncUrnArray U M w) n = k := ⟨t, ht⟩
    classical
    unfold urnZeroTime
    rw [dite_true' hex]
    exact WithTop.coe_ne_top

private lemma simTrace_visits_le (U : List ℕ → ℕ → UrnState × ℕ) :
    ∀ n : ℕ, ∀ addr : List ℕ, (simTrace U n).visits addr ≤ n := by
  intro n
  induction n with
  | zero => intro addr; simp [simTrace, simInit]
  | succ n ih =>
    intro addr
    dsimp [simTrace, simStep]
    split_ifs
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.le_succ_of_le (ih addr)

private def simStepData (st : SimState) (jd : ℕ × ℕ) : SimState :=
  let v := st.tbrw.2.2
  let w := st.addr v.val
  let c := st.visits w + 1
  let j := jd.1
  let draw := jd.2
  let s_grown := grow st.tbrw j
  let new_ch := (List.range j).map fun m => st.tbrw.1 + 1 + m
  let ch' := st.children w ++ new_ch
  let addr' : ℕ → List ℕ := fun u =>
    if u < st.tbrw.1 + 1 then st.addr u
    else w ++ [(st.children w).length + (u - (st.tbrw.1 + 1)) + 1]
  let next_v : Fin (s_grown.1 + 1) :=
    if _ : draw = 0 then s_grown.2.1.parent s_grown.2.2
    else if hlt : draw - 1 < ch'.length then
      let lbl := ch'[draw - 1]
      if hlbl : lbl < s_grown.1 + 1 then ⟨lbl, hlbl⟩
      else s_grown.2.1.parent s_grown.2.2
    else s_grown.2.1.parent s_grown.2.2
  { tbrw := ⟨s_grown.1, s_grown.2.1, next_v⟩
    addr := addr'
    visits := fun w' => if w' = w then c else st.visits w'
    children := fun w' => if w' = w then ch' else st.children w' }

private lemma simStep_eq_simStepData (U : List ℕ → ℕ → UrnState × ℕ) (st : SimState) :
    simStep U st = simStepData st
      ((U (st.addr st.tbrw.2.2.val) (st.visits (st.addr st.tbrw.2.2.val) + 1)).1.colors -
       (U (st.addr st.tbrw.2.2.val) (st.visits (st.addr st.tbrw.2.2.val) + 1 - 1)).1.colors,
       (U (st.addr st.tbrw.2.2.val) (st.visits (st.addr st.tbrw.2.2.val) + 1)).2) := rfl

private lemma simTrace_truncUrnArray (U : List ℕ → ℕ → UrnState × ℕ) (M : ℕ) :
    ∀ n ≤ M, simTrace (truncUrnArray U M) n = simTrace U n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (Nat.le_of_succ_le hn)
    simp only [simTrace, ih']
    have hc : (simTrace U n).visits
        ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) + 1 ≤ M := by
      have := simTrace_visits_le U n ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
      omega
    have hcm : (simTrace U n).visits
        ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) ≤ M := by omega
    have hU1 : truncUrnArray U M ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
        ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) + 1) =
        U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
        ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) + 1) := by
      simp [truncUrnArray, hc]
    have hU0 : truncUrnArray U M ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
        ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)) =
        U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
        ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)) := by
      simp [truncUrnArray, hcm]
    rw [simStep_eq_simStepData, simStep_eq_simStepData]
    simp only [Nat.add_sub_cancel]
    exact congrArg (simStepData (simTrace U n)) (by simp [hU1, hU0])

private def simTraceList : List (ℕ × ℕ) → SimState
  | [] => simInit
  | jd :: rest => simStepData (simTraceList rest) jd

private def simData (U : List ℕ → ℕ → UrnState × ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 =>
    let rest := simData U n
    let st := simTraceList rest
    let w := st.addr st.tbrw.2.2.val
    let c := st.visits w + 1
    ((U w c).1.colors - (U w (c - 1)).1.colors, (U w c).2) :: rest

private lemma simTrace_eq_simTraceList_simData (U : List ℕ → ℕ → UrnState × ℕ) (n : ℕ) :
    simTrace U n = simTraceList (simData U n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [simTrace, simData, simTraceList, ih]
    rfl

private lemma measurableSet_simData_eq (n : ℕ) (seq : List (ℕ × ℕ)) :
    MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ | simData U n = seq} := by
  induction n generalizing seq with
  | zero =>
    by_cases h : ([] : List (ℕ × ℕ)) = seq
    · subst h
      have heq : {U : List ℕ → ℕ → UrnState × ℕ | simData U 0 = []} = Set.univ := by
        ext U; simp [simData]
      rw [heq]; exact MeasurableSet.univ
    · have heq : {U : List ℕ → ℕ → UrnState × ℕ | simData U 0 = seq} = ∅ := by
        ext U; simp [simData, h]
      rw [heq]; exact MeasurableSet.empty
  | succ n ih =>
    rcases seq with _ | ⟨jd, rest⟩
    · have heq : {U : List ℕ → ℕ → UrnState × ℕ | simData U (n + 1) = []} = ∅ := by
        ext U; simp [simData]
      rw [heq]; exact MeasurableSet.empty
    · let st := simTraceList rest
      let w := st.addr st.tbrw.2.2.val
      let c := st.visits w + 1
      have heq : {U : List ℕ → ℕ → UrnState × ℕ | simData U (n + 1) = jd :: rest} =
          {U | simData U n = rest} ∩
          {U | ((U w c).1.colors - (U w (c - 1)).1.colors, (U w c).2) = jd} := by
        ext U
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, simData, List.cons.injEq]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h2, ?_⟩
          dsimp only [st, w, c]
          subst h2
          exact h1
        · rintro ⟨h2, h1⟩
          refine ⟨?_, h2⟩
          dsimp only [st, w, c] at h1
          subst h2
          exact h1
      rw [heq]
      refine (ih rest).inter ?_
      have hm : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
          ((U w c).1.colors - (U w (c - 1)).1.colors, (U w c).2) := by
        have hm1 : Measurable fun U : List ℕ → ℕ → UrnState × ℕ => (U w c).1.colors :=
          (measurable_from_top (f := fun u : UrnState => u.colors)).comp
            (measurable_fst.comp ((measurable_pi_apply c).comp (measurable_pi_apply w)))
        have hm2 : Measurable fun U : List ℕ → ℕ → UrnState × ℕ => (U w (c - 1)).1.colors :=
          (measurable_from_top (f := fun u : UrnState => u.colors)).comp
            (measurable_fst.comp ((measurable_pi_apply (c - 1)).comp (measurable_pi_apply w)))
        have hm3 : Measurable fun U : List ℕ → ℕ → UrnState × ℕ => (U w c).2 :=
          measurable_snd.comp ((measurable_pi_apply c).comp (measurable_pi_apply w))
        exact (hm1.sub hm2).prodMk hm3
      exact hm (measurableSet_singleton jd)

lemma measurable_simTBRW :
    Measurable (simTBRW : (List ℕ → ℕ → UrnState × ℕ) → ℕ → TBRWState) := by
  refine Measurable.of_eval fun n => ?_
  refine measurable_to_countable' fun s => ?_
  have hset : {U : List ℕ → ℕ → UrnState × ℕ | simTBRW U n = s} =
      ⋃ seq ∈ {seq : List (ℕ × ℕ) | (simTraceList seq).tbrw = s},
        {U | simData U n = seq} := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, simTBRW, simTrace_eq_simTraceList_simData]
    exact ⟨fun h => ⟨simData U n, h, rfl⟩, fun ⟨seq, h1, h2⟩ => by rw [h2, h1]⟩
  change MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ | simTBRW U n = s}
  rw [hset]
  exact MeasurableSet.biUnion (Set.to_countable _) fun seq _ => measurableSet_simData_eq n seq

/-! #### Countable coding of simulator prefixes

The simulator state itself lives on an uncountable type, but `simTrace U n` only depends on the
countable list `simData U n` of raw urn increments. We record here the resulting factorisation of
the prefix maps, which lets us compare laws of simulator prefixes by comparing measures on a
countable space. -/

private lemma simData_length (U : List ℕ → ℕ → UrnState × ℕ) (n : ℕ) :
    (simData U n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a, ha⟩ : ∃ a, simData U (n + 1) = a :: simData U n := ⟨_, rfl⟩
    rw [ha, List.length_cons, ih]

private lemma simData_drop (U : List ℕ → ℕ → UrnState × ℕ) {k n : ℕ} (h : k ≤ n) :
    simData U k = (simData U n).drop (n - k) := by
  induction n with
  | zero =>
    have hk : k = 0 := Nat.le_zero.mp h
    subst hk
    rfl
  | succ n ih =>
    obtain ⟨a, ha⟩ : ∃ a, simData U (n + 1) = a :: simData U n := ⟨_, rfl⟩
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rw [Nat.sub_self, List.drop_zero]
    · have hk : k ≤ n := Nat.lt_succ_iff.mp hlt
      rw [ha, show n + 1 - k = (n - k) + 1 from by omega, List.drop_succ_cons, ← ih hk]

/-- Decode a list of raw urn increments (of length `n`) into a simulator prefix. -/
private def simSeqCode (n : ℕ) (seq : List (ℕ × ℕ)) : Π _ : Finset.Iic n, SimState :=
  fun i => simTraceList (seq.drop (n - i.1))

private lemma simTrace_prefix_eq_code (U : List ℕ → ℕ → UrnState × ℕ) (n : ℕ) :
    Preorder.frestrictLe n (fun k => simTrace U k) = simSeqCode n (simData U n) := by
  funext i
  rw [Preorder.frestrictLe_apply]
  simp only [simSeqCode]
  rw [simTrace_eq_simTraceList_simData, simData_drop U (Finset.mem_Iic.mp i.2)]

/-- Decode a list of raw urn increments (of length `n`) into a TBRW prefix. -/
private def tbrwSeqCode (n : ℕ) (seq : List (ℕ × ℕ)) : Π _ : Finset.Iic n, TBRWState :=
  fun i => (simTraceList (seq.drop (n - i.1))).tbrw

private lemma simTBRW_prefix_eq_code (U : List ℕ → ℕ → UrnState × ℕ) (n : ℕ) :
    Preorder.frestrictLe n (fun k => simTBRW U k) = tbrwSeqCode n (simData U n) := by
  funext i
  rw [Preorder.frestrictLe_apply]
  simp only [simTBRW, tbrwSeqCode, simTrace_eq_simTraceList_simData]
  rw [simData_drop U (Finset.mem_Iic.mp i.2)]

/-- Decode a list of raw urn increments (of length `n + 1`) into the pair consisting of the
simulator prefix up to time `n` and the simulator state at time `n + 1`. -/
private def simPairCode (n : ℕ) (seq : List (ℕ × ℕ)) :
    (Π _ : Finset.Iic n, SimState) × SimState :=
  (simSeqCode n (seq.drop 1), simTraceList seq)

private lemma simTrace_pair_eq_code (U : List ℕ → ℕ → UrnState × ℕ) (n : ℕ) :
    (Preorder.frestrictLe n (fun k => simTrace U k), simTrace U (n + 1)) =
      simPairCode n (simData U (n + 1)) := by
  rw [simTrace_prefix_eq_code, simTrace_eq_simTraceList_simData]
  simp only [simPairCode]
  rw [simData_drop U (Nat.le_succ n), show n + 1 - n = 1 from by omega]

/-- Two measures on a space with measurable singletons that agree on the singletons of a
common countable support set are equal. -/
private lemma measure_eq_of_countable_singletons {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} {T : Set α} (hT : T.Countable)
    (hμ : μ Tᶜ = 0) (hν : ν Tᶜ = 0) (h : ∀ t ∈ T, μ {t} = ν {t}) : μ = ν := by
  have hkey : ∀ (ρ : Measure α), ρ Tᶜ = 0 → ∀ s : Set α, MeasurableSet s →
      ρ s = ∑' t : T, ρ (({t.1} : Set α) ∩ s) := by
    intro ρ hρ s hs
    have hsplit : ρ s = ρ (s ∩ T) := by
      have h2 : s \ T ⊆ Tᶜ := fun x hx => hx.2
      rw [← measure_inter_add_sdiff s hT.measurableSet, measure_mono_null h2 hρ, add_zero]
    have hbUnion : (⋃ t ∈ T, (({t} : Set α) ∩ s)) = s ∩ T := by
      ext x
      constructor
      · rintro hx
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff] at hx
        obtain ⟨t, ht, hxt, hxs⟩ := hx
        exact ⟨hxs, hxt ▸ ht⟩
      · rintro ⟨hxs, hxT⟩
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
        exact ⟨x, hxT, rfl, hxs⟩
    rw [hsplit, ← hbUnion]
    refine measure_biUnion hT ?_ ?_
    · intro x _ y _ hxy
      show Disjoint (({x} : Set α) ∩ s) (({y} : Set α) ∩ s)
      have hd : Disjoint ({x} : Set α) ({y} : Set α) := by
        rw [Set.disjoint_singleton_left]
        simpa using hxy
      exact hd.mono Set.inter_subset_left Set.inter_subset_left
    · intro t _
      exact (measurableSet_singleton t).inter hs
  refine Measure.ext fun s hs => ?_
  rw [hkey μ hμ s hs, hkey ν hν s hs]
  refine tsum_congr fun t => ?_
  by_cases ht : t.1 ∈ s
  · rw [Set.singleton_inter_of_mem ht, h t t.2]
  · rw [Set.singleton_inter_of_notMem ht]
    simp

private lemma grow_parent_castLE_any (s : TBRWState) (j : ℕ) (u : Fin (s.1 + 1)) :
    (grow s j).2.1.parent (u.castLE (by dsimp [grow]; omega)) =
      (s.2.1.parent u).castLE (by dsimp [grow]; omega) := by
  apply Fin.ext
  dsimp [grow]
  split_ifs with h
  · rfl
  · exact absurd u.isLt h

private lemma simTrace_children_complete {U : List ℕ → ℕ → UrnState × ℕ}
    (_hU : ValidUrnArray U) :
    ∀ n : ℕ, let st := simTrace U n
      ∀ v u : Fin (st.tbrw.1 + 1), u ≠ 0 → st.tbrw.2.1.parent u = v →
        u.val ∈ st.children (st.addr v.val) := by
  intro n
  induction n with
  | zero =>
    intro st v u hu _
    exact absurd (Fin.eq_zero u) hu
  | succ n ih =>
    intro st' v' u' hu' hp'
    let st := simTrace U n
    let v_curr := st.tbrw.2.2
    let w_curr := st.addr v_curr.val
    let c := st.visits w_curr + 1
    let j := (U w_curr c).1.colors - (U w_curr (c - 1)).1.colors
    have htree_eq : st'.tbrw.2.1 = (grow st.tbrw j).2.1 := by
      dsimp [st', simTrace, simStep]; rfl
    have h1_eq : st'.tbrw.1 = st.tbrw.1 + j := by
      dsimp [st', simTrace, simStep, grow]; rfl
    have haddr_lt : ∀ x < st.tbrw.1 + 1, st'.addr x = st.addr x := by
      intro x hx; dsimp [st', simTrace, simStep]; rw [ite_true' hx]
    by_cases hu_lt : u'.val < st.tbrw.1 + 1
    · have hv_lt : v'.val < st.tbrw.1 + 1 := by
        have hplt : (st'.tbrw.2.1.parent u').val < u'.val :=
          st'.tbrw.2.1.parent_lt u' (Fin.pos_iff_ne_zero.mpr hu')
        rw [hp'] at hplt
        omega
      let u : Fin (st.tbrw.1 + 1) := ⟨u'.val, hu_lt⟩
      let v : Fin (st.tbrw.1 + 1) := ⟨v'.val, hv_lt⟩
      have hu0 : u ≠ 0 := fun h => hu' (Fin.ext (by simpa [u] using congrArg Fin.val h))
      have hp_old : st.tbrw.2.1.parent u = v := by
        apply Fin.ext
        have hgp := congrArg Fin.val (grow_parent_castLE_any st.tbrw j u)
        dsimp only [Fin.val_castLE] at hgp
        have hp1 : st'.tbrw.1 = (grow st.tbrw j).1 := h1_eq
        have h_eq : (st'.tbrw.2.1.parent u').val =
            ((grow st.tbrw j).2.1.parent (u.castLE (by dsimp [grow]; omega))).val := by
          have : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (T₁ : RootedTree (n₁ + 1)) (T₂ : RootedTree (n₂ + 1))
              (hT : HEq T₁ T₂) (a₁ : Fin (n₁ + 1)) (a₂ : Fin (n₂ + 1)) (ha : a₁.val = a₂.val),
              (T₁.parent a₁).val = (T₂.parent a₂).val := by
            rintro n₁ _ rfl T₁ T₂ hT a₁ a₂ ha
            cases eq_of_heq hT
            rw [Fin.ext ha]
          exact this st'.tbrw.1 (grow st.tbrw j).1 hp1 st'.tbrw.2.1 (grow st.tbrw j).2.1
            (heq_of_eq htree_eq) u' (u.castLE (by dsimp [grow]; omega)) rfl
        have hp_val : (st'.tbrw.2.1.parent u').val = v'.val := congrArg Fin.val hp'
        rw [← hp_val, h_eq, hgp]
      have hmem := ih v u hu0 hp_old
      rw [haddr_lt v'.val hv_lt]
      dsimp [st', simTrace, simStep]
      change u.val ∈ _
      by_cases hw : st.addr v.val = w_curr
      · have hw' : st.addr v'.val = w_curr := hw
        rw [ite_true' hw']
        rw [hw] at hmem
        exact List.mem_append_left _ hmem
      · have hw' : st.addr v'.val ≠ w_curr := hw
        rw [ite_false' hw']; exact hmem
    · have hm_lt : u'.val - (st.tbrw.1 + 1) < j := by omega
      have hpar : (grow st.tbrw j).2.1.parent u' =
          v_curr.castLE (by dsimp [grow]; omega) := by
        dsimp [grow]
        split_ifs with h
        · exact absurd hu_lt (by omega)
        · rfl
      have hv_eq : v' = v_curr.castLE (by rw [h1_eq]; omega) := by
        have hv_val : v'.val = v_curr.val := by
          have := congrArg Fin.val hpar
          rw [← htree_eq, hp'] at this
          exact this
        exact Fin.ext hv_val
      have hv_val : v'.val = v_curr.val := congrArg Fin.val hv_eq
      rw [haddr_lt v'.val (by rw [hv_val]; exact v_curr.isLt), hv_val]
      dsimp [st', simTrace, simStep]
      rw [ite_true' rfl]
      refine List.mem_append_right _ (List.mem_map.mpr ⟨u'.val - (st.tbrw.1 + 1),
        List.mem_range.mpr hm_lt, Nat.add_sub_of_le (Nat.le_of_not_lt hu_lt)⟩)

private def simStepFromPair (st : SimState) (u : UrnState) (p : UrnState × ℕ) : TBRWState :=
  (simStepData st (p.1.colors - u.colors, p.2)).tbrw

private lemma simStepFromPair_map_urnStepPMF {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) (n : ℕ) :
    let st := simTrace U n
    let w := st.addr st.tbrw.2.2.val
    let u := (U w (st.visits w)).1
    (urnStepPMF ρ hρ ν u).map (simStepFromPair st u) = stepPMF ρ ν st.tbrw := by
  intro st w u
  unfold urnStepPMF stepPMF
  rw [PMF.map_bind]
  refine congrArg (ν.bind ·) (funext fun j => ?_)
  rw [PMF.map_comp]
  let s_grown := grow st.tbrw j
  let new_ch := (List.range j).map fun m => st.tbrw.1 + 1 + m
  let ch' := st.children w ++ new_ch
  have hs_grown_def : s_grown = grow st.tbrw j := rfl
  have hinv := simTrace_invariants hU n
  have hch_len : (st.children w).length = u.colors - 1 := hinv.2.2.2.1 w
  have hu_pos : 1 ≤ u.colors := u.one_le
  have hch'_len : ch'.length = (addColors j u).colors - 1 := by
    simp only [ch', new_ch, List.length_append, List.length_map, List.length_range,
      addColors_colors, hch_len]
    omega
  have hs_grown_1 : s_grown.1 = st.tbrw.1 + j := rfl
  have hch'_lt : ∀ m (hm : m < ch'.length), ch'[m] < s_grown.1 + 1 := by
    intro m hm
    by_cases hm0 : m < (st.children w).length
    · rw [List.getElem_append_left hm0]
      have hlt : (st.children w)[m] < st.tbrw.1 + 1 := (hinv.2.2.2.2.1 w m hm0).1
      omega
    · have hm1 : m - (st.children w).length < new_ch.length := by
        simp only [ch', List.length_append] at hm; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hm0)]
      simp only [new_ch, List.length_map, List.length_range] at hm1 ⊢
      rw [List.getElem_map, List.getElem_range]
      omega
  have hch'_nodup : ch'.Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_iff_getElem?_ne_getElem?]
      intro i₁ i₂ hlt hlt₂ heq
      have hi₁ : i₁ < (st.children w).length := hlt.trans hlt₂
      have h1 := (hinv.2.2.2.2.1 w i₁ hi₁).2
      have h2 := (hinv.2.2.2.2.1 w i₂ hlt₂).2
      rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hlt₂] at heq
      have heqv := Option.some.inj heq
      rw [heqv, h2] at h1
      simp at h1
      omega
    · refine List.Nodup.map (fun _ _ h => by omega) List.nodup_range
    · intro x hx y hy heq
      subst heq
      obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨r, hr, hr_eq⟩ := List.mem_map.mp hy
      have hlt : (st.children w)[m] < st.tbrw.1 + 1 := (hinv.2.2.2.2.1 w m hm).1
      rw [← hm_eq] at hr_eq
      omega
  have hch'_mem_wc : ∀ m (hm : m < ch'.length),
      (⟨ch'[m], hch'_lt m hm⟩ : Fin (s_grown.1 + 1)) ∈ walkerChildren s_grown := by
    intro m hm
    simp only [walkerChildren, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hm0 : m < (st.children w).length
    · have hget : ch'[m] = (st.children w)[m] := List.getElem_append_left hm0
      have hspec := hinv.2.2.2.2.1 w m hm0
      have hne0 : (⟨ch'[m], hch'_lt m hm⟩ : Fin (s_grown.1 + 1)) ≠ 0 := by
        intro h0
        have hv0 : ch'[m] = 0 := congrArg Fin.val h0
        have ha0 : st.addr 0 = [] := hinv.2.2.1
        have haddr_m := hspec.2
        rw [← hget, hv0, ha0] at haddr_m
        simp at haddr_m
      refine ⟨hne0, ?_⟩
      let u_old : Fin (st.tbrw.1 + 1) := ⟨(st.children w)[m], hspec.1⟩
      have hu_old_ne0 : u_old ≠ 0 := fun h =>
        hne0 (Fin.ext (by dsimp only; rw [hget]; exact congrArg Fin.val h))
      have hpar := grow_parent_castLE_any st.tbrw j u_old
      have hcast : u_old.castLE (by rw [hs_grown_1]; omega) =
          ⟨ch'[m], hch'_lt m hm⟩ :=
        Fin.ext hget.symm
      rw [hcast] at hpar
      rw [hpar]
      have hpar_old : st.tbrw.2.1.parent u_old = st.tbrw.2.2 := by
        exact Fin.ext (hinv.1 _ (st.tbrw.2.1.parent u_old).isLt _ st.tbrw.2.2.isLt (by
          rw [hinv.2.1 u_old hu_old_ne0]
          change (st.addr (st.children w)[m]).dropLast = w
          rw [hspec.2]
          simp))
      rw [hpar_old]
      exact (grow_walker st.tbrw j).symm
    · have hm1 : m - (st.children w).length < j := by
        simp only [ch', new_ch, List.length_append, List.length_map, List.length_range] at hm
        omega
      have hget : ch'[m] = st.tbrw.1 + 1 + (m - (st.children w).length) := by
        rw [List.getElem_append_right (Nat.le_of_not_lt hm0)]
        simp [new_ch]
      have hne0 : (⟨ch'[m], hch'_lt m hm⟩ : Fin (s_grown.1 + 1)) ≠ 0 := by
        intro h0
        have hv0 : ch'[m] = 0 := congrArg Fin.val h0
        omega
      refine ⟨hne0, ?_⟩
      dsimp [s_grown, grow]
      split_ifs with h
      · exact absurd (hget ▸ h) (by omega)
      · exact (grow_walker st.tbrw j).symm
  have hwc_mem_ch' : ∀ x ∈ walkerChildren s_grown, x.val ∈ ch' := by
    intro x hx
    simp only [walkerChildren, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨hx0, hxp⟩
    by_cases hx_lt : x.val < st.tbrw.1 + 1
    · let x_old : Fin (st.tbrw.1 + 1) := ⟨x.val, hx_lt⟩
      have hx_old_ne0 : x_old ≠ 0 := fun h =>
        hx0 (Fin.ext (by simpa [x_old] using congrArg Fin.val h))
      have hpar := grow_parent_castLE_any st.tbrw j x_old
      have hcast : x_old.castLE (by rw [hs_grown_1]; omega) = x := by
        apply Fin.ext; rfl
      dsimp [s_grown] at hxp
      rw [hcast, hxp, grow_walker] at hpar
      have hpar_old : st.tbrw.2.1.parent x_old = st.tbrw.2.2 :=
        Fin.ext (by simpa using congrArg Fin.val hpar.symm)
      exact List.mem_append_left _ (simTrace_children_complete hU n st.tbrw.2.2 x_old hx_old_ne0 hpar_old)
    · have hm_lt : x.val - (st.tbrw.1 + 1) < j := by
        have := x.isLt; omega
      exact List.mem_append_right _ (List.mem_map.mpr ⟨x.val - (st.tbrw.1 + 1),
        List.mem_range.mpr hm_lt, by omega⟩)
  have hcard : (walkerChildren s_grown).card = ch'.length := by
    let lfin : List (Fin (s_grown.1 + 1)) :=
      ch'.attach.map fun ⟨a, ha⟩ =>
        ⟨a, by
          obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ha
          exact hch'_lt m hm⟩
    have hlfin_nodup : lfin.Nodup := by
      refine List.Nodup.of_map Fin.val ?_
      have hmap : lfin.map Fin.val = ch' := by
        have : ∀ (R : List ℕ) (hR : ∀ a ∈ R, a < s_grown.1 + 1),
            (R.attach.map fun ⟨a, ha⟩ => (⟨a, hR a ha⟩ : Fin (s_grown.1 + 1))).map Fin.val = R := by
          intro R hR; induction R with
          | nil => rfl
          | cons a R' ih_R =>
            simp only [List.attach_cons, List.map_cons, List.map_map]
            congr 1
            simp [Function.comp_def]
        exact this ch' fun a ha => by
          obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ha
          exact hch'_lt m hm
      rw [hmap]
      exact hch'_nodup
    have hlfin_eq : lfin.toFinset = walkerChildren s_grown := by
      ext x
      simp only [List.mem_toFinset, lfin, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ha
        exact hch'_mem_wc m hm
      · intro hx
        exact ⟨x.val, hwc_mem_ch' x hx, Fin.ext rfl⟩
    rw [← hlfin_eq, List.toFinset_card_of_nodup hlfin_nodup]
    simp [lfin]
  -- Now compare the two PMFs pointwise on `TBRWState`
  ext s'
  rw [← hs_grown_def]
  simp only [PMF.map_apply, movePMF, dite_true' hρ]
  let step_i : Fin (addColors j u).colors → TBRWState := fun i =>
    if hi0 : i.val = 0 then ⟨s_grown.1, s_grown.2.1, s_grown.2.1.parent s_grown.2.2⟩
    else ⟨s_grown.1, s_grown.2.1, ⟨ch'[i.val - 1], hch'_lt (i.val - 1) (by omega)⟩⟩
  have hf_val : ∀ i : Fin (addColors j u).colors,
      simStepFromPair st u (addColors j u, i.val) = step_i i := by
    intro i
    have hj_eq : (addColors j u).colors - u.colors = j := by
      rw [addColors_colors, Nat.add_sub_cancel_left]
    unfold simStepFromPair simStepData
    dsimp only [step_i]
    rw [hj_eq]
    by_cases hi0 : i.val = 0
    · simp [hi0, s_grown]
    · have hm : i.val - 1 < ch'.length := by omega
      have hlt' : ch'[i.val - 1] < s_grown.1 + 1 := hch'_lt (i.val - 1) hm
      have hm' : i.val - 1 < (st.children (st.addr st.tbrw.2.2.val)).length + j := by
        simpa [ch', new_ch] using hm
      have hlt'' : (st.children (st.addr st.tbrw.2.2.val) ++
          (List.range j).map fun m => st.tbrw.1 + 1 + m)[i.val - 1] ≤ (grow st.tbrw j).1 := by
        have := Nat.le_of_lt_succ hlt'
        simpa [ch', new_ch, s_grown] using this
      simp [hi0, hm', hlt'']
      simp [ch', new_ch, s_grown, w]
  classical
  have htsum_eq : (∑' a : Fin (addColors j u).colors,
      @ite ℝ≥0∞ (s' = (simStepFromPair st u ∘ fun i => (addColors j u, i.val)) a)
        (Classical.propDecidable _) (urnDraw ρ hρ (addColors j u) a) 0) =
      ∑' i : Fin (addColors j u).colors,
      if s' = step_i i then urnDraw ρ hρ (addColors j u) i else 0 := by
    refine tsum_congr fun i => ?_
    simp only [Function.comp_def, hf_val i]
  refine htsum_eq.trans ?_
  have htot : urnTotal ρ (addColors j u) =
      ENNReal.ofReal ((walkerChildren s_grown).card + ρ) := by
    have hu_tot : urnTotal ρ (addColors j u) =
        ENNReal.ofReal ρ + (((addColors j u).colors - 1 : ℕ) : ℝ≥0∞) := rfl
    rw [hu_tot, ← hch'_len, ← hcard,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add hρ.le (Nat.cast_nonneg _), add_comm]
  have hden_pos : (0 : ℝ) < (walkerChildren s_grown).card + ρ := by positivity
  by_cases hs1 : s'.1 = s_grown.1
  · rcases s' with ⟨n', T', v'⟩
    dsimp only at hs1
    subst hs1
    by_cases hT : T' = s_grown.2.1
    · subst hT
      by_cases hv_par : v' = s_grown.2.1.parent s_grown.2.2
      · subst hv_par
        have hnot_wc : s_grown.2.1.parent s_grown.2.2 ∉ walkerChildren s_grown := by
          intro h
          simp only [walkerChildren, Finset.mem_filter, Finset.mem_univ, true_and] at h
          rcases h with ⟨h0, hp⟩
          have hlt1 := s_grown.2.1.parent_lt (s_grown.2.1.parent s_grown.2.2)
            (Fin.pos_iff_ne_zero.mpr h0)
          rw [hp] at hlt1
          by_cases hv0 : s_grown.2.2 = 0
          · rw [hv0, s_grown.2.1.parent_zero] at h0; exact h0 rfl
          · have hlt2 := s_grown.2.1.parent_lt s_grown.2.2 (Fin.pos_iff_ne_zero.mpr hv0)
            exact Nat.lt_asymm hlt1 hlt2
        have hL : (∑' i : Fin (addColors j u).colors,
            if (⟨s_grown.1, s_grown.2.1, s_grown.2.1.parent s_grown.2.2⟩ : TBRWState) = step_i i
            then urnDraw ρ hρ (addColors j u) i else 0) =
            urnDraw ρ hρ (addColors j u) ⟨0, by have := (addColors j u).one_le; omega⟩ := by
          rw [tsum_fintype, Finset.sum_eq_single ⟨0, by have := (addColors j u).one_le; omega⟩]
          · simp [step_i]
          · intro i _ hne
            have hi0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
            by_cases heq : (⟨s_grown.1, s_grown.2.1, s_grown.2.1.parent s_grown.2.2⟩ : TBRWState) =
                ⟨s_grown.1, s_grown.2.1, ⟨ch'[i.val - 1], hch'_lt (i.val - 1) (by omega)⟩⟩
            · exfalso
              have hval := congrArg (fun x : TBRWState => x.2.2.val) heq
              have hv_mem : s_grown.2.1.parent s_grown.2.2 ∈ walkerChildren s_grown := by
                have := hch'_mem_wc (i.val - 1) (by omega)
                convert this using 1
                exact Fin.ext (by simpa using hval)
              exact hnot_wc hv_mem
            · simp [step_i, hi0, heq]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        refine hL.trans ?_
        rw [urnDraw_zero, htot, ← ENNReal.ofReal_div_of_pos hden_pos]
        rw [tsum_fintype,
          Finset.sum_eq_single (s_grown.2.1.parent s_grown.2.2)]
        · simp [PMF.ofFinset_apply]
        · intro x _ hne
          have hcond : ¬ ((⟨s_grown.1, s_grown.2.1,
              s_grown.2.1.parent s_grown.2.2⟩ : TBRWState) =
              (⟨s_grown.1, s_grown.2.1, x⟩ : TBRWState)) := by
            intro h
            have hval := congrArg (fun y : TBRWState => y.2.2.val) h
            exact hne (Fin.ext hval.symm)
          rw [ite_eq_right hcond]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · by_cases hv_wc : v' ∈ walkerChildren s_grown
        · obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp (hwc_mem_ch' v' hv_wc)
          let i₀ : Fin (addColors j u).colors := ⟨m + 1, by omega⟩
          have hL : (∑' i : Fin (addColors j u).colors,
              if (⟨s_grown.1, s_grown.2.1, v'⟩ : TBRWState) = step_i i
              then urnDraw ρ hρ (addColors j u) i else 0) =
              urnDraw ρ hρ (addColors j u) i₀ := by
            rw [tsum_fintype, Finset.sum_eq_single i₀]
            · have hi0 : i₀.val ≠ 0 := by simp [i₀]
              simp only [step_i, dite_eq_right hi0]
              have heq : (⟨s_grown.1, s_grown.2.1, v'⟩ : TBRWState) =
                  ⟨s_grown.1, s_grown.2.1, ⟨ch'[i₀.val - 1], hch'_lt (i₀.val - 1) (by omega)⟩⟩ := by
                congr 1; simp [i₀, hm_eq]
              simp [heq]
            · intro i _ hne
              by_cases hi0 : i.val = 0
              · simp [step_i, hi0, hv_par]
              · simp only [step_i, dite_eq_right hi0]
                split_ifs with heq
                · exfalso
                  have hval := congrArg (fun x : TBRWState => x.2.2.val) heq
                  dsimp only at hval
                  have hm' : i.val - 1 < ch'.length := by omega
                  have hidx := (List.nodup_iff_injective_getElem.mp hch'_nodup)
                    (a₁ := ⟨i.val - 1, hm'⟩) (a₂ := ⟨m, hm⟩)
                    (by simpa [hm_eq] using hval.symm)
                  have hii : i = i₀ := by
                    apply Fin.ext
                    have hval' : i.val - 1 = m := congrArg Fin.val hidx
                    dsimp only [i₀]
                    omega
                  exact hne hii
                · rfl
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hi₀_ne0 : i₀ ≠ ⟨0, by have := (addColors j u).one_le; omega⟩ := by
            intro h; have := congrArg Fin.val h; simp [i₀] at this
          have hi₀_val : i₀.val ≠ 0 := by
            intro h; exact hi₀_ne0 (Fin.ext h)
          rw [hL, urnDraw_nonroot ρ hρ (addColors j u) i₀ hi₀_val,
            htot, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hden_pos]
          rw [tsum_fintype, Finset.sum_eq_single v']
          · simp [PMF.ofFinset_apply, hv_par, hv_wc]
          · intro x _ hne
            have hcond : ¬ ((⟨s_grown.1, s_grown.2.1, v'⟩ : TBRWState) =
                (⟨s_grown.1, s_grown.2.1, x⟩ : TBRWState)) := by
              intro h
              have hval := congrArg (fun y : TBRWState => y.2.2.val) h
              exact hne (Fin.ext hval.symm)
            rw [ite_eq_right hcond]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · have hL : (∑' i : Fin (addColors j u).colors,
              if (⟨s_grown.1, s_grown.2.1, v'⟩ : TBRWState) = step_i i
              then urnDraw ρ hρ (addColors j u) i else 0) = 0 := by
            rw [tsum_fintype, Finset.sum_eq_zero]
            intro i _
            by_cases hi0 : i.val = 0
            · simp [step_i, hi0, hv_par]
            · simp only [step_i, dite_false' hi0]
              split_ifs with heq
              · exfalso
                have hval := congrArg (fun x : TBRWState => x.2.2.val) heq
                exact hv_wc (by
                  have := hch'_mem_wc (i.val - 1) (by omega)
                  convert this using 1
                  exact Fin.ext (by simpa using hval))
              · rfl
          rw [hL]
          symm
          rw [tsum_fintype, Finset.sum_eq_zero]
          intro x _
          split_ifs with heq
          · have hval := congrArg (fun y : TBRWState => y.2.2.val) heq
            have hx : x = v' := Fin.ext (by simpa using hval.symm)
            subst hx
            simp [PMF.ofFinset_apply, hv_par, hv_wc]
          · rfl
    · have hL : (∑' i : Fin (addColors j u).colors,
          if (⟨s_grown.1, T', v'⟩ : TBRWState) = step_i i
          then urnDraw ρ hρ (addColors j u) i else 0) = 0 := by
        rw [tsum_fintype, Finset.sum_eq_zero]
        intro i _
        by_cases hi0 : i.val = 0
        · simp only [step_i, dite_true' hi0]
          split_ifs with heq
          · exfalso
            injection heq with _ htree
            exact hT (congrArg Prod.fst htree)
          · rfl
        · simp only [step_i, dite_false' hi0]
          split_ifs with heq
          · exfalso
            injection heq with _ htree
            exact hT (congrArg Prod.fst htree)
          · rfl
      rw [hL]
      symm
      rw [tsum_fintype, Finset.sum_eq_zero]
      intro x _
      split_ifs with heq
      · exfalso
        injection heq with _ htree
        exact hT (congrArg Prod.fst htree)
      · rfl
  · have hL : (∑' i : Fin (addColors j u).colors,
        if s' = step_i i
        then urnDraw ρ hρ (addColors j u) i else 0) = 0 := by
      rw [tsum_fintype, Finset.sum_eq_zero]
      intro i _
      by_cases hi0 : i.val = 0
      · simp only [step_i, dite_true' hi0]
        split_ifs with heq
        · exact absurd (congrArg Sigma.fst heq) hs1
        · rfl
      · simp only [step_i, dite_false' hi0]
        split_ifs with heq
        · exact absurd (congrArg Sigma.fst heq) hs1
        · rfl
    rw [hL]
    symm
    rw [tsum_fintype, Finset.sum_eq_zero]
    intro x _
    split_ifs with heq
    · exact absurd (congrArg Sigma.fst heq) hs1
    · rfl

/-! #### Law of `simTBRW`: the SimState chain and its one-step transition -/

/-- Canonical urn state at the walker's current address, read off from the tree: one more
color than the number of children recorded for that address. -/
private noncomputable def simUrnState (st : SimState) : UrnState :=
  ⟨(st.children (st.addr st.tbrw.2.2.val)).length + 1, by omega⟩

/-- One-step transition of the forward simulator on `SimState`: sample the next urn entry at
the walker's current address from `urnStepPMF` and run the deterministic step. -/
private noncomputable def simStepPMF (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (st : SimState) :
    PMF SimState :=
  (urnStepPMF ρ hρ ν (simUrnState st)).map fun p =>
    simStepData st (p.1.colors - (simUrnState st).colors, p.2)

private lemma urnState_ext {u v : UrnState} (h : u.colors = v.colors) : u = v := by
  cases u; cases v; simp_all

private lemma simUrnState_eq {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) (n : ℕ) :
    simUrnState (simTrace U n) =
      (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
        ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val))).1 := by
  have hlen := (simTrace_invariants hU n).2.2.2.1
    ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
  have hpos := (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
    ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val))).1.one_le
  refine urnState_ext ?_
  dsimp only [simUrnState]
  omega

/-- The `tbrw` component of one simulator step has the canonical TBRW law. -/
private lemma simStepPMF_map_tbrw {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) (n : ℕ) :
    (simStepPMF ρ hρ ν (simTrace U n)).map (fun st => st.tbrw) =
      stepPMF ρ ν (simTrace U n).tbrw := by
  rw [simStepPMF, PMF.map_comp]
  change (urnStepPMF ρ hρ ν (simUrnState (simTrace U n))).map
      (simStepFromPair (simTrace U n) (simUrnState (simTrace U n))) = _
  rw [simUrnState_eq hU n]
  exact simStepFromPair_map_urnStepPMF (ρ := ρ) hρ ν hU n

/-- The `tbrw` component of one simulator step has the canonical TBRW law, under the a.s.
prefix conditions only. -/
private lemma simStepPMF_map_tbrw_prefix {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : UrnPrefixOK U) (n : ℕ) :
    (simStepPMF ρ hρ ν (simTrace U n)).map (fun st => st.tbrw) =
      stepPMF ρ ν (simTrace U n).tbrw := by
  have hvalid : ValidUrnArray (truncUrnArray U n) := validUrnArray_truncUrnArray hU n
  have htrace : simTrace (truncUrnArray U n) n = simTrace U n :=
    simTrace_truncUrnArray U n n le_rfl
  rw [← htrace]
  exact simStepPMF_map_tbrw hρ ν hvalid n

/-- The children count of the current tree records the number of colors of the urn at the
walker's address. This version only needs the a.s. prefix conditions, not infinitely many
returns to the root color. -/
private lemma simTrace_children_length_prefix {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : UrnPrefixOK U) (n : ℕ) (w : List ℕ) :
    ((simTrace U n).children w).length = (U w ((simTrace U n).visits w)).1.colors - 1 := by
  have hvalid : ValidUrnArray (truncUrnArray U n) := validUrnArray_truncUrnArray hU n
  have htrace : simTrace (truncUrnArray U n) n = simTrace U n :=
    simTrace_truncUrnArray U n n le_rfl
  have hinv := (simTrace_invariants hvalid n).2.2.2.1 w
  rw [htrace] at hinv
  have hle : (simTrace U n).visits w ≤ n := simTrace_visits_le U n w
  simpa [truncUrnArray, hle] using hinv

/-- The visit counter at a fixed address is nondecreasing in time. -/
private lemma simTrace_visits_mono (U : List ℕ → ℕ → UrnState × ℕ) (n : ℕ) (w : List ℕ) :
    (simTrace U n).visits w ≤ (simTrace U (n + 1)).visits w := by
  set st := simTrace U n with hst
  have hstep : simTrace U (n + 1) = simStep U st := rfl
  rw [hstep]
  dsimp only [simStep]
  split_ifs with h
  · rw [h]; omega
  · exact le_rfl

/-- Changing row `w` of the urn array only at indices above the current visit count does
not change the simulator state. Proved with `simStep_eq_simStepData` so that no `simStep`
record has to be unfolded. -/
private lemma simTrace_update_row (U : List ℕ → ℕ → UrnState × ℕ) (w : List ℕ)
    (x : ℕ → UrnState × ℕ) :
    ∀ n : ℕ, (∀ m ≤ (simTrace U n).visits w, x m = U w m) →
      simTrace (Function.update U w x) n = simTrace U n
  | 0, _ => rfl
  | n + 1, h => by
    have ih : simTrace (Function.update U w x) n = simTrace U n :=
      simTrace_update_row U w x n fun m hm => h m (hm.trans (simTrace_visits_mono U n w))
    change simStep (Function.update U w x) (simTrace (Function.update U w x) n) =
      simStep U (simTrace U n)
    rw [ih, simStep_eq_simStepData, simStep_eq_simStepData]
    simp only [Nat.add_sub_cancel]
    set st := simTrace U n
    set w' := st.addr st.tbrw.2.2.val
    by_cases hw : w' = w
    · subst hw
      have hvis : (simTrace U (n + 1)).visits w' = st.visits w' + 1 := by
        change (simStep U st).visits w' = st.visits w' + 1
        simp [simStep, st, w']
      have h0 : Function.update U w' x w' (st.visits w') = U w' (st.visits w') := by
        rw [Function.update_self]; exact h _ (by omega)
      have h1 : Function.update U w' x w' (st.visits w' + 1) = U w' (st.visits w' + 1) := by
        rw [Function.update_self]; exact h _ (by omega)
      exact congrArg (simStepData st) (by simp [h0, h1])
    · exact congrArg (simStepData st) (by simp [Function.update_of_ne hw])

/-! #### Fresh-coordinate identity for the independent-urn array -/

private lemma urnStepKernel_eq_mcKernel {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) :
    urnStepKernel ρ hρ ν = mcKernel (fun p : UrnState × ℕ => urnStepPMF ρ hρ ν p.1) := by
  ext p
  rfl

private lemma urnFamily_eq_mcFamily {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) :
    urnFamily ρ hρ ν = mcFamily (fun p : UrnState × ℕ => urnStepPMF ρ hρ ν p.1) := by
  funext n
  rw [urnFamily, mcFamily, urnStepKernel_eq_mcKernel]

private lemma urnTrajectory_eq_trajFrom {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) :
    urnTrajectory ρ hρ ν =
      trajFrom (fun p : UrnState × ℕ => urnStepPMF ρ hρ ν p.1) (initialUrn, 0) := by
  simp only [urnTrajectory, urnTrajectoryFrom, trajFrom]
  congr 1

/-- Coupled one-step Markov identity for a single urn trajectory. -/
private lemma lintegral_urnTrajectory_pair {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {m : ℕ} {h : (Π _ : Finset.Iic m, UrnState × ℕ) → ℝ≥0∞} (hh : Measurable h)
    {K : (UrnState × ℕ) → (UrnState × ℕ) → ℝ≥0∞}
    (hK : Measurable fun p : (UrnState × ℕ) × (UrnState × ℕ) => K p.1 p.2) :
    ∫⁻ x, h (Preorder.frestrictLe m x) * K (x m) (x (m + 1)) ∂(urnTrajectory ρ hρ ν) =
      ∫⁻ x, h (Preorder.frestrictLe m x) *
        (∑' y, urnStepPMF ρ hρ ν (x m).1 y * K (x m) y) ∂(urnTrajectory ρ hρ ν) := by
  rw [urnTrajectory_eq_trajFrom hρ ν]
  exact lintegral_trajFrom_pair (fun p : UrnState × ℕ => urnStepPMF ρ hρ ν p.1) m
    (initialUrn, 0) hh hK

/-- Reassemble an urn array from its row `w` and the remaining rows. -/
private def urnArrayJoin (w : List ℕ) :
    (ℕ → UrnState × ℕ) × ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ) →
      List ℕ → ℕ → UrnState × ℕ :=
  fun p w' => if h : w' = w then p.1 else p.2 ⟨w', h⟩

private lemma measurable_urnArrayJoin (w : List ℕ) : Measurable (urnArrayJoin w) := by
  refine Measurable.of_eval fun w' => Measurable.of_eval fun m => ?_
  by_cases h : w' = w
  · subst h
    simpa [urnArrayJoin, Function.comp_def] using (measurable_pi_apply m).comp measurable_fst
  · simpa [urnArrayJoin, h, Function.comp_def] using (measurable_pi_apply m).comp
      ((measurable_pi_apply (⟨w', h⟩ : {w' : List ℕ // w' ≠ w})).comp measurable_snd)

private lemma urnArrayJoin_split (w : List ℕ) (U : List ℕ → ℕ → UrnState × ℕ) :
    urnArrayJoin w (U w, fun w' => U w'.1) = U := by
  funext w' m
  by_cases h : w' = w
  · subst h; simp [urnArrayJoin]
  · simp [urnArrayJoin, h]

private lemma urnArrayMeasure_map_split {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (w : List ℕ) :
    (urnArrayMeasure ρ hρ ν).map (fun U : List ℕ → ℕ → UrnState × ℕ =>
        (U w, fun w' : {w' : List ℕ // w' ≠ w} => U w'.1)) =
      (urnTrajectory ρ hρ ν).prod
        (Measure.infinitePi fun _ : {w' : List ℕ // w' ≠ w} => urnTrajectory ρ hρ ν) := by
  simpa [urnArrayMeasure] using infinitePi_splitAt (urnTrajectory ρ hρ ν) w

/-- Fresh-coordinate identity for the independent-urn array. If `F` only sees row `w` at
indices `< c`, then the joint law of the prefix entry `U w (c-1)` and the fresh entry
`U w c` is the prefix law times `urnStepPMF` applied to the prefix entry. -/
private lemma lintegral_urnArrayMeasure_fresh {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {w : List ℕ} {c : ℕ} (hc : 1 ≤ c)
    {F : (List ℕ → ℕ → UrnState × ℕ) → ℝ≥0∞} (hF : Measurable F)
    (hF_ind : ∀ (U : List ℕ → ℕ → UrnState × ℕ) (x : ℕ → UrnState × ℕ),
      (∀ m < c, x m = U w m) → F (Function.update U w x) = F U)
    {K : (UrnState × ℕ) → (UrnState × ℕ) → ℝ≥0∞}
    (hK : Measurable fun p : (UrnState × ℕ) × (UrnState × ℕ) => K p.1 p.2) :
    ∫⁻ U, F U * K (U w (c - 1)) (U w c) ∂(urnArrayMeasure ρ hρ ν) =
      ∫⁻ U, F U *
        (∑' p, urnStepPMF ρ hρ ν (U w (c - 1)).1 p * K (U w (c - 1)) p)
        ∂(urnArrayMeasure ρ hρ ν) := by
  classical
  let μ := urnArrayMeasure ρ hρ ν
  let restμ := Measure.infinitePi fun _ : {w' : List ℕ // w' ≠ w} => urnTrajectory ρ hρ ν
  let splitFun : (List ℕ → ℕ → UrnState × ℕ) →
      (ℕ → UrnState × ℕ) × ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ) :=
    fun U => (U w, fun w' => U w'.1)
  have hsplitFun : Measurable splitFun :=
    (measurable_pi_apply w).prodMk (Measurable.of_eval fun w' => measurable_pi_apply w'.1)
  have hsplit : μ.map splitFun = (urnTrajectory ρ hρ ν).prod restμ := by
    simpa [μ, restμ, splitFun] using urnArrayMeasure_map_split (ρ := ρ) hρ ν w
  -- the two integrands as functions of the split pair
  let g₁ : (ℕ → UrnState × ℕ) × ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ) → ℝ≥0∞ :=
    fun p => F (urnArrayJoin w p) *
      K ((urnArrayJoin w p) w (c - 1)) ((urnArrayJoin w p) w c)
  let g₂ : (ℕ → UrnState × ℕ) × ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ) → ℝ≥0∞ :=
    fun p => F (urnArrayJoin w p) *
      (∑' q, urnStepPMF ρ hρ ν ((urnArrayJoin w p) w (c - 1)).1 q *
        K ((urnArrayJoin w p) w (c - 1)) q)
  have hjoin_eval : ∀ (p : (ℕ → UrnState × ℕ) × ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ)),
      (urnArrayJoin w p) w = p.1 := fun p => by simp [urnArrayJoin]
  have hgF : Measurable fun p : (ℕ → UrnState × ℕ) ×
      ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ) => F (urnArrayJoin w p) :=
    hF.comp (measurable_urnArrayJoin w)
  have hgK : Measurable fun p : (ℕ → UrnState × ℕ) ×
      ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ) =>
      K ((urnArrayJoin w p) w (c - 1)) ((urnArrayJoin w p) w c) := by
    simp only [hjoin_eval]
    have hm : Measurable fun p : (ℕ → UrnState × ℕ) ×
        ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ) => (p.1 (c - 1), p.1 c) :=
      ((measurable_pi_apply (c - 1)).comp measurable_fst).prodMk
        ((measurable_pi_apply c).comp measurable_fst)
    simpa [Function.comp_def] using hK.comp hm
  have hg₁ : Measurable g₁ := hgF.mul hgK
  have hg₂ : Measurable g₂ := by
    refine hgF.mul ?_
    have hterm : Measurable fun p : (ℕ → UrnState × ℕ) ×
        ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ) =>
        ∑' q, urnStepPMF ρ hρ ν ((urnArrayJoin w p) w (c - 1)).1 q *
          K ((urnArrayJoin w p) w (c - 1)) q := by
      simp only [hjoin_eval]
      refine Measurable.tsum fun q => ?_
      have hrow : Measurable fun p : (ℕ → UrnState × ℕ) ×
          ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ) => p.1 (c - 1) :=
        (measurable_pi_apply (c - 1)).comp measurable_fst
      have hu : Measurable fun p : (ℕ → UrnState × ℕ) ×
          ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ) => (p.1 (c - 1)).1 :=
        measurable_fst.comp hrow
      have hq : Measurable fun p : (ℕ → UrnState × ℕ) ×
          ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ) =>
          urnStepPMF ρ hρ ν (p.1 (c - 1)).1 q :=
        (measurable_from_top (f := fun u : UrnState => urnStepPMF ρ hρ ν u q)).comp hu
      have hKq : Measurable fun p : (ℕ → UrnState × ℕ) ×
          ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ) =>
          K (p.1 (c - 1)) q := by
        have hm : Measurable fun p : (ℕ → UrnState × ℕ) ×
            ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ) => (p.1 (c - 1), q) :=
          hrow.prodMk measurable_const
        simpa [Function.comp_def] using hK.comp hm
      exact hq.mul hKq
    exact hterm
  have step1 : ∫⁻ U, F U * K (U w (c - 1)) (U w c) ∂μ = ∫⁻ p, g₁ p ∂(μ.map splitFun) := by
    rw [lintegral_map hg₁ hsplitFun]
    refine lintegral_congr fun U => ?_
    simp only [g₁, splitFun, urnArrayJoin_split]
  have step2 : ∫⁻ U, F U *
        (∑' p, urnStepPMF ρ hρ ν (U w (c - 1)).1 p * K (U w (c - 1)) p) ∂μ =
      ∫⁻ p, g₂ p ∂(μ.map splitFun) := by
    rw [lintegral_map hg₂ hsplitFun]
    refine lintegral_congr fun U => ?_
    simp only [g₂, splitFun, urnArrayJoin_split]
  rw [step1, step2, hsplit]
  -- now integrate over the product measure
  have hKprod : Measurable fun p : (UrnState × ℕ) × (UrnState × ℕ) => K p.1 p.2 := hK
  let extend : (Π _ : Finset.Iic (c - 1), UrnState × ℕ) → (ℕ → UrnState × ℕ) :=
    fun pre m => if h : m < c then pre ⟨m, Finset.mem_Iic.mpr (by omega)⟩ else (initialUrn, 0)
  have hextend : Measurable extend := by
    refine Measurable.of_eval fun m => ?_
    by_cases h : m < c
    · simpa [extend, h] using
        (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr (by omega)⟩ : Finset.Iic (c - 1)))
    · simp [extend, h]
  -- `F` on the joined array only depends on the prefix `x 0 .. x (c-1)` of the row
  have hdep : ∀ (x : ℕ → UrnState × ℕ) (V : {w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ),
      F (urnArrayJoin w (x, V)) = F (urnArrayJoin w (extend (Preorder.frestrictLe (c - 1) x), V)) := by
    intro x V
    have hagree : ∀ m < c, x m = (extend (Preorder.frestrictLe (c - 1) x)) m := by
      intro m hm
      simp only [extend, dite_eq_left hm]
      rfl
    have hupd : urnArrayJoin w (x, V) =
        Function.update (urnArrayJoin w (extend (Preorder.frestrictLe (c - 1) x), V)) w x := by
      funext w' m
      by_cases hw : w' = w
      · subst hw
        simp [urnArrayJoin, Function.update]
      · simp [urnArrayJoin, Function.update, hw]
    rw [hupd]
    exact hF_ind (urnArrayJoin w (extend (Preorder.frestrictLe (c - 1) x), V)) x (by
      simpa [urnArrayJoin] using hagree)
  have hrow : ∀ (V : {w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ),
      ∫⁻ x, F (urnArrayJoin w (x, V)) * K (x (c - 1)) (x c) ∂(urnTrajectory ρ hρ ν) =
        ∫⁻ x, F (urnArrayJoin w (x, V)) *
          (∑' q, urnStepPMF ρ hρ ν (x (c - 1)).1 q * K (x (c - 1)) q)
          ∂(urnTrajectory ρ hρ ν) := by
    intro V
    let hV : (Π _ : Finset.Iic (c - 1), UrnState × ℕ) → ℝ≥0∞ :=
      fun pre => F (urnArrayJoin w (extend pre, V))
    have hhV : Measurable hV :=
      hF.comp ((measurable_urnArrayJoin w).comp (hextend.prodMk measurable_const))
    have hgoal : ∀ x : ℕ → UrnState × ℕ,
        F (urnArrayJoin w (x, V)) * K (x (c - 1)) (x c) =
          hV (Preorder.frestrictLe (c - 1) x) * K (x (c - 1)) (x ((c - 1) + 1)) := by
      intro x
      rw [hdep x V]
      congr 2
      rw [Nat.sub_add_cancel hc]
    calc ∫⁻ x, F (urnArrayJoin w (x, V)) * K (x (c - 1)) (x c) ∂(urnTrajectory ρ hρ ν)
        = ∫⁻ x, hV (Preorder.frestrictLe (c - 1) x) * K (x (c - 1)) (x ((c - 1) + 1))
            ∂(urnTrajectory ρ hρ ν) := lintegral_congr hgoal
      _ = ∫⁻ x, hV (Preorder.frestrictLe (c - 1) x) *
            (∑' q, urnStepPMF ρ hρ ν (x (c - 1)).1 q * K (x (c - 1)) q)
            ∂(urnTrajectory ρ hρ ν) :=
          lintegral_urnTrajectory_pair hρ ν hhV hK
      _ = _ := by
          refine lintegral_congr fun x => ?_
          rw [hdep x V]
  have hprod : ∫⁻ p, g₁ p ∂((urnTrajectory ρ hρ ν).prod restμ) =
      ∫⁻ p, g₂ p ∂((urnTrajectory ρ hρ ν).prod restμ) := by
    change ∫⁻ p : (ℕ → UrnState × ℕ) × ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ),
        F (urnArrayJoin w p) * K ((urnArrayJoin w p) w (c - 1)) ((urnArrayJoin w p) w c)
        ∂((urnTrajectory ρ hρ ν).prod restμ) =
      ∫⁻ p, F (urnArrayJoin w p) *
        (∑' q, urnStepPMF ρ hρ ν ((urnArrayJoin w p) w (c - 1)).1 q *
          K ((urnArrayJoin w p) w (c - 1)) q) ∂((urnTrajectory ρ hρ ν).prod restμ)
    rw [← MeasureTheory.lintegral_prod_swap (μ := urnTrajectory ρ hρ ν) (ν := restμ) (f := g₁),
      ← MeasureTheory.lintegral_prod_swap (μ := urnTrajectory ρ hρ ν) (ν := restμ) (f := g₂),
      MeasureTheory.lintegral_prod (μ := restμ) (ν := urnTrajectory ρ hρ ν)
        (fun z : ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ) × (ℕ → UrnState × ℕ) => g₁ z.swap)
        ((hg₁.comp measurable_swap).aemeasurable),
      MeasureTheory.lintegral_prod (μ := restμ) (ν := urnTrajectory ρ hρ ν)
        (fun z : ({w' : List ℕ // w' ≠ w} → ℕ → UrnState × ℕ) × (ℕ → UrnState × ℕ) => g₂ z.swap)
        ((hg₂.comp measurable_swap).aemeasurable)]
    refine lintegral_congr fun V => ?_
    dsimp only [g₁, g₂, Prod.swap]
    simp only [hjoin_eval]
    exact hrow V
  exact hprod

/-! #### Measurability of simulator cylinders -/

private lemma measurableSet_simTrace_pred (n : ℕ) (p : SimState → Prop) :
    MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ | p (simTrace U n)} := by
  have hset : {U : List ℕ → ℕ → UrnState × ℕ | p (simTrace U n)} =
      ⋃ seq ∈ {seq : List (ℕ × ℕ) | p (simTraceList seq)}, {U | simData U n = seq} := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      exact ⟨simData U n, by rwa [← simTrace_eq_simTraceList_simData], rfl⟩
    · rintro ⟨seq, hseq, hdata⟩
      rw [simTrace_eq_simTraceList_simData, hdata]
      exact hseq
  rw [hset]
  exact MeasurableSet.biUnion (Set.to_countable _) fun seq _ => measurableSet_simData_eq n seq

private lemma measurableSet_simTrace_prefix :
    ∀ (n : ℕ) (σ : Π _ : Finset.Iic n, SimState),
      MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ |
        Preorder.frestrictLe n (fun k => simTrace U k) = σ} := by
  intro n
  induction n with
  | zero =>
    intro σ
    by_cases h : simInit = σ ⟨0, Finset.mem_Iic.mpr le_rfl⟩
    · have heq : {U : List ℕ → ℕ → UrnState × ℕ |
          Preorder.frestrictLe 0 (fun k => simTrace U k) = σ} = Set.univ := by
        ext U
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        funext i
        have hi0 : (i : ℕ) = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp i.2)
        rw [show i = ⟨0, Finset.mem_Iic.mpr (Nat.zero_le 0)⟩ from Subtype.ext hi0]
        rw [Preorder.frestrictLe_apply]
        exact h
      rw [heq]; exact MeasurableSet.univ
    · have heq : {U : List ℕ → ℕ → UrnState × ℕ |
          Preorder.frestrictLe 0 (fun k => simTrace U k) = σ} = ∅ := by
        ext U
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hU
        apply h
        simpa [simTrace] using congrFun hU ⟨0, Finset.mem_Iic.mpr le_rfl⟩
      rw [heq]; exact MeasurableSet.empty
  | succ n ih =>
    intro σ
    let σn : Π _ : Finset.Iic n, SimState :=
      fun i => σ ⟨i.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩
    have hset : {U : List ℕ → ℕ → UrnState × ℕ |
        Preorder.frestrictLe (n + 1) (fun k => simTrace U k) = σ} =
        {U | Preorder.frestrictLe n (fun k => simTrace U k) = σn} ∩
        {U | simTrace U (n + 1) = σ ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩} := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · funext i
          simpa [σn] using congrFun h ⟨i.1, Finset.mem_Iic.mpr
            (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩
        · simpa using congrFun h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
      · rintro ⟨h1, h2⟩
        funext i
        by_cases hi : i.1 ≤ n
        · simpa [σn, hi] using congrFun h1 ⟨i.1, Finset.mem_Iic.mpr hi⟩
        · have hi' : (i : ℕ) = n + 1 := by have := Finset.mem_Iic.mp i.2; omega
          have hieq : i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ := Subtype.ext hi'
          rw [hieq]
          simpa using h2
    rw [hset]
    exact (ih σn).inter (measurableSet_simTrace_pred (n + 1)
      (fun s => s = σ ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩))

/-- Append a last state to a finite simulator prefix. -/
private def simCombine {n : ℕ} (σ : Π _ : Finset.Iic n, SimState) (st' : SimState) :
    Π _ : Finset.Iic (n + 1), SimState :=
  fun i => if h : i.1 ≤ n then σ ⟨i.1, Finset.mem_Iic.mpr h⟩ else st'

/-- Monotonicity of the visit counter over a time interval. -/
private lemma simTrace_visits_mono_le (U : List ℕ → ℕ → UrnState × ℕ) (w : List ℕ) (i : ℕ) :
    ∀ {n : ℕ}, i ≤ n → (simTrace U i).visits w ≤ (simTrace U n).visits w := by
  intro n h
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (simTrace_visits_mono U k w)

/-- Splitting one simulator step off a finite prefix. -/
private lemma simTrace_prefix_succ_eq (n : ℕ) (σ : Π _ : Finset.Iic n, SimState)
    (st' : SimState) :
    {U : List ℕ → ℕ → UrnState × ℕ |
        Preorder.frestrictLe (n + 1) (fun k => simTrace U k) = simCombine σ st'} =
      {U | Preorder.frestrictLe n (fun k => simTrace U k) = σ} ∩
        {U | simTrace U (n + 1) = st'} := by
  ext U
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext i
      simpa [simCombine, Finset.mem_Iic.mp i.2] using congrFun h
        ⟨i.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩
    · simpa [simCombine] using congrFun h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
  · rintro ⟨h1, h2⟩
    funext i
    by_cases hi : i.1 ≤ n
    · simpa [simCombine, hi] using congrFun h1 ⟨i.1, Finset.mem_Iic.mpr hi⟩
    · have hi' : (i : ℕ) = n + 1 := by have := Finset.mem_Iic.mp i.2; omega
      have hieq : i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ := Subtype.ext hi'
      rw [hieq]
      simpa [simCombine] using h2

/-- One-step prefix recursion for the simulator, from the fresh-coordinate identity, for an
arbitrary measurable set `B` of possible next states. -/
private lemma simTrace_cylinder_succ_meas {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (n : ℕ)
    (σ : Π _ : Finset.Iic n, SimState) (B : Set SimState) :
    (urnArrayMeasure ρ hρ ν) {U | Preorder.frestrictLe n (fun k => simTrace U k) = σ ∧
        simTrace U (n + 1) ∈ B} =
      (urnArrayMeasure ρ hρ ν) {U | Preorder.frestrictLe n (fun k => simTrace U k) = σ} *
        (simStepPMF ρ hρ ν (σ ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure B := by
  classical
  set st := σ ⟨n, Finset.mem_Iic.mpr le_rfl⟩ with hst
  set w := st.addr st.tbrw.2.2.val with hw
  set c := st.visits w + 1 with hc
  have hc1 : 1 ≤ c := by omega
  let E : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | Preorder.frestrictLe n (fun k => simTrace U k) = σ}
  let NEXT : Set (List ℕ → ℕ → UrnState × ℕ) := {U | simTrace U (n + 1) ∈ B}
  have hE : MeasurableSet E := measurableSet_simTrace_prefix n σ
  have hNEXT : MeasurableSet NEXT := measurableSet_simTrace_pred (n + 1) (fun s => s ∈ B)
  let F : (List ℕ → ℕ → UrnState × ℕ) → ℝ≥0∞ := E.indicator fun _ => 1
  have hF : Measurable F := Measurable.indicator measurable_const hE
  have hFval : ∀ U, F U = if U ∈ E then 1 else 0 := by
    intro U; simp only [F, Set.indicator_apply]
  set K : (UrnState × ℕ) → (UrnState × ℕ) → ℝ≥0∞ := fun prev new =>
    if simStepData st (new.1.colors - prev.1.colors, new.2) ∈ B then 1 else 0
  have hK : Measurable fun p : (UrnState × ℕ) × (UrnState × ℕ) => K p.1 p.2 := by
    refine Measurable.ite ?_ measurable_const measurable_const
    have hpair : Measurable fun p : (UrnState × ℕ) × (UrnState × ℕ) =>
        (p.2.1.colors - p.1.1.colors, p.2.2) := by
      have h1 : Measurable fun p : (UrnState × ℕ) × (UrnState × ℕ) => p.1.1.colors :=
        (measurable_from_top (f := fun u : UrnState => u.colors)).comp
          (by simpa [Function.comp_def] using measurable_fst.comp measurable_fst)
      have h2 : Measurable fun p : (UrnState × ℕ) × (UrnState × ℕ) => p.2.1.colors :=
        (measurable_from_top (f := fun u : UrnState => u.colors)).comp
          (by simpa [Function.comp_def] using measurable_fst.comp measurable_snd)
      have h3 : Measurable fun p : (UrnState × ℕ) × (UrnState × ℕ) => p.2.2 := by
        simpa [Function.comp_def] using measurable_snd.comp measurable_snd
      exact (h2.sub h1).prodMk h3
    exact hpair (Set.to_countable {jd : ℕ × ℕ |
      simStepData st jd ∈ B}).measurableSet
  have hforward : ∀ (U' : List ℕ → ℕ → UrnState × ℕ) (x' : ℕ → UrnState × ℕ),
      Preorder.frestrictLe n (fun k => simTrace U' k) = σ →
      (∀ m < c, x' m = U' w m) →
      Preorder.frestrictLe n (fun k => simTrace (Function.update U' w x') k) = σ := by
    intro U' x' hU' hx'
    have hn' : (simTrace U' n).visits w = c - 1 := by
      have hcon := congrFun hU' ⟨n, Finset.mem_Iic.mpr le_rfl⟩
      have hcon' := congrArg (fun s : SimState => s.visits w) hcon
      simpa [Preorder.frestrictLe_apply, st, hc] using hcon'
    funext i
    rw [Preorder.frestrictLe_apply]
    have hrowi : simTrace (Function.update U' w x') i.1 = simTrace U' i.1 := by
      refine simTrace_update_row U' w x' i.1 ?_
      intro m hm
      have hle : (simTrace U' i.1).visits w ≤ (simTrace U' n).visits w :=
        simTrace_visits_mono_le U' w i.1 (Finset.mem_Iic.mp i.2)
      exact hx' m (by omega)
    rw [hrowi]
    exact congrFun hU' i
  have hF_ind : ∀ (U : List ℕ → ℕ → UrnState × ℕ) (x : ℕ → UrnState × ℕ),
      (∀ m < c, x m = U w m) → F (Function.update U w x) = F U := by
    intro U x hx
    have hback : Function.update (Function.update U w x) w (U w) = U := by
      funext v
      by_cases hv : v = w
      · subst hv; simp
      · simp [Function.update, hv]
    have hiff : Function.update U w x ∈ E ↔ U ∈ E := by
      constructor
      · intro hU'
        have hU'fun : Preorder.frestrictLe n
            (fun k => simTrace (Function.update U w x) k) = σ := hU'
        have hx' : ∀ m < c, (U w) m = (Function.update U w x) w m := by
          intro m hm
          rw [Function.update_self]
          exact (hx m hm).symm
        have := hforward (Function.update U w x) (U w) hU'fun hx'
        rwa [hback] at this
      · intro hU
        exact hforward U x hU hx
    rw [hFval, hFval]
    by_cases hU : U ∈ E
    · simp only [ite_eq_left hU, ite_eq_left (hiff.mpr hU)]
    · simp only [ite_eq_right hU, ite_eq_right (fun h => hU (hiff.mp h))]
  have hfresh := lintegral_urnArrayMeasure_fresh (ρ := ρ) hρ ν (w := w) (c := c) hc1
    hF hF_ind hK
  have hleft_pt : ∀ U : List ℕ → ℕ → UrnState × ℕ,
      F U * K (U w (c - 1)) (U w c) = (E ∩ NEXT).indicator (fun _ => 1) U := by
    intro U
    by_cases hU : U ∈ E
    · have hstU : simTrace U n = st := by
        have := congrFun hU ⟨n, Finset.mem_Iic.mpr le_rfl⟩
        simpa [Preorder.frestrictLe_apply, st] using this
      have hstepU : simStep U st = simStepData st
          ((U w c).1.colors - (U w (c - 1)).1.colors, (U w c).2) :=
        simStep_eq_simStepData U st
      have hnext : simTrace U (n + 1) = simStep U st := by rw [simTrace, hstU]
      by_cases hN : U ∈ NEXT
      · have hval : K (U w (c - 1)) (U w c) = 1 := by
          have hcond : simStepData st
              ((U w c).1.colors - (U w (c - 1)).1.colors, (U w c).2) ∈ B := by
            have hN' : simTrace U (n + 1) ∈ B := hN
            rw [hnext, hstepU] at hN'
            exact hN'
          simp only [K, ite_eq_left hcond]
        have hmem : U ∈ E ∩ NEXT := ⟨hU, hN⟩
        simp only [hFval, ite_eq_left hU, hval, one_mul, Set.indicator_apply, ite_eq_left hmem]
      · have hval : K (U w (c - 1)) (U w c) = 0 := by
          have hcond : simStepData st
              ((U w c).1.colors - (U w (c - 1)).1.colors, (U w c).2) ∉ B := by
            intro h
            exact hN (by
              show simTrace U (n + 1) ∈ B
              rw [hnext, hstepU]; exact h)
          simp only [K, ite_eq_right hcond]
        have hmem : U ∉ E ∩ NEXT := fun h => hN h.2
        simp only [hFval, ite_eq_left hU, hval, mul_zero, Set.indicator_apply,
          ite_eq_right hmem]
    · have hmem : U ∉ E ∩ NEXT := fun h => hU h.1
      simp only [hFval, ite_eq_right hU, zero_mul, Set.indicator_apply, ite_eq_right hmem]
  have hright_pt : ∀ᵐ U ∂(urnArrayMeasure ρ hρ ν),
      F U * (∑' p, urnStepPMF ρ hρ ν (U w (c - 1)).1 p * K (U w (c - 1)) p) =
        F U * (∑' p, urnStepPMF ρ hρ ν (simUrnState st) p *
          K (simUrnState st, 0) p) := by
    filter_upwards [ae_urnPrefixOK ρ hρ ν] with U hU
    by_cases hUE : U ∈ E
    · have hstU : simTrace U n = st := by
        have := congrFun hUE ⟨n, Finset.mem_Iic.mpr le_rfl⟩
        simpa [Preorder.frestrictLe_apply, st] using this
      have hcol : (U w (c - 1)).1.colors = (simUrnState st).colors := by
        have hinv := simTrace_children_length_prefix hU n w
        rw [hstU] at hinv
        have hcle : c - 1 = st.visits w := by simp [hc]
        have hw' : (st.children w).length = (st.children (st.addr st.tbrw.2.2.val)).length := by
          rw [hw]
        rw [hw'] at hinv
        rw [hcle]
        have hpos : 1 ≤ (U w (st.visits w)).1.colors := (U w (st.visits w)).1.one_le
        simp only [simUrnState]
        omega
      have hu : (U w (c - 1)).1 = simUrnState st := urnState_ext hcol
      have hsum : (∑' p, urnStepPMF ρ hρ ν (U w (c - 1)).1 p * K (U w (c - 1)) p) =
          (∑' p, urnStepPMF ρ hρ ν (simUrnState st) p * K (simUrnState st, 0) p) := by
        refine tsum_congr fun p => ?_
        rw [hu]
        congr 1
        simp only [K]
        rw [hu]
      rw [hsum]
    · simp only [hFval, ite_eq_right hUE, zero_mul]
  have hconst : ∑' p, urnStepPMF ρ hρ ν (simUrnState st) p * K (simUrnState st, 0) p =
      (simStepPMF ρ hρ ν st).toMeasure B := by
    rw [simStepPMF,
      PMF.toMeasure_map_apply (fun p : UrnState × ℕ =>
        simStepData st (p.1.colors - (simUrnState st).colors, p.2))
        (urnStepPMF ρ hρ ν (simUrnState st)) B Measurable.of_discrete
        MeasurableSet.of_discrete,
      PMF.toMeasure_apply _ MeasurableSet.of_discrete]
    refine tsum_congr fun p => ?_
    by_cases hp : simStepData st (p.1.colors - (simUrnState st).colors, p.2) ∈ B
    · rw [Set.indicator_of_mem (show p ∈ (fun p : UrnState × ℕ =>
          simStepData st (p.1.colors - (simUrnState st).colors, p.2)) ⁻¹' B from hp)]
      rw [show K (simUrnState st, 0) p = 1 from by
        simp only [K]; rw [ite_eq_left hp]]
      rw [mul_one]
    · rw [Set.indicator_of_notMem (show p ∉ (fun p : UrnState × ℕ =>
          simStepData st (p.1.colors - (simUrnState st).colors, p.2)) ⁻¹' B from hp)]
      rw [show K (simUrnState st, 0) p = 0 from by
        simp only [K]; rw [ite_eq_right hp]]
      rw [mul_zero]
  have hleft : ∫⁻ U, F U * K (U w (c - 1)) (U w c) ∂(urnArrayMeasure ρ hρ ν) =
      (urnArrayMeasure ρ hρ ν) (E ∩ NEXT) := by
    rw [show ∫⁻ U, F U * K (U w (c - 1)) (U w c) ∂(urnArrayMeasure ρ hρ ν) =
        ∫⁻ U, (E ∩ NEXT).indicator (fun _ => 1) U ∂(urnArrayMeasure ρ hρ ν) from
      lintegral_congr hleft_pt]
    rw [lintegral_indicator_const (hE.inter hNEXT) 1, one_mul]
  have hFint : ∫⁻ U, F U ∂(urnArrayMeasure ρ hρ ν) = (urnArrayMeasure ρ hρ ν) E := by
    rw [show ∫⁻ U, F U ∂(urnArrayMeasure ρ hρ ν) =
        ∫⁻ U, E.indicator (fun _ => 1) U ∂(urnArrayMeasure ρ hρ ν) from
      lintegral_congr fun U => by simp only [F, Set.indicator_apply]]
    rw [lintegral_indicator_const hE 1, one_mul]
  have hright : ∫⁻ U, F U *
        (∑' p, urnStepPMF ρ hρ ν (U w (c - 1)).1 p * K (U w (c - 1)) p)
        ∂(urnArrayMeasure ρ hρ ν) =
      (urnArrayMeasure ρ hρ ν) E * (simStepPMF ρ hρ ν st).toMeasure B := by
    rw [lintegral_congr_ae hright_pt, hconst, lintegral_mul_const _ hF, hFint]
  change (urnArrayMeasure ρ hρ ν) (E ∩ NEXT) = _
  rw [← hleft, hfresh, hright]

/-! #### The cylinder recursion for `simTBRW` -/

/-- Append a last state to a finite TBRW prefix. -/
private def tbrwCombine {n : ℕ} (τ : Π _ : Finset.Iic n, TBRWState) (s' : TBRWState) :
    Π _ : Finset.Iic (n + 1), TBRWState :=
  fun i => if h : i.1 ≤ n then τ ⟨i.1, Finset.mem_Iic.mpr h⟩ else s'

private lemma tbrw_prefix_succ_eq (n : ℕ) (τ : Π _ : Finset.Iic n, TBRWState)
    (s' : TBRWState) :
    {U : List ℕ → ℕ → UrnState × ℕ |
        Preorder.frestrictLe (n + 1) (fun k => simTBRW U k) = tbrwCombine τ s'} =
      {U | Preorder.frestrictLe n (fun k => simTBRW U k) = τ} ∩
        {U | simTBRW U (n + 1) = s'} := by
  ext U
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext i
      simpa [tbrwCombine, Finset.mem_Iic.mp i.2] using congrFun h
        ⟨i.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩
    · simpa [tbrwCombine] using congrFun h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
  · rintro ⟨h1, h2⟩
    funext i
    by_cases hi : i.1 ≤ n
    · simpa [tbrwCombine, hi] using congrFun h1 ⟨i.1, Finset.mem_Iic.mpr hi⟩
    · have hi' : (i : ℕ) = n + 1 := by have := Finset.mem_Iic.mp i.2; omega
      have hieq : i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ := Subtype.ext hi'
      rw [hieq]
      simpa [tbrwCombine] using h2

private lemma tbrwCombine_frestrict {n : ℕ} (τ : Π _ : Finset.Iic (n + 1), TBRWState) :
    tbrwCombine (fun i => τ ⟨i.1, Finset.mem_Iic.mpr
      (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩)
      (τ ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩) = τ := by
  funext i
  by_cases hi : i.1 ≤ n
  · rw [tbrwCombine, dite_eq_left hi]
  · rw [tbrwCombine, dite_eq_right hi]
    have hi' : (i : ℕ) = n + 1 := by have := Finset.mem_Iic.mp i.2; omega
    exact (congrArg τ (Subtype.ext hi')).symm

/-- Simulator prefixes that are compatible with a fixed TBRW prefix `τ`, among the countably
many prefixes that arise from a list of urn increments. -/
private def simFibreSet (n : ℕ) (τ : Π _ : Finset.Iic n, TBRWState) :
    Set (Π _ : Finset.Iic n, SimState) :=
  {σ | (∀ k, (σ k).tbrw = τ k) ∧ σ ∈ Set.range (simSeqCode n)}

private lemma simFibreSet_countable (n : ℕ) (τ : Π _ : Finset.Iic n, TBRWState) :
    (simFibreSet n τ).Countable :=
  (Set.countable_range (simSeqCode n)).mono fun _ hσ => hσ.2

private lemma tbrw_prefix_eq_biUnion (n : ℕ) (τ : Π _ : Finset.Iic n, TBRWState) :
    {U : List ℕ → ℕ → UrnState × ℕ |
        Preorder.frestrictLe n (fun k => simTBRW U k) = τ} =
      ⋃ σ ∈ simFibreSet n τ,
        {U | Preorder.frestrictLe n (fun k => simTrace U k) = σ} := by
  ext U
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · intro hU
    refine ⟨Preorder.frestrictLe n (fun k => simTrace U k), ⟨?_, ?_⟩, rfl⟩
    · intro k
      show (simTrace U k.1).tbrw = τ k
      have h := congrFun hU k
      rwa [Preorder.frestrictLe_apply] at h
    · rw [simTrace_prefix_eq_code]
      exact ⟨simData U n, rfl⟩
  · rintro ⟨σ, ⟨htbrw, -⟩, hσ⟩
    funext k
    show (simTrace U k.1).tbrw = τ k
    have hk : simTrace U k.1 = σ k := by
      have h := congrFun hσ k
      rwa [Preorder.frestrictLe_apply] at h
    rw [hk]
    exact htbrw k

/-- Cylinder mass of a finite TBRW prefix. -/
private noncomputable def qtbrw (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (n : ℕ)
    (τ : Π _ : Finset.Iic n, TBRWState) : ℝ≥0∞ :=
  (urnArrayMeasure ρ hρ ν) {U | Preorder.frestrictLe n (fun k => simTBRW U k) = τ}

private theorem qtbrw_succ {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (n : ℕ)
    (τ : Π _ : Finset.Iic n, TBRWState) (s' : TBRWState) :
    qtbrw ρ hρ ν (n + 1) (tbrwCombine τ s') =
      qtbrw ρ hρ ν n τ * stepPMF ρ ν (τ ⟨n, Finset.mem_Iic.mpr le_rfl⟩) s' := by
  classical
  unfold qtbrw
  set S := simFibreSet n τ with hS
  set F : (Π _ : Finset.Iic n, SimState) → Set (List ℕ → ℕ → UrnState × ℕ) :=
    fun σ => {U | Preorder.frestrictLe n (fun k => simTrace U k) = σ} with hF
  set NEXT : Set (List ℕ → ℕ → UrnState × ℕ) := {U | simTBRW U (n + 1) = s'} with hNEXT
  set c : ℝ≥0∞ := stepPMF ρ ν (τ ⟨n, Finset.mem_Iic.mpr le_rfl⟩) s' with hc
  rw [tbrw_prefix_succ_eq n τ s']
  have hpart : {U | Preorder.frestrictLe n (fun k => simTBRW U k) = τ} = ⋃ σ ∈ S, F σ :=
    tbrw_prefix_eq_biUnion n τ
  have hdisj : S.PairwiseDisjoint (fun σ => F σ ∩ NEXT) := by
    intro σ₁ _ σ₂ _ hne
    show Disjoint (F σ₁ ∩ NEXT) (F σ₂ ∩ NEXT)
    have hd : Disjoint (F σ₁) (F σ₂) := by
      rw [Set.disjoint_left]
      intro U hU1 hU2
      exact hne (hU1.symm.trans hU2)
    exact hd.mono Set.inter_subset_left Set.inter_subset_left
  have hdisj' : S.PairwiseDisjoint F := by
    intro σ₁ _ σ₂ _ hne
    show Disjoint (F σ₁) (F σ₂)
    rw [Set.disjoint_left]
    intro U hU1 hU2
    exact hne (hU1.symm.trans hU2)
  have hmeas : ∀ σ ∈ S, MeasurableSet (F σ ∩ NEXT) := by
    intro σ _
    exact (measurableSet_simTrace_prefix n σ).inter
      (((measurable_pi_apply (n + 1)).comp measurable_simTBRW) (measurableSet_singleton s'))
  have hmeas' : ∀ σ ∈ S, MeasurableSet (F σ) :=
    fun σ _ => measurableSet_simTrace_prefix n σ
  have hmain : (urnArrayMeasure ρ hρ ν)
        ({U | Preorder.frestrictLe n (fun k => simTBRW U k) = τ} ∩ NEXT) =
      ∑' σ : {σ // σ ∈ S}, (urnArrayMeasure ρ hρ ν) (F σ.1 ∩ NEXT) := by
    rw [hpart]
    have hid : (⋃ σ ∈ S, F σ) ∩ NEXT = ⋃ σ ∈ S, F σ ∩ NEXT := by
      ext U
      simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
      tauto
    rw [hid, measure_biUnion (simFibreSet_countable n τ) hdisj hmeas]
  have hsumS : (urnArrayMeasure ρ hρ ν)
        {U | Preorder.frestrictLe n (fun k => simTBRW U k) = τ} =
      ∑' σ : {σ // σ ∈ S}, (urnArrayMeasure ρ hρ ν) (F σ.1) := by
    rw [hpart, measure_biUnion (simFibreSet_countable n τ) hdisj' hmeas']
  -- the transition factor is the canonical one, for every fibre carrying mass
  have hkey : ∀ σ : {σ // σ ∈ S},
      (urnArrayMeasure ρ hρ ν) (F σ.1 ∩ NEXT) =
        (urnArrayMeasure ρ hρ ν) (F σ.1) * c := by
    intro σ
    have hcyl := simTrace_cylinder_succ_meas (ρ := ρ) hρ ν n σ.1
      {st' : SimState | st'.tbrw = s'}
    have hset : F σ.1 ∩ NEXT = {U | Preorder.frestrictLe n (fun k => simTrace U k) = σ.1 ∧
        simTrace U (n + 1) ∈ {st' : SimState | st'.tbrw = s'}} := by
      ext U
      simp only [hF, hNEXT, Set.mem_inter_iff, Set.mem_ofPred_eq, simTBRW]
    rw [hset, hcyl]
    simp only [hF]
    by_cases hzero : (urnArrayMeasure ρ hρ ν)
        {U | Preorder.frestrictLe n (fun k => simTrace U k) = σ.1} = 0
    · rw [hzero, zero_mul, zero_mul]
    · -- a non-null fibre contains a genuine urn array
      set E : Set (List ℕ → ℕ → UrnState × ℕ) :=
        {U | Preorder.frestrictLe n (fun k => simTrace U k) = σ.1} with hE
      set P : Set (List ℕ → ℕ → UrnState × ℕ) := {U | UrnPrefixOK U} with hPset
      have hP : (urnArrayMeasure ρ hρ ν) Pᶜ = 0 := by
        rw [hPset]
        exact ae_iff.mp (ae_urnPrefixOK ρ hρ ν)
      have hsub : E ⊆ (E ∩ P) ∪ Pᶜ := by
        intro U hU
        by_cases h : U ∈ P
        · exact Or.inl ⟨hU, h⟩
        · exact Or.inr h
      have hfull : (urnArrayMeasure ρ hρ ν) (E ∩ P) =
          (urnArrayMeasure ρ hρ ν) E := by
        refine le_antisymm (measure_mono Set.inter_subset_left) ?_
        calc (urnArrayMeasure ρ hρ ν) E ≤ (urnArrayMeasure ρ hρ ν) ((E ∩ P) ∪ Pᶜ) :=
              measure_mono hsub
          _ ≤ (urnArrayMeasure ρ hρ ν) (E ∩ P) + (urnArrayMeasure ρ hρ ν) Pᶜ :=
              measure_union_le (s := E ∩ P) (t := Pᶜ)
          _ = (urnArrayMeasure ρ hρ ν) (E ∩ P) := by rw [hP, add_zero]
      obtain ⟨U₀, hU₀F, hU₀OK⟩ : (E ∩ P).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        exact hzero (by rw [← hfull, hempty, measure_empty])
      have hσn : simTrace U₀ n = σ.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩ := by
        have h := congrFun hU₀F ⟨n, Finset.mem_Iic.mpr le_rfl⟩
        rwa [Preorder.frestrictLe_apply] at h
      have hstep := simStepPMF_map_tbrw_prefix (ρ := ρ) hρ ν hU₀OK n
      have hmapeq : (simStepPMF ρ hρ ν (σ.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).map
            (fun st => st.tbrw) =
          stepPMF ρ ν (σ.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).tbrw := by
        rw [← hσn]
        exact hstep
      have hfac : (simStepPMF ρ hρ ν (σ.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure
            {st' : SimState | st'.tbrw = s'} =
          ((simStepPMF ρ hρ ν (σ.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).map
            (fun st => st.tbrw)).toMeasure {s'} := by
        rw [PMF.toMeasure_map_apply (fun st : SimState => st.tbrw)
          (simStepPMF ρ hρ ν (σ.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩)) {s'}
          Measurable.of_discrete MeasurableSet.of_discrete]
        congr 1
      rw [hfac]
      rw [hmapeq]
      rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
      rw [σ.2.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩]
  rw [hmain, hsumS, ← ENNReal.tsum_mul_right]
  exact tsum_congr hkey

/-! #### Finite-dimensional law of `simTBRW` -/

/-! #### Finite-dimensional law of `simTBRW` -/

private lemma stepFamily_apply_singleton (ρ : ℝ) (ν : PMF ℕ) (n : ℕ)
    (τ : Π _ : Finset.Iic n, TBRWState) (s' : TBRWState) :
    (stepFamily ρ ν n τ) {s'} =
      stepPMF ρ ν (τ ⟨n, Finset.mem_Iic.mpr le_rfl⟩) s' := by
  rw [stepFamily, Kernel.comap_apply]
  exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s')

private lemma piSingleton_apply_eq (n : ℕ) (s' : TBRWState) :
    (MeasurableEquiv.piSingleton (X := fun _ : ℕ => TBRWState) n) s' = fun _ => s' := by
  funext i
  obtain ⟨j, hj⟩ := i
  obtain rfl : j = n + 1 := Nat.mem_Ioc_succ.1 hj
  rfl

private lemma IicProdIoc_piSingleton_combine {n : ℕ} (τ : Π _ : Finset.Iic n, TBRWState)
    (s' : TBRWState) :
    (MeasurableEquiv.IicProdIoc (X := fun _ : ℕ => TBRWState) (Nat.le_succ n))
      (τ, (MeasurableEquiv.piSingleton (X := fun _ : ℕ => TBRWState) n) s') =
      tbrwCombine τ s' := by
  funext i
  rw [piSingleton_apply_eq, MeasurableEquiv.coe_IicProdIoc]
  simp only [IicProdIoc_def]
  by_cases hi : i.1 ≤ n
  · rw [dite_eq_left hi, tbrwCombine, dite_eq_left hi]
  · rw [dite_eq_right hi, tbrwCombine, dite_eq_right hi]

/-- Singleton recursion for the finite-dimensional laws of the reference TBRW chain. -/
private lemma partialTraj_succ_singleton (ρ : ℝ) (ν : PMF ℕ) (n : ℕ)
    (τ : Π _ : Finset.Iic n, TBRWState) (s' : TBRWState) :
    (Kernel.partialTraj (X := fun _ => TBRWState) (stepFamily ρ ν) 0 (n + 1)
        (fun _ : Finset.Iic 0 => initialState)) {tbrwCombine τ s'} =
      (Kernel.partialTraj (X := fun _ => TBRWState) (stepFamily ρ ν) 0 n
        (fun _ : Finset.Iic 0 => initialState)) {τ} *
        stepPMF ρ ν (τ ⟨n, Finset.mem_Iic.mpr le_rfl⟩) s' := by
  classical
  set x₀ : Π _ : Finset.Iic 0, TBRWState := fun _ => initialState with hx₀
  set μ : Measure (Π _ : Finset.Iic n, TBRWState) :=
    Kernel.partialTraj (X := fun _ => TBRWState) (stepFamily ρ ν) 0 n x₀ with hμ
  set e := MeasurableEquiv.IicProdIoc (X := fun _ : ℕ => TBRWState) (Nat.le_succ n) with he
  set π := MeasurableEquiv.piSingleton (X := fun _ : ℕ => TBRWState) n with hπ
  set p₀ : (Π _ : Finset.Iic n, TBRWState) × (Π _ : Finset.Ioc n (n + 1), TBRWState) :=
    (τ, π s') with hp₀
  have hpre : IicProdIoc (X := fun _ : ℕ => TBRWState) n (n + 1) ⁻¹'
      {tbrwCombine τ s'} = {p₀} := by
    rw [← MeasurableEquiv.coe_IicProdIoc (X := fun _ : ℕ => TBRWState) (Nat.le_succ n)]
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hp
      exact e.injective (hp.trans (IicProdIoc_piSingleton_combine τ s').symm)
    · rintro rfl
      exact IicProdIoc_piSingleton_combine τ s'
  have hmeasIic : Measurable (IicProdIoc (X := fun _ : ℕ => TBRWState) n (n + 1)) :=
    measurable_IicProdIoc
  rw [Kernel.partialTraj_succ_of_le (Nat.zero_le n),
    Kernel.map_apply (f := IicProdIoc (X := fun _ : ℕ => TBRWState) n (n + 1)) _ hmeasIic,
    Kernel.comp_apply]
  rw [Measure.map_apply (f := IicProdIoc (X := fun _ : ℕ => TBRWState) n (n + 1)) hmeasIic
    (measurableSet_singleton _), hpre]
  rw [Measure.bind_apply (measurableSet_singleton _) (Kernel.measurable _).aemeasurable]
  have hfac2 : ∀ x : Π _ : Finset.Iic n, TBRWState,
      (((stepFamily ρ ν n).map π) x) {(π s')} =
        ((stepFamily ρ ν n) x) {s'} := by
    intro x
    rw [Kernel.map_apply (κ := stepFamily ρ ν n) (f := ⇑π) π.measurable,
      MeasurableEquiv.map_apply]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => π.injective h, fun h => by rw [h]⟩
  have hpt : ∀ x : Π _ : Finset.Iic n, TBRWState,
      (Kernel.id ×ₖ ((stepFamily ρ ν n).map π)) x ({p₀} : Set _) =
      (({τ} : Set (Π _ : Finset.Iic n, TBRWState)).indicator
        (fun _ => ((stepFamily ρ ν n) τ) {s'})) x := by
    intro x
    have hxn : (Kernel.id ×ₖ ((stepFamily ρ ν n).map π)) x ({p₀} : Set _) =
        (Measure.dirac x) {τ} * (((stepFamily ρ ν n).map π) x) {(π s')} := by
      rw [Kernel.prod_apply, ← Set.singleton_prod_singleton, Measure.prod_prod, Kernel.id_apply]
    rw [hxn, hfac2]
    by_cases hx : x = τ
    · rw [hx, Measure.dirac_apply' _ (measurableSet_singleton τ),
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, one_mul,
        Set.indicator_of_mem (Set.mem_singleton _)]
    · rw [Set.indicator_of_notMem (by simpa using hx)]
      have hzero : (Measure.dirac x) {τ} = 0 := by
        rw [Measure.dirac_apply' x (measurableSet_singleton τ)]
        exact Set.indicator_of_notMem (by simpa using hx) 1
      rw [hzero, zero_mul]
  rw [lintegral_congr hpt, lintegral_indicator_const (measurableSet_singleton τ), mul_comm,
    stepFamily_apply_singleton]

private lemma measurable_tbrwPrefix (n : ℕ) :
    Measurable (fun U : List ℕ → ℕ → UrnState × ℕ =>
      Preorder.frestrictLe n (fun k => simTBRW U k)) :=
  (Preorder.measurable_frestrictLe n).comp measurable_simTBRW

private lemma qtbrw_eq_map_apply (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (n : ℕ)
    (τ : Π _ : Finset.Iic n, TBRWState) :
    qtbrw ρ hρ ν n τ = ((urnArrayMeasure ρ hρ ν).map
      (fun U => Preorder.frestrictLe n (fun k => simTBRW U k))) {τ} := by
  rw [qtbrw, Measure.map_apply (f := fun U : List ℕ → ℕ → UrnState × ℕ =>
      Preorder.frestrictLe n (fun k => simTBRW U k)) (measurable_tbrwPrefix n)
    (measurableSet_singleton τ)]
  -- both sides are the measure of the same set, written with `⁻¹'` respectively a set-builder
  congr 1

/-- The prefix of `simTBRW U` has the reference TBRW law. -/
private theorem simTBRW_prefix_law (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (n : ℕ) :
    (urnArrayMeasure ρ hρ ν).map (fun U => Preorder.frestrictLe n (fun k => simTBRW U k)) =
      Kernel.partialTraj (X := fun _ => TBRWState) (stepFamily ρ ν) 0 n
        (fun _ : Finset.Iic 0 => initialState) := by
  classical
  set x₀ : Π _ : Finset.Iic 0, TBRWState := fun _ => initialState with hx₀
  induction n with
  | zero =>
    have hconst : (fun U : List ℕ → ℕ → UrnState × ℕ =>
        Preorder.frestrictLe 0 (fun k => simTBRW U k)) = fun _ => x₀ := by
      funext U i
      have hi : (i : ℕ) = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp i.2)
      rw [Preorder.frestrictLe_apply, hi]
      rfl
    rw [hconst, Measure.map_const, measure_univ, one_smul, Kernel.partialTraj_self,
      Kernel.id_apply]
  | succ n ih =>
    refine Measure.ext_of_singleton fun τ' => ?_
    rw [← qtbrw_eq_map_apply ρ hρ ν (n + 1) τ']
    set τ : Π _ : Finset.Iic n, TBRWState :=
      fun i => τ' ⟨i.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩
    set s' : TBRWState := τ' ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
    have hτ : τ' = tbrwCombine τ s' := (tbrwCombine_frestrict τ').symm
    rw [hτ, qtbrw_succ, partialTraj_succ_singleton,
      qtbrw_eq_map_apply ρ hρ ν n τ, ih]

/-- The finite-dimensional projections of `tbrwTrajectory` are the `partialTraj` laws of the
step kernel. -/
private lemma tbrwTrajectory_map_frestrictLe (ρ : ℝ) (ν : PMF ℕ) (n : ℕ) :
    (tbrwTrajectory ρ ν).map (Preorder.frestrictLe n) =
      Kernel.partialTraj (X := fun _ => TBRWState) (stepFamily ρ ν) 0 n
        (fun _ : Finset.Iic 0 => initialState) := by
  have htraj : tbrwTrajectory ρ ν = Kernel.traj (X := fun _ => TBRWState)
      (stepFamily ρ ν) 0 (fun _ : Finset.Iic 0 => initialState) := by
    rw [tbrwTrajectory, Kernel.trajMeasure,
      Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable,
      Measure.dirac_bind (Kernel.measurable _)]
    rfl
  rw [htraj, Kernel.traj_map_frestrictLe_apply]

/-- **The law of the forward simulator.** The simulated TBRW trajectory `simTBRW U` under the
independent-urn array measure has exactly the canonical `(ρ, ν)`-TBRW law. This is the
`simTBRW_law` statement of Milestone 3B-2. -/
theorem simTBRW_law (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    (urnArrayMeasure ρ hρ ν).map (fun U => simTBRW U) = tbrwTrajectory ρ ν := by
  refine eq_trajMeasure_of_map_frestrictLe (S := TBRWState) initialState (stepFamily ρ ν)
    (μ := (urnArrayMeasure ρ hρ ν).map (fun U => simTBRW U)) ?_
  intro n
  have hcomp : ((urnArrayMeasure ρ hρ ν).map (fun U => simTBRW U)).map
        (Preorder.frestrictLe n) =
      (urnArrayMeasure ρ hρ ν).map (fun U => Preorder.frestrictLe n (fun k => simTBRW U k)) :=
    Measure.map_map (Preorder.measurable_frestrictLe n) measurable_simTBRW
  rw [hcomp, simTBRW_prefix_law ρ hρ ν n]
  exact (tbrwTrajectory_map_frestrictLe ρ ν n).symm

/-! #### Measurability of the root-loop events -/

private lemma measurableSet_rootLoopAt (i : ℕ) :
    MeasurableSet {x : ℕ → TBRWState | rootLoopAt x i} := by
  have h1 : Measurable fun x : ℕ → TBRWState => (x i).2.2.val :=
    (measurable_from_top (f := fun s : TBRWState => s.2.2.val)).comp (measurable_pi_apply i)
  have h2 : Measurable fun x : ℕ → TBRWState => (x (i + 1)).2.2.val :=
    (measurable_from_top (f := fun s : TBRWState => s.2.2.val)).comp
      (measurable_pi_apply (i + 1))
  have heq : {x : ℕ → TBRWState | rootLoopAt x i} =
      {x | (x i).2.2.val = 0} ∩ {x | (x (i + 1)).2.2.val = 0} := by
    ext x; simp [rootLoopAt]
  rw [heq]
  exact (measurableSet_eq_fun h1 measurable_const).inter
    (measurableSet_eq_fun h2 measurable_const)

lemma measurable_rootLoopCount (n : ℕ) :
    Measurable fun x : ℕ → TBRWState => rootLoopCount x n := by
  have h : (fun x : ℕ → TBRWState => rootLoopCount x n) =
      fun x => ∑ i ∈ Finset.range n, if rootLoopAt x i then (1 : ℕ) else 0 := by
    funext x
    rw [rootLoopCount, Finset.card_filter]
  rw [h]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_rootLoopAt i) measurable_const measurable_const

private lemma measurableSet_rootLoopTime_ne_top (k : ℕ) :
    MeasurableSet {x : ℕ → TBRWState | rootLoopTime x k ≠ ⊤} := by
  have heq : {x : ℕ → TBRWState | rootLoopTime x k ≠ ⊤} =
      ⋃ t : ℕ, {x | rootLoopCount x t = k} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
      exact ⟨t, rootLoopCount_rootLoopTime ht.symm⟩
    · rintro ⟨t, ht⟩
      simp only [rootLoopTime]
      rw [dite_eq_left ⟨t, ht⟩]
      exact WithTop.coe_ne_top
  rw [heq]
  exact MeasurableSet.iUnion fun t =>
    (measurable_rootLoopCount t) (measurableSet_singleton k)

/-! #### Theorem 1.1 (critical regime): recurrence at the root -/

/-- **Theorem 1.1, critical case, forward simulator form.** For `ρ = 1 + 2 * νMean` with
`0 < νMean`, the forward simulator `simTBRW U` crosses the root loop infinitely often
`urnArrayMeasure`-almost surely. -/
theorem simTBRW_ae_rootLoopTime_ne_top_of_critical {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) (k : ℕ) :
    ∀ᵐ U ∂(urnArrayMeasure ρ hρ ν), rootLoopTime (simTBRW U) k ≠ ⊤ := by
  have hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ := by rw [hcrit]; linarith
  have hvalid : ∀ᵐ U ∂(urnArrayMeasure ρ hρ ν), ValidUrnArray U :=
    ae_validUrnArray hρ hν_summ hρν
  have hbp : ∀ᵐ Z ∂(bpTrajectory ρ hρ ν k), ∃ D : ℕ, Z D = [] :=
    critical_bp_ae_extinction hρ hν_summ hν_pos hcrit k
  rw [← simBP_law ρ hρ ν k] at hbp
  have hbp' : ∀ᵐ U ∂(urnArrayMeasure ρ hρ ν), ∃ D : ℕ, simBP U k D = [] :=
    ae_of_ae_map (measurable_simBP k).aemeasurable hbp
  filter_upwards [hvalid, hbp'] with U hU hD
  exact (simTBRW_rootLoopTime_le_of_simBP_eq_nil hU k hD.choose hD.choose_spec).1

/-- **Theorem 1.1, critical case, canonical trajectory form.** At criticality the canonical
TBRW crosses the root loop at every level almost surely. Obtained by transporting the forward
simulator statement along `simTBRW_law`. -/
theorem tbrwTrajectory_ae_rootLoopTime_ne_top_of_critical {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (k : ℕ) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν), rootLoopTime x k ≠ ⊤ := by
  rw [← simTBRW_law ρ hρ ν]
  exact (ae_map_iff (μ := urnArrayMeasure ρ hρ ν) (f := fun U => simTBRW U)
    measurable_simTBRW.aemeasurable (measurableSet_rootLoopTime_ne_top k)).mpr
    (simTBRW_ae_rootLoopTime_ne_top_of_critical hρ hν_summ hν_pos hcrit k)

/-- **Theorem 1.1, critical case, canonical trajectory form**: almost surely, the canonical
TBRW crosses the root loop at every level, i.e. returns to the root infinitely often. -/
theorem tbrwTrajectory_ae_all_rootLoopTime_ne_top_of_critical {ρ : ℝ} (hρ : 0 < ρ)
    {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν), ∀ k : ℕ, rootLoopTime x k ≠ ⊤ := by
  rw [ae_all_iff]
  intro k
  exact tbrwTrajectory_ae_rootLoopTime_ne_top_of_critical hρ hν_summ hν_pos hcrit k

/-- **Theorem 1.1, critical case, unbounded root-loop count**: almost surely
`rootLoopCount x ·` is unbounded. -/
theorem tbrwTrajectory_ae_rootLoopCount_unbounded_of_critical {ρ : ℝ} (hρ : 0 < ρ)
    {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν), ∀ k : ℕ, ∃ n : ℕ, rootLoopCount x n = k := by
  filter_upwards [tbrwTrajectory_ae_all_rootLoopTime_ne_top_of_critical hρ hν_summ hν_pos
    hcrit] with x hx k
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hx k)
  exact ⟨t, rootLoopCount_rootLoopTime ht.symm⟩

/-! #### Theorem 1.1 (subcritical regime): recurrence at the root -/

/-- **Theorem 1.1, subcritical case, forward simulator form.** For `ρ > 1 + 2 * νMean` the
forward simulator `simTBRW U` crosses the root loop infinitely often
`urnArrayMeasure`-almost surely. -/
theorem simTBRW_ae_rootLoopTime_ne_top_of_subcritical {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hsub : 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (k : ℕ) :
    ∀ᵐ U ∂(urnArrayMeasure ρ hρ ν), rootLoopTime (simTBRW U) k ≠ ⊤ := by
  have hmean_nn : (0 : ℝ) ≤ ∑' j : ℕ, (j : ℝ) * (ν j).toReal :=
    tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg j) ENNReal.toReal_nonneg
  have hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ := by linarith
  have hvalid : ∀ᵐ U ∂(urnArrayMeasure ρ hρ ν), ValidUrnArray U :=
    ae_validUrnArray hρ hν_summ hρν
  have hbp : ∀ᵐ Z ∂(bpTrajectory ρ hρ ν k), ∃ D : ℕ, Z D = [] :=
    subcritical_bp_ae_extinction hρ hν_summ hsub k
  rw [← simBP_law ρ hρ ν k] at hbp
  have hbp' : ∀ᵐ U ∂(urnArrayMeasure ρ hρ ν), ∃ D : ℕ, simBP U k D = [] :=
    ae_of_ae_map (measurable_simBP k).aemeasurable hbp
  filter_upwards [hvalid, hbp'] with U hU hD
  exact (simTBRW_rootLoopTime_le_of_simBP_eq_nil hU k hD.choose hD.choose_spec).1

/-- **Theorem 1.1, subcritical case, canonical trajectory form.** For `ρ > 1 + 2 * νMean` the
canonical TBRW crosses the root loop at every level almost surely. Obtained by transporting the
forward simulator statement along `simTBRW_law`. -/
theorem tbrwTrajectory_ae_rootLoopTime_ne_top_of_subcritical {ρ : ℝ} (hρ : 0 < ρ)
    {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hsub : 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (k : ℕ) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν), rootLoopTime x k ≠ ⊤ := by
  rw [← simTBRW_law ρ hρ ν]
  exact (ae_map_iff (μ := urnArrayMeasure ρ hρ ν) (f := fun U => simTBRW U)
    measurable_simTBRW.aemeasurable (measurableSet_rootLoopTime_ne_top k)).mpr
    (simTBRW_ae_rootLoopTime_ne_top_of_subcritical hρ hν_summ hsub k)

/-- **Theorem 1.1, subcritical case, canonical trajectory form**: almost surely, the canonical
TBRW crosses the root loop at every level, i.e. returns to the root infinitely often. -/
theorem tbrwTrajectory_ae_all_rootLoopTime_ne_top_of_subcritical {ρ : ℝ} (hρ : 0 < ρ)
    {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hsub : 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν), ∀ k : ℕ, rootLoopTime x k ≠ ⊤ := by
  rw [ae_all_iff]
  intro k
  exact tbrwTrajectory_ae_rootLoopTime_ne_top_of_subcritical hρ hν_summ hsub k

/-- **Theorem 1.1, subcritical case, unbounded root-loop count**: for `ρ > 1 + 2 * νMean`,
almost surely `rootLoopCount x ·` is unbounded. -/
theorem tbrwTrajectory_ae_rootLoopCount_unbounded_of_subcritical {ρ : ℝ} (hρ : 0 < ρ)
    {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hsub : 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν), ∀ k : ℕ, ∃ n : ℕ, rootLoopCount x n = k := by
  filter_upwards [tbrwTrajectory_ae_all_rootLoopTime_ne_top_of_subcritical hρ hν_summ hsub]
    with x hx k
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hx k)
  exact ⟨t, rootLoopCount_rootLoopTime ht.symm⟩

/-! #### Theorem 1.1 (unified recurrent regimes) -/

/-- **Theorem 1.1, unified recurrent form.** For `1 + 2 * νMean ≤ ρ` with `0 < νMean`, the
canonical TBRW crosses the root loop at every level almost surely. This combines the critical
and supercritical-bias cases. -/
theorem tbrwTrajectory_ae_all_rootLoopTime_ne_top_of_ge {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hge : 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) ≤ ρ) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν), ∀ k : ℕ, rootLoopTime x k ≠ ⊤ := by
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact tbrwTrajectory_ae_all_rootLoopTime_ne_top_of_subcritical hρ hν_summ hlt
  · exact tbrwTrajectory_ae_all_rootLoopTime_ne_top_of_critical hρ hν_summ hν_pos heq.symm

/-- **Theorem 1.1, unified recurrent form, unbounded root-loop count**: under
`1 + 2 * νMean ≤ ρ` and `0 < νMean`, almost surely `rootLoopCount x ·` is unbounded. -/
theorem tbrwTrajectory_ae_rootLoopCount_unbounded_of_ge {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hge : 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) ≤ ρ) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν), ∀ k : ℕ, ∃ n : ℕ, rootLoopCount x n = k := by
  filter_upwards [tbrwTrajectory_ae_all_rootLoopTime_ne_top_of_ge hρ hν_summ hν_pos hge]
    with x hx k
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hx k)
  exact ⟨t, rootLoopCount_rootLoopTime ht.symm⟩

/-! ### Root-urn stopping index `K(M)` for the Question 1.5 bridge -/

/-- The root urn coordinate is independent of all other coordinates in `urnArrayMeasure`. -/
theorem urnArrayMeasure_map_split_root {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) :
    (urnArrayMeasure ρ hρ ν).map
      (fun U : List ℕ → ℕ → UrnState × ℕ =>
        (U [], (fun w : {w : List ℕ // w ≠ []} => U w.1))) =
      (urnTrajectory ρ hρ ν).prod
        (Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν) := by
  simpa [urnArrayMeasure] using infinitePi_splitAt (urnTrajectory ρ hρ ν) ([] : List ℕ)

/-- Number of children with positive draw count in `offspringList x k`. -/
@[expose] noncomputable def urnPosCount (x : ℕ → UrnState × ℕ) (k : ℕ) : ℕ :=
  ((offspringList x k).filter fun y => 1 ≤ y).length

/-- First zero-time index at which at least `M` positive-draw children have appeared
(fallback `0` if no such index exists). -/
@[expose] noncomputable def urnStopIndex (x : ℕ → UrnState × ℕ) (M : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, M ≤ urnPosCount x k then Nat.find h else 0

/-- Root-urn positive child count. -/
@[expose] noncomputable def rootPosCount (U : List ℕ → ℕ → UrnState × ℕ) (k : ℕ) : ℕ :=
  urnPosCount (U []) k

/-- Root-urn stopping index `K(M)`: depends only on `U []`. -/
@[expose] noncomputable def rootStopIndex (U : List ℕ → ℕ → UrnState × ℕ) (M : ℕ) : ℕ :=
  urnStopIndex (U []) M

lemma measurable_urnPosCount (k : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => urnPosCount x k := by
  unfold urnPosCount
  exact (Measurable.of_discrete
    (f := fun L : List ℕ => ((L.filter fun y => 1 ≤ y).length))).comp
      (measurable_offspringList k)

private lemma urnStopIndex_zero_iff (x : ℕ → UrnState × ℕ) (M : ℕ) :
    urnStopIndex x M = 0 ↔
      (¬ ∃ k : ℕ, M ≤ urnPosCount x k) ∨ M ≤ urnPosCount x 0 := by
  classical
  unfold urnStopIndex
  by_cases hEx : ∃ k : ℕ, M ≤ urnPosCount x k
  · rw [dite_true' hEx]
    constructor
    · intro hzero
      right
      have hspec := Nat.find_spec hEx
      rw [hzero] at hspec
      exact hspec
    · rintro (hnot | h0)
      · exact absurd hEx hnot
      · have hle := Nat.find_min' hEx h0
        omega
  · rw [dite_false' hEx]
    constructor
    · intro _; exact Or.inl hEx
    · intro _; rfl

private lemma urnStopIndex_succ_iff (x : ℕ → UrnState × ℕ) (M k : ℕ) :
    urnStopIndex x M = k + 1 ↔
      M ≤ urnPosCount x (k + 1) ∧ ∀ j : Fin (k + 1), urnPosCount x j.1 < M := by
  classical
  unfold urnStopIndex
  by_cases hEx : ∃ j : ℕ, M ≤ urnPosCount x j
  · rw [dite_true' hEx]
    constructor
    · intro hfind
      constructor
      · have hspec := Nat.find_spec hEx
        rwa [hfind] at hspec
      · intro j
        have hjlt : j.1 < Nat.find hEx := by omega
        exact not_le.mp (Nat.find_min hEx hjlt)
    · rintro ⟨hP, hmin⟩
      refine le_antisymm (Nat.find_min' hEx hP) ?_
      by_contra hlt
      push Not at hlt
      have hPfind := Nat.find_spec hEx
      have hnot := hmin ⟨Nat.find hEx, hlt⟩
      exact (not_le.mpr hnot) hPfind
  · rw [dite_false' hEx]
    constructor
    · intro h; omega
    · rintro ⟨hP, _⟩
      exact absurd ⟨k + 1, hP⟩ hEx

lemma measurable_urnStopIndex (M : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => urnStopIndex x M := by
  classical
  refine measurable_to_countable' fun k => ?_
  have hP : ∀ j : ℕ, MeasurableSet {x : ℕ → UrnState × ℕ | M ≤ urnPosCount x j} :=
    fun j => (measurable_urnPosCount j)
      (MeasurableSet.of_discrete (s := {n : ℕ | M ≤ n}))
  have hLt : ∀ j : ℕ, MeasurableSet {x : ℕ → UrnState × ℕ | urnPosCount x j < M} :=
    fun j => (measurable_urnPosCount j)
      (MeasurableSet.of_discrete (s := {n : ℕ | n < M}))
  cases k with
  | zero =>
      have hset : {x : ℕ → UrnState × ℕ | urnStopIndex x M = 0} =
          {x | M ≤ urnPosCount x 0} ∪ ⋂ j : ℕ, {x | urnPosCount x j < M} := by
        ext x
        change urnStopIndex x M = 0 ↔
          x ∈ {x : ℕ → UrnState × ℕ | M ≤ urnPosCount x 0} ∪
            ⋂ j : ℕ, {x : ℕ → UrnState × ℕ | urnPosCount x j < M}
        rw [urnStopIndex_zero_iff]
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · rintro (hnot | h0)
          · right
            intro j
            by_contra hle
            exact hnot ⟨j, le_of_not_gt hle⟩
          · exact Or.inl h0
        · rintro (h0 | hall)
          · exact Or.inr h0
          · left
            rintro ⟨j, hj⟩
            exact not_le.mpr (hall j) hj
      change MeasurableSet {x : ℕ → UrnState × ℕ | urnStopIndex x M = 0}
      rw [hset]
      exact (hP 0).union (MeasurableSet.iInter fun j => hLt j)
  | succ k =>
      have hset : {x : ℕ → UrnState × ℕ | urnStopIndex x M = k + 1} =
          {x | M ≤ urnPosCount x (k + 1)} ∩
            ⋂ j : Fin (k + 1), {x | urnPosCount x j.1 < M} := by
        ext x
        change urnStopIndex x M = k + 1 ↔
          x ∈ {x : ℕ → UrnState × ℕ | M ≤ urnPosCount x (k + 1)} ∩
            ⋂ j : Fin (k + 1), {x : ℕ → UrnState × ℕ | urnPosCount x j.1 < M}
        rw [urnStopIndex_succ_iff]
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      change MeasurableSet {x : ℕ → UrnState × ℕ | urnStopIndex x M = k + 1}
      rw [hset]
      exact (hP (k + 1)).inter (MeasurableSet.iInter fun j => hLt j.1)

lemma measurable_rootStopIndex (M : ℕ) :
    Measurable fun U : List ℕ → ℕ → UrnState × ℕ => rootStopIndex U M :=
  (measurable_urnStopIndex M).comp (measurable_pi_apply ([] : List ℕ))

lemma urnStopIndex_spec {x : ℕ → UrnState × ℕ} {M : ℕ}
    (h : ∃ k : ℕ, M ≤ urnPosCount x k) :
    M ≤ urnPosCount x (urnStopIndex x M) := by
  classical
  unfold urnStopIndex
  rw [dite_true' h]
  exact Nat.find_spec h

lemma urnStopIndex_le_of {x : ℕ → UrnState × ℕ} {M k : ℕ}
    (h : M ≤ urnPosCount x k) :
    urnStopIndex x M ≤ k := by
  classical
  have hex : ∃ j : ℕ, M ≤ urnPosCount x j := ⟨k, h⟩
  unfold urnStopIndex
  rw [dite_true' hex]
  exact Nat.find_min' hex h

lemma urnStopIndex_eq_zero_of_not_exists {x : ℕ → UrnState × ℕ} {M : ℕ}
    (h : ¬ ∃ k : ℕ, M ≤ urnPosCount x k) :
    urnStopIndex x M = 0 := by
  classical
  unfold urnStopIndex
  rw [dite_false' h]

lemma rootStopIndex_congr {U V : List ℕ → ℕ → UrnState × ℕ} {M : ℕ}
    (h : U [] = V []) :
    rootStopIndex U M = rootStopIndex V M := by
  change urnStopIndex (U []) M = urnStopIndex (V []) M
  rw [h]

lemma rootStopIndex_spec {U : List ℕ → ℕ → UrnState × ℕ} {M : ℕ}
    (h : ∃ k : ℕ, M ≤ rootPosCount U k) :
    M ≤ rootPosCount U (rootStopIndex U M) :=
  urnStopIndex_spec h

lemma rootStopIndex_le_of {U : List ℕ → ℕ → UrnState × ℕ} {M k : ℕ}
    (h : M ≤ rootPosCount U k) :
    rootStopIndex U M ≤ k :=
  urnStopIndex_le_of h


/-! ### Type-truncated simulator `simBPTrunc` and its law -/

/-- Offspring list of type `i`, truncated to types `≤ K`; particles of type `> K`
produce no children. -/
@[expose] noncomputable def truncOffspringList (K : ℕ) (x : ℕ → UrnState × ℕ) (i : ℕ) : List ℕ :=
  if i ≤ K then (offspringList x i).filter (fun y => decide (y ≤ K)) else []

private lemma measurable_truncOffspringList (K i : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => truncOffspringList K x i := by
  have hfilter : Measurable fun L : List ℕ =>
      (if i ≤ K then L.filter (fun y => decide (y ≤ K)) else []) :=
    Measurable.of_discrete
  exact hfilter.comp (measurable_offspringList i)

private lemma urnTrajectory_map_truncOffspringList (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K i : ℕ) :
    (urnTrajectory ρ hρ ν).map (fun x => truncOffspringList K x i) =
      (offspringPMFTrunc ρ hρ ν K i).toMeasure := by
  classical
  by_cases hi : i ≤ K
  · have hfun : (fun x => truncOffspringList K x i) =
        (fun cs : List ℕ => cs.filter (fun y => decide (y ≤ K))) ∘
          (fun x => offspringList x i) := by
      funext x
      simp [truncOffspringList, hi]
    have hmap1 : (urnTrajectory ρ hρ ν).map (fun x => offspringList x i) =
        (offspringPMF ρ hρ ν i).toMeasure := by
      have : IsProbabilityMeasure ((urnTrajectory ρ hρ ν).map
          (fun x => offspringList x i)) := by
        constructor
        rw [Measure.map_apply (measurable_offspringList i) MeasurableSet.univ]
        unfold urnTrajectory urnTrajectoryFrom
        simp
      unfold offspringPMF
      rw [Measure.toPMF_toMeasure]
    have hfilmeas : Measurable fun cs : List ℕ => cs.filter (fun y => decide (y ≤ K)) :=
      Measurable.of_discrete
    rw [hfun, ← Measure.map_map hfilmeas (measurable_offspringList i), hmap1]
    unfold offspringPMFTrunc
    rw [ite_eq_left hi]
    exact PMF.toMeasure_map _ _ hfilmeas
  · have hfun : (fun x => truncOffspringList K x i) = fun _ => ([] : List ℕ) := by
      funext x
      simp [truncOffspringList, hi]
    rw [hfun, Measure.map_const, measure_univ, one_smul]
    unfold offspringPMFTrunc
    rw [ite_eq_right (by simp [hi]), PMF.toMeasure_pure]

/-- Truncated branching tree at depth `d`: killed types `> K` and filters offspring `> K`. -/
@[expose] noncomputable def simBPTreeTrunc (U : List ℕ → ℕ → UrnState × ℕ) (K k : ℕ) :
    ℕ → List (List ℕ × ℕ)
  | 0 => [([], k)]
  | d + 1 => (simBPTreeTrunc U K k d).flatMap fun p =>
      if p.2 ≤ K then
        ((List.range (urnColorsAtZeroTime (U p.1) p.2)).map fun m =>
          (p.1 ++ [m + 1], urnDrawCountAtZeroTime (U p.1) p.2 (m + 1))).filter
          (fun q => decide (q.2 ≤ K))
      else []

/-- Type-truncated simulated branching process `Z_d^{(K)}`. -/
@[expose] noncomputable def simBPTrunc (U : List ℕ → ℕ → UrnState × ℕ) (K k d : ℕ) : List ℕ :=
  (simBPTreeTrunc U K k d).map Prod.snd

private lemma simBPTreeTrunc_sublist (U : List ℕ → ℕ → UrnState × ℕ) (K k d : ℕ) :
    (simBPTreeTrunc U K k d).Sublist (simBPTree U k d) := by
  induction d with
  | zero => simp [simBPTreeTrunc, simBPTree]
  | succ d ih =>
      let bTrunc : List ℕ × ℕ → List (List ℕ × ℕ) := fun p =>
        if p.2 ≤ K then
          ((List.range (urnColorsAtZeroTime (U p.1) p.2)).map fun m =>
            (p.1 ++ [m + 1], urnDrawCountAtZeroTime (U p.1) p.2 (m + 1))).filter
            (fun q => decide (q.2 ≤ K))
        else []
      let bFull : List ℕ × ℕ → List (List ℕ × ℕ) := fun p =>
        (List.range (urnColorsAtZeroTime (U p.1) p.2)).map fun m =>
          (p.1 ++ [m + 1], urnDrawCountAtZeroTime (U p.1) p.2 (m + 1))
      have hleft : List.Sublist ((simBPTreeTrunc U K k d).flatMap bTrunc)
          ((simBPTreeTrunc U K k d).flatMap bFull) := by
        refine List.Sublist.flatMap_right _ fun p _ => ?_
        dsimp only [bTrunc, bFull]
        by_cases hp : p.2 ≤ K
        · rw [ite_eq_left hp]
          exact List.filter_sublist
        · rw [ite_eq_right hp]
          exact List.nil_sublist _
      have hright : List.Sublist ((simBPTreeTrunc U K k d).flatMap bFull)
          ((simBPTree U k d).flatMap bFull) :=
        ih.flatMap bFull
      have h := hleft.trans hright
      simpa [simBPTreeTrunc, simBPTree, bTrunc, bFull] using h

private lemma simBPTreeTrunc_mem_length (U : List ℕ → ℕ → UrnState × ℕ) (K k d : ℕ) :
    ∀ p ∈ simBPTreeTrunc U K k d, p.1.length = d := by
  intro p hp
  exact simBPTree_mem_length U k d p ((simBPTreeTrunc_sublist U K k d).subset hp)

private lemma simBPTreeTrunc_nodup (U : List ℕ → ℕ → UrnState × ℕ) (K k d : ℕ) :
    ((simBPTreeTrunc U K k d).map Prod.fst).Nodup :=
  (simBPTree_nodup U k d).sublist ((simBPTreeTrunc_sublist U K k d).map Prod.fst)

private lemma simBPTreeTrunc_eq_of_eq_lt (U₁ U₂ : List ℕ → ℕ → UrnState × ℕ) (K k d : ℕ)
    (heq : ∀ w : List ℕ, w.length < d → U₁ w = U₂ w) :
    simBPTreeTrunc U₁ K k d = simBPTreeTrunc U₂ K k d := by
  induction d with
  | zero => rfl
  | succ d ih =>
      have ih' := ih fun w hw => heq w (Nat.lt_succ_of_lt hw)
      simp only [simBPTreeTrunc, ih']
      refine List.flatMap_congr fun p hp => ?_
      have hlen : p.1.length = d := by
        rw [← ih'] at hp
        exact simBPTreeTrunc_mem_length U₁ K k d p hp
      have hu : U₁ p.1 = U₂ p.1 := heq p.1 (by omega)
      rw [hu]

private lemma measurableSet_simBPTreeTrunc_eq (K k d : ℕ) (L : List (List ℕ × ℕ)) :
    MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ | simBPTreeTrunc U K k d = L} := by
  induction d generalizing L with
  | zero =>
      by_cases hL : [([], k)] = L
      · subst hL
        have heq : {U : List ℕ → ℕ → UrnState × ℕ | simBPTreeTrunc U K k 0 = [([], k)]} =
            Set.univ := by
          ext U; simp [simBPTreeTrunc]
        rw [heq]; exact MeasurableSet.univ
      · have heq : {U : List ℕ → ℕ → UrnState × ℕ | simBPTreeTrunc U K k 0 = L} = ∅ := by
          ext U; simp [simBPTreeTrunc, hL]
        rw [heq]; exact MeasurableSet.empty
  | succ d ih =>
      let _ : MeasurableSpace (List (List ℕ × ℕ)) := ⊤
      let stepFn : List (List ℕ × ℕ) →
          (List ℕ → ℕ → UrnState × ℕ) → List (List ℕ × ℕ) :=
        fun L₀ U => L₀.flatMap fun p =>
          if p.2 ≤ K then
            ((List.range (urnColorsAtZeroTime (U p.1) p.2)).map fun m =>
              (p.1 ++ [m + 1], urnDrawCountAtZeroTime (U p.1) p.2 (m + 1))).filter
              (fun q => decide (q.2 ≤ K))
          else []
      have hstep_meas : ∀ L₀, Measurable (stepFn L₀) := by
        intro L₀
        induction L₀ with
        | nil =>
            change Measurable (fun _ : List ℕ → ℕ → UrnState × ℕ => ([] : List (List ℕ × ℕ)))
            exact measurable_const
        | cons p rest ih_L =>
            rcases p with ⟨w, type⟩
            have hhead0 : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
                (List.range (urnColorsAtZeroTime (U w) type)).map fun m =>
                  (w ++ [m + 1], urnDrawCountAtZeroTime (U w) type (m + 1)) := by
              refine measurable_to_countable' fun M => ?_
              have hset : {U : List ℕ → ℕ → UrnState × ℕ |
                  ((List.range (urnColorsAtZeroTime (U w) type)).map fun m =>
                    (w ++ [m + 1], urnDrawCountAtZeroTime (U w) type (m + 1))) = M} =
                  {U | urnColorsAtZeroTime (U w) type = M.length} ∩
                    ⋂ j : Fin M.length,
                      {U | (w ++ [j.1 + 1], urnDrawCountAtZeroTime (U w) type (j.1 + 1)) = M[j]} := by
                ext U
                simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
                constructor
                · intro h
                  have hlen : urnColorsAtZeroTime (U w) type = M.length := by
                    have := congrArg List.length h
                    simpa using this
                  refine ⟨hlen, fun j => ?_⟩
                  have hj : j.1 < urnColorsAtZeroTime (U w) type := by omega
                  have helem := congrArg (fun K : List (List ℕ × ℕ) => K[j.1]?) h
                  rw [List.getElem?_map, List.getElem?_range hj, Option.map_some,
                    List.getElem?_eq_getElem j.isLt] at helem
                  exact Option.some.inj helem
                · rintro ⟨hlen, hj⟩
                  refine List.ext_getElem (by simp [hlen]) fun m hm1 hm2 => ?_
                  simp only [List.getElem_map, List.getElem_range]
                  simpa using hj ⟨m, hm2⟩
              change MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ | _ = M}
              rw [hset]
              refine MeasurableSet.inter
                (((measurable_urnColorsAtZeroTime'' type).comp (measurable_pi_apply w))
                  (measurableSet_singleton M.length))
                (MeasurableSet.iInter fun j => ?_)
              by_cases hfst : w ++ [j.1 + 1] = M[j].1
              · have hdraw : {U : List ℕ → ℕ → UrnState × ℕ |
                    (w ++ [j.1 + 1], urnDrawCountAtZeroTime (U w) type (j.1 + 1)) = M[j]} =
                    {U | urnDrawCountAtZeroTime (U w) type (j.1 + 1) = M[j].2} := by
                  ext U; simp [Prod.ext_iff, hfst]
                rw [hdraw]
                exact ((measurable_urnDrawCountAtZeroTime'' (j.1 + 1) |> fun _ =>
                  measurable_urnDrawCountAtZeroTime'' type (j.1 + 1)).comp (measurable_pi_apply w))
                  (measurableSet_singleton M[j].2)
              · have hempty : {U : List ℕ → ℕ → UrnState × ℕ |
                    (w ++ [j.1 + 1], urnDrawCountAtZeroTime (U w) type (j.1 + 1)) = M[j]} = ∅ := by
                  ext U
                  simp only [Set.mem_ofPred_eq, Prod.ext_iff, Set.mem_empty_iff_false, iff_false,
                    not_and]
                  intro h
                  exact absurd h hfst
                rw [hempty]
                exact MeasurableSet.empty
            have hhead : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
                (if type ≤ K then
                  ((List.range (urnColorsAtZeroTime (U w) type)).map fun m =>
                    (w ++ [m + 1], urnDrawCountAtZeroTime (U w) type (m + 1))).filter
                    (fun q => decide (q.2 ≤ K))
                else []) := by
              have hfilt : Measurable fun l : List (List ℕ × ℕ) =>
                  if type ≤ K then l.filter (fun q => decide (q.2 ≤ K)) else [] :=
                Measurable.of_discrete
              exact hfilt.comp hhead0
            have hcomb : Measurable fun p : List (List ℕ × ℕ) × List (List ℕ × ℕ) =>
                p.1 ++ p.2 := Measurable.of_discrete
            exact hcomb.comp (hhead.prodMk ih_L)
      have hset : {U : List ℕ → ℕ → UrnState × ℕ | simBPTreeTrunc U K k (d + 1) = L} =
          ⋃ L₀ : List (List ℕ × ℕ),
            {U | simBPTreeTrunc U K k d = L₀} ∩ {U | stepFn L₀ U = L} := by
        ext U
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · intro h; exact ⟨simBPTreeTrunc U K k d, rfl, h⟩
        · rintro ⟨L₀, h1, h2⟩; simpa [simBPTreeTrunc, stepFn, h1] using h2
      rw [hset]
      exact MeasurableSet.iUnion fun L₀ =>
        (ih L₀).inter ((hstep_meas L₀) (measurableSet_singleton L))

lemma measurable_simBPTrunc (K k : ℕ) :
    Measurable fun U : List ℕ → ℕ → UrnState × ℕ => simBPTrunc U K k := by
  refine Measurable.of_eval fun d => ?_
  refine measurable_to_countable' fun ys => ?_
  have hset : {U : List ℕ → ℕ → UrnState × ℕ | simBPTrunc U K k d = ys} =
      ⋃ L ∈ {L : List (List ℕ × ℕ) | L.map Prod.snd = ys},
        {U | simBPTreeTrunc U K k d = L} := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, simBPTrunc]
    constructor
    · intro h; exact ⟨simBPTreeTrunc U K k d, h, rfl⟩
    · rintro ⟨L, hL, hU⟩; rw [hU, hL]
  change MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ | simBPTrunc U K k d = ys}
  rw [hset]
  exact MeasurableSet.biUnion (Set.to_countable _) fun L _ =>
    measurableSet_simBPTreeTrunc_eq K k d L

private lemma infinitePi_flatMap_truncOffspringList_aux (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ) :
    ∀ (n : ℕ) {ι : Type} [DecidableEq ι]
      (L : List (ι × ℕ)), L.length = n → (L.map Prod.fst).Nodup → ∀ (ys : List ℕ),
      (Measure.infinitePi fun _ : ι => urnTrajectory ρ hρ ν)
          {U : ι → ℕ → UrnState × ℕ |
            (L.flatMap fun ⟨w, type⟩ => truncOffspringList K (U w) type) = ys} =
        bpStepPMFTrunc ρ hρ ν K (L.map Prod.snd) ys := by
  intro n
  induction n with
  | zero =>
    intro ι _ L hlen _ ys
    obtain rfl : L = [] := List.length_eq_zero_iff.mp hlen
    simp only [List.flatMap_nil, List.map_nil, bpStepPMFTrunc, PMF.pure_apply]
    by_cases hys : [] = ys
    · subst hys; simp
    · have hempty : {U : ι → ℕ → UrnState × ℕ | ([] : List ℕ) = ys} = ∅ := by
        ext _; simp [hys]
      rw [hempty, measure_empty]
      simp [Ne.symm hys]
  | succ n ih =>
    intro ι _ L hlen hnodup ys
    rcases L with _ | ⟨⟨w₀, t₀⟩, rest⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hw₀_not_mem, hnodup_rest⟩
      let φ : (ι → ℕ → UrnState × ℕ) →
          ((ℕ → UrnState × ℕ) × ({w : ι // w ≠ w₀} → ℕ → UrnState × ℕ)) :=
        fun U => (U w₀, fun w => U w.1)
      have hφ_meas : Measurable φ :=
        (measurable_pi_apply w₀).prodMk (Measurable.of_eval fun w => measurable_pi_apply w.1)
      have hsplit := infinitePi_splitAt (urnTrajectory ρ hρ ν) w₀
      let rest' : List ({w : ι // w ≠ w₀} × ℕ) :=
        rest.attach.map fun ⟨q, hq⟩ =>
          (⟨q.1, fun heq => hw₀_not_mem (heq ▸ List.mem_map_of_mem hq)⟩, q.2)
      have hlen_rest' : rest'.length = n := by simp [rest', hlen]
      have hnodup_rest' : (rest'.map Prod.fst).Nodup := by
        have hmap : (rest'.map Prod.fst).map Subtype.val = rest.map Prod.fst := by
          simp [rest', List.map_map, Function.comp_def, List.attach_map_val]
        exact List.Nodup.of_map Subtype.val (hmap ▸ hnodup_rest)
      have hsnd_rest' : rest'.map Prod.snd = rest.map Prod.snd := by
        have h_snd : ∀ (R : List (ι × ℕ)) (hR : ∀ q ∈ R, q.1 ≠ w₀),
            (R.attach.map fun ⟨q, hq⟩ =>
              ((⟨q.1, hR q hq⟩ : {w : ι // w ≠ w₀}), q.2)).map Prod.snd = R.map Prod.snd := by
          intro R hR
          induction R with
          | nil => rfl
          | cons q R' ih_R =>
            simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
            congr 1
            have h := ih_R fun r hr => hR r (List.mem_cons_of_mem _ hr)
            simpa [List.map_map, Function.comp_def] using h
        exact h_snd rest fun q hq heq => hw₀_not_mem (heq ▸ List.mem_map_of_mem hq)
      let S_prod : Set ((ℕ → UrnState × ℕ) × ({w : ι // w ≠ w₀} → ℕ → UrnState × ℕ)) :=
        {q | truncOffspringList K q.1 t₀ ++
          (rest'.flatMap fun ⟨w, type⟩ => truncOffspringList K (q.2 w) type) = ys}
      have hpre : φ ⁻¹' S_prod =
          {U : ι → ℕ → UrnState × ℕ |
            (((w₀, t₀) :: rest).flatMap fun ⟨w, type⟩ => truncOffspringList K (U w) type) = ys} := by
        ext U
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_prod, φ, List.flatMap_cons,
          rest', List.flatMap_map]
        have h_att : ∀ R : List (ι × ℕ),
            R.attach.flatMap (fun a => truncOffspringList K (U a.1.1) a.1.2) =
            R.flatMap (fun x => truncOffspringList K (U x.1) x.2) := by
          intro R
          induction R with
          | nil => rfl
          | cons q R' ih_R =>
            simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
            simpa [Function.comp_def] using ih_R
        rw [h_att rest]
      have hS_meas : MeasurableSet S_prod := by
        have hm1 : Measurable fun q : (ℕ → UrnState × ℕ) × ({w : ι // w ≠ w₀} → ℕ → UrnState × ℕ) =>
            truncOffspringList K q.1 t₀ :=
          (measurable_truncOffspringList K t₀).comp measurable_fst
        have hm2 : ∀ R : List ({w : ι // w ≠ w₀} × ℕ),
            Measurable fun q : (ℕ → UrnState × ℕ) × ({w : ι // w ≠ w₀} → ℕ → UrnState × ℕ) =>
              R.flatMap fun ⟨w, type⟩ => truncOffspringList K (q.2 w) type := by
          intro R
          induction R with
          | nil => exact measurable_const
          | cons q R' ih_R =>
            simp only [List.flatMap_cons]
            have hq : Measurable fun x : (ℕ → UrnState × ℕ) × ({w : ι // w ≠ w₀} → ℕ → UrnState × ℕ) =>
                truncOffspringList K (x.2 q.1) q.2 :=
              (measurable_truncOffspringList K q.2).comp ((measurable_pi_apply q.1).comp measurable_snd)
            exact (Measurable.of_discrete (f := fun p : List ℕ × List ℕ => p.1 ++ p.2)).comp
              (hq.prodMk ih_R)
        exact (Measurable.of_discrete (f := fun p : List ℕ × List ℕ => p.1 ++ p.2)).comp
          (hm1.prodMk (hm2 rest')) (measurableSet_singleton ys)
      rw [← hpre, ← Measure.map_apply hφ_meas hS_meas, hsplit, Measure.prod_apply hS_meas]
      have hinner : ∀ x : ℕ → UrnState × ℕ,
          (Measure.infinitePi fun _ : {w : ι // w ≠ w₀} => urnTrajectory ρ hρ ν)
            (Prod.mk x ⁻¹' S_prod) =
            ((bpStepPMFTrunc ρ hρ ν K (rest.map Prod.snd)).map fun rs => truncOffspringList K x t₀ ++ rs) ys := by
        intro x
        have hset : Prod.mk x ⁻¹' S_prod =
            ⋃ rs ∈ {rs : List ℕ | truncOffspringList K x t₀ ++ rs = ys},
              {U' : {w : ι // w ≠ w₀} → ℕ → UrnState × ℕ |
                (rest'.flatMap fun ⟨w, type⟩ => truncOffspringList K (U' w) type) = rs} := by
          ext U'
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_prod, Set.mem_iUnion, exists_prop]
          exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨rs, hrs, hU'⟩ => by rw [hU', hrs]⟩
        rw [hset, measure_biUnion (Set.to_countable _) _ _]
        · simp_rw [ih rest' hlen_rest' hnodup_rest', hsnd_rest']
          rw [tsum_subtype {rs : List ℕ | truncOffspringList K x t₀ ++ rs = ys}
            (fun rs => bpStepPMFTrunc ρ hρ ν K (rest.map Prod.snd) rs), PMF.map_apply]
          refine tsum_congr fun rs => ?_
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          by_cases h1 : truncOffspringList K x t₀ ++ rs = ys
          · simp [h1]
          · simp [h1, eq_comm (a := ys)]
        · intro r1 _ r2 _ hne
          dsimp only [Function.onFun]
          rw [Set.disjoint_left]
          intro U' h1 h2
          exact hne (h1.symm.trans h2)
        · intro rs _
          have hm_rest' : ∀ R : List ({w : ι // w ≠ w₀} × ℕ),
              Measurable fun U' : {w : ι // w ≠ w₀} → ℕ → UrnState × ℕ =>
                R.flatMap fun ⟨w, type⟩ => truncOffspringList K (U' w) type := by
            intro R
            induction R with
            | nil => exact measurable_const
            | cons q R' ih_R =>
              simp only [List.flatMap_cons]
              exact (Measurable.of_discrete (f := fun p : List ℕ × List ℕ => p.1 ++ p.2)).comp
                (((measurable_truncOffspringList K q.2).comp (measurable_pi_apply q.1)).prodMk ih_R)
          exact (hm_rest' rest') (measurableSet_singleton rs)
      simp_rw [hinner]
      have hmap_off : (urnTrajectory ρ hρ ν).map (fun x => truncOffspringList K x t₀) =
          (offspringPMFTrunc ρ hρ ν K t₀).toMeasure :=
        urnTrajectory_map_truncOffspringList ρ hρ ν K t₀
      have hm_f : Measurable fun cs : List ℕ =>
          ((bpStepPMFTrunc ρ hρ ν K (rest.map Prod.snd)).map fun rs => cs ++ rs) ys :=
        Measurable.of_discrete
      have hlint : ∫⁻ x, ((bpStepPMFTrunc ρ hρ ν K (rest.map Prod.snd)).map
            (fun rs => truncOffspringList K x t₀ ++ rs)) ys ∂(urnTrajectory ρ hρ ν) =
          ∫⁻ cs, ((bpStepPMFTrunc ρ hρ ν K (rest.map Prod.snd)).map (fun rs => cs ++ rs)) ys
            ∂((urnTrajectory ρ hρ ν).map (fun x => truncOffspringList K x t₀)) :=
        (lintegral_map hm_f (measurable_truncOffspringList K t₀)).symm
      rw [hlint, hmap_off, lintegral_countable']
      simp only [List.map_cons, bpStepPMFTrunc, PMF.bind_apply]
      refine tsum_congr fun cs => ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton cs), mul_comm]

private lemma infinitePi_flatMap_truncOffspringList {ι : Type} [DecidableEq ι]
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (L : List (ι × ℕ)) (hnodup : (L.map Prod.fst).Nodup) (ys : List ℕ) :
    (Measure.infinitePi fun _ : ι => urnTrajectory ρ hρ ν)
        {U : ι → ℕ → UrnState × ℕ |
          (L.flatMap fun ⟨w, type⟩ => truncOffspringList K (U w) type) = ys} =
      bpStepPMFTrunc ρ hρ ν K (L.map Prod.snd) ys :=
  infinitePi_flatMap_truncOffspringList_aux ρ hρ ν K L.length L rfl hnodup ys

set_option maxHeartbeats 1000000 in
/-- The simulated branching process `simBPTrunc U K k` has the exact law
`bpTrajectoryTrunc ρ hρ ν K k`. -/
theorem simBPTrunc_law (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K k : ℕ) :
    (urnArrayMeasure ρ hρ ν).map (fun U => simBPTrunc U K k) = bpTrajectoryTrunc ρ hρ ν K k := by
  unfold bpTrajectoryTrunc trajFrom
  refine eq_trajMeasure_of_map_frestrictLe [k] (mcFamily (bpStepPMFTrunc ρ hρ ν K)) fun D => ?_
  induction D with
  | zero =>
    have hL : ((urnArrayMeasure ρ hρ ν).map (fun U => simBPTrunc U K k)).map (Preorder.frestrictLe 0) =
        Measure.dirac (fun _ : Finset.Iic 0 => [k]) := by
      rw [Measure.map_map (Preorder.measurable_frestrictLe 0) (measurable_simBPTrunc K k)]
      have hconst : (Preorder.frestrictLe 0 ∘ fun U : List ℕ → ℕ → UrnState × ℕ => simBPTrunc U K k) =
          fun _ => (fun _ : Finset.Iic 0 => [k]) := by
        ext U i
        rcases i with ⟨i, hi⟩
        have hi0 : i = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hi)
        subst hi0
        simp [simBPTrunc, simBPTreeTrunc]
      rw [hconst, Measure.map_const, measure_univ, one_smul]
    have hR : (Kernel.trajMeasure (X := fun _ => List ℕ) (Measure.dirac [k])
          (mcFamily (bpStepPMFTrunc ρ hρ ν K))).map (Preorder.frestrictLe 0) =
        Measure.dirac (fun _ : Finset.Iic 0 => [k]) := by
      rw [Kernel.trajMeasure, Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable,
        Measure.dirac_bind (Kernel.measurable _), Kernel.traj_map_frestrictLe_apply,
        Kernel.partialTraj_self, Kernel.id_apply]
      rfl
    rw [hL, hR]
  | succ D ih =>
    let combine : (Π _ : Finset.Iic D, List ℕ) × List ℕ → Π _ : Finset.Iic (D + 1), List ℕ :=
      fun p i => if h : i.1 ≤ D then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2
    have hcomb_meas : Measurable combine :=
      Measurable.of_eval fun i => by
        by_cases h : i.1 ≤ D
        · simp only [combine, dite_true' h]
          exact (measurable_pi_apply (⟨i.1, Finset.mem_Iic.mpr h⟩ : Finset.Iic D)).comp measurable_fst
        · simp only [combine, dite_false' h]
          exact measurable_snd
    have hfrestrict : ∀ Z : ℕ → List ℕ,
        combine (Preorder.frestrictLe D Z, Z (D + 1)) = Preorder.frestrictLe (D + 1) Z := by
      intro Z; funext ⟨i, hi⟩
      rw [Finset.mem_Iic] at hi
      by_cases h : i ≤ D
      · simp [combine, h]
      · have hiD : i = D + 1 := by omega
        subst hiD; simp [combine, h]
    have hR : (Kernel.trajMeasure (X := fun _ => List ℕ) (Measure.dirac [k])
          (mcFamily (bpStepPMFTrunc ρ hρ ν K))).map (Preorder.frestrictLe (D + 1)) =
        (((Kernel.trajMeasure (X := fun _ => List ℕ) (Measure.dirac [k])
          (mcFamily (bpStepPMFTrunc ρ hρ ν K))).map (Preorder.frestrictLe D)) ⊗ₘ
            mcFamily (bpStepPMFTrunc ρ hρ ν K) D).map combine := by
      rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        Measure.map_map hcomb_meas ((Preorder.measurable_frestrictLe D).prodMk (measurable_pi_apply (D + 1)))]
      congr 1; funext Z; exact (hfrestrict Z).symm
    let pairFn : (List ℕ → ℕ → UrnState × ℕ) → (Π _ : Finset.Iic D, List ℕ) × List ℕ :=
      fun U => (Preorder.frestrictLe D (simBPTrunc U K k), simBPTrunc U K k (D + 1))
    have hm_pair : Measurable pairFn :=
      ((Preorder.measurable_frestrictLe D).comp (measurable_simBPTrunc K k)).prodMk
        ((measurable_pi_apply (D + 1)).comp (measurable_simBPTrunc K k))
    have hL : ((urnArrayMeasure ρ hρ ν).map (fun U => simBPTrunc U K k)).map (Preorder.frestrictLe (D + 1)) =
        ((urnArrayMeasure ρ hρ ν).map pairFn).map combine := by
      rw [Measure.map_map (Preorder.measurable_frestrictLe (D + 1)) (measurable_simBPTrunc K k),
        Measure.map_map hcomb_meas hm_pair]
      congr 1; funext U; exact (hfrestrict (simBPTrunc U K k)).symm
    have hpair : (urnArrayMeasure ρ hρ ν).map pairFn =
        (((urnArrayMeasure ρ hρ ν).map (fun U => simBPTrunc U K k)).map (Preorder.frestrictLe D)) ⊗ₘ
          mcFamily (bpStepPMFTrunc ρ hρ ν K) D := by
      refine Measure.ext_of_singleton fun ⟨f, ys⟩ => ?_
      rw [Measure.map_apply hm_pair (measurableSet_singleton (f, ys))]
      have hcomp_apply :
          ((((urnArrayMeasure ρ hρ ν).map (fun U => simBPTrunc U K k)).map (Preorder.frestrictLe D)) ⊗ₘ
            mcFamily (bpStepPMFTrunc ρ hρ ν K) D) {(f, ys)} =
          (urnArrayMeasure ρ hρ ν) {U | Preorder.frestrictLe D (simBPTrunc U K k) = f} *
            bpStepPMFTrunc ρ hρ ν K (f ⟨D, Finset.mem_Iic.mpr le_rfl⟩) ys := by
        rw [Measure.compProd_apply (measurableSet_singleton (f, ys))]
        have hsing : ∀ x : Π _ : Finset.Iic D, List ℕ,
            mcFamily (bpStepPMFTrunc ρ hρ ν K) D x (Prod.mk x ⁻¹' {(f, ys)}) =
              Set.indicator {f} (fun _ => bpStepPMFTrunc ρ hρ ν K (f ⟨D, Finset.mem_Iic.mpr le_rfl⟩) ys) x := by
          intro x
          by_cases hx : x = f
          · subst hx
            have hpre : Prod.mk x ⁻¹' ({(x, ys)} : Set _) = {ys} := by ext y; simp
            rw [hpre, Set.indicator_of_mem rfl, mcFamily, Kernel.comap_apply, mcKernel]
            change (bpStepPMFTrunc ρ hρ ν K (x ⟨D, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure {ys} = _
            rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ys)]
          · have hpre : Prod.mk x ⁻¹' ({(f, ys)} : Set _) = ∅ := by ext y; simp [hx]
            rw [hpre, Set.indicator_of_notMem hx, measure_empty]
        simp_rw [hsing]
        rw [lintegral_indicator (measurableSet_singleton f), lintegral_singleton,
          Measure.map_map (Preorder.measurable_frestrictLe D) (measurable_simBPTrunc K k),
          Measure.map_apply ((Preorder.measurable_frestrictLe D).comp (measurable_simBPTrunc K k))
            (measurableSet_singleton f), mul_comm]
        rfl
      rw [hcomp_apply]
      let φ : (List ℕ → ℕ → UrnState × ℕ) →
          (({w : List ℕ // w.length < D} → ℕ → UrnState × ℕ) ×
           ({w : List ℕ // ¬ w.length < D} → ℕ → UrnState × ℕ)) :=
        fun U => (fun w => U w.1, fun w => U w.1)
      let ψ : ({w : List ℕ // w.length < D} → ℕ → UrnState × ℕ) ×
          ({w : List ℕ // ¬ w.length < D} → ℕ → UrnState × ℕ) →
          (List ℕ → ℕ → UrnState × ℕ) :=
        fun p w => if h : w.length < D then p.1 ⟨w, h⟩ else p.2 ⟨w, h⟩
      have hψφ : ∀ U, ψ (φ U) = U := fun U => by
        funext w; by_cases h : w.length < D <;> simp [ψ, φ, h]
      have hm_φ : Measurable φ :=
        (Measurable.of_eval fun w => measurable_pi_apply w.1).prodMk
          (Measurable.of_eval fun w => measurable_pi_apply w.1)
      have hm_ψ : Measurable ψ :=
        Measurable.of_eval fun w => by
          by_cases h : w.length < D
          · simp only [ψ, dite_true' h]
            exact (measurable_pi_apply (⟨w, h⟩ : {w : List ℕ // w.length < D})).comp measurable_fst
          · simp only [ψ, dite_false' h]
            exact (measurable_pi_apply (⟨w, h⟩ : {w : List ℕ // ¬ w.length < D})).comp measurable_snd
      let dummy : ℕ → UrnState × ℕ := fun _ => (initialUrn, 0)
      let U_of_lt : ({w : List ℕ // w.length < D} → ℕ → UrnState × ℕ) →
          (List ℕ → ℕ → UrnState × ℕ) :=
        fun u_lt => ψ (u_lt, fun _ => dummy)
      have hm_U_of_lt : Measurable U_of_lt :=
        hm_ψ.comp (measurable_id.prodMk measurable_const)
      have hsimBP_lt : ∀ p d, d ≤ D → simBPTreeTrunc (ψ p) K k d = simBPTreeTrunc (U_of_lt p.1) K k d := by
        intro p d hd
        refine simBPTreeTrunc_eq_of_eq_lt _ _ K k d fun w hw => ?_
        have hwD : w.length < D := lt_of_lt_of_le hw hd
        simp [U_of_lt, ψ, dite_true' hwD]
      let A_lt : Set ({w : List ℕ // w.length < D} → ℕ → UrnState × ℕ) :=
        {u_lt | Preorder.frestrictLe D (simBPTrunc (U_of_lt u_lt) K k) = f}
      have hm_A_lt : MeasurableSet A_lt :=
        ((Preorder.measurable_frestrictLe D).comp ((measurable_simBPTrunc K k).comp hm_U_of_lt))
          (measurableSet_singleton f)
      have hpre_f : {U : List ℕ → ℕ → UrnState × ℕ | Preorder.frestrictLe D (simBPTrunc U K k) = f} =
          φ ⁻¹' (A_lt ×ˢ Set.univ) := by
        ext U
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq, A_lt]
        have heq : Preorder.frestrictLe D (simBPTrunc U K k) =
            Preorder.frestrictLe D (simBPTrunc (U_of_lt (φ U).1) K k) := by
          funext ⟨d, hd⟩
          rw [Finset.mem_Iic] at hd
          simp only [Preorder.frestrictLe_apply, simBPTrunc]
          conv_lhs => rw [← hψφ U, hsimBP_lt (φ U) d hd]
        rw [heq]
      have hA_lt_eq : (urnArrayMeasure ρ hρ ν) {U | Preorder.frestrictLe D (simBPTrunc U K k) = f} =
          (Measure.infinitePi fun _ : {w : List ℕ // w.length < D} => urnTrajectory ρ hρ ν) A_lt := by
        rw [hpre_f, ← Measure.map_apply hm_φ (hm_A_lt.prod MeasurableSet.univ)]
        unfold urnArrayMeasure
        rw [infinitePi_split (urnTrajectory ρ hρ ν) (fun w : List ℕ => w.length < D),
          Measure.prod_prod, measure_univ, mul_one]
      let S_split : Set (({w : List ℕ // w.length < D} → ℕ → UrnState × ℕ) ×
          ({w : List ℕ // ¬ w.length < D} → ℕ → UrnState × ℕ)) :=
        ψ ⁻¹' (pairFn ⁻¹' {(f, ys)})
      have hS_split_meas : MeasurableSet S_split :=
        hm_ψ (hm_pair (measurableSet_singleton (f, ys)))
      have hpre_pair : pairFn ⁻¹' {(f, ys)} = φ ⁻¹' S_split := by
        ext U; simp [S_split, hψφ]
      rw [hpre_pair, ← Measure.map_apply hm_φ hS_split_meas, hA_lt_eq]
      unfold urnArrayMeasure
      rw [infinitePi_split (urnTrajectory ρ hρ ν) (fun w : List ℕ => w.length < D),
        Measure.prod_apply hS_split_meas]
      have hsec : ∀ u_lt : {w : List ℕ // w.length < D} → ℕ → UrnState × ℕ,
          (Measure.infinitePi fun _ : {w : List ℕ // ¬ w.length < D} => urnTrajectory ρ hρ ν)
            (Prod.mk u_lt ⁻¹' S_split) =
          A_lt.indicator (fun _ => bpStepPMFTrunc ρ hρ ν K (f ⟨D, Finset.mem_Iic.mpr le_rfl⟩) ys) u_lt := by
        intro u_lt
        by_cases hu : u_lt ∈ A_lt
        · rw [Set.indicator_of_mem hu]
          let L := simBPTreeTrunc (U_of_lt u_lt) K k D
          have hL_snd : L.map Prod.snd = f ⟨D, Finset.mem_Iic.mpr le_rfl⟩ := by
            have := congrArg (fun g : Π _ : Finset.Iic D, List ℕ =>
              g ⟨D, Finset.mem_Iic.mpr le_rfl⟩) hu
            simpa [A_lt, simBPTrunc, L] using this
          have hL_nodup : (L.map Prod.fst).Nodup := simBPTreeTrunc_nodup (U_of_lt u_lt) K k D
          have hL_len : ∀ q ∈ L, ¬ q.1.length < D := fun q hq => by
            have := simBPTreeTrunc_mem_length (U_of_lt u_lt) K k D q hq
            omega
          let L' : List ({w : List ℕ // ¬ w.length < D} × ℕ) :=
            L.attach.map fun ⟨q, hq⟩ => (⟨q.1, hL_len q hq⟩, q.2)
          have hL'_nodup : (L'.map Prod.fst).Nodup := by
            have hmap : (L'.map Prod.fst).map Subtype.val = L.map Prod.fst := by
              have h_fst : ∀ (R : List (List ℕ × ℕ)) (hR : ∀ q ∈ R, ¬ q.1.length < D),
                  ((R.attach.map fun ⟨q, hq⟩ =>
                    ((⟨q.1, hR q hq⟩ : {w : List ℕ // ¬ w.length < D}), q.2)).map Prod.fst).map
                    Subtype.val = R.map Prod.fst := by
                intro R hR
                induction R with
                | nil => rfl
                | cons q R' ih_R =>
                  simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
                  congr 1
                  have h := ih_R fun r hr => hR r (List.mem_cons_of_mem _ hr)
                  simpa [List.map_map, Function.comp_def] using h
              exact h_fst L hL_len
            exact List.Nodup.of_map Subtype.val (hmap ▸ hL_nodup)
          have hL'_snd : L'.map Prod.snd = L.map Prod.snd := by
            have h_snd : ∀ (R : List (List ℕ × ℕ)) (hR : ∀ q ∈ R, ¬ q.1.length < D),
                (R.attach.map fun ⟨q, hq⟩ =>
                  ((⟨q.1, hR q hq⟩ : {w : List ℕ // ¬ w.length < D}), q.2)).map Prod.snd =
                  R.map Prod.snd := by
              intro R hR
              induction R with
              | nil => rfl
              | cons q R' ih_R =>
                simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
                congr 1
                have h := ih_R fun r hr => hR r (List.mem_cons_of_mem _ hr)
                simpa [List.map_map, Function.comp_def] using h
            exact h_snd L hL_len
          have hpre_sec : Prod.mk u_lt ⁻¹' S_split =
              {u_ge : {w : List ℕ // ¬ w.length < D} → ℕ → UrnState × ℕ |
                (L'.flatMap fun p => truncOffspringList K (u_ge p.1) p.2) = ys} := by
            ext u_ge
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, S_split,
              Set.mem_ofPred_eq]
            have hf_eq : Preorder.frestrictLe D (simBPTrunc (ψ (u_lt, u_ge)) K k) = f := by
              funext ⟨d, hd⟩
              rw [Finset.mem_Iic] at hd
              simp only [Preorder.frestrictLe_apply, simBPTrunc]
              rw [hsimBP_lt (u_lt, u_ge) d hd]
              exact congrArg (fun g : Π _ : Finset.Iic D, List ℕ => g ⟨d, Finset.mem_Iic.mpr hd⟩) hu
            have hbranch : ∀ (x : ℕ → UrnState × ℕ) (p : List ℕ × ℕ),
                List.map Prod.snd
                  (if p.2 ≤ K then
                    ((List.range (urnColorsAtZeroTime (x) p.2)).map fun m =>
                      (p.1 ++ [m + 1], urnDrawCountAtZeroTime (x) p.2 (m + 1))).filter
                      (fun q => decide (q.2 ≤ K))
                  else []) = truncOffspringList K x p.2 := by
              intro x p
              by_cases hpK : p.2 ≤ K
              · unfold truncOffspringList offspringList
                rw [ite_eq_left hpK, ite_eq_left hpK]
                rw [List.filter_map]
                conv_rhs => rw [List.filter_map]
                simp only [List.map_map, Function.comp_def]
              · rw [ite_eq_right hpK]
                unfold truncOffspringList
                rw [ite_eq_right hpK]
                rfl
            have hnext_eq : simBPTrunc (ψ (u_lt, u_ge)) K k (D + 1) =
                L'.flatMap fun p => truncOffspringList K (u_ge p.1) p.2 := by
              have hstep : simBPTrunc (ψ (u_lt, u_ge)) K k (D + 1) =
                  (simBPTreeTrunc (ψ (u_lt, u_ge)) K k D).flatMap fun p =>
                    truncOffspringList K (ψ (u_lt, u_ge) p.1) p.2 := by
                unfold simBPTrunc
                rw [simBPTreeTrunc]
                simp only [List.map_flatMap]
                refine List.flatMap_congr fun p hp => ?_
                exact hbranch (ψ (u_lt, u_ge) p.1) p
              rw [hstep, hsimBP_lt (u_lt, u_ge) D le_rfl]
              have hatt : ∀ (R : List (List ℕ × ℕ)) (hR : ∀ q ∈ R, ¬ q.1.length < D),
                  R.flatMap (fun p => truncOffspringList K (ψ (u_lt, u_ge) p.1) p.2) =
                  (R.attach.map fun ⟨q, hq⟩ =>
                    ((⟨q.1, hR q hq⟩ : {w : List ℕ // ¬ w.length < D}), q.2)).flatMap
                    (fun p => truncOffspringList K (u_ge p.1) p.2) := by
                intro R hR
                induction R with
                | nil => rfl
                | cons q R' ih_R =>
                  simp only [List.flatMap_cons, List.attach_cons, List.map_cons]
                  rw [ih_R fun r hr => hR r (List.mem_cons_of_mem _ hr)]
                  simp only [List.map_map, Function.comp_def]
                  congr 1
                  have hq_ge : ¬ q.1.length < D := hR q List.mem_cons_self
                  have hψq : ψ (u_lt, u_ge) q.1 = u_ge ⟨q.1, hq_ge⟩ := by
                    funext m
                    simp [ψ, dite_false' hq_ge]
                  rw [hψq]
              exact hatt L hL_len
            simp only [pairFn, hf_eq, true_and]
            rw [hnext_eq]
          rw [hpre_sec, infinitePi_flatMap_truncOffspringList ρ hρ ν K L' hL'_nodup ys, hL'_snd, hL_snd]
        · rw [Set.indicator_of_notMem hu]
          have hempty : Prod.mk u_lt ⁻¹' S_split = ∅ := by
            ext u_ge
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, S_split,
              Set.mem_empty_iff_false, iff_false, not_and]
            intro hf_eq _
            apply hu
            change Preorder.frestrictLe D (simBPTrunc (U_of_lt u_lt) K k) = f
            rw [← hf_eq]
            funext ⟨d, hd⟩
            rw [Finset.mem_Iic] at hd
            simp only [Preorder.frestrictLe_apply, simBPTrunc]
            exact congrArg (List.map Prod.snd) (hsimBP_lt (u_lt, u_ge) d hd).symm
          rw [hempty, measure_empty]
      simp_rw [hsec]
      rw [lintegral_indicator hm_A_lt, lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, mul_comm]
    rw [hL, hpair, ih, ← hR]



private lemma prefix_append_singleton_iff {w x : List ℕ} {c : ℕ} :
    w <+: x ++ [c] ↔ w <+: x ∨ w = x ++ [c] := by
  constructor
  · intro h
    have hlen : w.length ≤ x.length + 1 := by
      simpa using h.length_le
    by_cases hle : w.length ≤ x.length
    · left
      rw [List.prefix_iff_eq_take] at h ⊢
      rwa [List.take_append_of_le_length hle] at h
    · right
      have heq : w.length = x.length + 1 := by omega
      rw [List.prefix_iff_eq_take] at h
      rw [h]
      have htake : List.take (x.length + 1) (x ++ [c]) = x ++ [c] := by
        apply List.take_of_length_le
        simp
      simp [heq]
  · rintro (h | rfl)
    · exact h.trans (List.prefix_append x [c])
    · exact List.prefix_refl _

private lemma prefix_dropLast_of_prefix_ne {w x : List ℕ} (h : w <+: x) (hne : x ≠ w) :
    w <+: x.dropLast := by
  rcases h with ⟨t, rfl⟩
  have ht : t ≠ [] := by
    intro ht0
    subst ht0
    apply hne
    simp
  have hdrop : (w ++ t).dropLast = w ++ t.dropLast := by
    rw [List.dropLast_append_of_ne_nil ht]
  rw [hdrop]
  exact List.prefix_append w t.dropLast

private lemma prefix_dropLast_iff {w x : List ℕ} (hw : w ≠ []) :
    w <+: x.dropLast ↔ w <+: x ∧ x ≠ w := by
  constructor
  · intro h
    exact ⟨h.trans (List.dropLast_prefix x), by
      intro hxw
      rw [hxw] at h
      have hlen := h.length_le
      have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
      simp only [List.length_dropLast] at hlen
      omega⟩
  · rintro ⟨h, hne⟩
    exact prefix_dropLast_of_prefix_ne h hne

private lemma simEntries_eq_simReturns_add_indicator {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {w : List ℕ} (hw : w ≠ []) :
    ∀ n : ℕ,
      simEntries U w n = simReturns U w n +
        if w <+: (simTrace U n).addr (simTrace U n).tbrw.2.2.val then 1 else 0 := by
  intro n
  induction n with
  | zero =>
      have haddr0 : (simTrace U 0).addr (simTrace U 0).tbrw.2.2.val = [] := rfl
      rw [haddr0]
      have hnot : ¬ w <+: ([] : List ℕ) := by
        intro hpre
        exact hw (List.prefix_nil.mp hpre)
      simp [simEntries, simReturns, hnot]
  | succ n ih =>
      obtain ⟨hinj, hpar, hroot, hchlen, hchspec, haddr_bd, hvis, hret⟩ := simTrace_invariants hU n
      set st := simTrace U n
      set v := st.tbrw.2.2
      set w_n := st.addr v.val
      set c := st.visits w_n + 1
      set draw := (U w_n c).2
      set st' := simTrace U (n + 1)
      set w' := st'.addr st'.tbrw.2.2.val
      have hdraw_lt : draw < (U w_n c).1.colors := (hU w_n).2.1 (st.visits w_n) |>.2
      have hw'_cases :
          (draw = 0 ∧ w' = w_n.dropLast) ∨
          (draw ≠ 0 ∧ w' = w_n ++ [draw]) := simTrace_step_addr hU n
      have hret_step : simReturns U w (n + 1) =
          simReturns U w n + if w_n = w ∧ draw = 0 then 1 else 0 := by
        unfold simReturns at hret ⊢
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hcond : w_n = w ∧ draw = 0
        · have hmem : n ∉ (Finset.range n).filter fun m =>
              (simTrace U m).addr (simTrace U m).tbrw.2.2.val = w ∧
                (U w ((simTrace U m).visits w + 1)).2 = 0 := by simp
          have hc1 : (simTrace U n).addr (simTrace U n).tbrw.2.2.val = w := hcond.1
          have hc2 : (U w ((simTrace U n).visits w + 1)).2 = 0 := by
            have h2 : (U (st.addr v.val) (st.visits (st.addr v.val) + 1)).2 = 0 := hcond.2
            rwa [show st.addr v.val = w from hc1] at h2
          rw [ite_true' (⟨hc1, hc2⟩ : (simTrace U n).addr (simTrace U n).tbrw.2.2.val = w ∧
              (U w ((simTrace U n).visits w + 1)).2 = 0),
            Finset.card_insert_of_notMem hmem, ite_true' hcond, add_comm]
        · have hcond' : ¬ ((simTrace U n).addr (simTrace U n).tbrw.2.2.val = w ∧
              (U w ((simTrace U n).visits w + 1)).2 = 0) := by
            rintro ⟨hc1, hc2⟩
            apply hcond
            refine ⟨hc1, ?_⟩
            have h2 : (U (st.addr v.val) (st.visits (st.addr v.val) + 1)).2 = 0 := by
              rwa [show st.addr v.val = w from hc1]
            exact h2
          rw [ite_false' hcond', ite_false' hcond, add_zero]
      have hent_step : simEntries U w (n + 1) =
          simEntries U w n + if w_n = w.dropLast ∧ w' = w then 1 else 0 := by
        unfold simEntries
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hcond : w_n = w.dropLast ∧ w' = w
        · have hmem : n ∉ (Finset.range n).filter fun m =>
              (simTrace U m).addr (simTrace U m).tbrw.2.2.val = w.dropLast ∧
                (simTrace U (m + 1)).addr (simTrace U (m + 1)).tbrw.2.2.val = w := by simp
          have hcond' : (simTrace U n).addr (simTrace U n).tbrw.2.2.val = w.dropLast ∧
              (simTrace U (n + 1)).addr (simTrace U (n + 1)).tbrw.2.2.val = w := hcond
          rw [ite_true' hcond', Finset.card_insert_of_notMem hmem, ite_true' hcond, add_comm]
        · have hcond' : ¬ ((simTrace U n).addr (simTrace U n).tbrw.2.2.val = w.dropLast ∧
              (simTrace U (n + 1)).addr (simTrace U (n + 1)).tbrw.2.2.val = w) := hcond
          rw [ite_false' hcond', ite_false' hcond, add_zero]
      rw [hent_step, hret_step, ih]
      have hmain : (if w <+: w_n then (1 : ℕ) else 0) +
            (if w_n = w.dropLast ∧ w' = w then 1 else 0) =
          (if w_n = w ∧ draw = 0 then 1 else 0) +
            (if w <+: w' then 1 else 0) := by
        rcases hw'_cases with ⟨hd0, hw'_eq⟩ | ⟨hdne0, hw'_eq⟩
        · -- draw = 0, w' = w_n.dropLast
          rw [hd0]
          rw [hw'_eq]
          have hret_if : (if w_n = w ∧ (0 : ℕ) = 0 then (1 : ℕ) else 0) =
              if w_n = w then 1 else 0 := by simp
          have hent_if : (if w_n = w.dropLast ∧ w_n.dropLast = w then (1 : ℕ) else 0) = 0 := by
            have hnot : ¬ (w_n = w.dropLast ∧ w_n.dropLast = w) := by
              rintro ⟨h1, h2⟩
              have hl1 := congrArg List.length h1
              have hl2 := congrArg List.length h2
              have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
              simp only [List.length_dropLast] at hl1 hl2
              omega
            simp [hnot]
          rw [hret_if, hent_if, add_zero]
          by_cases hpre : w <+: w_n
          · by_cases hwn : w_n = w
            · have hpost : ¬ w <+: w_n.dropLast := by
                rw [prefix_dropLast_iff hw]
                exact fun h => h.2 hwn
              rw [ite_true' hpre, ite_true' hwn, ite_false' hpost]
            · have hpost : w <+: w_n.dropLast := prefix_dropLast_of_prefix_ne hpre hwn
              rw [ite_true' hpre, ite_false' hwn, ite_true' hpost]
          · have hpost : ¬ w <+: w_n.dropLast := by
              rw [prefix_dropLast_iff hw]
              exact fun h => hpre h.1
            have hwn : w_n ≠ w := by
              intro h
              apply hpre
              rw [← h]
            rw [ite_false' hpre, ite_false' hwn, ite_false' hpost]
        · -- draw ≠ 0, w' = w_n ++ [draw]
          have hret_if : (if w_n = w ∧ draw = 0 then (1 : ℕ) else 0) = 0 := by
            simp [hdne0]
          rw [hw'_eq, hret_if, zero_add]
          by_cases hpre : w <+: w_n
          · have hpost : w <+: w_n ++ [draw] := hpre.trans (List.prefix_append w_n [draw])
            have hent_if : (if w_n = w.dropLast ∧ w_n ++ [draw] = w then (1 : ℕ) else 0) = 0 := by
              have hnot : ¬ (w_n = w.dropLast ∧ w_n ++ [draw] = w) := by
                rintro ⟨_, h2⟩
                have hle := hpre.length_le
                have hlen := congrArg List.length h2
                simp at hlen
                omega
              simp [hnot]
            simp [hpre, hpost, hent_if]
          · have hpost_iff : w <+: w_n ++ [draw] ↔ w_n ++ [draw] = w := by
              rw [prefix_append_singleton_iff]
              constructor
              · rintro (h | h)
                · exact absurd h hpre
                · exact h.symm
              · intro h; right; exact h.symm
            by_cases hw'eq : w_n ++ [draw] = w
            · have hpost : w <+: w_n ++ [draw] := hpost_iff.mpr hw'eq
              have hdrop : w_n = w.dropLast := by
                rw [← hw'eq]
                simp [List.dropLast_append_of_ne_nil, List.dropLast_singleton]
              have hent_if : (if w_n = w.dropLast ∧ w_n ++ [draw] = w then (1 : ℕ) else 0) = 1 := by
                rw [ite_true' (⟨hdrop, hw'eq⟩ : w_n = w.dropLast ∧ w_n ++ [draw] = w)]
              simp [hpre, hpost, hent_if]
            · have hpost : ¬ w <+: w_n ++ [draw] := fun h => hw'eq (hpost_iff.mp h)
              have hent_if : (if w_n = w.dropLast ∧ w_n ++ [draw] = w then (1 : ℕ) else 0) = 0 := by
                simp [hw'eq]
              simp [hpre, hpost, hent_if]
      have hpre := ih
      omega

private lemma simEntries_eq_urnColorCount {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (w' : List ℕ) (m : ℕ) :
    ∀ n : ℕ, simEntries U (w' ++ [m + 1]) n =
      urnColorCount (U w') ((simTrace U n).visits w') (m + 1) := by
  intro n
  induction n with
  | zero => simp [simEntries, urnColorCount, simTrace, simInit]
  | succ n ih =>
      obtain ⟨hinj, hpar, hroot, hchlen, hchspec, haddr_bd, hvis, hret⟩ := simTrace_invariants hU n
      set st := simTrace U n
      set v := st.tbrw.2.2
      set w_n := st.addr v.val
      set c := st.visits w_n + 1
      set draw := (U w_n c).2
      set st' := simTrace U (n + 1)
      set w_next := st'.addr st'.tbrw.2.2.val
      have hdrop : (w' ++ [m + 1]).dropLast = w' := by
        rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
      have hent_step : simEntries U (w' ++ [m + 1]) (n + 1) =
          simEntries U (w' ++ [m + 1]) n +
            if w_n = w' ∧ w_next = w' ++ [m + 1] then 1 else 0 := by
        unfold simEntries
        rw [Finset.range_add_one, Finset.filter_insert, hdrop]
        by_cases hcond : w_n = w' ∧ w_next = w' ++ [m + 1]
        · have hmem : n ∉ (Finset.range n).filter fun t =>
              (simTrace U t).addr (simTrace U t).tbrw.2.2.val = w' ∧
                (simTrace U (t + 1)).addr (simTrace U (t + 1)).tbrw.2.2.val = w' ++ [m + 1] := by
            simp
          have hcond' : (simTrace U n).addr (simTrace U n).tbrw.2.2.val = w' ∧
              (simTrace U (n + 1)).addr (simTrace U (n + 1)).tbrw.2.2.val = w' ++ [m + 1] := hcond
          rw [ite_true' hcond', Finset.card_insert_of_notMem hmem, ite_true' hcond]
        · have hcond' : ¬ ((simTrace U n).addr (simTrace U n).tbrw.2.2.val = w' ∧
              (simTrace U (n + 1)).addr (simTrace U (n + 1)).tbrw.2.2.val = w' ++ [m + 1]) := hcond
          rw [ite_false' hcond', ite_false' hcond, add_zero]
      have hvis_step : st'.visits w' = st.visits w' + if w_n = w' then 1 else 0 := by
        dsimp [st', simTrace, simStep]
        by_cases hw : w' = w_n
        · have hw1 : w' = (simTrace U n).addr (simTrace U n).tbrw.2.2.val := hw
          have hw2 : w_n = w' := hw.symm
          simp only [ite_true' hw1, ite_true' hw2]
          rw [← hw1]
        · have hw1 : w' ≠ (simTrace U n).addr (simTrace U n).tbrw.2.2.val := hw
          have hw2 : w_n ≠ w' := Ne.symm hw
          simp only [ite_false' hw1, ite_false' hw2, add_zero]; rfl
      rw [hent_step, hvis_step]
      by_cases hw : w_n = w'
      · subst hw
        rw [ite_true' rfl]
        unfold urnColorCount at ih ⊢
        have hIcc : Finset.Icc 1 (st.visits w_n + 1) =
            insert (st.visits w_n + 1) (Finset.Icc 1 (st.visits w_n)) := by
          ext x; simp; omega
        rw [hIcc, Finset.filter_insert]
        by_cases hd : draw = m + 1
        · have hmem : st.visits w_n + 1 ∉ (Finset.Icc 1 (st.visits w_n)).filter fun c' =>
              (U w_n c').2 = m + 1 := by simp
          have hd' : (U w_n (st.visits w_n + 1)).2 = m + 1 := hd
          rw [ite_true' hd', Finset.card_insert_of_notMem hmem]
          have hwnext : w_next = w_n ++ [m + 1] := by
            rcases simTrace_step_addr hU n with ⟨hd0, _⟩ | ⟨hd0, happ⟩
            · have hdraw0 : draw = 0 := hd0
              rw [hdraw0] at hd
              exact False.elim ((Nat.succ_ne_zero m) hd.symm)
            · have happ' : w_next = w_n ++ [draw] := by
                simpa [w_next, w_n, st, st'] using happ
              rw [happ', hd]
          have hcond : w_n = w_n ∧ w_next = w_n ++ [m + 1] := ⟨rfl, hwnext⟩
          rw [ite_true' hcond]
          omega
        · have hnot : ¬ (w_n = w_n ∧ w_next = w_n ++ [m + 1]) := by
            rintro ⟨_, heq⟩
            rcases simTrace_step_addr hU n with ⟨hd0, hdropw⟩ | ⟨hd0, happ⟩
            · have hlen_lt : w_next.length ≤ w_n.length := by
                rw [show w_next = w_n.dropLast from hdropw, List.length_dropLast]
                omega
              rw [heq] at hlen_lt
              simp at hlen_lt
            · have happ' : w_next = w_n ++ [draw] := by
                simpa [w_next, w_n, st, st'] using happ
              rw [happ'] at heq
              have hcons := List.append_cancel_left heq
              simp only [List.cons.injEq, and_true] at hcons
              exact hd hcons
          have hd' : (U w_n (st.visits w_n + 1)).2 ≠ m + 1 := hd
          rw [ite_false' hnot, ite_false' hd', add_zero]
          exact ih
      · rw [ite_false' (fun h => hw h.1), ite_false' hw, add_zero, add_zero]
        exact ih


private lemma urnColorCount_mono_local (x : ℕ → UrnState × ℕ) (i : ℕ) :
    Monotone fun n => urnColorCount x n i := by
  intro n m hnm
  unfold urnColorCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hnm))

private lemma simTrace_addr_at_rootLoopTime {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {k n₀ : ℕ} (hk : 1 ≤ k)
    (hτ : rootLoopTime (simTBRW U) k = (n₀ : WithTop ℕ)) :
    (simTrace U n₀).addr (simTrace U n₀).tbrw.2.2.val = [] := by
  have hpos : 0 < n₀ := by
    by_contra h0
    have hn0 : n₀ = 0 := by omega
    subst hn0
    have hc := rootLoopCount_rootLoopTime hτ
    simp [rootLoopCount] at hc
    omega
  have hdepth : walkerDepth (simTBRW U n₀) = 0 :=
    walkerDepth_rootLoopTime_of_pos hτ hpos
  have hlen := depthAux_eq_addr_length hU n₀ (simTrace U n₀).tbrw.2.2
  have hzero : ((simTrace U n₀).addr (simTrace U n₀).tbrw.2.2.val).length = 0 := by
    rw [← hlen]
    simpa [simTBRW, walkerDepth] using hdepth
  exact List.length_eq_zero_iff.mp hzero

private lemma untopD_le_of_urnZeroTime_le {x : ℕ → UrnState × ℕ} {r v : ℕ}
    (hfin : urnZeroTime x r ≠ ⊤) (hle : urnZeroTime x r ≤ (v : WithTop ℕ)) :
    (urnZeroTime x r).untopD 0 ≤ v := by
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hT' : urnZeroTime x r = (T : WithTop ℕ) := hT.symm
  rw [hT'] at hle ⊢
  exact WithTop.coe_le_coe.mp hle

lemma urnZeroCount_le_self (x : ℕ → UrnState × ℕ) : ∀ n : ℕ, urnZeroCount x n ≤ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [urnZeroCount_succ]
      split_ifs <;> omega

private lemma urnZeroTime_le_visits_of_rootLoopTime {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {k n₀ : ℕ} (hk : 1 ≤ k)
    (hτ : rootLoopTime (simTBRW U) k = (n₀ : WithTop ℕ)) :
    ∀ d : ℕ, ∀ p ∈ simBPTree U k d,
      (urnZeroTime (U p.1) p.2).untopD 0 ≤ (simTrace U n₀).visits p.1 := by
  have hrootaddr := simTrace_addr_at_rootLoopTime hU hk hτ
  have hrootcount : rootLoopCount (simTBRW U) n₀ = k := rootLoopCount_rootLoopTime hτ
  have hrootzero : urnZeroCount (U []) ((simTrace U n₀).visits []) = k := by
    rw [← simTBRW_rootLoopCount_eq hU n₀, hrootcount]
  have hrootbound : (urnZeroTime (U []) k).untopD 0 ≤ (simTrace U n₀).visits [] := by
    have hfin := (hU []).2.2 k
    obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hle : urnZeroTime (U []) k ≤ ((simTrace U n₀).visits [] : WithTop ℕ) :=
      (urnZeroTime_le_coe_iff (U []) hk).mpr
        ⟨(simTrace U n₀).visits [], le_rfl, hrootzero⟩
    exact untopD_le_of_urnZeroTime_le hfin hle
  intro d
  induction d with
  | zero =>
      intro p hp
      simp only [simBPTree, List.mem_singleton] at hp
      rw [hp]
      exact hrootbound
  | succ d ih =>
      intro p hp
      simp only [simBPTree, List.mem_flatMap] at hp
      rcases hp with ⟨⟨w', type'⟩, hmem_d, hp'⟩
      simp only [List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨m, hm_lt, hp_eq⟩
      cases hp_eq
      let w := w' ++ [m + 1]
      let y := urnDrawCountAtZeroTime (U w') type' (m + 1)
      change (urnZeroTime (U w) y).untopD 0 ≤ (simTrace U n₀).visits w
      have hw_ne : w ≠ [] := by simp [w]
      have htype_pos : 1 ≤ type' := by
        by_contra hlt
        have hzero : type' = 0 := by omega
        have hN0 : urnColorsAtZeroTime (U w') type' = 0 := by
          simp [urnColorsAtZeroTime, urnZeroTime_zero, (hU w').1, initialUrn, hzero]
        omega
      have hvis'_le := ih (w', type') hmem_d
      have hvis'_ge : (urnZeroTime (U w') type').untopD 0 ≤ (simTrace U n₀).visits w' :=
        hvis'_le
      have hcol_le : urnColorCount (U w') ((urnZeroTime (U w') type').untopD 0) (m + 1) ≤
          urnColorCount (U w') ((simTrace U n₀).visits w') (m + 1) :=
        urnColorCount_mono_local (U w') (m + 1) hvis'_ge
      have hy_le : y ≤ urnColorCount (U w') ((simTrace U n₀).visits w') (m + 1) := by
        dsimp only [y]
        unfold urnDrawCountAtZeroTime
        exact hcol_le
      have hent_eq := simEntries_eq_urnColorCount hU w' m n₀
      -- exact balance at root time n₀
      have hbal := simEntries_eq_simReturns_add_indicator hU hw_ne n₀
      have hroot_bal : simEntries U w n₀ = simReturns U w n₀ := by
        have hpref : ¬ w <+: (simTrace U n₀).addr (simTrace U n₀).tbrw.2.2.val := by
          rw [hrootaddr]
          intro h
          exact hw_ne (List.prefix_nil.mp h)
        rw [ite_false' hpref, add_zero] at hbal
        exact hbal
      have hret_eq : simReturns U w n₀ = urnZeroCount (U w) ((simTrace U n₀).visits w) :=
        (simTrace_invariants hU n₀).2.2.2.2.2.2.2 w hw_ne
      have hzero_ge : y ≤ urnZeroCount (U w) ((simTrace U n₀).visits w) := by
        calc y ≤ urnColorCount (U w') ((simTrace U n₀).visits w') (m + 1) := hy_le
          _ = simEntries U w n₀ := hent_eq.symm
          _ = simReturns U w n₀ := hroot_bal
          _ = urnZeroCount (U w) ((simTrace U n₀).visits w) := hret_eq
      have hfin := (hU w).2.2 y
      by_cases hy0 : y = 0
      · rw [hy0, urnZeroTime_zero]
        simp
      · have hypos : 1 ≤ y := by omega
        obtain ⟨n, hnv, hneq⟩ := urnZeroCount_exists_le (U w) hzero_ge
        have hle : urnZeroTime (U w) y ≤ ((simTrace U n₀).visits w : WithTop ℕ) :=
          (urnZeroTime_le_coe_iff (U w) hypos).mpr ⟨n, le_trans hnv le_rfl, hneq⟩
        exact untopD_le_of_urnZeroTime_le hfin hle

private lemma list_pos_length_le_sum (L : List ℕ) :
    ((L.filter fun y => 1 ≤ y)).length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      rw [List.filter_cons]
      by_cases ha : 1 ≤ a
      · rw [ite_eq_left (decide_eq_true ha), List.length_cons, List.sum_cons]
        omega
      · rw [ite_eq_right (by simp [ha]), List.sum_cons]
        have ha0 : a = 0 := by omega
        rw [ha0, zero_add]
        exact ih

private lemma simBP_pos_sum_le_of_rootLoopTime {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {k n₀ D : ℕ} (hk : 1 ≤ k)
    (hτ : rootLoopTime (simTBRW U) k = (n₀ : WithTop ℕ)) :
    ∑ d ∈ Finset.Icc 1 D,
      ((simBP U k d).filter fun y => 1 ≤ y).length ≤ n₀ := by
  have hzt_le := urnZeroTime_le_visits_of_rootLoopTime hU hk hτ
  have hstep1 : ∀ d ∈ Finset.Icc 1 D,
      ((simBP U k d).filter fun y => 1 ≤ y).length ≤
        ((simBPTree U k d).map (fun p =>
          (simTrace U n₀).visits p.1)).sum := by
    intro d _
    unfold simBP
    calc
      ((simBPTree U k d).map Prod.snd |>.filter (fun y => 1 ≤ y)).length
          ≤ ((simBPTree U k d).map Prod.snd).sum := list_pos_length_le_sum _
      _ = ((simBPTree U k d).map (fun p => p.2)).sum := by simp
      _ ≤ ((simBPTree U k d).map (fun p =>
            (simTrace U n₀).visits p.1)).sum := by
          refine list_sum_map_le _ _ _ fun p hp => ?_
          have hp_le := hzt_le d p hp
          have htype_le : p.2 ≤ (urnZeroTime (U p.1) p.2).untopD 0 := by
            by_cases hp0 : p.2 = 0
            · simp [hp0]
            · have hfin := (hU p.1).2.2 p.2
              obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hfin
              have hT' : urnZeroTime (U p.1) p.2 = (T : WithTop ℕ) := hT.symm
              have hcnt := ((urnZeroTime_eq_coe_iff (U p.1)).mp hT').1
              have hle : p.2 ≤ T := by
                rw [← hcnt]
                exact urnZeroCount_le_self (U p.1) T
              have hTun : (urnZeroTime (U p.1) p.2).untopD 0 = T := by
                rw [hT']
                exact WithTop.untopD_coe 0 T
              rw [hTun]
              exact hle
          exact le_trans htype_le hp_le
  have hsum_le : ∑ d ∈ Finset.Icc 1 D,
        ((simBPTree U k d).map (fun p => (simTrace U n₀).visits p.1)).sum ≤ n₀ := by
    -- sum over distinct addresses in S, then bound by total visits
    let S : Finset (List ℕ) :=
      (Finset.Icc 1 D).biUnion fun d => ((simBPTree U k d).map Prod.fst).toFinset
    have hdisj_depth : Set.PairwiseDisjoint ↑(Finset.Icc 1 D)
        (fun d => ((simBPTree U k d).map Prod.fst).toFinset) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [List.mem_toFinset, List.mem_map] at hw1 hw2
      rcases hw1 with ⟨p₁, hp₁, rfl⟩
      rcases hw2 with ⟨p₂, hp₂, hw2eq⟩
      have hlen1 := simBPTree_mem_length U k d₁ p₁ hp₁
      have hlen2 := simBPTree_mem_length U k d₂ p₂ hp₂
      rw [hw2eq] at hlen2
      rw [hlen1] at hlen2
      exact hne hlen2
    have hsum_eq : ∑ d ∈ Finset.Icc 1 D,
          ((simBPTree U k d).map (fun p => (simTrace U n₀).visits p.1)).sum =
        ∑ w ∈ S, (simTrace U n₀).visits w := by
      dsimp only [S]
      rw [Finset.sum_biUnion hdisj_depth]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hnd : ((simBPTree U k d).map Prod.fst).Nodup := simBPTree_nodup U k d
      rw [List.sum_toFinset _ hnd, List.map_map]
      rfl
    have hvis_sum : ∑ w ∈ S, (simTrace U n₀).visits w ≤ n₀ := by
      let fib : List ℕ → Finset ℕ := fun w =>
        (Finset.range n₀).filter fun t =>
          (simTrace U t).addr (simTrace U t).tbrw.2.2.val = w
      have hvis_eq : ∀ w ∈ S, (simTrace U n₀).visits w = (fib w).card := by
        intro w _
        rw [(simTrace_invariants hU n₀).2.2.2.2.2.2.1 w]
      rw [Finset.sum_congr rfl hvis_eq]
      have hdisj_fib : (S : Set (List ℕ)).PairwiseDisjoint fib := by
        intro w₁ _ w₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [fib, Finset.mem_filter] at ht1 ht2
        exact hne (ht1.2.symm.trans ht2.2)
      rw [← Finset.card_biUnion (fun w₁ hw₁ w₂ hw₂ hne => hdisj_fib hw₁ hw₂ hne)]
      have hsub : S.biUnion fib ⊆ Finset.range n₀ := by
        intro t ht
        rw [Finset.mem_biUnion] at ht
        rcases ht with ⟨w, _, htw⟩
        simp only [fib, Finset.mem_filter] at htw
        exact htw.1
      calc (S.biUnion fib).card ≤ (Finset.range n₀).card := Finset.card_le_card hsub
        _ = n₀ := Finset.card_range n₀
    calc ∑ d ∈ Finset.Icc 1 D,
          ((simBPTree U k d).map (fun p => (simTrace U n₀).visits p.1)).sum
        = ∑ w ∈ S, (simTrace U n₀).visits w := hsum_eq
      _ ≤ n₀ := hvis_sum
  exact (Finset.sum_le_sum hstep1).trans hsum_le


/-! ### Shifted subtrees, pathwise positive-volume bound, and product independence -/

/-- Prefixing the Ulam–Harris address: `shiftUrnArray p U` is the urn array of the
subtree rooted at `p`. -/
@[expose] noncomputable def shiftUrnArray (p : List ℕ)
    (U : List ℕ → ℕ → UrnState × ℕ) : List ℕ → ℕ → UrnState × ℕ :=
  fun w => U (p ++ w)

private lemma validUrnArray_shift {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U)
    (p : List ℕ) : ValidUrnArray (shiftUrnArray p U) := by
  intro w
  exact hU (p ++ w)

private lemma offspringList_dominated_of_valid {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (w : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    (offspringList (U w) i).length ≤ (offspringList (U w) j).length ∧
      (∀ (r : ℕ) (hrA : r < (offspringList (U w) i).length)
        (hrB : r < (offspringList (U w) j).length),
        (offspringList (U w) i)[r] ≤ (offspringList (U w) j)[r]) := by
  obtain ⟨h0, hstep, hzero⟩ := hU w
  have hN : urnColorsAtZeroTime (U w) i ≤ urnColorsAtZeroTime (U w) j := by
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · subst hi0
      rw [urnColorsAtZeroTime_zero_of_init h0]
      exact Nat.zero_le _
    · exact urnColorsAtZeroTime_mono_of_ne_top (fun m => (hstep m).1) hij le_rfl
        (hzero j)
  constructor
  · unfold offspringList
    simp only [List.length_map, List.length_range]
    exact hN
  · intro r hrA hrB
    have hrNi : r < urnColorsAtZeroTime (U w) i := by simpa [offspringList] using hrA
    have hA_eq : (offspringList (U w) i)[r] =
        urnDrawCountAtZeroTime (U w) i (r + 1) := by
      simp only [offspringList, List.getElem_map, List.getElem_range]
    have hB_eq : (offspringList (U w) j)[r] =
        urnDrawCountAtZeroTime (U w) j (r + 1) := by
      simp only [offspringList, List.getElem_map, List.getElem_range]
    rw [hA_eq, hB_eq]
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · subst hi0
      rw [urnColorsAtZeroTime_zero_of_init h0] at hrNi
      omega
    · have hj1 : 1 ≤ j := le_trans hipos hij
      have ht := urnZeroTime_mono_of_ne_top (U w) hij (hzero j)
      unfold urnDrawCountAtZeroTime
      exact urnColorCount_mono_local (U w) (r + 1) ht.2

private lemma sublistForall₂_append {α : Type*} {R : α → α → Prop}
    {a b c d : List α}
    (h1 : List.SublistForall₂ R a b) (h2 : List.SublistForall₂ R c d) :
    List.SublistForall₂ R (a ++ c) (b ++ d) := by
  rcases (List.sublistForall₂_iff).mp h1 with ⟨l1, hf1, hs1⟩
  rcases (List.sublistForall₂_iff).mp h2 with ⟨l2, hf2, hs2⟩
  exact (List.sublistForall₂_iff).mpr
    ⟨l1 ++ l2, List.rel_append hf1 hf2, List.Sublist.append hs1 hs2⟩

private lemma sublistForall₂_flatMap {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} (h : List.SublistForall₂ R l₁ l₂)
    {g₁ g₂ : α → List α}
    (hg : ∀ a b, R a b → List.SublistForall₂ R (g₁ a) (g₂ b)) :
    List.SublistForall₂ R (l₁.flatMap g₁) (l₂.flatMap g₂) := by
  induction h with
  | nil => exact List.SublistForall₂.nil
  | cons rab _ ih =>
      simp only [List.flatMap_cons]
      exact sublistForall₂_append (hg _ _ rab) ih
  | cons_right _ ih =>
      simp only [List.flatMap_cons]
      exact sublistForall₂_append List.SublistForall₂.nil ih

private lemma simBPTree_sublistForall₂_of_le {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {i j : ℕ} (hij : i ≤ j) :
    ∀ d : ℕ,
      List.SublistForall₂ (fun p q : List ℕ × ℕ => p.1 = q.1 ∧ p.2 ≤ q.2)
        (simBPTree U i d) (simBPTree U j d) := by
  intro d
  induction d with
  | zero =>
      simp only [simBPTree]
      exact List.SublistForall₂.cons ⟨rfl, hij⟩ List.SublistForall₂.nil
  | succ d ih =>
      simp only [simBPTree]
      refine sublistForall₂_flatMap ih ?_
      rintro ⟨w, t₁⟩ ⟨w', t₂⟩ ⟨rfl, ht⟩
      have hdom := offspringList_dominated_of_valid hU w ht
      have hNle : urnColorsAtZeroTime (U w) t₁ ≤ urnColorsAtZeroTime (U w) t₂ := by
        simpa [offspringList] using hdom.1
      let N₁ := urnColorsAtZeroTime (U w) t₁
      let N₂ := urnColorsAtZeroTime (U w) t₂
      let f₁ : ℕ → List ℕ × ℕ := fun m =>
        (w ++ [m + 1], urnDrawCountAtZeroTime (U w) t₁ (m + 1))
      let f₂ : ℕ → List ℕ × ℕ := fun m =>
        (w ++ [m + 1], urnDrawCountAtZeroTime (U w) t₂ (m + 1))
      let A : List (List ℕ × ℕ) := (List.range N₁).map f₁
      let B : List (List ℕ × ℕ) := (List.range N₂).map f₂
      have hNle : N₁ ≤ N₂ := by
        simpa [N₁, N₂, offspringList] using hdom.1
      have htake_eq : List.take N₁ B = (List.range N₁).map f₂ := by
        dsimp only [B, f₂]
        rw [← List.map_take, List.take_range]
        simp [Nat.min_eq_left hNle]
      have hforall : List.Forall₂
          (fun p q : List ℕ × ℕ => p.1 = q.1 ∧ p.2 ≤ q.2) A
            (List.take N₁ B) := by
        dsimp only [A]
        rw [htake_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
          List.forall₂_same]
        intro m hm
        have hmN : m < N₁ := List.mem_range.mp hm
        refine ⟨rfl, ?_⟩
        have hle := hdom.2 m (by simpa [N₁, offspringList] using hmN)
          (by simpa [N₂, offspringList] using (lt_of_lt_of_le hmN hNle))
        simpa [f₁, f₂, offspringList] using hle
      exact (List.sublistForall₂_iff).mpr
        ⟨List.take N₁ B, hforall, List.take_sublist _ _⟩

private lemma filter_pos_length_le_of_forall₂_le {L₁ L₂ : List ℕ}
    (h : List.Forall₂ (fun a b => a ≤ b) L₁ L₂) :
    ((L₁.filter fun y => 1 ≤ y)).length ≤ ((L₂.filter fun y => 1 ≤ y)).length := by
  induction h with
  | nil => simp
  | @cons a b l₁ l₂ hle htail ih =>
      simp only [List.filter_cons]
      by_cases ha : 1 ≤ a
      · have hb : 1 ≤ b := le_trans ha hle
        rw [ite_eq_left (decide_eq_true ha), ite_eq_left (decide_eq_true hb)]
        simp only [List.length_cons]
        omega
      · rw [ite_eq_right (by simp [ha])]
        by_cases hb : 1 ≤ b
        · rw [ite_eq_left (decide_eq_true hb)]
          simp only [List.length_cons]
          omega
        · rw [ite_eq_right (by simp [hb])]
          exact ih

private lemma filter_pos_length_le_of_sublistForall₂ {A B : List (List ℕ × ℕ)}
    (h : List.SublistForall₂ (fun p q => p.1 = q.1 ∧ p.2 ≤ q.2) A B) :
    ((A.map Prod.snd).filter fun y => 1 ≤ y).length ≤
      ((B.map Prod.snd).filter fun y => 1 ≤ y).length := by
  rcases (List.sublistForall₂_iff).mp h with ⟨C, hAC, hCB⟩
  have hle : List.Forall₂ (fun a b => a ≤ b) (A.map Prod.snd) (C.map Prod.snd) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hAC.imp fun _ _ hpq => hpq.2
  have h1 := filter_pos_length_le_of_forall₂_le hle
  have hsub : List.Sublist
      ((C.map Prod.snd).filter (fun y => 1 ≤ y))
      ((B.map Prod.snd).filter (fun y => 1 ≤ y)) :=
    List.Sublist.filter (fun y : ℕ => decide (1 ≤ y))
      (List.Sublist.map Prod.snd hCB)
  have h2 : ((C.map Prod.snd).filter fun y => 1 ≤ y).length ≤
      ((B.map Prod.snd).filter fun y => 1 ≤ y).length := hsub.length_le
  exact h1.trans h2

private lemma bpTrunc_pos_length_le_simBP {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (c : ℕ) {y : ℕ} (hy : 1 ≤ y) (K d : ℕ) :
    ((simBPTrunc (shiftUrnArray [c] U) K 1 d).filter fun y => 1 ≤ y).length ≤
      ((simBP (shiftUrnArray [c] U) y d).filter fun y => 1 ≤ y).length := by
  let U' := shiftUrnArray [c] U
  have hU' : ValidUrnArray U' := validUrnArray_shift hU [c]
  have htrunc_tree : List.Sublist (simBPTreeTrunc U' K 1 d) (simBPTree U' 1 d) :=
    simBPTreeTrunc_sublist U' K 1 d
  have htrunc_types : List.Sublist (simBPTrunc U' K 1 d) (simBP U' 1 d) := by
    simpa only [simBPTrunc, simBP] using List.Sublist.map Prod.snd htrunc_tree
  have htrunc_pos : ((simBPTrunc U' K 1 d).filter fun y => 1 ≤ y).length ≤
      ((simBP U' 1 d).filter fun y => 1 ≤ y).length := by
    have hf : List.Sublist
        ((simBPTrunc U' K 1 d).filter (fun y : ℕ => decide (1 ≤ y)))
        ((simBP U' 1 d).filter (fun y : ℕ => decide (1 ≤ y))) :=
      List.Sublist.filter (fun y : ℕ => decide (1 ≤ y)) htrunc_types
    exact hf.length_le
  have hdom : ((simBP U' 1 d).filter fun y => 1 ≤ y).length ≤
      ((simBP U' y d).filter fun y => 1 ≤ y).length := by
    have hSF := simBPTree_sublistForall₂_of_le hU' hy d
    simpa only [simBP] using filter_pos_length_le_of_sublistForall₂ hSF
  exact htrunc_pos.trans hdom

private noncomputable def treeStep (U : List ℕ → ℕ → UrnState × ℕ)
    (p : List ℕ × ℕ) : List (List ℕ × ℕ) :=
  (List.range (urnColorsAtZeroTime (U p.1) p.2)).map fun m =>
    (p.1 ++ [m + 1], urnDrawCountAtZeroTime (U p.1) p.2 (m + 1))

private lemma simBPTree_succ_eq_flatMap_treeStep (U : List ℕ → ℕ → UrnState × ℕ)
    (k d : ℕ) :
    simBPTree U k (d + 1) = (simBPTree U k d).flatMap (treeStep U) := rfl

private noncomputable def prefixPairs (p : List ℕ) (L : List (List ℕ × ℕ)) :
    List (List ℕ × ℕ) :=
  L.map fun q => (p ++ q.1, q.2)

private lemma treeStep_prefix (U : List ℕ → ℕ → UrnState × ℕ) (p : List ℕ)
    (q : List ℕ × ℕ) :
    treeStep U (p ++ q.1, q.2) =
      prefixPairs p (treeStep (shiftUrnArray p U) q) := by
  rcases q with ⟨w, t⟩
  simp [treeStep, prefixPairs, shiftUrnArray, List.append_assoc]

private lemma flatMap_treeStep_prefixPairs {U : List ℕ → ℕ → UrnState × ℕ}
    (p : List ℕ) (L : List (List ℕ × ℕ)) :
    (prefixPairs p L).flatMap (treeStep U) =
      prefixPairs p (L.flatMap (treeStep (shiftUrnArray p U))) := by
  induction L with
  | nil => simp [prefixPairs]
  | cons q L ih =>
      simp only [prefixPairs, List.map_cons, List.flatMap_cons] at ih ⊢
      rw [treeStep_prefix U p q]
      rw [ih]
      simp [prefixPairs, List.map_append]

private lemma simBPTree_one (U : List ℕ → ℕ → UrnState × ℕ) (k : ℕ) :
    simBPTree U k 1 =
      (List.range (urnColorsAtZeroTime (U []) k)).map fun m =>
        ([m + 1], urnDrawCountAtZeroTime (U []) k (m + 1)) := by
  simp [simBPTree]

private lemma simBPTree_eq_flatMap_root (U : List ℕ → ℕ → UrnState × ℕ) (k d : ℕ) :
    simBPTree U k (d + 1) =
      (simBPTree U k 1).flatMap fun c =>
        prefixPairs c.1 (simBPTree (shiftUrnArray c.1 U) c.2 d) := by
  induction d with
  | zero =>
      simp [prefixPairs, simBPTree]
  | succ d ih =>
      rw [simBPTree_succ_eq_flatMap_treeStep, ih, List.flatMap_assoc]
      refine List.flatMap_congr fun c _ => ?_
      rw [flatMap_treeStep_prefixPairs]
      rw [simBPTree_succ_eq_flatMap_treeStep]

/-- Root decomposition of the simulated branching process: the generation-`d+1`
population is the union of the depth-`d` subtrees rooted at the children of the
root urn at its `k`-th zero time. -/
lemma simBP_succ_eq_flatMap_root (U : List ℕ → ℕ → UrnState × ℕ) (k d : ℕ) :
    simBP U k (d + 1) =
      (List.range (urnColorsAtZeroTime (U []) k)).flatMap fun m =>
        simBP (shiftUrnArray [m + 1] U)
          (urnDrawCountAtZeroTime (U []) k (m + 1)) d := by
  have h := simBPTree_eq_flatMap_root U k d
  unfold simBP
  rw [h]
  simp only [List.map_flatMap]
  rw [simBPTree_one U k]
  rw [List.flatMap_map]
  refine List.flatMap_congr fun m _ => ?_
  simp [prefixPairs]

private lemma filter_pos_length_flatMap {α : Type*} (L : List α) (f : α → List ℕ) :
    ((L.flatMap f).filter fun y => 1 ≤ y).length =
      (L.map fun a => ((f a).filter fun y => 1 ≤ y).length).sum := by
  rw [List.filter_flatMap]
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

private lemma finset_sum_range_eq_list_sum (N : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ Finset.range N, f x = ((List.range N).map f).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self, ih,
        List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [Nat.add_comm]

private lemma simBP_pos_sum_le_of_rootLoopCount {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {k n D : ℕ} (hk : 1 ≤ k)
    (hcount : k ≤ rootLoopCount (simTBRW U) n) :
    ∑ d ∈ Finset.Icc 1 D,
      ((simBP U k d).filter fun y => 1 ≤ y).length ≤ n := by
  obtain ⟨t, htn, htcount⟩ := exists_rootLoopCount_eq_of_le (simTBRW U) n k hcount
  have hex : ∃ m, rootLoopCount (simTBRW U) m = k := ⟨t, htcount⟩
  have hτne : rootLoopTime (simTBRW U) k ≠ ⊤ := by
    classical
    unfold rootLoopTime
    rw [dite_true' hex]
    exact WithTop.coe_ne_top
  obtain ⟨n₀, hn₀⟩ := WithTop.ne_top_iff_exists.mp hτne
  have hτ : rootLoopTime (simTBRW U) k = (n₀ : WithTop ℕ) := hn₀.symm
  have hle : n₀ ≤ n := by
    classical
    unfold rootLoopTime at hτ
    rw [dite_true' hex] at hτ
    have hfind : Nat.find hex = n₀ := WithTop.coe_inj.mp hτ
    rw [← hfind]
    exact (Nat.find_min' hex htcount).trans htn
  have hbound : ∑ d ∈ Finset.Icc 1 D,
      ((simBP U k d).filter fun y => 1 ≤ y).length ≤ n₀ :=
    simBP_pos_sum_le_of_rootLoopTime (D := D) hU hk hτ
  omega

/-- Pathwise positive-type volume bound for `M` distinct active root child subtrees:
if `k ≥ 1` is reached by the root-loop count at time `n`, the positive-type volumes up to
depth `D` of the `M` shifted truncated type-`1` subtrees sum to at most `n`. -/
lemma sum_filter_pos_simBPTrunc_le {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {k n D K M : ℕ} (hk : 1 ≤ k)
    (hcount : k ≤ rootLoopCount (simTBRW U) n)
    (c : Fin M → ℕ) (hc_inj : Function.Injective c)
    (hc_one : ∀ j, 1 ≤ c j)
    (hc_pos : ∀ j, 1 ≤ urnDrawCountAtZeroTime (U []) k (c j))
    (hc_le : ∀ j, c j ≤ urnColorsAtZeroTime (U []) k) :
    ∑ j : Fin M, ∑ d ∈ Finset.range D,
      ((simBPTrunc (shiftUrnArray [c j] U) K 1 d).filter fun y => 1 ≤ y).length ≤ n := by
  classical
  let N := urnColorsAtZeroTime (U []) k
  let y : ℕ → ℕ := fun m => urnDrawCountAtZeroTime (U []) k (m + 1)
  have hchild : ∀ j : Fin M,
      (∑ d ∈ Finset.range D,
        ((simBPTrunc (shiftUrnArray [c j] U) K 1 d).filter fun y => 1 ≤ y).length) ≤
        ∑ d ∈ Finset.range D,
          ((simBP (shiftUrnArray [c j] U) (y (c j - 1)) d).filter fun y => 1 ≤ y).length := by
    intro j
    refine Finset.sum_le_sum fun d _ => ?_
    have hc1 : 1 ≤ c j := hc_one j
    have hy : 1 ≤ y (c j - 1) := by
      dsimp only [y]
      rw [Nat.sub_add_cancel hc1]
      exact hc_pos j
    exact bpTrunc_pos_length_le_simBP hU (c j) hy K d
  calc ∑ j : Fin M, ∑ d ∈ Finset.range D,
        ((simBPTrunc (shiftUrnArray [c j] U) K 1 d).filter fun y => 1 ≤ y).length
      ≤ ∑ j : Fin M, ∑ d ∈ Finset.range D,
          ((simBP (shiftUrnArray [c j] U) (y (c j - 1)) d).filter fun y => 1 ≤ y).length := by
        exact Finset.sum_le_sum fun j _ => hchild j
    _ = ∑ j : Fin M, ∑ d ∈ Finset.range D,
          ((simBP (shiftUrnArray [c j - 1 + 1] U)
            (urnDrawCountAtZeroTime (U []) k (c j - 1 + 1)) d).filter fun y => 1 ≤ y).length := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
        dsimp only [y]
        rw [Nat.sub_add_cancel (hc_one j)]
    _ ≤ ∑ m ∈ Finset.range N, ∑ d ∈ Finset.range D,
          ((simBP (shiftUrnArray [m + 1] U)
            (urnDrawCountAtZeroTime (U []) k (m + 1)) d).filter fun y => 1 ≤ y).length := by
        let mf : Fin M → ℕ := fun j => c j - 1
        have hmf_inj : Function.Injective mf := by
          intro j₁ j₂ h
          apply hc_inj
          have h1 : 1 ≤ c j₁ := hc_one j₁
          have h2 : 1 ≤ c j₂ := hc_one j₂
          dsimp only [mf] at h
          omega
        have hmf_mem : ∀ j : Fin M, mf j ∈ Finset.range N := by
          intro j
          rw [Finset.mem_range]
          have h1 : 1 ≤ c j := hc_one j
          have h2 := hc_le j
          dsimp only [mf, N]
          omega
        have hsum_sub : ∑ j : Fin M, ∑ d ∈ Finset.range D,
              ((simBP (shiftUrnArray [mf j + 1] U)
                (urnDrawCountAtZeroTime (U []) k (mf j + 1)) d).filter fun y => 1 ≤ y).length
            = ∑ m ∈ Finset.univ.image mf, ∑ d ∈ Finset.range D,
              ((simBP (shiftUrnArray [m + 1] U)
                (urnDrawCountAtZeroTime (U []) k (m + 1)) d).filter fun y => 1 ≤ y).length := by
          rw [Finset.sum_image]
          intro a _ b _ h
          exact hmf_inj h
        rw [show (∑ j : Fin M, _) = _ from hsum_sub]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro m hm
          rw [Finset.mem_image] at hm
          rcases hm with ⟨j, _, rfl⟩
          exact hmf_mem j
        · intro m _ _
          exact Nat.zero_le _
    _ = ∑ d ∈ Finset.range D,
          ((simBP U k (d + 1)).filter fun y => 1 ≤ y).length := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [simBP_succ_eq_flatMap_root U k d, filter_pos_length_flatMap,
          finset_sum_range_eq_list_sum]
    _ = ∑ d ∈ Finset.Icc 1 D,
          ((simBP U k d).filter fun y => 1 ≤ y).length := by
        have hshift : (Finset.range D).image (fun d => d + 1) = Finset.Icc 1 D := by
          ext m; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
          constructor
          · rintro ⟨d, hd, rfl⟩; omega
          · intro hm; exact ⟨m - 1, by omega, Nat.sub_add_cancel hm.1⟩
        rw [← hshift, Finset.sum_image]
        intro a _ b _ h
        exact Nat.succ.inj (by simpa using h)
    _ ≤ n := simBP_pos_sum_le_of_rootLoopCount hU hk hcount


/-- Pushforward of an infinite product under restricting along an injective map
of indices. -/
lemma infinitePi_map_comp_injective {α β X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {f : α → β} (hf : Function.Injective f) :
    (Measure.infinitePi fun _ : β => μ).map (fun U : β → X => fun a => U (f a)) =
      Measure.infinitePi fun _ : α => μ := by
  let I : Set β := Set.range f
  let e : α ≃ I := Equiv.ofInjective f hf
  let E := MeasurableEquiv.piCongrLeft (fun _ : I => X) e
  let dom : (β → X) → (I → X) := fun U => I.domRestrict U
  have hdom_meas : Measurable dom :=
    Measurable.of_eval fun i => measurable_pi_apply i.1
  have hfun : (fun U : β → X => fun a : α => U (f a)) = E.symm ∘ dom := by
    funext U a
    change U (e a).1 = U (f a)
    have hea : (e a).1 = f a := by
      change ((Equiv.ofInjective f hf) a).1 = f a
      rw [Equiv.ofInjective_apply]
    rw [hea]
  have hrestrict : Measure.map dom (Measure.infinitePi fun _ : β => μ) =
      Measure.infinitePi fun _ : I => μ :=
    Measure.infinitePi_map_restrict' (μ := fun _ : β => μ)
  have hcurry : Measure.map E (Measure.infinitePi fun _ : α => μ) =
      Measure.infinitePi fun _ : I => μ := by
    have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : I => X)
      (μ := fun _ : I => μ) e
    simpa [E] using h
  have hrev : Measure.map E.symm (Measure.infinitePi fun _ : I => μ) =
      Measure.infinitePi fun _ : α => μ := by
    have h := (E.map_apply_eq_iff_map_symm_apply_eq).mp hcurry
    exact h.symm
  rw [hfun, ← Measure.map_map E.symm.measurable hdom_meas, hrestrict, hrev]

/-- Restriction of a non-root urn array to the subtree rooted at child `c`. -/
@[expose] noncomputable def nonrootShift (c : ℕ)
    (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) : List ℕ → ℕ → UrnState × ℕ :=
  fun w => V ⟨c :: w, by simp⟩

/-- Conditional on the root urn, the truncated subtree trajectories at `M` distinct child
indices are i.i.d. with law `bpTrajectoryTrunc ρ hρ ν K 1`. -/
theorem nonroot_shift_bpTrunc_law (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) {M : ℕ}
    (c : Fin M → ℕ) (hc : Function.Injective c) (K : ℕ) :
    (Measure.infinitePi
        fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν).map
      (fun V => fun j : Fin M => simBPTrunc (nonrootShift (c j) V) K 1) =
      Measure.pi (fun _ : Fin M => bpTrajectoryTrunc ρ hρ ν K 1) := by
  let β := {w : List ℕ // w ≠ []}
  let X := ℕ → UrnState × ℕ
  let α := Fin M × List ℕ
  let f : α → β := fun p => ⟨c p.1 :: p.2, by simp⟩
  have hf : Function.Injective f := by
    rintro ⟨j, w⟩ ⟨j', w'⟩ h
    have hval : c j :: w = c j' :: w' := congrArg Subtype.val h
    rcases List.cons.inj hval with ⟨hcj, hw⟩
    have hjj : j = j' := hc hcj
    subst hjj
    subst hw
    rfl
  let F : (β → X) → (α → X) := fun V p => V (f p)
  let H : (α → X) → (Fin M → (ℕ → List ℕ)) :=
    fun W j => simBPTrunc (fun w : List ℕ => W (j, w)) K 1
  let G : (β → X) → (Fin M → (ℕ → List ℕ)) :=
    fun V j => simBPTrunc (nonrootShift (c j) V) K 1
  have hG_eq : G = H ∘ F := by
    funext V j
    simp only [G, H, F, Function.comp_apply]
    congr 1
  have hF_meas : Measurable F :=
    Measurable.of_eval fun p => measurable_pi_apply (f p)
  have hH_meas : Measurable H := by
    refine Measurable.of_eval fun j => ?_
    have har : Measurable fun W : α → X => fun w : List ℕ => W (j, w) :=
      Measurable.of_eval fun w => measurable_pi_apply (j, w)
    exact (measurable_simBPTrunc K 1).comp har
  have hbase := infinitePi_map_comp_injective (μ := urnTrajectory ρ hρ ν) hf
  have hH_law : Measure.map H (Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν) =
      Measure.pi (fun _ : Fin M => bpTrajectoryTrunc ρ hρ ν K 1) := by
    let C := MeasurableEquiv.curry (Fin M) (List ℕ) X
    let coord : (Fin M → (List ℕ → X)) → (Fin M → (ℕ → List ℕ)) :=
      fun ω j => simBPTrunc (ω j) K 1
    have hH_eq : H = coord ∘ C := by
      funext W j
      rfl
    have hcoord_meas : Measurable coord := by
      refine Measurable.of_eval fun j => ?_
      exact (measurable_simBPTrunc K 1).comp (measurable_pi_apply j)
    have hcurry : Measure.map C
        (Measure.infinitePi fun _ : Fin M × List ℕ => urnTrajectory ρ hρ ν) =
        Measure.pi (fun _ : Fin M => urnArrayMeasure ρ hρ ν) := by
      have h := Measure.infinitePi_map_curry
        (μ := fun (_ : Fin M) (_ : List ℕ) => urnTrajectory ρ hρ ν)
      have hc : Measure.map C
          (Measure.infinitePi fun _ : Fin M × List ℕ => urnTrajectory ρ hρ ν) =
          Measure.infinitePi (fun _ : Fin M => urnArrayMeasure ρ hρ ν) := by
        simpa [C, urnArrayMeasure] using h
      rw [hc]
      exact Measure.infinitePi_eq_pi (μ := fun _ : Fin M => urnArrayMeasure ρ hρ ν)
    calc Measure.map H (Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν)
        = Measure.map coord (Measure.map C
            (Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν)) := by
          rw [hH_eq, ← Measure.map_map hcoord_meas C.measurable]
      _ = Measure.map coord (Measure.pi (fun _ : Fin M => urnArrayMeasure ρ hρ ν)) := by
          rw [hcurry]
      _ = Measure.pi (fun _ : Fin M => bpTrajectoryTrunc ρ hρ ν K 1) := by
          have hpi := Measure.pi_map_pi (μ := fun _ : Fin M => urnArrayMeasure ρ hρ ν)
            (f := fun _ : Fin M => fun ar : List ℕ → X => simBPTrunc ar K 1)
            (fun _ => (measurable_simBPTrunc K 1).aemeasurable)
          have hcoord_eq : coord =
              fun ω : Fin M → (List ℕ → X) => fun j : Fin M => simBPTrunc (ω j) K 1 := rfl
          rw [hcoord_eq, hpi]
          congr 1
          funext j
          exact simBPTrunc_law ρ hρ ν K 1
  change Measure.map G (Measure.infinitePi
      fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν) = _
  rw [hG_eq, ← Measure.map_map hH_meas hF_meas, hbase, hH_law]


private lemma simTBRW_treeHeight_le_succ (U : List ℕ → ℕ → UrnState × ℕ) (n : ℕ) :
    treeHeight (simTBRW U n) ≤ treeHeight (simTBRW U (n + 1)) := by
  let j : ℕ :=
    (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
        ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val) + 1)).1.colors -
      (U ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)
        ((simTrace U n).visits ((simTrace U n).addr (simTrace U n).tbrw.2.2.val))).1.colors
  have h := treeHeight_le_treeHeight_grow (simTBRW U n) j
  have heq : treeHeight (grow (simTBRW U n) j) = treeHeight (simTBRW U (n + 1)) := by
    rfl
  rwa [heq] at h

lemma simTBRW_treeHeight_mono (U : List ℕ → ℕ → UrnState × ℕ) :
    Monotone fun n : ℕ => treeHeight (simTBRW U n) :=
  monotone_nat_of_le_succ fun n => simTBRW_treeHeight_le_succ U n

private lemma urnType_le_urnZeroTime_untopD {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (w : List ℕ) (t : ℕ) :
    t ≤ (urnZeroTime (U w) t).untopD 0 := by
  by_cases ht : t = 0
  · subst ht
    simp
  · have htpos : 1 ≤ t := by omega
    have hfin := (hU w).2.2 t
    obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hT' : urnZeroTime (U w) t = (T : WithTop ℕ) := hT.symm
    have hcnt := ((urnZeroTime_eq_coe_iff (U w)).mp hT').1
    have hle : t ≤ T := by
      rw [← hcnt]
      exact urnZeroCount_le_self (U w) T
    have hun : (urnZeroTime (U w) t).untopD 0 = T := by
      rw [hT']
      exact WithTop.untopD_coe 0 T
    rwa [hun]

/-- A positive-type particle in the simulated branching tree at depth `D` at the
`k`-th root-loop time forces the TBRW tree height at that time to be at least `D`. -/
theorem simBPTree_pos_type_treeHeight_ge {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {k n0 D : ℕ} (hk : 1 ≤ k)
    (hτ : rootLoopTime (simTBRW U) k = (n0 : WithTop ℕ))
    {p : List ℕ × ℕ} (hp : p ∈ simBPTree U k D) (hp_pos : 1 ≤ p.2) :
    D ≤ treeHeight (simTBRW U n0) := by
  have hzt_le := urnZeroTime_le_visits_of_rootLoopTime hU hk hτ D p hp
  have htype_le : p.2 ≤ (urnZeroTime (U p.1) p.2).untopD 0 :=
    urnType_le_urnZeroTime_untopD hU p.1 p.2
  have hvis_pos : 0 < (simTrace U n0).visits p.1 := by
    have hpos : 0 < (urnZeroTime (U p.1) p.2).untopD 0 := lt_of_lt_of_le hp_pos htype_le
    exact lt_of_lt_of_le hpos hzt_le
  have hvis_eq := (simTrace_invariants hU n0).2.2.2.2.2.2.1 p.1
  rw [hvis_eq, Finset.card_pos] at hvis_pos
  obtain ⟨t, ht⟩ := hvis_pos
  rw [Finset.mem_filter, Finset.mem_range] at ht
  have haddr : (simTrace U t).addr (simTrace U t).tbrw.2.2.val = p.1 := ht.2
  have hw_eq : walkerDepth (simTBRW U t) = D := by
    change depthAux (simTrace U t).tbrw.2.1 (simTrace U t).tbrw.2.2 = D
    rw [depthAux_eq_addr_length hU t, haddr]
    exact simBPTree_mem_length U k D p hp
  calc D = walkerDepth (simTBRW U t) := hw_eq.symm
    _ ≤ treeHeight (simTBRW U t) := walkerDepth_le_treeHeight _
    _ ≤ treeHeight (simTBRW U n0) := (simTBRW_treeHeight_mono U) ht.1.le

private lemma exists_mem_of_flatMap_ne_nil_local {α β : Type*} {L : List α}
    {f : α → List β} (h : L.flatMap f ≠ []) :
    ∃ a ∈ L, f a ≠ [] := by
  induction L with
  | nil => simp at h
  | cons a rest ih =>
      by_cases ha : f a = []
      · simp only [List.flatMap_cons, ha, List.nil_append] at h
        obtain ⟨b, hb, hne⟩ := ih h
        exact ⟨b, List.mem_cons_of_mem _ hb, hne⟩
      · exact ⟨a, List.mem_cons_self, ha⟩

/-- If generation `d+1` of the simulated branching tree is nonempty, some parent in
generation `d` has positive draw-count type. -/
lemma exists_pos_type_of_simBPTree_succ_nonempty {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (k d : ℕ)
    (hne : simBPTree U k (d + 1) ≠ []) :
    ∃ p ∈ simBPTree U k d, 1 ≤ p.2 := by
  classical
  rw [simBPTree_succ_eq_flatMap_treeStep] at hne
  obtain ⟨p, hp_mem, hstep_ne⟩ := exists_mem_of_flatMap_ne_nil_local hne
  refine ⟨p, hp_mem, ?_⟩
  rcases p with ⟨w, t⟩
  by_contra hlt
  have ht0 : t = 0 := by omega
  subst ht0
  apply hstep_ne
  dsimp only [treeStep]
  have hN0 : urnColorsAtZeroTime (U w) 0 = 0 :=
    urnColorsAtZeroTime_zero_of_init (hU w).1
  simp [hN0]


private lemma exists_of_mem_of_sublistForall₂ {α β : Type*} {R : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.SublistForall₂ R l₁ l₂) {a : α}
    (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons rab _ ih =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨_, List.mem_cons_self, rab⟩
      · obtain ⟨b, hb, hrab⟩ := ih ha'
        exact ⟨b, List.mem_cons_of_mem _ hb, hrab⟩
  | cons_right _ ih =>
      obtain ⟨b, hb, hrab⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hrab⟩

/-- Nonemptiness of `simBP` is monotone in the starting type. -/
lemma simBP_nonempty_mono_type {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {i j d : ℕ} (hij : i ≤ j) (hne : simBP U i d ≠ []) :
    simBP U j d ≠ [] := by
  intro hnil
  have hnilT : simBPTree U j d = [] := by
    unfold simBP at hnil
    exact List.map_eq_nil_iff.mp hnil
  have hdom := simBPTree_sublistForall₂_of_le hU hij d
  have htree_ne : simBPTree U i d ≠ [] := by
    intro hnil_i
    apply hne
    unfold simBP
    rw [hnil_i]
    simp
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ htree_ne
  obtain ⟨q, hq, _⟩ := exists_of_mem_of_sublistForall₂ hdom hp
  rw [hnilT] at hq
  simp at hq

/-- A particle in a root-child shifted subtree embeds into the original tree. -/
lemma simBPTree_mem_prefix_root_child {U : List ℕ → ℕ → UrnState × ℕ}
    {k c d : ℕ} (hc1 : 1 ≤ c) (hcN : c ≤ urnColorsAtZeroTime (U []) k)
    {p : List ℕ × ℕ}
    (hp : p ∈ simBPTree (shiftUrnArray [c] U) (urnDrawCountAtZeroTime (U []) k c) d) :
    ([c] ++ p.1, p.2) ∈ simBPTree U k (d + 1) := by
  classical
  let m : ℕ := c - 1
  have hc_eq : m + 1 = c := by omega
  have hmN : m < urnColorsAtZeroTime (U []) k := by omega
  have h := simBPTree_eq_flatMap_root U k d
  rw [h, List.mem_flatMap]
  have hroot : ([m + 1], urnDrawCountAtZeroTime (U []) k (m + 1)) ∈ simBPTree U k 1 := by
    rw [simBPTree_one, List.mem_map]
    exact ⟨m, List.mem_range.mpr hmN, rfl⟩
  refine ⟨([m + 1], urnDrawCountAtZeroTime (U []) k (m + 1)), hroot, ?_⟩
  have hp' : p ∈ simBPTree (shiftUrnArray [m + 1] U)
      (urnDrawCountAtZeroTime (U []) k (m + 1)) d := by
    simpa [hc_eq] using hp
  simp only [prefixPairs, List.mem_map]
  refine ⟨p, hp', ?_⟩
  simp [hc_eq]

/-- If at least `k` root loops occurred by time `n`, the `k`-th root-loop time is
finite and at most `n`. -/
lemma rootLoopTime_le_of_le_rootLoopCount {x : ℕ → TBRWState} {k n : ℕ}
    (hk : k ≤ rootLoopCount x n) :
    rootLoopTime x k ≠ ⊤ ∧ (rootLoopTime x k).untopD 0 ≤ n := by
  classical
  obtain ⟨t, htn, htc⟩ := exists_rootLoopCount_eq_of_le x n k hk
  have hex : ∃ m, rootLoopCount x m = k := ⟨t, htc⟩
  have hne : rootLoopTime x k ≠ ⊤ := by
    unfold rootLoopTime
    rw [dite_true' hex]
    exact WithTop.coe_ne_top
  obtain ⟨t0, ht0⟩ := WithTop.ne_top_iff_exists.mp hne
  have hfind : Nat.find hex = t0 := by
    have := ht0
    unfold rootLoopTime at this
    rw [dite_true' hex] at this
    exact WithTop.coe_inj.mp this.symm
  have hmin : Nat.find hex ≤ t := Nat.find_min' hex htc
  have hun : (rootLoopTime x k).untopD 0 = t0 := by rw [← ht0]; rfl
  exact ⟨hne, by rw [hun, ← hfind]; exact hmin.trans htn⟩


/-- Joint law of `M` independent shifted full branching-process trajectories. -/
lemma nonroot_shifts_simBP_pi_law (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) {M : ℕ}
    (c : Fin M → ℕ) (hc : Function.Injective c) (k : ℕ) :
    (Measure.infinitePi
        fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν).map
      (fun V => fun j : Fin M => simBP (nonrootShift (c j) V) k) =
      Measure.pi (fun _ : Fin M => bpTrajectory ρ hρ ν k) := by
  let β := {w : List ℕ // w ≠ []}
  let X := ℕ → UrnState × ℕ
  let α := Fin M × List ℕ
  let f : α → β := fun p => ⟨c p.1 :: p.2, by simp⟩
  have hf : Function.Injective f := by
    rintro ⟨j, w⟩ ⟨j', w'⟩ h
    have hval : c j :: w = c j' :: w' := congrArg Subtype.val h
    rcases List.cons.inj hval with ⟨hcj, hw⟩
    have hjj : j = j' := hc hcj
    subst hjj
    subst hw
    rfl
  let F : (β → X) → (α → X) := fun V p => V (f p)
  let H : (α → X) → (Fin M → (ℕ → List ℕ)) :=
    fun W j => simBP (fun w : List ℕ => W (j, w)) k
  let G : (β → X) → (Fin M → (ℕ → List ℕ)) :=
    fun V j => simBP (nonrootShift (c j) V) k
  have hG_eq : G = H ∘ F := by
    funext V j
    simp only [G, H, F, Function.comp_apply]
    congr 1
  have hF_meas : Measurable F :=
    Measurable.of_eval fun p => measurable_pi_apply (f p)
  have hH_meas : Measurable H := by
    refine Measurable.of_eval fun j => ?_
    have har : Measurable fun W : α → X => fun w : List ℕ => W (j, w) :=
      Measurable.of_eval fun w => measurable_pi_apply (j, w)
    exact (measurable_simBP k).comp har
  have hbase := infinitePi_map_comp_injective (μ := urnTrajectory ρ hρ ν) hf
  have hH_law : Measure.map H (Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν) =
      Measure.pi (fun _ : Fin M => bpTrajectory ρ hρ ν k) := by
    let C := MeasurableEquiv.curry (Fin M) (List ℕ) X
    let coord : (Fin M → (List ℕ → X)) → (Fin M → (ℕ → List ℕ)) :=
      fun ω j => simBP (ω j) k
    have hH_eq : H = coord ∘ C := by
      funext W j
      rfl
    have hcoord_meas : Measurable coord := by
      refine Measurable.of_eval fun j => ?_
      exact (measurable_simBP k).comp (measurable_pi_apply j)
    have hcurry : Measure.map C
        (Measure.infinitePi fun _ : Fin M × List ℕ => urnTrajectory ρ hρ ν) =
        Measure.pi (fun _ : Fin M => urnArrayMeasure ρ hρ ν) := by
      have h := Measure.infinitePi_map_curry
        (μ := fun (_ : Fin M) (_ : List ℕ) => urnTrajectory ρ hρ ν)
      have hc : Measure.map C
          (Measure.infinitePi fun _ : Fin M × List ℕ => urnTrajectory ρ hρ ν) =
          Measure.infinitePi (fun _ : Fin M => urnArrayMeasure ρ hρ ν) := by
        simpa [C, urnArrayMeasure] using h
      rw [hc]
      exact Measure.infinitePi_eq_pi (μ := fun _ : Fin M => urnArrayMeasure ρ hρ ν)
    calc Measure.map H (Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν)
        = Measure.map coord (Measure.map C
            (Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν)) := by
          rw [hH_eq, ← Measure.map_map hcoord_meas C.measurable]
      _ = Measure.map coord (Measure.pi (fun _ : Fin M => urnArrayMeasure ρ hρ ν)) := by
          rw [hcurry]
      _ = Measure.pi (fun _ : Fin M => bpTrajectory ρ hρ ν k) := by
          have hpi := Measure.pi_map_pi (μ := fun _ : Fin M => urnArrayMeasure ρ hρ ν)
            (f := fun _ : Fin M => fun ar : List ℕ → X => simBP ar k)
            (fun _ => (measurable_simBP k).aemeasurable)
          have hcoord_eq : coord =
              fun ω : Fin M → (List ℕ → X) => fun j : Fin M => simBP (ω j) k := rfl
          rw [hcoord_eq, hpi]
          congr 1
          funext j
          exact simBP_law ρ hρ ν k
  change Measure.map G (Measure.infinitePi
      fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν) = _
  rw [hG_eq, ← Measure.map_map hH_meas hF_meas, hbase, hH_law]


/-- Deterministic occupation-time bound: before the `k`-th root loop, the number
of times `< n` at which the walker has depth `< H` is at most
`2 * ∑_{d < H+1} |Z_d(k)|` for the coupled branching process started at type `k`. -/
theorem simTBRW_occupation_depth_lt_le
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) {k H n : ℕ}
    (hn : rootLoopCount (simTBRW U) n < k) :
    ((Finset.range n).filter fun t => walkerDepth (simTBRW U t) < H).card
      ≤ 2 * ∑ d ∈ Finset.range (H + 1), (simBP U k d).sum := by
  classical
  rcases simTrace_invariants hU n with
    ⟨hinj, hpar, hroot, hchlen, hchspec, haddr_bd, hvis, hret⟩
  have hbound := simTBRW_rootLoop_visits_bound hU k n hn
  let S : Finset (List ℕ) :=
    (Finset.range H).biUnion fun d => ((simBPTree U k d).map Prod.fst).toFinset
  have hS_len_lt : ∀ w ∈ S, w.length < H := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    rcases hw with ⟨d, hd, hmem⟩
    rw [Finset.mem_range] at hd
    rw [List.mem_toFinset, List.mem_map] at hmem
    rcases hmem with ⟨p, hp, rfl⟩
    have hlen := simBPTree_mem_length U k d p hp
    omega
  have hwalker_len : ∀ t : ℕ,
      walkerDepth (simTBRW U t) =
        ((simTrace U t).addr (simTrace U t).tbrw.2.2.val).length := by
    intro t
    simpa [simTBRW, walkerDepth] using
      depthAux_eq_addr_length hU t (simTrace U t).tbrw.2.2
  have hmap_mem : ∀ t ∈ (Finset.range n).filter fun t =>
      walkerDepth (simTBRW U t) < H,
      (simTrace U t).addr (simTrace U t).tbrw.2.2.val ∈ S := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    rcases ht with ⟨htn, htdepth⟩
    set w := (simTrace U t).addr (simTrace U t).tbrw.2.2.val
    have hlen_lt : w.length < H := by
      have hlen : walkerDepth (simTBRW U t) = w.length := by
        simpa [w] using hwalker_len t
      omega
    have hvis_pos : 0 < (simTrace U n).visits w := by
      rw [hvis w, Finset.card_pos]
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htn, rfl⟩⟩
    have hmem_tree : w ∈ (simBPTree U k w.length).map Prod.fst := by
      by_contra hnot
      have hzero := (hbound.2 w.length).2 w rfl hnot
      rw [hzero] at hvis_pos
      exact lt_irrefl _ hvis_pos
    rw [Finset.mem_biUnion]
    refine ⟨w.length, Finset.mem_range.mpr hlen_lt, ?_⟩
    exact List.mem_toFinset.mpr hmem_tree
  have hfiber : ∀ w ∈ S,
      ((Finset.range n).filter fun t => walkerDepth (simTBRW U t) < H).filter
          (fun t => (simTrace U t).addr (simTrace U t).tbrw.2.2.val = w) =
        (Finset.range n).filter
          (fun t => (simTrace U t).addr (simTrace U t).tbrw.2.2.val = w) := by
    intro w hw
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      exact ⟨h.1.1, h.2⟩
    · rintro ⟨htn, htw⟩
      refine ⟨⟨htn, ?_⟩, htw⟩
      have hlen_lt := hS_len_lt w hw
      have hlen := hwalker_len t
      rw [htw] at hlen
      omega
  have hLHS_eq : ((Finset.range n).filter fun t =>
        walkerDepth (simTBRW U t) < H).card =
      ∑ w ∈ S, (simTrace U n).visits w := by
    rw [Finset.card_eq_sum_card_fiberwise hmap_mem]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hfiber w hw]
    exact (hvis w).symm
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range H)
      (fun d => ((simBPTree U k d).map Prod.fst).toFinset) := by
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [List.mem_toFinset, List.mem_map] at hw1 hw2
    rcases hw1 with ⟨p₁, hp₁, rfl⟩
    rcases hw2 with ⟨p₂, hp₂, heq⟩
    have hlen1 := simBPTree_mem_length U k d₁ p₁ hp₁
    have hlen2 := simBPTree_mem_length U k d₂ p₂ hp₂
    rw [heq] at hlen2
    omega
  have hS_sum : ∑ w ∈ S, (simTrace U n).visits w =
      ∑ d ∈ Finset.range H,
        ((simBPTree U k d).map fun p => (simTrace U n).visits p.1).sum := by
    dsimp only [S]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have hnd : ((simBPTree U k d).map Prod.fst).Nodup := simBPTree_nodup U k d
      rw [List.sum_toFinset _ hnd, List.map_map]
      rfl
    · intro d₁ hd₁ d₂ hd₂ hne
      exact hdisj (Finset.mem_coe.mpr hd₁) (Finset.mem_coe.mpr hd₂) hne
  have hvis_le_untop : ∑ w ∈ S, (simTrace U n).visits w ≤
      ∑ d ∈ Finset.range H,
        ((simBPTree U k d).map fun p =>
          (urnZeroTime (U p.1) p.2).untopD 0).sum := by
    rw [hS_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    exact list_sum_map_le _ _ _ fun p hp => (hbound.2 d).1 p hp
  have h_untop : ∀ d : ℕ,
      ((simBPTree U k d).map fun p =>
          (urnZeroTime (U p.1) p.2).untopD 0).sum =
        (simBP U k d).sum + (simBP U k (d + 1)).sum := by
    intro d
    have h_eq : (simBPTree U k d).map (fun p =>
        (urnZeroTime (U p.1) p.2).untopD 0) =
        (simBPTree U k d).map (fun p => p.2 +
          ((List.range (urnColorsAtZeroTime (U p.1) p.2)).map
            fun m => urnDrawCountAtZeroTime (U p.1) p.2 (m + 1)).sum) := by
      refine List.map_congr_left fun p _ => ?_
      rw [urnZeroTime_untopD_eq (hU p.1).1 (hU p.1).2.1 (hU p.1).2.2 p.2]
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rw [h_eq, List.sum_map_add]
    congr 1
    have hbp_next : simBP U k (d + 1) =
        ((simBPTree U k d).map fun p =>
          (List.range (urnColorsAtZeroTime (U p.1) p.2)).map
            fun m => urnDrawCountAtZeroTime (U p.1) p.2 (m + 1)).flatten := by
      simp [simBP, simBPTree, List.flatMap_def, Function.comp_def]
    rw [hbp_next, List.sum_flatten, List.map_map]
    rfl
  have hsum_eq :
      ∑ d ∈ Finset.range H,
          ((simBPTree U k d).map fun p =>
            (urnZeroTime (U p.1) p.2).untopD 0).sum =
        (∑ d ∈ Finset.range H, (simBP U k d).sum) +
          ∑ d ∈ Finset.range H, (simBP U k (d + 1)).sum := by
    simp_rw [h_untop, Finset.sum_add_distrib]
  have hfirst_le : ∑ d ∈ Finset.range H, (simBP U k d).sum ≤
      ∑ d ∈ Finset.range (H + 1), (simBP U k d).sum :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ H))
      (fun _ _ _ => Nat.zero_le _)
  have hsecond_le : ∑ d ∈ Finset.range H, (simBP U k (d + 1)).sum ≤
      ∑ d ∈ Finset.range (H + 1), (simBP U k d).sum := by
    rw [Finset.sum_range_succ' (f := fun d => (simBP U k d).sum)]
    exact Nat.le_add_right _ _
  calc ((Finset.range n).filter fun t =>
          walkerDepth (simTBRW U t) < H).card
      = ∑ w ∈ S, (simTrace U n).visits w := hLHS_eq
    _ ≤ ∑ d ∈ Finset.range H,
          ((simBPTree U k d).map fun p =>
            (urnZeroTime (U p.1) p.2).untopD 0).sum := hvis_le_untop
    _ = (∑ d ∈ Finset.range H, (simBP U k d).sum) +
          ∑ d ∈ Finset.range H, (simBP U k (d + 1)).sum := hsum_eq
    _ ≤ (∑ d ∈ Finset.range (H + 1), (simBP U k d).sum) +
          ∑ d ∈ Finset.range (H + 1), (simBP U k d).sum :=
        Nat.add_le_add hfirst_le hsecond_le
    _ = 2 * ∑ d ∈ Finset.range (H + 1), (simBP U k d).sum := by ring

end EJP.P25_EJP1460

