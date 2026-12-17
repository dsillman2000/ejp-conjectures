module

public import EJP.P25_EJP1460.TBRWCoupling
public import EJP.P25_EJP1460.TBRWVolumeTransfer

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-!
# Even/odd root-subtree decomposition (Step 5C, Question 1.5)

Deterministic definitions and local-time identities for the even/odd
root-child parity split used in the fixed-time lower bound for
`Question_1_5_walker_depth`.
-/

/-- The addresses in the root-child parity class `b`: the first child index has
parity `b` (odd for `b = true`, even for `b = false`). The root address `[]`
is in neither class. -/
@[expose] def isSide (b : Bool) (w : List ℕ) : Prop :=
  ∃ c w', w = (2 * c + if b then 1 else 0) :: w'

lemma not_isSide_nil (b : Bool) : ¬ isSide b [] := by
  intro h
  rcases h with ⟨c, w', hw⟩
  simp at hw

lemma not_isSide_true_and_false (w : List ℕ) :
    ¬ (isSide true w ∧ isSide false w) := by
  rintro ⟨⟨c₁, w₁, h₁⟩, ⟨c₂, w₂, h₂⟩⟩
  rw [h₁] at h₂
  simp only [ite_true] at h₂
  have hcons := List.cons.inj h₂
  have hpar : 2 * c₁ + 1 = 2 * c₂ := hcons.1
  omega

lemma isSide_or_not (b : Bool) (w : List ℕ) :
    ¬ isSide b w ∨ ¬ isSide (!b) w := by
  cases b
  · simp only [Bool.not_false]
    by_cases h : isSide false w
    · right
      intro ht
      exact not_isSide_true_and_false w ⟨ht, h⟩
    · exact Or.inl h
  · simp only [Bool.not_true]
    by_cases h : isSide true w
    · right
      intro hf
      exact not_isSide_true_and_false w ⟨h, hf⟩
    · exact Or.inl h

/-- Visits update by one exactly when the current address equals `w`. -/
lemma simTrace_visits_succ (U : List ℕ → ℕ → UrnState × ℕ) (n : ℕ) (w : List ℕ) :
    (simTrace U (n + 1)).visits w =
      (simTrace U n).visits w +
        if (simTrace U n).addr (simTrace U n).tbrw.2.2.val = w then 1 else 0 := by
  change (simStep U (simTrace U n)).visits w = _
  dsimp only [simStep]
  by_cases h : w = (simTrace U n).addr (simTrace U n).tbrw.2.2.val
  · have hrev : (simTrace U n).addr (simTrace U n).tbrw.2.2.val = w := h.symm
    simp only [h]
    have : (simTrace U n).addr (simTrace U n).tbrw.2.2.val = w := hrev
    simp [hrev]
  · have hrev : (simTrace U n).addr (simTrace U n).tbrw.2.2.val ≠ w := Ne.symm h
    simp only [h, hrev, ↓reduceIte, add_zero]

lemma simEntries_mono (U : List ℕ → ℕ → UrnState × ℕ) (w : List ℕ) :
    Monotone fun n => simEntries U w n := by
  classical
  intro n m hnm
  change simEntries U w n ≤ simEntries U w m
  classical
  unfold simEntries
  refine Finset.card_le_card ?_
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hx.1).trans_le hnm), hx.2⟩

lemma simReturns_mono (U : List ℕ → ℕ → UrnState × ℕ) (w : List ℕ) :
    Monotone fun n => simReturns U w n := by
  classical
  intro n m hnm
  change simReturns U w n ≤ simReturns U w m
  classical
  unfold simReturns
  refine Finset.card_le_card ?_
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hx.1).trans_le hnm), hx.2⟩

lemma walkerDepth_simTBRW_eq_addr_length {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (n : ℕ) :
    walkerDepth (simTBRW U n) =
      ((simTrace U n).addr (simTrace U n).tbrw.2.2.val).length := by
  simpa [simTBRW, walkerDepth] using
    depthAux_eq_addr_length hU n (simTrace U n).tbrw.2.2

/-- Walker depth at time `n` is at most `n`. -/
lemma walkerDepth_simTBRW_le_time {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (n : ℕ) :
    walkerDepth (simTBRW U n) ≤ n := by
  induction n with
  | zero =>
      have h0 : simTBRW U 0 = initialState := rfl
      rw [h0, walkerDepth_initialState]
  | succ n ih =>
      rw [walkerDepth_simTBRW_eq_addr_length hU (n + 1),
        walkerDepth_simTBRW_eq_addr_length hU n] at *
      rcases simTrace_step_addr hU n with ⟨_, hdrop⟩ | ⟨_, happ⟩
      · have hlen : ((simTrace U (n + 1)).addr
            (simTrace U (n + 1)).tbrw.2.2.val).length =
            ((simTrace U n).addr (simTrace U n).tbrw.2.2.val).length - 1 := by
          rw [hdrop, List.length_dropLast]
        omega
      · have hlen : ((simTrace U (n + 1)).addr
            (simTrace U (n + 1)).tbrw.2.2.val).length =
            ((simTrace U n).addr (simTrace U n).tbrw.2.2.val).length + 1 := by
          rw [happ, List.length_append]
          simp
        omega

/-- **Closed-subtree visit identity.** If at time `n` the walker is not inside
the subtree rooted at a non-root address `w`, then the total number of visits
to `w` equals the first time the urn at `w` has seen `simEntries U w n` zero
draws. -/
lemma visits_eq_urnZeroTime_of_closed {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {w : List ℕ} (hw : w ≠ []) {n : ℕ}
    (hclosed : ¬ w <+: (simTrace U n).addr (simTrace U n).tbrw.2.2.val) :
    (simTrace U n).visits w =
      (urnZeroTime (U w) (simEntries U w n)).untopD 0 := by
  classical
  obtain ⟨hinj, hpar, hroot, hchlen, hchspec, haddr_bd, hvis, hret⟩ :=
    simTrace_invariants hU n
  have hbal := simEntries_eq_simReturns_add_indicator hU hw n
  have hent_ret : simEntries U w n = simReturns U w n := by
    simp only [hclosed, ↓reduceIte, add_zero] at hbal
    exact hbal
  have hret_eq : simReturns U w n = urnZeroCount (U w) ((simTrace U n).visits w) :=
    hret w hw
  have hy_eq : simEntries U w n = urnZeroCount (U w) ((simTrace U n).visits w) := by
    rw [hent_ret, hret_eq]
  set v := (simTrace U n).visits w
  set y := simEntries U w n
  have hfin : urnZeroTime (U w) y ≠ ⊤ := (hU w).2.2 y
  obtain ⟨τ, hτeq⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hτspec : urnZeroCount (U w) τ = y ∧
      ∀ k < τ, urnZeroCount (U w) k ≠ y :=
    (urnZeroTime_eq_coe_iff (U w)).mp hτeq.symm
  have hun : (urnZeroTime (U w) y).untopD 0 = τ := by
    rw [← hτeq]
    rfl
  rw [hun]
  -- compare `v` and `τ`
  have hvzero : urnZeroCount (U w) v = y := hy_eq.symm
  apply le_antisymm
  · by_contra hle
    have hτltv : τ < v := Nat.lt_of_not_ge hle
    -- find a time `s < n` with `addr_s = w` and `visits_w(s) = τ`
    have hex : ∃ t : ℕ, τ < (simTrace U t).visits w := ⟨n, by simpa [v] using hτltv⟩
    let t := Nat.find hex
    have ht_spec : τ < (simTrace U t).visits w := Nat.find_spec hex
    have ht_min : ∀ k < t, ¬ τ < (simTrace U k).visits w :=
      fun k hk => Nat.find_min hex hk
    have ht_pos : 0 < t := by
      by_contra ht0
      have ht_eq : t = 0 := by omega
      rw [ht_eq] at ht_spec
      simp [simTrace, simInit] at ht_spec
    have ht_le_n : t ≤ n := Nat.find_min' hex (by simpa [v] using hτltv)
    have hstep := simTrace_visits_succ U (t - 1) w
    have ht_pred : t - 1 + 1 = t := by omega
    rw [ht_pred] at hstep
    have hprev_le : (simTrace U (t - 1)).visits w ≤ τ := by
      by_contra hgt
      have := ht_min (t - 1) (by omega)
      omega
    have hs_addr : (simTrace U (t - 1)).addr
        (simTrace U (t - 1)).tbrw.2.2.val = w := by
      by_contra hne
      have hith := hstep
      simp only [hne, ite_false, add_zero] at hith
      omega
    have hs_visits : (simTrace U (t - 1)).visits w = τ := by
      have hith : (simTrace U t).visits w =
          (simTrace U (t - 1)).visits w + 1 := by
        have h' := hstep
        simp only [hs_addr, ↓reduceIte] at h'
        exact h'
      omega
    let s := t - 1
    have hs_lt_n : s < n := by omega
    have hs_prefix : w <+: (simTrace U s).addr (simTrace U s).tbrw.2.2.val := by
      rw [hs_addr]
    have hbal_s := simEntries_eq_simReturns_add_indicator hU hw s
    simp only [hs_prefix, ↓reduceIte] at hbal_s
    have hret_s : simReturns U w s = urnZeroCount (U w) ((simTrace U s).visits w) :=
      (simTrace_invariants hU s).2.2.2.2.2.2.2 w hw
    rw [hret_s, hs_visits, hτspec.1] at hbal_s
    have hbal_s' : simEntries U w s = y + 1 := by simpa [y] using hbal_s
    have hmono : simEntries U w s ≤ simEntries U w n :=
      (simEntries_mono U w) hs_lt_n.le
    have hydef : simEntries U w n = y := rfl
    omega
  · have hmono := urnZeroCount_le_self (U w) v
    have hzero_le : y ≤ v := by omega
    by_cases hy0 : y = 0
    · have hτ0 : τ = 0 := by
        by_contra hne
        have hpos : 0 < τ := by omega
        exact hτspec.2 0 hpos (by simp [hy0])
      omega
    · have hypos : 1 ≤ y := by omega
      have hle : urnZeroTime (U w) y ≤ (v : WithTop ℕ) :=
        (urnZeroTime_le_coe_iff (U w) hypos).mpr ⟨v, le_rfl, hvzero⟩
      have hfin_un : urnZeroTime (U w) y = (τ : WithTop ℕ) := hτeq.symm
      rw [hfin_un] at hle
      exact WithTop.coe_le_coe.mp hle

/-- Total visits before time `n` to addresses beginning with the root child `c`. -/
@[expose] noncomputable def subtreeVisits
    (U : List ℕ → ℕ → UrnState × ℕ) (c n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun t =>
    [c] <+: (simTrace U t).addr (simTrace U t).tbrw.2.2.val).card

/-- Forward inclusion: every node in the branching tree of a closed root-child
subtree corresponds to an actually visited address, with type equal to its entry
count and visits equal to its urn zero time. -/
lemma closedSubtree_tree_node_entries {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {c : ℕ} (hc : 1 ≤ c) {n : ℕ}
    (hclosed : ¬ [c] <+: (simTrace U n).addr (simTrace U n).tbrw.2.2.val)
    (d : ℕ) :
    ∀ p ∈ simBPTree (shiftUrnArray [c] U)
        (urnColorCount (U []) ((simTrace U n).visits []) c) d,
      simEntries U ([c] ++ p.1) n = p.2 ∧
      (simTrace U n).visits ([c] ++ p.1) =
        (urnZeroTime (shiftUrnArray [c] U p.1) p.2).untopD 0 := by
  induction d with
  | zero =>
      intro p hp
      simp only [simBPTree, List.mem_singleton] at hp
      subst hp
      have hc_eq : c - 1 + 1 = c := by omega
      have hent_c : simEntries U [c] n =
          urnColorCount (U []) ((simTrace U n).visits []) c := by
        have h := simEntries_eq_urnColorCount hU [] (c - 1) n
        simpa [hc_eq] using h
      constructor
      · simpa using hent_c
      · have hw : ([c] : List ℕ) ≠ [] := by simp
        have hcl : ¬ ([c] : List ℕ) <+: (simTrace U n).addr (simTrace U n).tbrw.2.2.val := by
          intro h
          apply hclosed
          simpa using h
        have h := visits_eq_urnZeroTime_of_closed hU hw hcl
        rw [hent_c] at h
        simpa [shiftUrnArray] using h
  | succ d ih =>
      intro p hp
      simp only [simBPTree, List.mem_flatMap, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨w, type⟩, hwmem, m, hm, hp_eq⟩
      cases hp_eq
      obtain ⟨hent, hvis⟩ := ih (w, type) hwmem
      constructor
      · dsimp only
        have hsplit : ([c] ++ (w ++ [m + 1])) = (([c] ++ w) ++ [m + 1]) := by simp
        change simEntries U ([c] ++ (w ++ [m + 1])) n = urnDrawCountAtZeroTime
          (shiftUrnArray [c] U w) type (m + 1)
        rw [hsplit, simEntries_eq_urnColorCount hU ([c] ++ w) m n]
        have hvis' := hvis
        change (simTrace U n).visits ([c] ++ w) =
          (urnZeroTime (U ([c] ++ w)) type).untopD 0 at hvis'
        rw [hvis']
        rfl
      · have hfull : ([c] ++ (w ++ [m + 1])) ≠ [] := by simp
        have hcl : ¬ ([c] ++ (w ++ [m + 1])) <+:
            (simTrace U n).addr (simTrace U n).tbrw.2.2.val := by
          intro h
          apply hclosed
          have : ([c] ++ (w ++ [m + 1])) <+:
              (simTrace U n).addr (simTrace U n).tbrw.2.2.val := h
          -- prefix of prefix
          have hcpref : ([c] : List ℕ) <+: ([c] ++ (w ++ [m + 1])) :=
            List.prefix_append [c] _
          exact hcpref.trans h
        have hvisit := visits_eq_urnZeroTime_of_closed hU hfull hcl
        have hent_child : simEntries U ([c] ++ (w ++ [m + 1])) n =
            urnDrawCountAtZeroTime (shiftUrnArray [c] U w) type (m + 1) := by
          have hsplit : ([c] ++ (w ++ [m + 1])) = (([c] ++ w) ++ [m + 1]) := by
            simp
          change simEntries U ([c] ++ (w ++ [m + 1])) n = _
          rw [hsplit, simEntries_eq_urnColorCount hU ([c] ++ w) m n]
          have hvis' := hvis
          change (simTrace U n).visits ([c] ++ w) =
            (urnZeroTime (U ([c] ++ w)) type).untopD 0 at hvis'
          rw [hvis']
          rfl
        rw [hvisit, hent_child]
        rfl

private lemma prefix_append_singleton_iff {w x : List ℕ} {c : ℕ} :
    w <+: x ++ [c] ↔ w <+: x ∨ w = x ++ [c] := by
  constructor
  · intro h
    have hlen : w.length ≤ x.length + 1 := by simpa using h.length_le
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

/-- If a nonempty address is a prefix of the walker's address at time `t`, then the
walker was exactly at that address at some time `≤ t`. -/
lemma exists_time_addr_eq_of_prefix {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {p : List ℕ} (hp : p ≠ []) :
    ∀ t : ℕ, p <+: (simTrace U t).addr (simTrace U t).tbrw.2.2.val →
      ∃ s ≤ t, (simTrace U s).addr (simTrace U s).tbrw.2.2.val = p := by
  intro t
  induction t with
  | zero =>
      intro h
      have h0 : (simTrace U 0).addr (simTrace U 0).tbrw.2.2.val = [] := rfl
      rw [h0] at h
      exact absurd (List.prefix_nil.mp h) hp
  | succ t ih =>
      intro h
      rcases simTrace_step_addr hU t with ⟨hd0, hdrop⟩ | ⟨hdne, happ⟩
      · have hpref_drop : p <+: ((simTrace U t).addr
            (simTrace U t).tbrw.2.2.val).dropLast := by
          simpa [hdrop] using h
        have hpref : p <+: (simTrace U t).addr (simTrace U t).tbrw.2.2.val :=
          hpref_drop.trans (List.dropLast_prefix _)
        obtain ⟨s, hst, hseq⟩ := ih hpref
        exact ⟨s, Nat.le_succ_of_le hst, hseq⟩
      · rw [happ] at h
        rcases prefix_append_singleton_iff.mp h with hpref | heq
        · obtain ⟨s, hst, hseq⟩ := ih hpref
          exact ⟨s, Nat.le_succ_of_le hst, hseq⟩
        · have haddr : (simTrace U (t + 1)).addr (simTrace U (t + 1)).tbrw.2.2.val =
            (simTrace U t).addr (simTrace U t).tbrw.2.2.val ++
              [(U ((simTrace U t).addr (simTrace U t).tbrw.2.2.val)
                ((simTrace U t).visits ((simTrace U t).addr
                  (simTrace U t).tbrw.2.2.val) + 1)).2] := happ
          refine ⟨t + 1, le_rfl, ?_⟩
          rw [haddr]
          exact heq.symm

/-- Every entry of a walker address after time `0` is a positive child index. -/
lemma simTrace_addr_elements_pos {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) :
    ∀ t : ℕ, ∀ j ∈ (simTrace U t).addr (simTrace U t).tbrw.2.2.val, 1 ≤ j := by
  intro t
  induction t with
  | zero =>
      intro j hj
      simp [simTrace, simInit] at hj
  | succ t ih =>
      intro j hj
      rcases simTrace_step_addr hU t with ⟨hd0, hdrop⟩ | ⟨hdne, happ⟩
      · rw [hdrop] at hj
        have hsub : ((simTrace U t).addr
            (simTrace U t).tbrw.2.2.val).dropLast <+:
            (simTrace U t).addr (simTrace U t).tbrw.2.2.val :=
          List.dropLast_prefix _
        obtain ⟨r, hr⟩ := hsub
        have hj' : j ∈ (simTrace U t).addr (simTrace U t).tbrw.2.2.val := by
          rw [← hr]
          exact List.mem_append_left r hj
        exact ih j hj'
      · rw [happ] at hj
        rw [List.mem_append] at hj
        rcases hj with hj | hj
        · exact ih j hj
        · simp at hj
          omega

lemma exists_time_addr_eq_of_urnColorCount_pos {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {w : List ℕ} {n i : ℕ}
    (hpos : 0 < urnColorCount (U w) ((simTrace U n).visits w) i) :
    ∃ t < n, (simTrace U t).addr (simTrace U t).tbrw.2.2.val = w := by
  classical
  have hv : 0 < (simTrace U n).visits w := by
    by_contra hnot
    have hv0 : (simTrace U n).visits w = 0 := by omega
    rw [hv0] at hpos
    simp [urnColorCount] at hpos
  have hcard := (simTrace_invariants hU n).2.2.2.2.2.2.1 w
  rw [hcard, Finset.card_pos] at hv
  obtain ⟨t, ht⟩ := hv
  rw [Finset.mem_filter, Finset.mem_range] at ht
  exact ⟨t, ht.1, ht.2⟩

lemma colorIndex_le_urnColorsAtZeroTime {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (w : List ℕ) {k i : ℕ}
    (hpos : 0 < urnColorCount (U w) ((urnZeroTime (U w) k).untopD 0) i) :
    i ≤ urnColorsAtZeroTime (U w) k := by
  classical
  let T := (urnZeroTime (U w) k).untopD 0
  unfold urnColorCount at hpos
  rw [Finset.card_pos] at hpos
  rcases hpos with ⟨m, hmem⟩
  simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
  rcases hmem with ⟨hmIcc, hdraw⟩
  have hm1 : 1 ≤ m := hmIcc.1
  have hmT : m ≤ T := hmIcc.2
  have hm_eq : (m - 1) + 1 = m := by omega
  have hlt_colors : (U w m).2 < (U w m).1.colors := by
    have h := (hU w).2.1 (m - 1)
    rw [hm_eq] at h
    exact h.2
  have hcol_mono : (U w m).1.colors ≤ (U w T).1.colors := by
    have hmono : ∀ a b : ℕ, a ≤ b → (U w a).1.colors ≤ (U w b).1.colors := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans ((hU w).2.1 _).1
    exact hmono m T hmT
  have hC : urnColorsAtZeroTime (U w) k = (U w T).1.colors - 1 := by
    dsimp only [urnColorsAtZeroTime, T]
  rw [hC]
  have hdraw_eq : (U w m).2 = i := hdraw
  have : i < (U w T).1.colors := by linarith
  omega

lemma simEntries_rootChild_eq {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    simEntries U [c] n =
      urnColorCount (U []) ((simTrace U n).visits []) c := by
  have h := simEntries_eq_urnColorCount hU [] (c - 1) n
  have hc_eq : c - 1 + 1 = c := by omega
  simpa [hc_eq] using h

/-- Backward inclusion: every visited address in the subtree of a closed root child
appears in the shifted branching tree with type equal to its entry count. -/
lemma closedSubtree_visited_mem_tree {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {c : ℕ} (hc : 1 ≤ c) {n : ℕ}
    (hclosed : ¬ [c] <+: (simTrace U n).addr (simTrace U n).tbrw.2.2.val) :
    ∀ (w : List ℕ) (t : ℕ), t < n →
      (simTrace U t).addr (simTrace U t).tbrw.2.2.val = [c] ++ w →
      (w, simEntries U ([c] ++ w) n) ∈
        simBPTree (shiftUrnArray [c] U)
          (urnColorCount (U []) ((simTrace U n).visits []) c) w.length := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
      intro t ht haddr
      have hent := simEntries_rootChild_eq hU hc n
      have hmem : ([], urnColorCount (U []) ((simTrace U n).visits []) c) ∈
          simBPTree (shiftUrnArray [c] U)
            (urnColorCount (U []) ((simTrace U n).visits []) c) 0 := by
        simp [simBPTree]
      simpa [simEntries_rootChild_eq hU hc n] using hmem
  | append_singleton l a ih =>
      intro t ht haddr
      have ha_pos : 1 ≤ a := by
        have helem := simTrace_addr_elements_pos hU t a ?_
        · exact helem
        · rw [haddr]
          simp
      let parentAddr : List ℕ := [c] ++ l
      let fullAddr : List ℕ := [c] ++ (l ++ [a])
      have hfull_eq : fullAddr = parentAddr ++ [a] := by
        simp [fullAddr, parentAddr]
      have haddr_full : (simTrace U t).addr (simTrace U t).tbrw.2.2.val = fullAddr := by
        simpa [fullAddr] using haddr
      have hfull_ne : fullAddr ≠ [] := by simp [fullAddr]
      have hent_pos : 0 < simEntries U fullAddr n := by
        have hpref : fullAddr <+: (simTrace U t).addr (simTrace U t).tbrw.2.2.val := by
          rw [haddr_full]
        have hbal := simEntries_eq_simReturns_add_indicator hU hfull_ne t
        simp only [hpref, ↓reduceIte] at hbal
        have hpos_t : 0 < simEntries U fullAddr t := by omega
        exact lt_of_lt_of_le hpos_t ((simEntries_mono U fullAddr) ht.le)
      have hcnt_pos : 0 < urnColorCount (U parentAddr) ((simTrace U n).visits parentAddr) a := by
        have h := simEntries_eq_urnColorCount hU parentAddr (a - 1) n
        have ha_eq : a - 1 + 1 = a := by omega
        have harg : parentAddr ++ [a - 1 + 1] = fullAddr := by
          rw [ha_eq]; exact hfull_eq
        rw [harg] at h
        have h' : simEntries U fullAddr n =
            urnColorCount (U parentAddr) ((simTrace U n).visits parentAddr) a := by
          simpa [ha_eq] using h
        rw [← h'] 
        exact hent_pos
      obtain ⟨s, hsn, hsaddr⟩ := exists_time_addr_eq_of_urnColorCount_pos hU hcnt_pos
      have hsaddr' : (simTrace U s).addr (simTrace U s).tbrw.2.2.val = [c] ++ l := by
        simpa [parentAddr] using hsaddr
      have hmem_parent := ih s hsn hsaddr'
      let typeP : ℕ := simEntries U ([c] ++ l) n
      -- forward identity for the parent node
      have hp_forward := closedSubtree_tree_node_entries hU hc hclosed l.length
        (l, typeP) hmem_parent
      have hvis_parent : (simTrace U n).visits ([c] ++ l) =
          (urnZeroTime (U ([c] ++ l)) typeP).untopD 0 := by
        simpa [shiftUrnArray] using hp_forward.2
      -- identify child type
      have hchild_type : urnDrawCountAtZeroTime (shiftUrnArray [c] U l) typeP a =
          simEntries U fullAddr n := by
        change urnDrawCountAtZeroTime (U ([c] ++ l)) typeP a =
          simEntries U fullAddr n
        dsimp only [typeP]
        unfold urnDrawCountAtZeroTime
        rw [← hvis_parent]
        have ha_eq : a - 1 + 1 = a := by omega
        have hfull_eq2 : [c] ++ (l ++ [a]) = ([c] ++ l) ++ [a] := by simp
        have h' : simEntries U fullAddr n = urnColorCount (U ([c] ++ l))
            ((simTrace U n).visits ([c] ++ l)) a := by
          have h := simEntries_eq_urnColorCount hU ([c] ++ l) (a - 1) n
          have harg : ([c] ++ l) ++ [a - 1 + 1] = fullAddr := by
            rw [ha_eq]
            simp [fullAddr]
          rw [harg] at h
          simpa [ha_eq] using h
        rw [h']
      have hC_bound : a ≤ urnColorsAtZeroTime (U ([c] ++ l)) typeP := by
        have hcount_zero : 0 < urnColorCount
            (U ([c] ++ l)) ((urnZeroTime (U ([c] ++ l)) typeP).untopD 0) a := by
          rw [← hvis_parent]
          exact hcnt_pos
        exact colorIndex_le_urnColorsAtZeroTime hU ([c] ++ l) hcount_zero
      have hm_lt : a - 1 < urnColorsAtZeroTime (U ([c] ++ l)) typeP := by omega
      -- membership in the next generation
      have hmem_child : (l ++ [a], simEntries U fullAddr n) ∈
          simBPTree (shiftUrnArray [c] U)
            (urnColorCount (U []) ((simTrace U n).visits []) c) (l ++ [a]).length := by
        have hlen : (l ++ [a]).length = l.length + 1 := by simp
        rw [hlen, simBPTree]
        simp only [List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨(l, typeP), hmem_parent, a - 1, hm_lt, ?_⟩
        have ha_eq : a - 1 + 1 = a := by omega
        have hpair : (l ++ [a - 1 + 1],
            urnDrawCountAtZeroTime (shiftUrnArray [c] U l) typeP (a - 1 + 1)) =
            (l ++ [a], simEntries U fullAddr n) := by
          rw [ha_eq]
          exact Prod.ext rfl hchild_type
        exact hpair
      have hmem_child' : (l ++ [a], simEntries U ([c] ++ (l ++ [a])) n) ∈
          simBPTree (shiftUrnArray [c] U)
            (urnColorCount (U []) ((simTrace U n).visits []) c) (l.length + 1) := by
        have hlen : (l ++ [a]).length = l.length + 1 := by simp
        rw [← hlen]
        simpa [fullAddr] using hmem_child
      simpa using hmem_child'

end EJP.P25_EJP1460
