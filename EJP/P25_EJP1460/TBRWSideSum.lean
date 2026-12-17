module

public import EJP.P25_EJP1460.TBRWSubtree

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-!
# Deterministic side-subtree decomposition (Step 5C, Question 1.5)

Collects the deterministic identities for the even/odd root-child parity split:
the parity colour predicate, the partition of time into root visits and root-child
subtree visits, and the resulting identity
`sideVisits U b n = ∑_{c side} (y_c + 2 Ṽ_c)` when the walker ends outside side `b`.
-/

/-- Root-child parity: colour `c` belongs to side `b` when its parity is `b`. -/
@[expose] def sideColor (b : Bool) (c : ℕ) : Prop :=
  c % 2 = if b then 1 else 0

instance sideColor_decidable (b : Bool) (c : ℕ) : Decidable (sideColor b c) := by
  unfold sideColor
  infer_instance

lemma sideColor_iff_exists (b : Bool) (c : ℕ) :
    sideColor b c ↔ ∃ k : ℕ, c = 2 * k + (if b then 1 else 0) := by
  cases b with
  | false =>
      simp only [sideColor, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true]
      constructor
      · intro hmod
        refine ⟨c / 2, ?_⟩
        have hdiv := Nat.div_add_mod c 2
        omega
      · rintro ⟨k, rfl⟩
        omega
  | true =>
      simp only [sideColor, ↓reduceIte]
      constructor
      · intro hmod
        refine ⟨c / 2, ?_⟩
        have hdiv := Nat.div_add_mod c 2
        omega
      · rintro ⟨k, rfl⟩
        omega

lemma isSide_cons_iff {b : Bool} {c : ℕ} {w : List ℕ} :
    isSide b (c :: w) ↔ sideColor b c := by
  constructor
  · rintro ⟨k, w', h⟩
    have hhead : c = 2 * k + (if b then 1 else 0) := (List.cons.inj h).1
    exact (sideColor_iff_exists b c).mpr ⟨k, hhead⟩
  · intro hcol
    obtain ⟨k, hk⟩ := (sideColor_iff_exists b c).mp hcol
    exact ⟨k, w, by simp [hk]⟩

lemma sideColor_zero_false : sideColor false 0 := by
  simp [sideColor]

lemma sideColor_one_true : sideColor true 1 := by
  simp [sideColor]

/-- Positive colour counts in the root urn stay within the finite root-colour
range `1, ..., urnColorsAtZeroTime`. -/
lemma colorCount_pos_le_urnColorsAtZeroTime {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (w : List ℕ) {m i : ℕ}
    (hpos : 0 < urnColorCount (U w) m i) :
    i ≤ urnColorsAtZeroTime (U w) m := by
  let T := (urnZeroTime (U w) m).untopD 0
  have hmT : m ≤ T := urnType_le_urnZeroTime_untopD hU w m
  have hposT : 0 < urnColorCount (U w) T i :=
    lt_of_lt_of_le hpos (urnColorCount_mono (U w) i hmT)
  exact colorIndex_le_urnColorsAtZeroTime hU w hposT

lemma rootChildColorCount_pos_le_colors {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {c t n : ℕ} (htn : t ≤ n)
    (hpref : [c] <+: (simTrace U t).addr (simTrace U t).tbrw.2.2.val) :
    c ≤ urnColorsAtZeroTime (U [])
      ((simTrace U n).visits []) := by
  classical
  obtain ⟨s, hst, hsaddr⟩ :=
    exists_time_addr_eq_of_prefix hU (p := [c]) (by simp) t hpref
  have hc : 1 ≤ c := by
    have helem := simTrace_addr_elements_pos hU s c ?_
    · exact helem
    · rw [hsaddr]; simp
  have hw_ne : ([c] : List ℕ) ≠ [] := by simp
  have hpref_s : ([c] : List ℕ) <+: (simTrace U s).addr (simTrace U s).tbrw.2.2.val := by
    rw [hsaddr]
  have hbal := simEntries_eq_simReturns_add_indicator hU hw_ne s
  simp only [hpref_s, ↓reduceIte] at hbal
  have hent_s_pos : 0 < simEntries U [c] s := by omega
  have hent_n_pos : 0 < simEntries U [c] n :=
    lt_of_lt_of_le hent_s_pos ((simEntries_mono U [c]) (hst.trans htn))
  have hroot := simEntries_rootChild_eq hU hc n
  rw [hroot] at hent_n_pos
  exact colorCount_pos_le_urnColorsAtZeroTime hU [] hent_n_pos

/-- Root visits at time `n`. -/
@[expose] noncomputable def rootVisitCount (U : List ℕ → ℕ → UrnState × ℕ) (n : ℕ) : ℕ :=
  (simTrace U n).visits []

/-- Finite set of root-child colours currently present after `m` root visits. -/
@[expose] noncomputable def rootColors (U : List ℕ → ℕ → UrnState × ℕ) (m : ℕ) : Finset ℕ :=
  Finset.Icc 1 (urnColorsAtZeroTime (U []) m)

/-- Finite set of root-child colours of side `b`. -/
@[expose] noncomputable def sideColors (U : List ℕ → ℕ → UrnState × ℕ) (b : Bool) (m : ℕ) : Finset ℕ :=
  (rootColors U m).filter fun c => sideColor b c

/-- Total number of visits before time `n` to addresses in side `b`. -/
@[expose] noncomputable def sideVisits (U : List ℕ → ℕ → UrnState × ℕ) (b : Bool) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun t =>
    isSide b ((simTrace U t).addr (simTrace U t).tbrw.2.2.val)).card

/-- Number of entries from root into children of side `b` in the first `m` root visits. -/
@[expose] noncomputable def sideEntryCount (U : List ℕ → ℕ → UrnState × ℕ) (b : Bool) (m : ℕ) : ℕ :=
  ∑ c ∈ sideColors U b m, urnColorCount (U []) m c

/-- Total branching-process local time of the side-`b` child subtrees. -/
@[expose] noncomputable def sideBpTotal (U : List ℕ → ℕ → UrnState × ℕ) (b : Bool) (m : ℕ) : ℤ :=
  ∑ c ∈ sideColors U b m,
    bpTotalSum (simBP (shiftUrnArray [c] U) (urnColorCount (U []) m c))

/-- Partition of the `n` time instants before `n` into root visits and root-child subtree
visits. -/
lemma card_range_eq_rootVisits_add_subtreeVisits
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) (n : ℕ) :
    n = rootVisitCount U n +
      ∑ c ∈ rootColors U (rootVisitCount U n), subtreeVisits U c n := by
  classical
  let m := rootVisitCount U n
  let C := urnColorsAtZeroTime (U []) m
  let addr : ℕ → List ℕ := fun t => (simTrace U t).addr (simTrace U t).tbrw.2.2.val
  let rootT : Finset ℕ := (Finset.range n).filter fun t => addr t = []
  let subT : ℕ → Finset ℕ := fun c => (Finset.range n).filter fun t => [c] <+: addr t
  have hroot_card : rootT.card = m := by
    rw [← (simTrace_invariants hU n).2.2.2.2.2.2.1 []]
    rfl
  have hsub_card : ∀ c, (subT c).card = subtreeVisits U c n := by
    intro c
    rfl
  have hdisj_root : ∀ c, Disjoint rootT (subT c) := by
    intro c
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [rootT, subT, Finset.mem_filter] at ht1 ht2
    have hp := ht2.2
    rw [ht1.2] at hp
    obtain ⟨w, hw⟩ := hp
    simp at hw
  have hdisj_sub : Set.PairwiseDisjoint (↑(rootColors U m) : Set ℕ) subT := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [subT, Finset.mem_filter] at ht1 ht2
    obtain ⟨u, hu⟩ := ht1.2
    obtain ⟨v, hv⟩ := ht2.2
    have heq : [c₁] ++ u = [c₂] ++ v := hu.trans hv.symm
    rcases List.cons.inj heq with ⟨hhead, _⟩
    exact hne hhead
  have hcover : Finset.range n =
      rootT ∪ (rootColors U m).biUnion subT := by
    ext t
    rw [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro ht
      have htn : t < n := by simpa using ht
      have ht' : t ∈ Finset.range n := Finset.mem_range.mpr htn
      by_cases hroot : addr t = []
      · left
        exact Finset.mem_filter.mpr ⟨ht', hroot⟩
      · right
        obtain ⟨a, w, haw⟩ : ∃ a w, addr t = a :: w := by
          cases h : addr t with
          | nil => exact absurd h hroot
          | cons a w => exact ⟨a, w, rfl⟩
        have ha_pos : 1 ≤ a := by
          have helem := simTrace_addr_elements_pos hU t a ?_
          · exact helem
          · show a ∈ addr t
            rw [haw]; simp
        have hpref : [a] <+: addr t := by
          rw [haw]
          exact ⟨w, by simp⟩
        have htn : t < n := Finset.mem_range.mp ht
        have haC : a ≤ urnColorsAtZeroTime (U []) m := by
          have hle := rootChildColorCount_pos_le_colors hU htn.le hpref
          simpa [m, rootVisitCount] using hle
        refine ⟨a, ?_, ?_⟩
        · show a ∈ rootColors U m
          rw [rootColors, Finset.mem_Icc]
          exact ⟨ha_pos, haC⟩
        · show t ∈ subT a
          exact Finset.mem_filter.mpr ⟨ht', hpref⟩
    · rintro (ht | ⟨c, hc, htc⟩)
      · exact (Finset.mem_filter.mp ht).1
      · exact (Finset.mem_filter.mp htc).1
  have hdisj_union : Disjoint rootT ((rootColors U m).biUnion subT) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_biUnion] at ht2
    rcases ht2 with ⟨c, hc, htc⟩
    exact Finset.disjoint_left.mp (hdisj_root c) ht1 htc
  calc n = (Finset.range n).card := (Finset.card_range n).symm
    _ = (rootT ∪ (rootColors U m).biUnion subT).card := by rw [← hcover]
    _ = rootT.card + ((rootColors U m).biUnion subT).card := by
          rw [Finset.card_union_of_disjoint hdisj_union]
    _ = rootT.card + ∑ c ∈ rootColors U m, (subT c).card := by
          rw [Finset.card_biUnion]
          intro c₁ hc₁ c₂ hc₂ hne
          exact hdisj_sub (Finset.mem_coe.mpr hc₁) (Finset.mem_coe.mpr hc₂) hne
    _ = m + ∑ c ∈ rootColors U m, subtreeVisits U c n := by
          rw [hroot_card]
          exact congrArg (fun x => m + x)
            (Finset.sum_congr rfl fun c _ => hsub_card c)

/-- Decomposition of side visits into root-child subtree visits (no closure needed). -/
lemma not_isSide_forall_not_prefix {b : Bool} {w : List ℕ}
    (h : ¬ isSide b w) {c : ℕ} (hcol : sideColor b c) :
    ¬ [c] <+: w := by
  intro hp
  obtain ⟨w', hw'⟩ := hp
  obtain ⟨k, hk⟩ := (sideColor_iff_exists b c).mp hcol
  apply h
  refine ⟨k, w', ?_⟩
  rw [← hw']
  simp [hk]

lemma isSide_of_prefix_sideColor {b : Bool} {w : List ℕ} {c : ℕ}
    (hp : [c] <+: w) (hcol : sideColor b c) : isSide b w := by
  obtain ⟨w', hw'⟩ := hp
  obtain ⟨k, hk⟩ := (sideColor_iff_exists b c).mp hcol
  refine ⟨k, w', ?_⟩
  rw [← hw']
  simp [hk]

lemma sideVisits_eq_sum_subtreeVisits
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) (b : Bool) (n : ℕ) :
    sideVisits U b n =
      ∑ c ∈ sideColors U b (rootVisitCount U n), subtreeVisits U c n := by
  classical
  let m := rootVisitCount U n
  let addr : ℕ → List ℕ := fun t => (simTrace U t).addr (simTrace U t).tbrw.2.2.val
  let S := sideColors U b m
  let fib : ℕ → Finset ℕ := fun c => (Finset.range n).filter fun t => [c] <+: addr t
  have hcover : (Finset.range n).filter (fun t => isSide b (addr t)) =
      S.biUnion fib := by
    ext t
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨ht, hside⟩
      rcases hside with ⟨k, w', hk⟩
      let c := 2 * k + (if b then 1 else 0)
      have hc_eq : addr t = c :: w' := hk
      have hc_pos : 1 ≤ c := by
        have helem := simTrace_addr_elements_pos hU t c ?_
        · exact helem
        · show c ∈ addr t
          rw [hc_eq]; simp
      have hpref : [c] <+: addr t := by
        rw [hc_eq]
        exact ⟨w', by simp⟩
      have hcol : sideColor b c := (sideColor_iff_exists b c).mpr ⟨k, rfl⟩
      have htn : t < n := Finset.mem_range.mp ht
      have hc_le : c ≤ urnColorsAtZeroTime (U []) m := by
        have hle := rootChildColorCount_pos_le_colors hU htn.le hpref
        simpa [m, rootVisitCount] using hle
      refine ⟨c, ?_, ?_⟩
      · show c ∈ sideColors U b m
        rw [sideColors, Finset.mem_filter, rootColors, Finset.mem_Icc]
        exact ⟨⟨hc_pos, hc_le⟩, hcol⟩
      · show t ∈ fib c
        exact Finset.mem_filter.mpr ⟨ht, hpref⟩
    · rintro ⟨c, hc, hfib⟩
      have hcol : sideColor b c := by
        have hc' := hc
        dsimp only [S] at hc'
        rw [sideColors, Finset.mem_filter] at hc'
        exact hc'.2
      have hfib' := Finset.mem_filter.mp hfib
      exact ⟨hfib'.1, isSide_of_prefix_sideColor hfib'.2 hcol⟩
  have hdisj : Set.PairwiseDisjoint (↑S : Set ℕ) fib := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have h1 := Finset.mem_filter.mp ht1
    have h2 := Finset.mem_filter.mp ht2
    obtain ⟨u, hu⟩ := h1.2
    obtain ⟨v, hv⟩ := h2.2
    have heq : [c₁] ++ u = [c₂] ++ v := hu.trans hv.symm
    rcases List.cons.inj heq with ⟨hhead, _⟩
    exact hne hhead
  calc sideVisits U b n =
      ((Finset.range n).filter fun t => isSide b (addr t)).card := rfl
    _ = (S.biUnion fib).card := by rw [hcover]
    _ = ∑ c ∈ S, (fib c).card := Finset.card_biUnion hdisj
    _ = ∑ c ∈ S, subtreeVisits U c n := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rfl

/-- **Closed side-local-time identity.** On `¬ isSide b (addr_n)`, the side-`b`
visit count is the number of side-`b` entries plus twice the side-`b` branching
local time. -/
theorem sideVisits_eq_entry_add_bpTotal
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) {b : Bool} {n : ℕ}
    (hclosed : ¬ isSide b ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)) :
    (sideVisits U b n : ℤ) =
      (sideEntryCount U b (rootVisitCount U n) : ℤ) +
        2 * sideBpTotal U b (rootVisitCount U n) := by
  classical
  let m := rootVisitCount U n
  let S := sideColors U b m
  have hsum := sideVisits_eq_sum_subtreeVisits (U := U) hU b n
  calc (sideVisits U b n : ℤ)
      = ((∑ c ∈ S, subtreeVisits U c n : ℕ) : ℤ) := by
          rw [hsum]
      _ = ∑ c ∈ S, (subtreeVisits U c n : ℤ) := by simp
      _ = ∑ c ∈ S, ((urnColorCount (U []) m c : ℤ) +
            2 * bpTotalSum (simBP (shiftUrnArray [c] U)
              (urnColorCount (U []) m c))) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hc_mem := hc
          dsimp only [S] at hc_mem
          rw [sideColors, Finset.mem_filter, rootColors, Finset.mem_Icc] at hc_mem
          have hc_pos : 1 ≤ c := hc_mem.1.1
          have hcol : sideColor b c := hc_mem.2
          have hnopref := not_isSide_forall_not_prefix hclosed hcol
          exact closedSubtree_visits_eq_bpTotalSum hU hc_pos hnopref
      _ = (∑ c ∈ S, (urnColorCount (U []) m c : ℤ)) +
            2 * ∑ c ∈ S,
              bpTotalSum (simBP (shiftUrnArray [c] U)
                (urnColorCount (U []) m c)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (sideEntryCount U b m : ℤ) + 2 * sideBpTotal U b m := by
          rw [sideEntryCount, sideBpTotal]
          dsimp only [S]
          simp only [Nat.cast_sum]

/-- Exact wall-clock split: when the walker is not on side `b`, the time `n` is
twice the side-`b` branching local time plus a remainder depending only on the
root and the opposite side. -/
theorem time_eq_two_bpTotal_add_complement
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U) {b : Bool} {n : ℕ}
    (hclosed : ¬ isSide b ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)) :
    (n : ℤ) =
      2 * sideBpTotal U b (rootVisitCount U n) +
        ((sideEntryCount U b (rootVisitCount U n) +
          (n - sideVisits U b n) : ℕ) : ℤ) := by
  classical
  have hle : sideVisits U b n ≤ n := by
    unfold sideVisits
    simpa using Finset.card_le_card (Finset.filter_subset (fun t => isSide b
      ((simTrace U t).addr (simTrace U t).tbrw.2.2.val)) (Finset.range n))
  have hnat : sideVisits U b n + (n - sideVisits U b n) = n :=
    Nat.add_sub_of_le hle
  have hsv := sideVisits_eq_entry_add_bpTotal (U := U) hU hclosed
  calc (n : ℤ)
      = ((sideVisits U b n + (n - sideVisits U b n) : ℕ) : ℤ) := by
          rw [hnat]
      _ = (sideVisits U b n : ℤ) + ((n - sideVisits U b n : ℕ) : ℤ) := by
          push_cast; rfl
      _ = ((sideEntryCount U b (rootVisitCount U n) : ℤ) +
            2 * sideBpTotal U b (rootVisitCount U n)) +
            ((n - sideVisits U b n : ℕ) : ℤ) := by rw [hsv]
      _ = 2 * sideBpTotal U b (rootVisitCount U n) +
            ((sideEntryCount U b (rootVisitCount U n) +
              (n - sideVisits U b n) : ℕ) : ℤ) := by
          push_cast; ring

end EJP.P25_EJP1460
