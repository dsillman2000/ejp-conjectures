module

public import EJP.P25_EJP1460.TBRWSide

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-!
# Local time of a closed child subtree

Proves the deterministic identity
`subtreeVisits U c n = k + 2 * bpTotalSum (simBP (shiftUrnArray [c] U) k)`
for a root-child subtree `[c]` which the walker has completely left by time `n`,
where `k` is the number of entries into `[c]`.
-/

lemma validUrnArray_shift_side {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (p : List ℕ) :
    ValidUrnArray (shiftUrnArray p U) := by
  intro w
  exact hU (p ++ w)

lemma simBP_empty_stays {U : List ℕ → ℕ → UrnState × ℕ} (k : ℕ) :
    ∀ d d', d ≤ d' → simBP U k d = [] → simBP U k d' = [] := by
  intro d d' hdd' hd
  have htree : simBPTree U k d = [] := by
    unfold simBP at hd
    exact List.map_eq_nil_iff.mp hd
  have htree' : simBPTree U k d' = [] := simBPTree_eq_nil_of_le U k d htree d' hdd'
  unfold simBP
  rw [htree']
  simp

lemma bpTotalSum_eq_bpSumFromOne_of_empty {U : List ℕ → ℕ → UrnState × ℕ}
    (k D : ℕ) (hD : simBP U k D = []) :
    bpTotalSum (simBP U k) = (bpSumFromOne D (simBP U k) : ℤ) := by
  classical
  let Z := simBP U k
  have hD' : Z D = [] := hD
  have hex : ∃ N : ℕ, Z N = [] := ⟨D, hD'⟩
  rw [bpTotalSum_of_exists Z hex]
  have hd_le : Nat.find hex ≤ D := Nat.find_min' hex hD'
  have hsum_eq : bpSumFromOne (Nat.find hex) Z = bpSumFromOne D Z := by
    unfold bpSumFromOne
    refine Finset.sum_subset (Finset.range_subset_range.mpr hd_le) ?_
    intro m hmD hmd
    have hmd_ge : Nat.find hex ≤ m := by
      by_contra hlt
      exact hmd (Finset.mem_range.mpr (by omega))
    have hnil : Z (m + 1) = [] := by
      have hle : Nat.find hex ≤ m + 1 := by omega
      exact simBP_empty_stays k (Nat.find hex) (m + 1) hle (Nat.find_spec hex)
    simp [hnil]
  change (bpSumFromOne (Nat.find hex) Z : ℤ) = (bpSumFromOne D Z : ℤ)
  exact_mod_cast hsum_eq

lemma exists_time_addr_of_simEntries_pos {U : List ℕ → ℕ → UrnState × ℕ}
    {w : List ℕ} {n : ℕ} (hpos : 0 < simEntries U w n) :
    ∃ t ≤ n, (simTrace U t).addr (simTrace U t).tbrw.2.2.val = w := by
  classical
  unfold simEntries at hpos
  rw [Finset.card_pos] at hpos
  obtain ⟨s, hs⟩ := hpos
  simp only [Finset.mem_filter, Finset.mem_range] at hs
  refine ⟨s + 1, Nat.succ_le_of_lt hs.1, ?_⟩
  simpa using hs.2.2

/-- Extinction of the shifted branching tree of a closed root-child subtree:
its `(n+1)`-st generation is empty. -/
lemma closedSubtree_tree_extinct {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {c : ℕ} (hc : 1 ≤ c) {n : ℕ}
    (hclosed : ¬ [c] <+: (simTrace U n).addr (simTrace U n).tbrw.2.2.val) :
    simBPTree (shiftUrnArray [c] U)
      (urnColorCount (U []) ((simTrace U n).visits []) c) (n + 1) = [] := by
  classical
  let x := shiftUrnArray [c] U
  let k := urnColorCount (U []) ((simTrace U n).visits []) c
  by_contra hne
  have hUx : ValidUrnArray x := validUrnArray_shift_side hU [c]
  obtain ⟨q, hqmem, hqpos⟩ :=
    exists_pos_type_of_simBPTree_succ_nonempty hUx k n hne
  have hq_forward := closedSubtree_tree_node_entries hU hc hclosed n q hqmem
  have hent_pos : 0 < simEntries U ([c] ++ q.1) n := by
    rw [hq_forward.1]
    exact hqpos
  obtain ⟨t, htn, htaddr⟩ := exists_time_addr_of_simEntries_pos hent_pos
  have hlen_q : q.1.length = n := simBPTree_mem_length x k n q hqmem
  have hlen_full : ([c] ++ q.1).length = n + 1 := by simp [hlen_q]
  have hwd : walkerDepth (simTBRW U t) = n + 1 := by
    rw [walkerDepth_simTBRW_eq_addr_length hU t, htaddr, hlen_full]
  have hle := walkerDepth_simTBRW_le_time hU t
  omega

set_option maxHeartbeats 1000000 in
/-- **Closed root-child subtree local-time identity.** If the walker is outside the
subtree of child `c` at time `n`, then
`subtreeVisits U c n = k + 2 * bpTotalSum (simBP (shiftUrnArray [c] U) k)`. -/
theorem closedSubtree_visits_eq_bpTotalSum {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {c : ℕ} (hc : 1 ≤ c) {n : ℕ}
    (hclosed : ¬ [c] <+: (simTrace U n).addr (simTrace U n).tbrw.2.2.val) :
    (subtreeVisits U c n : ℤ) =
      (urnColorCount (U []) ((simTrace U n).visits []) c : ℤ) +
        2 * bpTotalSum (simBP (shiftUrnArray [c] U)
          (urnColorCount (U []) ((simTrace U n).visits []) c)) := by
  classical
  let x := shiftUrnArray [c] U
  let k := urnColorCount (U []) ((simTrace U n).visits []) c
  let D := n + 1
  have hUx : ValidUrnArray x := validUrnArray_shift_side hU [c]
  have hD : simBPTree x k D = [] := closedSubtree_tree_extinct hU hc hclosed
  have hD_bp : simBP x k D = [] := by
    unfold simBP
    rw [hD]
    simp
  -- Every visited address in the subtree lies in the tree.
  let S : Finset (List ℕ) :=
    (Finset.range D).biUnion fun d =>
      ((simBPTree x k d).map (fun p => [c] ++ p.1)).toFinset
  have hS_pref : ∀ w ∈ S, [c] <+: w := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    rcases hw with ⟨d, _, hwd⟩
    rw [List.mem_toFinset, List.mem_map] at hwd
    rcases hwd with ⟨p, _, rfl⟩
    exact List.prefix_append [c] p.1
  have hmem_S : ∀ t ∈ (Finset.range n).filter fun t =>
      [c] <+: (simTrace U t).addr (simTrace U t).tbrw.2.2.val,
      (simTrace U t).addr (simTrace U t).tbrw.2.2.val ∈ S := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨w, hw⟩ := ht.2
    have haddr : (simTrace U t).addr (simTrace U t).tbrw.2.2.val = [c] ++ w := hw.symm
    have hmem := closedSubtree_visited_mem_tree hU hc hclosed w t ht.1 haddr
    have hlen_le : w.length < D := by
      have hwd : walkerDepth (simTBRW U t) = ([c] ++ w).length := by
        rw [walkerDepth_simTBRW_eq_addr_length hU t, haddr]
      have hle := walkerDepth_simTBRW_le_time hU t
      simp only [List.length_append, List.length_singleton] at hwd
      dsimp only [D]
      omega
    rw [Finset.mem_biUnion]
    refine ⟨w.length, Finset.mem_range.mpr hlen_le, ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨(w, simEntries U ([c] ++ w) n), hmem, by simp [haddr]⟩
  -- Evaluate subtree visit count as sum over tree addresses.
  have hLHS : subtreeVisits U c n =
      ∑ w ∈ S, (simTrace U n).visits w := by
    unfold subtreeVisits
    rw [Finset.card_eq_sum_card_fiberwise hmem_S]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwpref := hS_pref w hw
    have hfilter_eq : (((Finset.range n).filter fun t =>
        [c] <+: (simTrace U t).addr (simTrace U t).tbrw.2.2.val).filter fun t =>
          (simTrace U t).addr (simTrace U t).tbrw.2.2.val = w) =
        (Finset.range n).filter fun t =>
          (simTrace U t).addr (simTrace U t).tbrw.2.2.val = w := by
      ext t
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨ht, _⟩, haddr⟩; exact ⟨ht, haddr⟩
      · rintro ⟨ht, haddr⟩
        exact ⟨⟨ht, by rw [haddr]; exact hwpref⟩, haddr⟩
    rw [hfilter_eq, ← (simTrace_invariants hU n).2.2.2.2.2.2.1 w]
  -- Disjointness of tree addresses across depths.
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range D)
      (fun d => ((simBPTree x k d).map (fun p => [c] ++ p.1)).toFinset) := by
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [List.mem_toFinset, List.mem_map] at hw1 hw2
    rcases hw1 with ⟨p₁, hp₁, rfl⟩
    rcases hw2 with ⟨p₂, hp₂, heq⟩
    have hlen1 := simBPTree_mem_length x k d₁ p₁ hp₁
    have hlen2 := simBPTree_mem_length x k d₂ p₂ hp₂
    have hlen_eq := congrArg List.length heq
    simp only [List.length_append, List.length_singleton] at hlen_eq
    omega
  have hS_sum : ∑ w ∈ S, (simTrace U n).visits w =
      ∑ d ∈ Finset.range D,
        ((simBPTree x k d).map fun p =>
          (simTrace U n).visits ([c] ++ p.1)).sum := by
    dsimp only [S]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have hnd : ((simBPTree x k d).map fun p => [c] ++ p.1).Nodup := by
        have hbase := simBPTree_nodup x k d
        have hmap : ((simBPTree x k d).map fun p => [c] ++ p.1) =
            (((simBPTree x k d).map Prod.fst).map fun w => [c] ++ w) := by
          simp [List.map_map, Function.comp_def]
        rw [hmap]
        exact hbase.map (fun a b h => List.append_cancel_left h)
      rw [List.sum_toFinset _ hnd, List.map_map]
      rfl
    · intro d₁ hd₁ d₂ hd₂ hne
      exact hdisj (Finset.mem_coe.mpr hd₁) (Finset.mem_coe.mpr hd₂) hne
  -- On tree nodes, visits equal urn zero times.
  have hnode_visits : ∀ d < D,
      ((simBPTree x k d).map fun p =>
          (simTrace U n).visits ([c] ++ p.1)).sum =
        ((simBPTree x k d).map fun p =>
          (urnZeroTime (x p.1) p.2).untopD 0).sum := by
    intro d hd
    have hmap : ((simBPTree x k d).map fun p =>
        (simTrace U n).visits ([c] ++ p.1)) =
        ((simBPTree x k d).map fun p =>
          (urnZeroTime (x p.1) p.2).untopD 0) := by
      refine List.map_congr_left fun p hp => ?_
      exact (closedSubtree_tree_node_entries hU hc hclosed d p hp).2
    rw [hmap]
  -- Compute the zero-time sum using `urnZeroTime_untopD_eq`.
  have hzt_eq : ∀ d : ℕ,
      ((simBPTree x k d).map fun p =>
          (urnZeroTime (x p.1) p.2).untopD 0).sum =
        (simBP x k d).sum + (simBP x k (d + 1)).sum := by
    intro d
    have h_eq : (simBPTree x k d).map (fun p =>
        (urnZeroTime (x p.1) p.2).untopD 0) =
        (simBPTree x k d).map (fun p => p.2 +
          ((List.range (urnColorsAtZeroTime (x p.1) p.2)).map
            fun m => urnDrawCountAtZeroTime (x p.1) p.2 (m + 1)).sum) := by
      refine List.map_congr_left fun p _ => ?_
      rw [urnZeroTime_untopD_eq (hUx p.1).1 (hUx p.1).2.1 (hUx p.1).2.2 p.2]
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rw [h_eq, List.sum_map_add]
    congr 1
    have hbp_next : simBP x k (d + 1) =
        ((simBPTree x k d).map fun p =>
          (List.range (urnColorsAtZeroTime (x p.1) p.2)).map
            fun m => urnDrawCountAtZeroTime (x p.1) p.2 (m + 1)).flatten := by
      simp [simBP, simBPTree, List.flatMap_def, Function.comp_def]
    rw [hbp_next, List.sum_flatten, List.map_map]
    rfl
  have htree_sum : ∑ d ∈ Finset.range D,
      ((simBPTree x k d).map fun p =>
        (simTrace U n).visits ([c] ++ p.1)).sum =
      ∑ d ∈ Finset.range D,
        ((simBP x k d).sum + (simBP x k (d + 1)).sum) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hnode_visits d (Finset.mem_range.mp hd), hzt_eq d]
  let Z := simBP x k
  let Sgen := ∑ d ∈ Finset.range D, (Z (d + 1)).sum
  have hsum_gen :
      ∑ d ∈ Finset.range D, ((Z d).sum + (Z (d + 1)).sum) =
      k + 2 * Sgen := by
    have hDpos : 0 < D := by
      by_contra hnot
      have hD0 : D = 0 := by omega
      rw [hD0] at hD_bp
      unfold simBP at hD_bp
      simp [simBPTree] at hD_bp
    obtain ⟨D', hD'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hDpos)
    have hzero : (Z D).sum = 0 := by simp [Z, hD_bp]
    have hZ0 : (Z 0).sum = k := by simp [Z, simBP, simBPTree]
    have hSgen : Sgen = ∑ d ∈ Finset.range D', (Z (d + 1)).sum := by
      dsimp only [Sgen]
      calc
        ∑ d ∈ Finset.range D, (Z (d + 1)).sum
            = ∑ d ∈ Finset.range (D' + 1), (Z (d + 1)).sum := by
              rw [hD']
        _ = ∑ d ∈ Finset.range D', (Z (d + 1)).sum + (Z (D' + 1)).sum := by
              rw [Finset.sum_range_succ]
        _ = ∑ d ∈ Finset.range D', (Z (d + 1)).sum := by
              have hz : (Z (D' + 1)).sum = 0 := by
                show (Z D'.succ).sum = 0
                rw [← hD']; exact hzero
              rw [hz, add_zero]
    have hfirst : ∑ d ∈ Finset.range D, (Z d).sum = k + Sgen := by
      calc
        ∑ d ∈ Finset.range D, (Z d).sum
            = ∑ d ∈ Finset.range (D' + 1), (Z d).sum := by rw [hD']
        _ = ∑ d ∈ Finset.range D', (Z (d + 1)).sum + (Z 0).sum := by
              rw [Finset.sum_range_succ']
        _ = Sgen + k := by rw [← hSgen, hZ0]
        _ = k + Sgen := add_comm _ _
    rw [Finset.sum_add_distrib, hfirst]
    ring
  have hbp_eq : bpTotalSum (simBP x k) = (Sgen : ℤ) := by
    rw [bpTotalSum_eq_bpSumFromOne_of_empty k D hD_bp]
    rfl
  have hnat : subtreeVisits U c n =
      ∑ d ∈ Finset.range D, ((Z d).sum + (Z (d + 1)).sum) := by
    rw [hLHS, hS_sum]
    exact Finset.sum_congr rfl fun d hd =>
      hnode_visits d (Finset.mem_range.mp hd) |>.trans (hzt_eq d)
  have hnat' : subtreeVisits U c n = k + 2 * Sgen := by
    rw [hnat, hsum_gen]
  have hcast : (subtreeVisits U c n : ℤ) = (k : ℤ) + 2 * (Sgen : ℤ) := by
    exact_mod_cast hnat'
  change (subtreeVisits U c n : ℤ) = (k : ℤ) + 2 * bpTotalSum (simBP x k)
  rw [hcast, hbp_eq]

end EJP.P25_EJP1460
