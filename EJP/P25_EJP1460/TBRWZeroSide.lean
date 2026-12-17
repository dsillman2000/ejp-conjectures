module

public import EJP.P25_EJP1460.TBRWSideSum

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-!
# The `zeroSide` coupling for Step 5C

`zeroSide b U` replaces every side-`b` subtree of the urn array `U` by the
constant urn trajectory `constZeroUrn` which always draws `0` without adding
colours. This keeps the root and the opposite-side arrays unchanged, makes all
side excursions last exactly two steps, and provides the deterministic bridge
between the full trajectory and the conditioned root/opposite-side trajectory.
-/

/-- Constant urn trajectory: only the root colour, always drawing `0`. -/
@[expose] noncomputable def constZeroUrn : ℕ → UrnState × ℕ :=
  fun _ => (initialUrn, 0)

/-- Replace all side-`b` subtree rows of `U` by `constZeroUrn`. -/
@[expose] noncomputable def zeroSide (b : Bool)
    (U : List ℕ → ℕ → UrnState × ℕ) (w : List ℕ) : ℕ → UrnState × ℕ := by
  classical
  exact if isSide b w then constZeroUrn else U w

lemma zeroSide_of_isSide {b : Bool} {U : List ℕ → ℕ → UrnState × ℕ} {w : List ℕ}
    (h : isSide b w) : zeroSide b U w = constZeroUrn := by
  classical
  unfold zeroSide
  simp [h]

lemma zeroSide_of_not_isSide {b : Bool} {U : List ℕ → ℕ → UrnState × ℕ} {w : List ℕ}
    (h : ¬ isSide b w) : zeroSide b U w = U w := by
  classical
  unfold zeroSide
  simp [h]

lemma zeroSide_root (b : Bool) (U : List ℕ → ℕ → UrnState × ℕ) :
    zeroSide b U [] = U [] := by
  apply zeroSide_of_not_isSide
  exact not_isSide_nil b

lemma constZeroUrn_zero_time (k : ℕ) :
    urnZeroTime constZeroUrn k = (k : WithTop ℕ) := by
  classical
  rw [urnZeroTime_eq_coe_iff]
  constructor
  · unfold urnZeroCount
    have hset : (Finset.Icc 1 k).filter (fun m => (constZeroUrn m).2 = 0) =
        Finset.Icc 1 k := by
      ext m
      simp [constZeroUrn]
    rw [hset, Nat.card_Icc]
    simp
  · intro j hj
    unfold urnZeroCount
    have hset : (Finset.Icc 1 j).filter (fun m => (constZeroUrn m).2 = 0) =
        Finset.Icc 1 j := by
      ext m
      simp [constZeroUrn]
    rw [hset, Nat.card_Icc]
    simp
    omega

lemma constZeroUrn_urnZeroTime_ne_top (k : ℕ) :
    urnZeroTime constZeroUrn k ≠ ⊤ := by
  rw [constZeroUrn_zero_time]
  exact WithTop.coe_ne_top

lemma validUrnArray_constZeroUrn : ValidUrnArray (fun _ : List ℕ => constZeroUrn) := by
  intro w
  refine ⟨rfl, ?_, ?_⟩
  · intro m
    refine ⟨?_, ?_⟩
    · simp [constZeroUrn]
    · change (0 : ℕ) < 1
      omega
  · intro k
    exact constZeroUrn_urnZeroTime_ne_top k

lemma validUrnArray_zeroSide {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U)
    (b : Bool) : ValidUrnArray (zeroSide b U) := by
  intro w
  classical
  unfold zeroSide
  by_cases h : isSide b w
  · simp only [h, ↓reduceIte]
    exact (validUrnArray_constZeroUrn) []
  · simp only [h, ↓reduceIte]
    exact hU w

lemma urnColorsAtZeroTime_constZeroUrn (k : ℕ) :
    urnColorsAtZeroTime constZeroUrn k = 0 := by
  unfold urnColorsAtZeroTime
  rw [constZeroUrn_zero_time]
  simp [constZeroUrn, initialUrn]

lemma offspringList_zeroSide_isSide {b : Bool} {U : List ℕ → ℕ → UrnState × ℕ}
    {w : List ℕ} (hw : isSide b w) (k : ℕ) :
    offspringList (zeroSide b U w) k = [] := by
  classical
  rw [zeroSide_of_isSide hw]
  unfold offspringList
  rw [urnColorsAtZeroTime_constZeroUrn]
  simp

lemma offspringList_zeroSide_not_isSide {b : Bool} {U : List ℕ → ℕ → UrnState × ℕ}
    {w : List ℕ} (hw : ¬ isSide b w) (k : ℕ) :
    offspringList (zeroSide b U w) k = offspringList (U w) k := by
  rw [zeroSide_of_not_isSide hw]

/-- `simBPTree` under `zeroSide` is a sublist of the full tree. -/
lemma flatMap_sublist_of_sublist {α β : Type*}
    {l₁ l₂ : List α} (h : l₁.Sublist l₂)
    {f g : α → List β} (hfg : ∀ a ∈ l₁, (f a).Sublist (g a)) :
    (l₁.flatMap f).Sublist (l₂.flatMap g) := by
  induction h with
  | slnil => simp
  | cons a h ih =>
      have hrest : (List.flatMap f _).Sublist (List.flatMap g _) :=
        ih (fun x hx => hfg x (by simp [hx]))
      simpa only [List.flatMap_cons, List.nil_append] using
        List.Sublist.append (List.nil_sublist (g a)) hrest
  | cons_cons a h ih =>
      simp only [List.flatMap_cons]
      have ha : (f a).Sublist (g a) := hfg a (by simp)
      have hrest : (List.flatMap f _).Sublist (List.flatMap g _) :=
        ih (fun x hx => hfg x (by simp [hx]))
      exact List.Sublist.append ha hrest

lemma simBPTree_zeroSide_sublist {U : List ℕ → ℕ → UrnState × ℕ}
    (b : Bool) (k : ℕ) :
    ∀ d : ℕ,
      (simBPTree (zeroSide b U) k d).Sublist (simBPTree U k d) := by
  intro d
  induction d with
  | zero => simp [simBPTree]
  | succ d ih =>
      rw [simBPTree, simBPTree]
      refine flatMap_sublist_of_sublist ih ?_
      intro p hp
      rcases p with ⟨w, type⟩
      have hmemU : (w, type) ∈ simBPTree U k d := ih.subset hp
      classical
      by_cases hw : isSide b w
      · have hz : urnColorsAtZeroTime (zeroSide b U w) type = 0 := by
          rw [zeroSide_of_isSide hw, urnColorsAtZeroTime_constZeroUrn]
        simp only [hz, List.range_zero, List.map_nil]
        exact List.nil_sublist _
      · have hrow : zeroSide b U w = U w := zeroSide_of_not_isSide hw
        simp only [hrow]
        rfl

private lemma list_sum_sublist_le {L₁ L₂ : List ℕ} (h : L₁.Sublist L₂) :
    L₁.sum ≤ L₂.sum := by
  induction h with
  | slnil => simp
  | cons a h ih => simp; omega
  | cons_cons a h ih => simp; omega

lemma simBP_zeroSide_sum_le {U : List ℕ → ℕ → UrnState × ℕ}
    (b : Bool) (k d : ℕ) :
    (simBP (zeroSide b U) k d).sum ≤ (simBP U k d).sum := by
  unfold simBP
  have hsub := (simBPTree_zeroSide_sublist (U := U) b k d).map Prod.snd
  exact list_sum_sublist_le hsub

lemma mem_sideColors {U : List ℕ → ℕ → UrnState × ℕ} {b : Bool} {m c : ℕ} :
    c ∈ sideColors U b m ↔
      1 ≤ c ∧ sideColor b c ∧ c ≤ urnColorsAtZeroTime (U []) m := by
  classical
  simp only [sideColors, Finset.mem_filter, rootColors, Finset.mem_Icc]
  tauto

/-- Number of times `< n` at which the walker is not on side `b`. -/
@[expose] noncomputable def nonSideVisits (U : List ℕ → ℕ → UrnState × ℕ)
    (b : Bool) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun t =>
    ¬ isSide b ((simTrace U t).addr (simTrace U t).tbrw.2.2.val)).card

lemma nonSideVisits_add_sideVisits (U : List ℕ → ℕ → UrnState × ℕ) (b : Bool) (n : ℕ) :
    nonSideVisits U b n + sideVisits U b n = n := by
  classical
  unfold nonSideVisits sideVisits
  have hpartition : (Finset.range n).filter (fun t =>
        ¬ isSide b ((simTrace U t).addr (simTrace U t).tbrw.2.2.val)) ∪
      (Finset.range n).filter (fun t =>
        isSide b ((simTrace U t).addr (simTrace U t).tbrw.2.2.val)) =
      Finset.range n := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint
      ((Finset.range n).filter fun t =>
        ¬ isSide b ((simTrace U t).addr (simTrace U t).tbrw.2.2.val))
      ((Finset.range n).filter fun t =>
        isSide b ((simTrace U t).addr (simTrace U t).tbrw.2.2.val)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hcard := congrArg Finset.card hpartition
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at hcard
  exact hcard

lemma nonSideVisits_succ_of_not (U : List ℕ → ℕ → UrnState × ℕ) (b : Bool) (t : ℕ)
    (h : ¬ isSide b ((simTrace U t).addr (simTrace U t).tbrw.2.2.val)) :
    nonSideVisits U b (t + 1) = nonSideVisits U b t + 1 := by
  classical
  unfold nonSideVisits
  rw [Finset.range_add_one, Finset.filter_insert]
  rw [ite_eq_left h]
  have hmem : t ∉ (Finset.range t).filter fun r =>
      ¬ isSide b ((simTrace U r).addr (simTrace U r).tbrw.2.2.val) := by simp
  rw [Finset.card_insert_of_notMem hmem]

lemma nonSideVisits_succ_of_isSide (U : List ℕ → ℕ → UrnState × ℕ) (b : Bool) (t : ℕ)
    (h : isSide b ((simTrace U t).addr (simTrace U t).tbrw.2.2.val)) :
    nonSideVisits U b (t + 1) = nonSideVisits U b t := by
  classical
  unfold nonSideVisits
  rw [Finset.range_add_one, Finset.filter_insert]
  rw [ite_eq_right (by simp [h])]

lemma rootVisitCount_succ_of_eq_nil (U : List ℕ → ℕ → UrnState × ℕ) (t : ℕ)
    (h : (simTrace U t).addr (simTrace U t).tbrw.2.2.val = []) :
    rootVisitCount U (t + 1) = rootVisitCount U t + 1 := by
  unfold rootVisitCount
  rw [simTrace_visits_succ U t []]
  simp [h]

lemma rootVisitCount_succ_of_ne_nil (U : List ℕ → ℕ → UrnState × ℕ) (t : ℕ)
    (h : (simTrace U t).addr (simTrace U t).tbrw.2.2.val ≠ []) :
    rootVisitCount U (t + 1) = rootVisitCount U t := by
  unfold rootVisitCount
  rw [simTrace_visits_succ U t []]
  simp [h]

lemma sideEntryCount_eq_card_draws {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) (m : ℕ) :
    sideEntryCount U b m =
      ((Finset.Icc 1 m).filter fun i =>
        (U [] i).2 ≠ 0 ∧ sideColor b ((U [] i).2)).card := by
  classical
  let S := sideColors U b m
  let x := U []
  let D : Finset ℕ := (Finset.Icc 1 m).filter fun i => (x i).2 ∈ S
  have hD_eq : D = (Finset.Icc 1 m).filter fun i =>
      (x i).2 ≠ 0 ∧ sideColor b ((x i).2) := by
    ext i
    simp only [D, Finset.mem_filter]
    constructor
    · rintro ⟨hi, hmem⟩
      have hmem' := (mem_sideColors).mp hmem
      exact ⟨hi, by omega, hmem'.2.1⟩
    · rintro ⟨hi, hne, hcol⟩
      have hiI := Finset.mem_Icc.mp hi
      refine ⟨hi, (mem_sideColors).mpr ⟨by omega, hcol, ?_⟩⟩
      have hcount_pos : 0 < urnColorCount x m (x i).2 := by
        unfold urnColorCount
        rw [Finset.card_pos]
        exact ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hiI.1, hiI.2⟩, rfl⟩⟩
      exact colorCount_pos_le_urnColorsAtZeroTime hU [] hcount_pos
  have hmemD : ∀ i ∈ D, (x i).2 ∈ S := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hcard_fiber :
      D.card = ∑ c ∈ S, (D.filter fun i => (x i).2 = c).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun i : ℕ => (x i).2) (s := D) (t := S) hmemD
    simpa using h
  have hfib_eq : ∀ c ∈ S, (D.filter fun i => (x i).2 = c).card =
      urnColorCount x m c := by
    intro c hc
    unfold urnColorCount
    congr 1
    ext i
    simp only [D, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hi1, hi2⟩, _⟩, heq⟩
      exact ⟨⟨hi1, hi2⟩, heq⟩
    · rintro ⟨⟨hi1, hi2⟩, heq⟩
      have hmem : (x i).2 ∈ S := by
        rw [heq]; exact hc
      exact ⟨⟨⟨hi1, hi2⟩, hmem⟩, heq⟩
  calc sideEntryCount U b m = ∑ c ∈ S, urnColorCount x m c := rfl
    _ = ∑ c ∈ S, (D.filter fun i => (x i).2 = c).card := by
        exact Finset.sum_congr rfl fun c hc => (hfib_eq c hc).symm
    _ = D.card := hcard_fiber.symm
    _ = ((Finset.Icc 1 m).filter fun i =>
        (U [] i).2 ≠ 0 ∧ sideColor b ((U [] i).2)).card := by rw [hD_eq]

lemma sideEntryCount_succ_of {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) (m : ℕ)
    (h : (U [] (m + 1)).2 ≠ 0 ∧ sideColor b ((U [] (m + 1)).2)) :
    sideEntryCount U b (m + 1) = sideEntryCount U b m + 1 := by
  classical
  rw [sideEntryCount_eq_card_draws hU b (m + 1),
    sideEntryCount_eq_card_draws hU b m]
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.filter_insert]
  rw [ite_eq_left h]
  have hmem : m + 1 ∉ (Finset.Icc 1 m).filter fun i =>
      (U [] i).2 ≠ 0 ∧ sideColor b ((U [] i).2) := by
    simp
  rw [Finset.card_insert_of_notMem hmem]

lemma sideEntryCount_succ_of_not {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) (m : ℕ)
    (h : ¬ ((U [] (m + 1)).2 ≠ 0 ∧ sideColor b ((U [] (m + 1)).2))) :
    sideEntryCount U b (m + 1) = sideEntryCount U b m := by
  classical
  rw [sideEntryCount_eq_card_draws hU b (m + 1),
    sideEntryCount_eq_card_draws hU b m]
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.filter_insert]
  rw [ite_eq_right h]

lemma isSide_append_singleton {b : Bool} {w : List ℕ} {c : ℕ} (hw : isSide b w) :
    isSide b (w ++ [c]) := by
  rcases hw with ⟨k, w', rfl⟩
  refine ⟨k, w' ++ [c], ?_⟩
  simp

lemma not_isSide_append_singleton {b : Bool} {w : List ℕ} {c : ℕ}
    (hw : ¬ isSide b w) (hne : w ≠ []) : ¬ isSide b (w ++ [c]) := by
  intro h
  obtain ⟨a, ws, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.cons_append] at h
  have hcol : sideColor b a := (isSide_cons_iff (b := b) (c := a) (w := ws ++ [c])).mp h
  exact hw ((isSide_cons_iff (b := b) (c := a) (w := ws)).mpr hcol)

lemma not_isSide_dropLast {b : Bool} {w : List ℕ} (hw : ¬ isSide b w) :
    ¬ isSide b w.dropLast := by
  intro hside
  cases w with
  | nil => exact hw hside
  | cons a ws =>
      cases ws with
      | nil => exact absurd hside (not_isSide_nil b)
      | cons b' rest =>
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b' rest)] at hside
          have hcol : sideColor b a :=
            (isSide_cons_iff (b := b) (c := a)
              (w := (b' :: rest).dropLast)).mp hside
          exact hw ((isSide_cons_iff (b := b) (c := a)
            (w := b' :: rest)).mpr hcol)

lemma dropLast_eq_nil_of_isSide_not_isSide {b : Bool} {w : List ℕ}
    (hside : isSide b w) (hnot : ¬ isSide b w.dropLast) : w.dropLast = [] := by
  cases w with
  | nil => exact absurd hside (not_isSide_nil b)
  | cons a ws =>
      have hcol : sideColor b a :=
        (isSide_cons_iff (b := b) (c := a) (w := ws)).mp hside
      cases ws with
      | nil => simp
      | cons c rest =>
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil c rest)] at hnot
          exact absurd ((isSide_cons_iff (b := b) (c := a)
            (w := (c :: rest).dropLast)).mpr hcol) hnot

lemma not_isSide_addr_zero (b : Bool) (U : List ℕ → ℕ → UrnState × ℕ) :
    ¬ isSide b ((simTrace U 0).addr (simTrace U 0).tbrw.2.2.val) := by
  change ¬ isSide b []
  exact not_isSide_nil b

/-- One-step address agreement for a non-side state. -/
lemma simTrace_step_addr_agree {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) {p s : ℕ}
    (hns : ¬ isSide b ((simTrace U p).addr (simTrace U p).tbrw.2.2.val))
    (haddr : (simTrace U p).addr (simTrace U p).tbrw.2.2.val =
      (simTrace (zeroSide b U) s).addr (simTrace (zeroSide b U) s).tbrw.2.2.val)
    (hvis : (simTrace (zeroSide b U) s).visits
        ((simTrace U p).addr (simTrace U p).tbrw.2.2.val) =
      (simTrace U p).visits ((simTrace U p).addr (simTrace U p).tbrw.2.2.val)) :
    (simTrace U (p + 1)).addr (simTrace U (p + 1)).tbrw.2.2.val =
      (simTrace (zeroSide b U) (s + 1)).addr
        (simTrace (zeroSide b U) (s + 1)).tbrw.2.2.val := by
  classical
  let w := (simTrace U p).addr (simTrace U p).tbrw.2.2.val
  let dU := (U w ((simTrace U p).visits w + 1)).2
  let dZ := (zeroSide b U
      ((simTrace (zeroSide b U) s).addr (simTrace (zeroSide b U) s).tbrw.2.2.val)
      ((simTrace (zeroSide b U) s).visits
        ((simTrace (zeroSide b U) s).addr (simTrace (zeroSide b U) s).tbrw.2.2.val) + 1)).2
  have hd : dU = dZ := by
    dsimp [dU, dZ, w]
    rw [← haddr, hvis, zeroSide_of_not_isSide hns]
  have hU' := simTrace_step_addr hU p
  have hZ' := simTrace_step_addr (validUrnArray_zeroSide hU b) s
  dsimp only [dU] at hd
  -- rewrite hZ's draw expression through address and visit equality
  rcases hU' with ⟨hd0, hdrop⟩ | ⟨hdne, happ⟩
  · have hz0 : (zeroSide b U
        ((simTrace (zeroSide b U) s).addr (simTrace (zeroSide b U) s).tbrw.2.2.val)
        ((simTrace (zeroSide b U) s).visits
          ((simTrace (zeroSide b U) s).addr (simTrace (zeroSide b U) s).tbrw.2.2.val) + 1)).2 = 0 := by
      dsimp only [dZ] at hd
      rw [← hd]; exact hd0
    rcases hZ' with ⟨_, hzd⟩ | ⟨hzne, _⟩
    · rw [hdrop, hzd, haddr]
    · exact absurd hz0 hzne
  · have hdneZ : (zeroSide b U
        ((simTrace (zeroSide b U) s).addr (simTrace (zeroSide b U) s).tbrw.2.2.val)
        ((simTrace (zeroSide b U) s).visits
          ((simTrace (zeroSide b U) s).addr (simTrace (zeroSide b U) s).tbrw.2.2.val) + 1)).2 ≠ 0 := by
      dsimp only [dZ] at hd
      rw [← hd]; exact hdne
    rcases hZ' with ⟨hz0, _⟩ | ⟨_, hzapp⟩
    · exact absurd hz0 hdneZ
    · rw [happ, hzapp]
      dsimp only [dZ] at hd
      rw [hd, haddr]

/-- One-step agreement of visits on non-side addresses. -/
lemma simTrace_step_visits_agree (U : List ℕ → ℕ → UrnState × ℕ) (b : Bool)
    {p s : ℕ}
    (haddr : (simTrace U p).addr (simTrace U p).tbrw.2.2.val =
      (simTrace (zeroSide b U) s).addr (simTrace (zeroSide b U) s).tbrw.2.2.val)
    (hvis : ∀ w, ¬ isSide b w →
      (simTrace (zeroSide b U) s).visits w = (simTrace U p).visits w)
    : ∀ w, ¬ isSide b w →
      (simTrace (zeroSide b U) (s + 1)).visits w =
        (simTrace U (p + 1)).visits w := by
  intro w hw
  rw [simTrace_visits_succ (zeroSide b U) s w, simTrace_visits_succ U p w,
    hvis w hw, ← haddr]


/-- `zTime U b t`: wall time in the `zeroSide` trajectory corresponding to a non-side
time `t` of `simTrace U`. -/
@[expose] noncomputable def zTime (U : List ℕ → ℕ → UrnState × ℕ) (b : Bool) (t : ℕ) : ℕ :=
  nonSideVisits U b t + sideEntryCount U b (rootVisitCount U t)

lemma exists_prev_nonSide {U : List ℕ → ℕ → UrnState × ℕ} {b : Bool} {t : ℕ}
    (ht0 : 0 < t) :
    ∃ p, p < t ∧ ¬ isSide b ((simTrace U p).addr (simTrace U p).tbrw.2.2.val) ∧
      ∀ r, p < r → r < t →
        isSide b ((simTrace U r).addr (simTrace U r).tbrw.2.2.val) := by
  classical
  let A := (Finset.range t).filter fun r =>
    ¬ isSide b ((simTrace U r).addr (simTrace U r).tbrw.2.2.val)
  have h0 : 0 ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_range]
    exact ⟨ht0, not_isSide_addr_zero b U⟩
  let p := A.max' ⟨0, h0⟩
  have hpA : p ∈ A := Finset.max'_mem A _
  have hle : ∀ r ∈ A, r ≤ p := fun r hr => Finset.le_max' A r hr
  have hpt : p < t := (Finset.mem_filter.mp hpA).1 |> Finset.mem_range.mp
  have hpns : ¬ isSide b ((simTrace U p).addr (simTrace U p).tbrw.2.2.val) :=
    (Finset.mem_filter.mp hpA).2
  refine ⟨p, hpt, hpns, ?_⟩
  intro r hpr hrt
  by_contra hns
  have hrA : r ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_range]
    exact ⟨hrt, hns⟩
  have hrp := hle r hrA
  omega

lemma nonSideVisits_eq_prev_add {U : List ℕ → ℕ → UrnState × ℕ} {b : Bool} {p t : ℕ}
    (hpt : p < t)
    (hp : ¬ isSide b ((simTrace U p).addr (simTrace U p).tbrw.2.2.val))
    (hbetween : ∀ r, p < r → r < t →
      isSide b ((simTrace U r).addr (simTrace U r).tbrw.2.2.val)) :
    nonSideVisits U b t = nonSideVisits U b p + 1 := by
  classical
  unfold nonSideVisits
  have hset : (Finset.range t).filter (fun r =>
        ¬ isSide b ((simTrace U r).addr (simTrace U r).tbrw.2.2.val)) =
      insert p ((Finset.range p).filter fun r =>
        ¬ isSide b ((simTrace U r).addr (simTrace U r).tbrw.2.2.val)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hrt, hns⟩
      by_cases hrp : r < p
      · exact Or.inr ⟨hrp, hns⟩
      · by_cases hrp' : r = p
        · exact Or.inl hrp'
        · exfalso
          have hle : p < r := by omega
          exact hns (hbetween r hle hrt)
    · rintro (rfl | ⟨hrp, _⟩)
      · exact ⟨hpt, hp⟩
      · exact ⟨hrp.trans hpt, by assumption⟩
  rw [hset]
  have hnot : p ∉ (Finset.range p).filter fun r =>
      ¬ isSide b ((simTrace U r).addr (simTrace U r).tbrw.2.2.val) := by simp
  rw [Finset.card_insert_of_notMem hnot]

lemma rootVisitCount_eq_add_card_Ico {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (p t : ℕ) (hpt : p ≤ t) :
    rootVisitCount U t = rootVisitCount U p +
      ((Finset.Ico p t).filter fun r =>
        (simTrace U r).addr (simTrace U r).tbrw.2.2.val = []).card := by
  classical
  have hvt := (simTrace_invariants hU t).2.2.2.2.2.2.1 []
  have hvp := (simTrace_invariants hU p).2.2.2.2.2.2.1 []
  change (simTrace U t).visits [] = (simTrace U p).visits [] + _
  rw [hvt, hvp]
  have hunion : Finset.range t = Finset.range p ∪ Finset.Ico p t := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hfil : (Finset.range t).filter (fun r =>
        (simTrace U r).addr (simTrace U r).tbrw.2.2.val = []) =
      ((Finset.range p).filter fun r =>
        (simTrace U r).addr (simTrace U r).tbrw.2.2.val = []) ∪
      ((Finset.Ico p t).filter fun r =>
        (simTrace U r).addr (simTrace U r).tbrw.2.2.val = []) := by
    rw [hunion, Finset.filter_union]
  rw [hfil]
  have hdisj : Disjoint
      ((Finset.range p).filter fun r =>
        (simTrace U r).addr (simTrace U r).tbrw.2.2.val = [])
      ((Finset.Ico p t).filter fun r =>
        (simTrace U r).addr (simTrace U r).tbrw.2.2.val = []) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    have hrp : r < p := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have hrge : p ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
    omega
  rw [Finset.card_union_of_disjoint hdisj]


lemma simTrace_visits_eq_add_card_Ico {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (w : List ℕ) (p t : ℕ) (hpt : p ≤ t) :
    (simTrace U t).visits w = (simTrace U p).visits w +
      ((Finset.Ico p t).filter fun r =>
        (simTrace U r).addr (simTrace U r).tbrw.2.2.val = w).card := by
  classical
  have hvt := (simTrace_invariants hU t).2.2.2.2.2.2.1 w
  have hvp := (simTrace_invariants hU p).2.2.2.2.2.2.1 w
  rw [hvt, hvp]
  have hunion : Finset.range t = Finset.range p ∪ Finset.Ico p t := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hfil : (Finset.range t).filter (fun r =>
        (simTrace U r).addr (simTrace U r).tbrw.2.2.val = w) =
      ((Finset.range p).filter fun r =>
        (simTrace U r).addr (simTrace U r).tbrw.2.2.val = w) ∪
      ((Finset.Ico p t).filter fun r =>
        (simTrace U r).addr (simTrace U r).tbrw.2.2.val = w) := by
    rw [hunion, Finset.filter_union]
  rw [hfil]
  have hdisj : Disjoint
      ((Finset.range p).filter fun r =>
        (simTrace U r).addr (simTrace U r).tbrw.2.2.val = w)
      ((Finset.Ico p t).filter fun r =>
        (simTrace U r).addr (simTrace U r).tbrw.2.2.val = w) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    have hrp : r < p := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have hrge : p ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
    omega
  rw [Finset.card_union_of_disjoint hdisj]

@[expose] def NonSideAgree (U : List ℕ → ℕ → UrnState × ℕ) (b : Bool) (s t : ℕ) : Prop :=
  (simTrace (zeroSide b U) s).addr (simTrace (zeroSide b U) s).tbrw.2.2.val =
    (simTrace U t).addr (simTrace U t).tbrw.2.2.val ∧
  (∀ w, ¬ isSide b w →
    (simTrace (zeroSide b U) s).visits w = (simTrace U t).visits w) ∧
  rootLoopCount (simTBRW (zeroSide b U)) s = rootLoopCount (simTBRW U) t

lemma sideEntryCount_zero {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) : sideEntryCount U b 0 = 0 := by
  classical
  unfold sideEntryCount
  have hS : sideColors U b 0 = ∅ := by
    ext c
    simp only [mem_sideColors, Finset.notMem_empty, iff_false]
    intro h
    have hC : urnColorsAtZeroTime (U []) 0 = 0 := by
      rw [urnColorsAtZeroTime, urnZeroTime_zero]
      simp [hU [] |>.1, initialUrn]
    omega
  rw [hS]
  simp

lemma zTime_zero {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) : zTime U b 0 = 0 := by
  unfold zTime nonSideVisits rootVisitCount
  simp [simTrace, simInit, sideEntryCount_zero hU b]


lemma zTime_succ_nonSide {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) (p : ℕ)
    (hp : ¬ isSide b ((simTrace U p).addr (simTrace U p).tbrw.2.2.val))
    (hnext : ¬ isSide b ((simTrace U (p + 1)).addr (simTrace U (p + 1)).tbrw.2.2.val)) :
    zTime U b (p + 1) = zTime U b p + 1 := by
  classical
  have hns := nonSideVisits_eq_prev_add (U := U) (b := b) (p := p) (t := p + 1)
    (Nat.lt_succ_self p) hp (fun r h1 h2 => by omega)
  have hentry : sideEntryCount U b (rootVisitCount U (p + 1)) =
      sideEntryCount U b (rootVisitCount U p) := by
    by_cases hroot : (simTrace U p).addr (simTrace U p).tbrw.2.2.val = []
    · have hrv := rootVisitCount_succ_of_eq_nil U p hroot
      rw [hrv]
      have hnot : ¬ ((U [] (rootVisitCount U p + 1)).2 ≠ 0 ∧
          sideColor b ((U [] (rootVisitCount U p + 1)).2)) := by
        rintro ⟨hne, hcol⟩
        have hcol' : isSide b [(U [] (rootVisitCount U p + 1)).2] :=
          (isSide_cons_iff (b := b) (c := (U [] (rootVisitCount U p + 1)).2)
            (w := [])).mpr hcol
        have hstep := simTrace_step_addr hU p
        dsimp only at hstep
        rw [hroot] at hstep
        have hdraw_eq : (U [] ((simTrace U p).visits [] + 1)).2 =
            (U [] (rootVisitCount U p + 1)).2 := rfl
        rw [hdraw_eq] at hstep
        rcases hstep with ⟨hd0, hdrop⟩ | ⟨hdne, happ⟩
        · exact hne hd0
        · have hnext_side : isSide b ((simTrace U (p + 1)).addr
              (simTrace U (p + 1)).tbrw.2.2.val) := by
            rw [happ]
            simpa using hcol'
          exact hnext hnext_side
      rw [sideEntryCount_succ_of_not hU b (rootVisitCount U p) hnot]
    · have hrv := rootVisitCount_succ_of_ne_nil U p hroot
      rw [hrv]
  unfold zTime
  rw [hns, hentry]
  omega


lemma rootVisitCount_side_excursion {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {b : Bool} {p t : ℕ} (hpt : p < t)
    (hp_root : (simTrace U p).addr (simTrace U p).tbrw.2.2.val = [])
    (hbetween : ∀ r, p < r → r < t →
      isSide b ((simTrace U r).addr (simTrace U r).tbrw.2.2.val)) :
    rootVisitCount U t = rootVisitCount U p + 1 := by
  classical
  rw [rootVisitCount_eq_add_card_Ico hU p t hpt.le]
  have hfilter : (Finset.Ico p t).filter (fun r =>
        (simTrace U r).addr (simTrace U r).tbrw.2.2.val = []) = {p} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hpr, hrt⟩, hroot⟩
      by_contra hne
      have hpr' : p < r := by omega
      have hside := hbetween r hpr' hrt
      rw [hroot] at hside
      exact not_isSide_nil b hside
    · rintro rfl
      exact ⟨⟨le_rfl, hpt⟩, hp_root⟩
  rw [hfilter, Finset.card_singleton]

lemma addr_side_excursion_return {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {b : Bool} {p t : ℕ} (hp1t : p + 1 < t)
    (ht : ¬ isSide b ((simTrace U t).addr (simTrace U t).tbrw.2.2.val))
    (hbetween : ∀ r, p < r → r < t →
      isSide b ((simTrace U r).addr (simTrace U r).tbrw.2.2.val)) :
    (simTrace U t).addr (simTrace U t).tbrw.2.2.val = [] := by
  classical
  have hpt : p < t := by omega
  have hrmem : p < t - 1 := by omega
  have hside_prev : isSide b ((simTrace U (t - 1)).addr
      (simTrace U (t - 1)).tbrw.2.2.val) :=
    hbetween (t - 1) (by omega) (by omega)
  have hstep := simTrace_step_addr hU (t - 1)
  have ht_eq : t - 1 + 1 = t := by omega
  rw [ht_eq] at hstep
  rcases hstep with ⟨hd0, hdrop⟩ | ⟨hdne, happ⟩
  · have hnot : ¬ isSide b (((simTrace U (t - 1)).addr
        (simTrace U (t - 1)).tbrw.2.2.val).dropLast) := by
      rw [← hdrop]; exact ht
    have hnil := dropLast_eq_nil_of_isSide_not_isSide hside_prev hnot
    rw [hdrop, hnil]
  · rw [happ] at ht
    exact absurd (isSide_append_singleton hside_prev) ht

lemma visits_side_excursion {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {b : Bool} {p t : ℕ} (hpt : p < t)
    (hp_root : (simTrace U p).addr (simTrace U p).tbrw.2.2.val = [])
    (hbetween : ∀ r, p < r → r < t →
      isSide b ((simTrace U r).addr (simTrace U r).tbrw.2.2.val)) :
    ∀ w, ¬ isSide b w →
      (simTrace U t).visits w =
        (simTrace U p).visits w + if w = [] then 1 else 0 := by
  intro w hw
  classical
  rw [simTrace_visits_eq_add_card_Ico hU w p t hpt.le]
  have hfilter : (Finset.Ico p t).filter (fun r =>
        (simTrace U r).addr (simTrace U r).tbrw.2.2.val = w) =
      if w = [] then {p} else ∅ := by
    by_cases hw0 : w = []
    · subst hw0
      rw [ite_eq_left rfl]
      ext r
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hpr, hrt⟩, hroot⟩
        by_contra hne
        have hpr' : p < r := by omega
        have hside := hbetween r hpr' hrt
        rw [hroot] at hside
        exact not_isSide_nil b hside
      · rintro rfl
        exact ⟨⟨le_rfl, hpt⟩, hp_root⟩
    · rw [ite_eq_right hw0]
      ext r
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hpr, hrt⟩, haddr⟩
      by_cases hrp : r = p
      · subst hrp
        rw [hp_root] at haddr
        exact hw0 haddr.symm
      · have hr_gt : p < r := by omega
        have hside := hbetween r hr_gt hrt
        rw [haddr] at hside
        exact hw hside
  rw [hfilter]
  by_cases hw0 : w = []
  · subst w
    simp
  · simp [hw0]


lemma zTime_side_excursion {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) {p t : ℕ} (hp1t : p + 1 < t)
    (hpns : ¬ isSide b ((simTrace U p).addr (simTrace U p).tbrw.2.2.val))
    (hbetween : ∀ r, p < r → r < t →
      isSide b ((simTrace U r).addr (simTrace U r).tbrw.2.2.val)) :
    zTime U b t = zTime U b p + 2 := by
  classical
  have hpt : p < t := by omega
  have hside_next : isSide b ((simTrace U (p + 1)).addr
      (simTrace U (p + 1)).tbrw.2.2.val) :=
    hbetween (p + 1) (by omega) hp1t
  have hp_root : (simTrace U p).addr (simTrace U p).tbrw.2.2.val = [] := by
    by_contra hne
    have hstep := simTrace_step_addr hU p
    rcases hstep with ⟨hd0, hdrop⟩ | ⟨hdne, happ⟩
    · apply not_isSide_dropLast hpns
      rw [← hdrop]
      exact hside_next
    · apply not_isSide_append_singleton hpns hne
      rw [← happ]
      exact hside_next
  have hdraw_cond : (U [] (rootVisitCount U p + 1)).2 ≠ 0 ∧
      sideColor b ((U [] (rootVisitCount U p + 1)).2) := by
    have hstep := simTrace_step_addr hU p
    dsimp only at hstep
    rw [hp_root] at hstep
    have hdraw_eq : (U [] ((simTrace U p).visits [] + 1)).2 =
        (U [] (rootVisitCount U p + 1)).2 := rfl
    rw [hdraw_eq] at hstep
    rcases hstep with ⟨hd0, hdrop⟩ | ⟨hdne, happ⟩
    · rw [hdrop] at hside_next
      exact absurd hside_next (not_isSide_nil b)
    · constructor
      · exact hdne
      · have hnext' : isSide b [(U [] (rootVisitCount U p + 1)).2] := by
          simpa [happ] using hside_next
        exact (isSide_cons_iff (b := b) (c := (U [] (rootVisitCount U p + 1)).2)
          (w := [])).mp hnext'
  have hns := nonSideVisits_eq_prev_add (U := U) (b := b) (p := p) (t := t)
    hpt hpns hbetween
  have hrv := rootVisitCount_side_excursion hU hpt hp_root hbetween
  unfold zTime
  rw [hns, hrv, sideEntryCount_succ_of hU b (rootVisitCount U p) hdraw_cond]
  omega


lemma isSide_ne_nil {b : Bool} {w : List ℕ} (h : isSide b w) : w ≠ [] := by
  rcases h with ⟨k, w', rfl⟩
  simp

lemma simTBRW_val_eq_zero_iff_addr_eq_nil {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (t : ℕ) :
    ((simTBRW U t).2.2.val = 0) ↔
      (simTrace U t).addr (simTrace U t).tbrw.2.2.val = [] := by
  obtain ⟨hinj, _, hroot, _⟩ := simTrace_invariants hU t
  constructor
  · intro hval
    change (simTrace U t).addr (simTBRW U t).2.2.val = []
    rw [hval]
    exact hroot
  · intro haddr
    have hsize : (simTBRW U t).2.2.val < (simTrace U t).tbrw.1 + 1 :=
      (simTBRW U t).2.2.isLt
    have hroot0 : (simTrace U t).addr (simTBRW U t).2.2.val =
        (simTrace U t).addr 0 := by
      change (simTrace U t).addr (simTrace U t).tbrw.2.2.val = _
      rw [haddr, hroot]
    exact hinj (simTrace U t).tbrw.2.2.val hsize 0 (by omega) hroot0

lemma rootLoopAt_simTBRW_iff {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (t : ℕ) :
    rootLoopAt (simTBRW U) t ↔
      (simTrace U t).addr (simTrace U t).tbrw.2.2.val = [] ∧
      (simTrace U (t + 1)).addr (simTrace U (t + 1)).tbrw.2.2.val = [] := by
  unfold rootLoopAt
  rw [simTBRW_val_eq_zero_iff_addr_eq_nil hU t,
    simTBRW_val_eq_zero_iff_addr_eq_nil hU (t + 1)]

lemma rootLoopAt_simTBRW_false_of_isSide {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) {b : Bool} {i : ℕ}
    (h : isSide b ((simTrace U i).addr (simTrace U i).tbrw.2.2.val)) :
    ¬ rootLoopAt (simTBRW U) i := by
  rw [rootLoopAt_simTBRW_iff hU i]
  rintro ⟨hroot, _⟩
  exact isSide_ne_nil h hroot

lemma rootLoopCount_eq_add_card_Ico (x : ℕ → TBRWState) (p t : ℕ) (hpt : p ≤ t) :
    rootLoopCount x t = rootLoopCount x p +
      ((Finset.Ico p t).filter fun i => rootLoopAt x i).card := by
  classical
  unfold rootLoopCount
  have hunion : Finset.range t = Finset.range p ∪ Finset.Ico p t := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hfil : (Finset.range t).filter (fun i => rootLoopAt x i) =
      ((Finset.range p).filter fun i => rootLoopAt x i) ∪
      ((Finset.Ico p t).filter fun i => rootLoopAt x i) := by
    rw [hunion, Finset.filter_union]
  rw [hfil]
  have hdisj : Disjoint
      ((Finset.range p).filter fun i => rootLoopAt x i)
      ((Finset.Ico p t).filter fun i => rootLoopAt x i) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    have hrp : r < p := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have hrge : p ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
    omega
  rw [Finset.card_union_of_disjoint hdisj]

set_option maxHeartbeats 1000000 in
lemma nonSideAgree_sideExcursion {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) {p t : ℕ} (hp1t : p + 1 < t)
    (hpns : ¬ isSide b ((simTrace U p).addr (simTrace U p).tbrw.2.2.val))
    (htns : ¬ isSide b ((simTrace U t).addr (simTrace U t).tbrw.2.2.val))
    (hbetween : ∀ r, p < r → r < t →
      isSide b ((simTrace U r).addr (simTrace U r).tbrw.2.2.val))
    (hp_agree : NonSideAgree U b (zTime U b p) p) :
    NonSideAgree U b (zTime U b p + 2) t := by
  classical
  have hpt : p < t := by omega
  have hside_next : isSide b ((simTrace U (p + 1)).addr
      (simTrace U (p + 1)).tbrw.2.2.val) :=
    hbetween (p + 1) (by omega) hp1t
  have hp_root : (simTrace U p).addr (simTrace U p).tbrw.2.2.val = [] := by
    by_contra hne
    have hstep := simTrace_step_addr hU p
    rcases hstep with ⟨hd0, hdrop⟩ | ⟨hdne, happ⟩
    · apply not_isSide_dropLast hpns
      rw [← hdrop]
      exact hside_next
    · apply not_isSide_append_singleton hpns hne
      rw [← happ]
      exact hside_next
  have hstep_addr1 : (simTrace U (p + 1)).addr (simTrace U (p + 1)).tbrw.2.2.val =
      (simTrace (zeroSide b U) (zTime U b p + 1)).addr
        (simTrace (zeroSide b U) (zTime U b p + 1)).tbrw.2.2.val := by
    refine simTrace_step_addr_agree hU b hpns ?_ ?_
    · exact hp_agree.1.symm
    · exact hp_agree.2.1 _ hpns
  have hZside1 : isSide b ((simTrace (zeroSide b U) (zTime U b p + 1)).addr
      (simTrace (zeroSide b U) (zTime U b p + 1)).tbrw.2.2.val) := by
    rw [← hstep_addr1]
    exact hside_next
  have hZdraw0 : (zeroSide b U
      ((simTrace (zeroSide b U) (zTime U b p + 1)).addr
        (simTrace (zeroSide b U) (zTime U b p + 1)).tbrw.2.2.val)
      ((simTrace (zeroSide b U) (zTime U b p + 1)).visits
        ((simTrace (zeroSide b U) (zTime U b p + 1)).addr
          (simTrace (zeroSide b U) (zTime U b p + 1)).tbrw.2.2.val) + 1)).2 = 0 := by
    rw [zeroSide_of_isSide hZside1]
    rfl
  have hstepZ2 := simTrace_step_addr (validUrnArray_zeroSide hU b) (zTime U b p + 1)
  dsimp only at hstepZ2
  have hZaddr2 : (simTrace (zeroSide b U) (zTime U b p + 2)).addr
      (simTrace (zeroSide b U) (zTime U b p + 2)).tbrw.2.2.val =
      ((simTrace (zeroSide b U) (zTime U b p + 1)).addr
        (simTrace (zeroSide b U) (zTime U b p + 1)).tbrw.2.2.val).dropLast := by
    rcases hstepZ2 with ⟨_, hdrop⟩ | ⟨hne, _⟩
    · exact hdrop
    · exact absurd hZdraw0 hne
  have hnext_eq : (simTrace U (p + 1)).addr (simTrace U (p + 1)).tbrw.2.2.val =
      [(U ((simTrace U p).addr (simTrace U p).tbrw.2.2.val)
        ((simTrace U p).visits ((simTrace U p).addr
          (simTrace U p).tbrw.2.2.val) + 1)).2] := by
    have hstep := simTrace_step_addr hU p
    dsimp only at hstep
    rcases hstep with ⟨hd0, hdrop⟩ | ⟨hdne, happ⟩
    · rw [hdrop, hp_root] at hside_next
      exact absurd hside_next (not_isSide_nil b)
    · rw [happ, hp_root, List.nil_append]
  have hUt_addr : (simTrace U t).addr (simTrace U t).tbrw.2.2.val = [] :=
    addr_side_excursion_return hU hp1t htns hbetween
  have haddr_eq : (simTrace (zeroSide b U) (zTime U b p + 2)).addr
      (simTrace (zeroSide b U) (zTime U b p + 2)).tbrw.2.2.val =
      (simTrace U t).addr (simTrace U t).tbrw.2.2.val := by
    rw [hZaddr2, ← hstep_addr1, hnext_eq, hUt_addr, List.dropLast_singleton]
  refine ⟨haddr_eq, ?_, ?_⟩
  · intro w hw
    have hZ2 : (simTrace (zeroSide b U) (zTime U b p + 2)).visits w =
        (simTrace (zeroSide b U) (zTime U b p + 1)).visits w := by
      rw [simTrace_visits_succ (zeroSide b U) (zTime U b p + 1) w]
      have hne : (simTrace (zeroSide b U) (zTime U b p + 1)).addr
          (simTrace (zeroSide b U) (zTime U b p + 1)).tbrw.2.2.val ≠ w := by
        intro heq
        apply hw
        rw [← heq]
        exact hZside1
      simp [hne]
    have hZ1 : (simTrace (zeroSide b U) (zTime U b p + 1)).visits w =
        (simTrace (zeroSide b U) (zTime U b p)).visits w +
          if (simTrace (zeroSide b U) (zTime U b p)).addr
            (simTrace (zeroSide b U) (zTime U b p)).tbrw.2.2.val = w then 1 else 0 :=
      simTrace_visits_succ (zeroSide b U) (zTime U b p) w
    have hZs0 : (simTrace (zeroSide b U) (zTime U b p)).visits w =
        (simTrace U p).visits w := hp_agree.2.1 w hw
    have hZs0_addr : (simTrace (zeroSide b U) (zTime U b p)).addr
        (simTrace (zeroSide b U) (zTime U b p)).tbrw.2.2.val = [] := by
      rw [hp_agree.1, hp_root]
    have hZ_total : (simTrace (zeroSide b U) (zTime U b p + 2)).visits w =
        (simTrace U p).visits w + if w = [] then 1 else 0 := by
      rw [hZ2, hZ1, hZs0, hZs0_addr]
      by_cases hw0 : w = []
      · subst w; simp
      · simp [hw0, Ne.symm hw0]
    rw [hZ_total]
    exact (visits_side_excursion hU hpt hp_root hbetween w hw).symm
  · -- rootLoopCount equality across the side excursion
    have hZ_loop : rootLoopCount (simTBRW (zeroSide b U)) (zTime U b p + 2) =
        rootLoopCount (simTBRW (zeroSide b U)) (zTime U b p) := by
      rw [rootLoopCount_eq_add_card_Ico (simTBRW (zeroSide b U))
        (zTime U b p) (zTime U b p + 2) (by omega)]
      have hempty : ((Finset.Ico (zTime U b p) (zTime U b p + 2)).filter fun i =>
            rootLoopAt (simTBRW (zeroSide b U)) i) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi
        rcases hi with ⟨⟨hge, hlt⟩, hloop⟩
        have hi_cases : i = zTime U b p ∨ i = zTime U b p + 1 := by omega
        rcases hi_cases with rfl | rfl
        · have hZside1' : isSide b ((simTrace (zeroSide b U) (zTime U b p + 1)).addr
              (simTrace (zeroSide b U) (zTime U b p + 1)).tbrw.2.2.val) := hZside1
          rw [rootLoopAt_simTBRW_iff (validUrnArray_zeroSide hU b) (zTime U b p)] at hloop
          exact isSide_ne_nil hZside1' hloop.2
        · exact rootLoopAt_simTBRW_false_of_isSide (validUrnArray_zeroSide hU b) hZside1 hloop
      rw [hempty]
      simp
    rw [hZ_loop, hp_agree.2.2]
    symm
    rw [rootLoopCount_eq_add_card_Ico (simTBRW U) p t hpt.le]
    have hempty : ((Finset.Ico p t).filter fun i => rootLoopAt (simTBRW U) i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi
      rcases hi with ⟨⟨hge, hlt⟩, hloop⟩
      by_cases hip : i = p
      · subst i
        rw [rootLoopAt_simTBRW_iff hU p] at hloop
        exact isSide_ne_nil hside_next hloop.2
      · have hgt : p < i := by omega
        exact rootLoopAt_simTBRW_false_of_isSide hU (hbetween i hgt hlt) hloop
    rw [hempty]
    simp

/-- **Exact step correspondence.** If the walker is outside side `b` at time `n`,
then `simTrace (zeroSide b U)` at time `zTime U b n` has the same address and the
same visit counts at every non-side address. -/
theorem simTrace_zeroSide_correspond {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) {n : ℕ}
    (hclosed : ¬ isSide b ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)) :
    NonSideAgree U b (zTime U b n) n := by
  classical
  have hmain : ∀ t, t ≤ n →
      ¬ isSide b ((simTrace U t).addr (simTrace U t).tbrw.2.2.val) →
      NonSideAgree U b (zTime U b t) t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
        intro htn htns
        by_cases ht0 : t = 0
        · subst t
          rw [zTime_zero hU b]
          refine ⟨?_, ?_, ?_⟩
          · rfl
          · intro w hw
            rfl
          · simp [rootLoopCount]
        · have htpos : 0 < t := by omega
          obtain ⟨p, hplt, hpns, hbetween⟩ :=
            exists_prev_nonSide (U := U) (b := b) htpos
          have hp_agree := ih p hplt (le_trans hplt.le htn) hpns
          by_cases hadj : p + 1 = t
          · subst t
            have hz_inc := zTime_succ_nonSide hU b p hpns htns
            rw [hz_inc]
            have haddr1 := simTrace_step_addr_agree hU b hpns
              hp_agree.1.symm (hp_agree.2.1 _ hpns)
            have hloop_iff : rootLoopAt (simTBRW (zeroSide b U)) (zTime U b p) ↔
                rootLoopAt (simTBRW U) p := by
              rw [rootLoopAt_simTBRW_iff (validUrnArray_zeroSide hU b),
                rootLoopAt_simTBRW_iff hU]
              constructor
              · rintro ⟨h1, h2⟩
                exact ⟨by rwa [hp_agree.1] at h1, by
                  have h2' := h2
                  rw [← haddr1] at h2'
                  exact h2'⟩
              · rintro ⟨h1, h2⟩
                exact ⟨by rw [hp_agree.1]; exact h1, by
                  rw [← haddr1]; exact h2⟩
            refine ⟨?_, ?_, ?_⟩
            · exact haddr1.symm
            · exact simTrace_step_visits_agree U b hp_agree.1.symm hp_agree.2.1
            · rw [rootLoopCount_succ, rootLoopCount_succ, hp_agree.2.2]
              by_cases hloop : rootLoopAt (simTBRW U) p
              · have hzloop := hloop_iff.mpr hloop
                rw [ite_eq_left hzloop, ite_eq_left hloop]
              · have hzloop : ¬ rootLoopAt (simTBRW (zeroSide b U)) (zTime U b p) :=
                  fun hz => hloop (hloop_iff.mp hz)
                rw [ite_eq_right hzloop, ite_eq_right hloop]
          · have hp1t : p + 1 < t := by omega
            have hzt := zTime_side_excursion hU b hp1t hpns hbetween
            rw [hzt]
            exact nonSideAgree_sideExcursion hU b hp1t hpns htns hbetween hp_agree
  exact hmain n le_rfl hclosed

lemma rootVisitCount_zeroSide_correspond {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) {n : ℕ}
    (hclosed : ¬ isSide b ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)) :
    rootVisitCount (zeroSide b U) (zTime U b n) = rootVisitCount U n := by
  have h := (simTrace_zeroSide_correspond hU b hclosed).2.1 [] (not_isSide_nil b)
  simpa [rootVisitCount] using h

lemma addr_zeroSide_correspond {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) {n : ℕ}
    (hclosed : ¬ isSide b ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)) :
    (simTrace (zeroSide b U) (zTime U b n)).addr
        (simTrace (zeroSide b U) (zTime U b n)).tbrw.2.2.val =
      (simTrace U n).addr (simTrace U n).tbrw.2.2.val :=
  (simTrace_zeroSide_correspond hU b hclosed).1

lemma walkerDepth_zeroSide_correspond {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) {n : ℕ}
    (hclosed : ¬ isSide b ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)) :
    walkerDepth (simTBRW (zeroSide b U) (zTime U b n)) =
      walkerDepth (simTBRW U n) := by
  rw [walkerDepth_simTBRW_eq_addr_length (validUrnArray_zeroSide hU b) (zTime U b n),
    walkerDepth_simTBRW_eq_addr_length hU n,
    addr_zeroSide_correspond hU b hclosed]


lemma rootLoopCount_zeroSide_correspond {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) {n : ℕ}
    (hclosed : ¬ isSide b ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)) :
    rootLoopCount (simTBRW (zeroSide b U)) (zTime U b n) =
      rootLoopCount (simTBRW U) n :=
  (simTrace_zeroSide_correspond hU b hclosed).2.2

lemma sideBpTotal_nonneg (U : List ℕ → ℕ → UrnState × ℕ) (b : Bool) (m : ℕ) :
    0 ≤ sideBpTotal U b m := by
  classical
  unfold sideBpTotal
  exact Finset.sum_nonneg fun c _ => bpTotalSum_nonneg _

lemma nonSideVisits_eq_sub_sideVisits (U : List ℕ → ℕ → UrnState × ℕ)
    (b : Bool) (n : ℕ) :
    nonSideVisits U b n = n - sideVisits U b n := by
  have h := nonSideVisits_add_sideVisits U b n
  omega

/-- The exact wall-time identity rewritten in terms of `zTime`. -/
theorem time_eq_zTime_add_two_sideBpTotal {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) (n : ℕ)
    (hclosed : ¬ isSide b ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)) :
    (n : ℤ) = (zTime U b n : ℤ) +
      2 * sideBpTotal U b (rootVisitCount U n) := by
  have h := time_eq_two_bpTotal_add_complement (U := U) (b := b) (n := n) hU hclosed
  have hsub := nonSideVisits_eq_sub_sideVisits U b n
  rw [← hsub] at h
  unfold zTime
  calc (n : ℤ) = 2 * sideBpTotal U b (rootVisitCount U n) +
        ((sideEntryCount U b (rootVisitCount U n) +
          nonSideVisits U b n : ℕ) : ℤ) := h
    _ = (nonSideVisits U b n +
          sideEntryCount U b (rootVisitCount U n) : ℕ) +
        2 * sideBpTotal U b (rootVisitCount U n) := by
        push_cast
        ring_nf
    _ = (nonSideVisits U b n : ℤ) +
          (sideEntryCount U b (rootVisitCount U n) : ℤ) +
        2 * sideBpTotal U b (rootVisitCount U n) := by
        push_cast
        ring

theorem n_eq_zTime_add_two_sideBpTotal {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) (n : ℕ)
    (hclosed : ¬ isSide b ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)) :
    n = zTime U b n +
      2 * (sideBpTotal U b (rootVisitCount U n)).toNat := by
  have h := time_eq_zTime_add_two_sideBpTotal (U := U) hU b n hclosed
  have hnonneg := sideBpTotal_nonneg U b (rootVisitCount U n)
  have htoNat : ((sideBpTotal U b (rootVisitCount U n)).toNat : ℤ) =
      sideBpTotal U b (rootVisitCount U n) := Int.toNat_of_nonneg hnonneg
  have hcast : (n : ℤ) = ((zTime U b n +
      2 * (sideBpTotal U b (rootVisitCount U n)).toNat : ℕ) : ℤ) := by
    push_cast
    rw [htoNat]
    linarith
  exact_mod_cast hcast

theorem zTime_le_n {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) (n : ℕ)
    (hclosed : ¬ isSide b ((simTrace U n).addr (simTrace U n).tbrw.2.2.val)) :
    zTime U b n ≤ n := by
  have h := n_eq_zTime_add_two_sideBpTotal (U := U) hU b n hclosed
  omega


/-- Candidate compressed times for the Step 5C union bound: they depend only on
`zeroSide b U`. -/
@[expose] noncomputable def candTimes (b : Bool)
    (U : List ℕ → ℕ → UrnState × ℕ) (n k H m_min : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter fun t =>
    rootLoopCount (simTBRW (zeroSide b U)) t < k ∧
    walkerDepth (simTBRW (zeroSide b U) t) < H ∧
    ¬ isSide b ((simTrace (zeroSide b U) t).addr
      (simTrace (zeroSide b U) t).tbrw.2.2.val) ∧
    m_min ≤ rootVisitCount (zeroSide b U) t

lemma mem_candTimes {b : Bool} {U : List ℕ → ℕ → UrnState × ℕ} {n k H m_min t : ℕ} :
    t ∈ candTimes b U n k H m_min ↔
      t ≤ n ∧
      rootLoopCount (simTBRW (zeroSide b U)) t < k ∧
      walkerDepth (simTBRW (zeroSide b U) t) < H ∧
      ¬ isSide b ((simTrace (zeroSide b U) t).addr
        (simTrace (zeroSide b U) t).tbrw.2.2.val) ∧
      m_min ≤ rootVisitCount (zeroSide b U) t := by
  classical
  unfold candTimes
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨ht, h1, h2, h3, h4⟩
    exact ⟨by omega, h1, h2, h3, h4⟩
  · rintro ⟨ht, h1, h2, h3, h4⟩
    exact ⟨by omega, h1, h2, h3, h4⟩

lemma event_mem_candTimes {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) {n k H m_min : ℕ}
    (hclosed : ¬ isSide b ((simTrace U n).addr (simTrace U n).tbrw.2.2.val))
    (hrootLoop : rootLoopCount (simTBRW U) n < k)
    (hdepth : walkerDepth (simTBRW U n) < H)
    (hm : m_min ≤ rootVisitCount U n) :
    zTime U b n ∈ candTimes b U n k H m_min ∧
      2 * sideBpTotal U b (rootVisitCount (zeroSide b U) (zTime U b n)) =
        (n : ℤ) - (zTime U b n : ℤ) := by
  constructor
  · rw [mem_candTimes]
    refine ⟨zTime_le_n hU b n hclosed, ?_, ?_, ?_, ?_⟩
    · rw [rootLoopCount_zeroSide_correspond hU b hclosed]
      exact hrootLoop
    · rw [walkerDepth_zeroSide_correspond hU b hclosed]
      exact hdepth
    · rw [addr_zeroSide_correspond hU b hclosed]
      exact hclosed
    · rw [rootVisitCount_zeroSide_correspond hU b hclosed]
      exact hm
  · rw [rootVisitCount_zeroSide_correspond hU b hclosed]
    have htime := time_eq_zTime_add_two_sideBpTotal (U := U) hU b n hclosed
    linarith


/-- Deterministic cardinality bound for `candTimes`, via the occupation-time
inequality applied to `zeroSide b U`. -/
lemma card_candTimes_le_bp {U : List ℕ → ℕ → UrnState × ℕ}
    (hU : ValidUrnArray U) (b : Bool) (n k H m_min : ℕ) :
    (candTimes b U n k H m_min).card ≤
      if k = 0 then 0 else
        2 * ∑ d ∈ Finset.range (H + 1), (simBP (zeroSide b U) k d).sum + 1 := by
  classical
  let Z := zeroSide b U
  let x := simTBRW Z
  have hUZ : ValidUrnArray Z := validUrnArray_zeroSide hU b
  by_cases hk0 : k = 0
  · rw [ite_eq_left hk0]
    have hempty : candTimes b U n k H m_min = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      rw [mem_candTimes] at ht
      have := ht.2.1
      rw [hk0] at this
      omega
    rw [hempty]
    simp
  · rw [ite_eq_right hk0]
    have hkpos : 1 ≤ k := by omega
    have hcard_le : (candTimes b U n k H m_min).card ≤
        ((Finset.range (n + 1)).filter fun t => walkerDepth (x t) < H).card := by
      refine Finset.card_le_card ?_
      intro t ht
      have ht' := mem_candTimes.mp ht
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by simpa [x, Z] using ht'.2.2.1⟩
    by_cases hlt : rootLoopCount x (n + 1) < k
    · have hocc := simTBRW_occupation_depth_lt_le hUZ (k := k) (H := H)
        (n := n + 1) hlt
      have hc : ((Finset.range (n + 1)).filter fun t => walkerDepth (x t) < H).card ≤
          2 * ∑ d ∈ Finset.range (H + 1), (simBP Z k d).sum := by
        simpa [x, Z] using hocc
      have hsum_eq : (∑ d ∈ Finset.range (H + 1), (simBP Z k d).sum) =
          (∑ d ∈ Finset.range (H + 1), (simBP (zeroSide b U) k d).sum) := rfl
      rw [hsum_eq] at hc
      exact le_trans hcard_le (le_trans hc (by omega))
    · have hle : k ≤ rootLoopCount x (n + 1) := by omega
      obtain ⟨N0, hN0le, hN0count⟩ :=
        exists_rootLoopCount_eq_of_le x (n + 1) k hle
      have hex : ∃ m, rootLoopCount x m = k := ⟨N0, hN0count⟩
      let N := Nat.find hex
      have hNcount : rootLoopCount x N = k := Nat.find_spec hex
      have hNle : N ≤ n + 1 := le_trans (Nat.find_min' hex hN0count) hN0le
      have hNpos : 0 < N := by
        by_contra h0
        have hN0eq : N = 0 := by omega
        rw [hN0eq] at hNcount
        simp [rootLoopCount] at hNcount
        omega
      obtain ⟨M, hNM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      have hNcount' : rootLoopCount x (M + 1) = k := by rwa [hNM] at hNcount
      have hNle' : M + 1 ≤ n + 1 := by rwa [hNM] at hNle
      have hMprev_lt : rootLoopCount x M < k := by
        have hne : rootLoopCount x M ≠ k :=
          Nat.find_min hex (by rw [hNM]; omega : M < N)
        have hmono : rootLoopCount x M ≤ rootLoopCount x (M + 1) :=
          rootLoopCount_mono x (by omega)
        omega
      have hsubset_rangeN : candTimes b U n k H m_min ⊆
          (Finset.range (M + 1)).filter fun t => walkerDepth (x t) < H := by
        intro t ht
        have ht' := mem_candTimes.mp ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · by_contra hge
          have hmono : rootLoopCount x (M + 1) ≤ rootLoopCount x t :=
            rootLoopCount_mono x (by omega)
          have hlt' : rootLoopCount x t < k := ht'.2.1
          omega
        · simpa [x, Z] using ht'.2.2.1
      have hocc := simTBRW_occupation_depth_lt_le hUZ (k := k) (H := H)
        (n := M) hMprev_lt
      have hocc' : ((Finset.range M).filter fun t => walkerDepth (x t) < H).card ≤
          2 * ∑ d ∈ Finset.range (H + 1), (simBP (zeroSide b U) k d).sum := by
        simpa [x, Z] using hocc
      have hrange : ((Finset.range (M + 1)).filter fun t => walkerDepth (x t) < H).card ≤
          ((Finset.range M).filter fun t => walkerDepth (x t) < H).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hd : walkerDepth (x M) < H
        · rw [ite_eq_left hd]
          have hmem : M ∉ (Finset.range M).filter fun t =>
              walkerDepth (x t) < H := by simp
          rw [Finset.card_insert_of_notMem hmem]
        · rw [ite_eq_right hd]
          omega
      have h1 : (candTimes b U n k H m_min).card ≤
          ((Finset.range (M + 1)).filter fun t => walkerDepth (x t) < H).card :=
        Finset.card_le_card hsubset_rangeN
      omega


end EJP.P25_EJP1460
