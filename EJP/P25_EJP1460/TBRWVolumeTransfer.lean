module

public import EJP.P25_EJP1460.TBRWVolumeWindow
public import Mathlib.MeasureTheory.Measure.Real

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-!
# Full-subtree volume window (Step 5C transfer)

This module transfers the truncated second-half volume window bound to the full
positive-time `Ṽ = ∑_{d ≥ 1} (Z d).sum` of the untruncated branching process, using
the forward urn-array simulator: `simBPTrunc U K y d` is a sublist of `simBP U y d`
and the two simulated trajectories have laws `bpTrajectoryTrunc` and `bpTrajectory`.

Main results:
- `bpTotalSum` (`Ṽ`), its measurability (`measurable_bpTotalSum`), and the finite-sum
  comparison lemmas `bpTotalSum_le_of_empty`,
  `bpTotalSum_ge_bpPosHalfVolume_of_extinct_absorbed`;
- `simBPTrunc_sublist` and `bpPosHalfVolume_simBPTrunc_le_simBP`: pathwise domination
  of truncated populations by full populations on the shared urn-array space;
- `measureReal_bpTrajectory_event_eq_urnArray`,
  `measureReal_bpTrajectoryTrunc_event_eq_urnArray` and
  `truncated_bpPosHalfVolume_ge_le_bpTotalSum_ge`: lower-tail transfer from the
  truncated law to the full law;
- `lintegral_bpSumFromOne_eq`, `lintegral_bpSumFromOne_le_of_rowBound`,
  `integral_bpSumFromOne_le_of_lintegral_le` and the survival/Markov tail bounds used in
  `eventually_bpTotalSum_window_ge_uniform`, which proves for every fixed `Y₀` that
  eventually for all `1 ≤ y ≤ Y₀`,
  `P_y(c' D²/log D ≤ Ṽ ≤ D² (log D)^5) ≥ c₄/(D log D)`.
-/
/-- Finite sum of generation types from generation `1` through generation `D`. -/
@[expose] noncomputable def bpSumFromOne (D : ℕ) (Z : ℕ → List ℕ) : ℕ :=
  ∑ d ∈ Finset.range D, (Z (d + 1)).sum

/-- Total local time `Ṽ = ∑_{d ≥ 1} (Z d).sum`, set to `0` on non-extinct trajectories. -/
@[expose] noncomputable def bpTotalSum (Z : ℕ → List ℕ) : ℤ := by
  classical
  exact if h : ∃ N : ℕ, Z N = [] then (bpSumFromOne (Nat.find h) Z : ℤ) else 0

lemma bpSumFromOne_mono (D₁ D₂ : ℕ) (Z : ℕ → List ℕ) (hD : D₁ ≤ D₂) :
    bpSumFromOne D₁ Z ≤ bpSumFromOne D₂ Z := by
  unfold bpSumFromOne
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hD) ?_
  intro d _ _
  exact Nat.zero_le _

lemma bpSumFromOne_nonneg (D : ℕ) (Z : ℕ → List ℕ) :
    0 ≤ bpSumFromOne D Z := Nat.zero_le _

lemma bpTotalSum_of_exists (Z : ℕ → List ℕ) (h : ∃ N : ℕ, Z N = []) :
    bpTotalSum Z = (bpSumFromOne (Nat.find h) Z : ℤ) := by
  classical
  unfold bpTotalSum
  simp [h]

lemma bpTotalSum_of_not_exists (Z : ℕ → List ℕ) (h : ¬ ∃ N : ℕ, Z N = []) :
    bpTotalSum Z = 0 := by
  classical
  unfold bpTotalSum
  simp [h]

lemma bpTotalSum_nonneg (Z : ℕ → List ℕ) : 0 ≤ bpTotalSum Z := by
  by_cases h : ∃ N : ℕ, Z N = []
  · rw [bpTotalSum_of_exists Z h]
    exact_mod_cast Nat.zero_le _
  · rw [bpTotalSum_of_not_exists Z h]

lemma bpTotalSum_le_of_empty (Z : ℕ → List ℕ) {D : ℕ} (hD : Z D = []) :
    bpTotalSum Z ≤ (bpSumFromOne D Z : ℤ) := by
  have h : ∃ N : ℕ, Z N = [] := ⟨D, hD⟩
  rw [bpTotalSum_of_exists Z h]
  have hfind : Nat.find h ≤ D := Nat.find_min' h hD
  exact_mod_cast bpSumFromOne_mono (Nat.find h) D Z hfind

lemma filter_pos_length_le_sum (L : List ℕ) :
    (L.filter fun y => 1 ≤ y).length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      rw [List.sum_cons]
      simp only [List.filter_cons]
      by_cases ha : 1 ≤ a
      · rw [ite_eq_left (decide_eq_true ha), List.length_cons]
        omega
      · rw [ite_eq_right (by simp [ha])]
        omega

lemma absorbed_empty_of_le {Z : ℕ → List ℕ}
    (habs : ∀ k : ℕ, Z k = [] → Z (k + 1) = [])
    {N d : ℕ} (hN : Z N = []) (hd : N ≤ d) : Z d = [] := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hgen : ∀ e : ℕ, Z (N + e) = [] := by
    intro e
    induction e with
    | zero => simpa using hN
    | succ e ih =>
        have h1 := habs (N + e) ih
        simpa [Nat.add_assoc] using h1
  exact hgen e

lemma bpTotalSum_ge_bpPosHalfVolume_of_extinct_absorbed
    (D : ℕ) (hD2 : 1 ≤ D / 2) {Z : ℕ → List ℕ}
    (habs : ∀ k : ℕ, Z k = [] → Z (k + 1) = [])
    (hex : ∃ N : ℕ, Z N = []) :
    (bpPosHalfVolume D Z : ℤ) ≤ bpTotalSum Z := by
  let N : ℕ := Nat.find hex
  have hN : Z N = [] := Nat.find_spec hex
  have hpos_le_sum : bpPosHalfVolume D Z ≤ bpSumFromOne N Z := by
    unfold bpPosHalfVolume bpSumFromOne
    have hfilter_le : ∀ d ∈ Finset.Ico (D / 2) D,
        ((Z d).filter fun y => 1 ≤ y).length ≤ (Z d).sum :=
      fun d _ => filter_pos_length_le_sum (Z d)
    calc (∑ d ∈ Finset.Ico (D / 2) D,
            ((Z d).filter fun y => 1 ≤ y).length)
        ≤ ∑ d ∈ Finset.Ico (D / 2) D, (Z d).sum :=
          Finset.sum_le_sum hfilter_le
      _ = ∑ d ∈ (Finset.Ico (D / 2) D).filter (fun d => d ≤ N), (Z d).sum := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hle : d ≤ N
          · simp [hle]
          · have hzero : Z d = [] :=
              absorbed_empty_of_le habs hN (le_of_lt (Nat.lt_of_not_ge hle))
            simp [hle, hzero]
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (Z k).sum := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro d hd
            rw [Finset.mem_filter] at hd
            obtain ⟨hdIco, hdN⟩ := hd
            rw [Finset.mem_Ico] at hdIco
            rw [Finset.mem_Icc]
            constructor <;> omega
          · intro k _ _
            exact Nat.zero_le _
      _ = ∑ d ∈ Finset.range N, (Z (d + 1)).sum := by
          have hbij : ∑ k ∈ Finset.Icc 1 N, (Z k).sum =
              ∑ d ∈ Finset.range N, (Z (d + 1)).sum := by
            refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_Icc] at hk
              rw [Finset.mem_range]
              omega
            · intro a ha b hb h
              rw [Finset.mem_Icc] at ha hb
              omega
            · intro d hd
              rw [Finset.mem_range] at hd
              refine ⟨d + 1, ?_, ?_⟩
              · rw [Finset.mem_Icc]; omega
              · omega
            · intro k hk
              rw [Finset.mem_Icc] at hk
              have : k - 1 + 1 = k := by omega
              rw [this]
          exact hbij
  rw [bpTotalSum_of_exists Z hex]
  dsimp only [N] at hpos_le_sum
  exact_mod_cast hpos_le_sum

/-- Measurability of `bpSumFromOne`. -/
lemma measurable_bpSumFromOne (D : ℕ) :
    Measurable fun Z : ℕ → List ℕ => (bpSumFromOne D Z : ℤ) := by
  have hEq : (fun Z : ℕ → List ℕ => (bpSumFromOne D Z : ℤ)) =
      fun Z => ∑ d ∈ Finset.range D, ((Z (d + 1)).sum : ℤ) := by
    funext Z
    simp [bpSumFromOne, Nat.cast_sum]
  rw [hEq]
  refine Finset.measurable_sum (Finset.range D) fun d _ => ?_
  exact (Measurable.of_discrete (f := fun L : List ℕ => (L.sum : ℤ))).comp
    (measurable_pi_apply (d + 1))

/-- Measurability of the total local time `Ṽ`. -/
lemma measurable_bpTotalSum : Measurable (bpTotalSum : (ℕ → List ℕ) → ℤ) := by
  classical
  refine measurable_to_countable' (f := bpTotalSum) (fun z : ℤ => ?_)
  let E : Set (ℕ → List ℕ) := {Z | ∃ N : ℕ, Z N = []}
  have hE : MeasurableSet E := by
    have hEq : E = ⋃ N : ℕ, {Z : ℕ → List ℕ | Z N = []} := by
      ext Z; simp [E]
    rw [hEq]
    exact MeasurableSet.iUnion fun N =>
      (measurable_pi_apply (X := fun _ : ℕ => List ℕ) N)
        (measurableSet_singleton [])
  have hpiece : ∀ N : ℕ, MeasurableSet
      ({Z : ℕ → List ℕ | Z N = [] ∧ ∀ m < N, Z m ≠ []} ∩
        {Z : ℕ → List ℕ | (bpSumFromOne N Z : ℤ) = z}) := by
    intro N
    have hfirst : MeasurableSet {Z : ℕ → List ℕ | Z N = [] ∧ ∀ m < N, Z m ≠ []} := by
      have h1 : MeasurableSet {Z : ℕ → List ℕ | Z N = []} :=
        (measurable_pi_apply (X := fun _ : ℕ => List ℕ) N) (measurableSet_singleton [])
      have h2 : MeasurableSet {Z : ℕ → List ℕ | ∀ m < N, Z m ≠ []} := by
        have hEq : {Z : ℕ → List ℕ | ∀ m < N, Z m ≠ []} =
            ⋂ m ∈ Finset.range N, {Z : ℕ → List ℕ | Z m ≠ []} := by
          ext Z
          simp [Finset.mem_range]
        rw [hEq]
        exact Finset.measurableSet_biInter (Finset.range N) fun m _ =>
          ((measurable_pi_apply (X := fun _ : ℕ => List ℕ) m)
            (measurableSet_singleton [])).compl
      exact h1.inter h2
    have hsecond : MeasurableSet {Z : ℕ → List ℕ | (bpSumFromOne N Z : ℤ) = z} :=
      (measurable_bpSumFromOne N) (measurableSet_singleton z)
    exact hfirst.inter hsecond
  have hmem : ∀ (N : ℕ) (Z : ℕ → List ℕ),
      Z ∈ ({Z : ℕ → List ℕ | Z N = [] ∧ ∀ m < N, Z m ≠ []} ∩
        {Z : ℕ → List ℕ | (bpSumFromOne N Z : ℤ) = z}) ↔
        Z N = [] ∧ (∀ m < N, Z m ≠ []) ∧ (bpSumFromOne N Z : ℤ) = z := by
    intro N Z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have hset : {Z : ℕ → List ℕ | bpTotalSum Z = z} =
      (if z = 0 then Eᶜ else ∅) ∪ ⋃ N : ℕ,
        ({Z : ℕ → List ℕ | Z N = [] ∧ ∀ m < N, Z m ≠ []} ∩
          {Z : ℕ → List ℕ | (bpSumFromOne N Z : ℤ) = z}) := by
    ext Z
    rw [Set.mem_ofPred_eq]
    by_cases hz0 : z = 0
    · have hzr : (if z = 0 then Eᶜ else ∅) = Eᶜ := by simp [hz0]
      rw [hzr]
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff, E, Set.mem_ofPred_eq]
      by_cases hEx : ∃ N : ℕ, Z N = []
      · rw [bpTotalSum_of_exists Z hEx]
        constructor
        · intro hz
          right
          refine ⟨Nat.find hEx, ?_⟩
          rw [hmem]
          exact ⟨Nat.find_spec hEx, fun m hm => Nat.find_min hEx hm, hz⟩
        · intro h
          rcases h with hnot | ⟨N, hN⟩
          · exact absurd hEx hnot
          · rw [hmem] at hN
            obtain ⟨hNnil, hNmin, hsum⟩ := hN
            have hfind_eq : Nat.find hEx = N := by
              rw [Nat.find_eq_iff hEx]
              exact ⟨hNnil, fun m hm hZm => hNmin m hm hZm⟩
            rw [hfind_eq]
            exact hsum
      · rw [bpTotalSum_of_not_exists Z hEx]
        simp only [not_exists]
        constructor
        · intro _
          left
          simpa using hEx
        · intro h
          rcases h with hnot | ⟨N, hN⟩
          · exact hz0.symm
          · rw [hmem] at hN
            obtain ⟨hNnil, _, _⟩ := hN
            exact absurd ⟨N, hNnil⟩ hEx
    · have hzr : (if z = 0 then Eᶜ else ∅) = ∅ := by simp [hz0]
      rw [hzr]
      simp only [Set.empty_union, Set.mem_iUnion]
      by_cases hEx : ∃ N : ℕ, Z N = []
      · rw [bpTotalSum_of_exists Z hEx]
        constructor
        · intro hz
          refine ⟨Nat.find hEx, ?_⟩
          rw [hmem]
          exact ⟨Nat.find_spec hEx, fun m hm => Nat.find_min hEx hm, hz⟩
        · intro h
          obtain ⟨N, hN⟩ := h
          rw [hmem] at hN
          obtain ⟨hNnil, hNmin, hsum⟩ := hN
          have hfind_eq : Nat.find hEx = N := by
            rw [Nat.find_eq_iff hEx]
            exact ⟨hNnil, fun m hm hZm => hNmin m hm hZm⟩
          rw [hfind_eq]
          exact hsum
      · rw [bpTotalSum_of_not_exists Z hEx]
        constructor
        · intro hz
          exact absurd hz.symm hz0
        · intro h
          obtain ⟨N, hN⟩ := h
          rw [hmem] at hN
          obtain ⟨hNnil, _, _⟩ := hN
          exact absurd ⟨N, hNnil⟩ hEx
  change MeasurableSet {Z : ℕ → List ℕ | bpTotalSum Z = z}
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · by_cases hz0 : z = 0
    · have hzr : (if z = 0 then Eᶜ else ∅) = Eᶜ := by simp [hz0]
      rw [hzr]
      exact hE.compl
    · have hzr : (if z = 0 then Eᶜ else ∅) = ∅ := by simp [hz0]
      rw [hzr]
      exact MeasurableSet.empty
  · exact MeasurableSet.iUnion hpiece


/-- Truncated simulated branching tree is a sublist of the full simulated tree. -/
private lemma simBPTreeTrunc_sublist_transfer (U : List ℕ → ℕ → UrnState × ℕ) (K k d : ℕ) :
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

/-- Pathwise sublist comparison of truncated and full simulated branching populations. -/
lemma simBPTrunc_sublist (U : List ℕ → ℕ → UrnState × ℕ) (K k d : ℕ) :
    (simBPTrunc U K k d).Sublist (simBP U k d) := by
  simpa only [simBPTrunc, simBP] using
    List.Sublist.map Prod.snd (simBPTreeTrunc_sublist_transfer U K k d)

lemma filter_pos_length_le_of_sublist {L₁ L₂ : List ℕ} (h : L₁.Sublist L₂) :
    (L₁.filter fun y => 1 ≤ y).length ≤ (L₂.filter fun y => 1 ≤ y).length := by
  have hf : List.Sublist (L₁.filter fun y : ℕ => decide (1 ≤ y))
      (L₂.filter fun y : ℕ => decide (1 ≤ y)) :=
    List.Sublist.filter (fun y : ℕ => decide (1 ≤ y)) h
  simpa using hf.length_le

lemma bpPosHalfVolume_simBPTrunc_le_simBP (U : List ℕ → ℕ → UrnState × ℕ)
    (K k D : ℕ) :
    bpPosHalfVolume D (simBPTrunc U K k) ≤ bpPosHalfVolume D (simBP U k) := by
  unfold bpPosHalfVolume
  refine Finset.sum_le_sum fun d _ => ?_
  exact filter_pos_length_le_of_sublist (simBPTrunc_sublist U K k d)

/-- Transport of a trajectory event measure along `simBP_law`. -/
lemma measureReal_bpTrajectory_event_eq_urnArray (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (k : ℕ) {P : (ℕ → List ℕ) → Prop} (hP : MeasurableSet {Z : ℕ → List ℕ | P Z}) :
    (bpTrajectory ρ hρ ν k).real {Z : ℕ → List ℕ | P Z} =
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ | P (simBP U k)} := by
  rw [← simBP_law ρ hρ ν k]
  simpa only [Set.preimage_ofPred_eq] using
    map_measureReal_apply (measurable_simBP k) hP

/-- Transport of a trajectory event measure along `simBPTrunc_law`. -/
lemma measureReal_bpTrajectoryTrunc_event_eq_urnArray (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K k : ℕ) {P : (ℕ → List ℕ) → Prop} (hP : MeasurableSet {Z : ℕ → List ℕ | P Z}) :
    (bpTrajectoryTrunc ρ hρ ν K k).real {Z : ℕ → List ℕ | P Z} =
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ | P (simBPTrunc U K k)} := by
  rw [← simBPTrunc_law ρ hρ ν K k]
  simpa only [Set.preimage_ofPred_eq] using
    map_measureReal_apply (measurable_simBPTrunc K k) hP

/-- Lower-tail transfer: the truncated second-half positive-volume lower event implies,
on the full trajectory, the total-local-time lower event. -/
theorem truncated_bpPosHalfVolume_ge_le_bpTotalSum_ge
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (K y D : ℕ) (hD2 : 1 ≤ D / 2) {l : ℝ} :
    (bpTrajectoryTrunc ρ hρ ν K y).real
        {Z : ℕ → List ℕ | l ≤ ((bpPosHalfVolume D Z : ℕ) : ℝ)} ≤
      (bpTrajectory ρ hρ ν y).real
        {Z : ℕ → List ℕ | l ≤ (bpTotalSum Z : ℝ)} := by
  classical
  let μU := urnArrayMeasure ρ hρ ν
  let A : Set (ℕ → List ℕ) := {Z | l ≤ ((bpPosHalfVolume D Z : ℕ) : ℝ)}
  let C : Set (ℕ → List ℕ) := {Z | l ≤ (bpTotalSum Z : ℝ)}
  have hAm : MeasurableSet A :=
    (measurable_bpPosHalfVolumeReal D) measurableSet_Ici
  have hCm : MeasurableSet C := by
    have hcast : Measurable fun z : ℤ => (z : ℝ) := measurable_of_countable _
    have hmeas : Measurable fun Z : ℕ → List ℕ => (bpTotalSum Z : ℝ) :=
      hcast.comp measurable_bpTotalSum
    exact hmeas measurableSet_Ici
  -- almost-sure facts for the full simulator
  have hae_abs_Z : ∀ᵐ Z ∂(bpTrajectory ρ hρ ν y),
      ∀ d : ℕ, Z d = [] → Z (d + 1) = [] :=
    bpTrajectory_ae_empty_stays ρ hρ ν y
  rw [← simBP_law ρ hρ ν y] at hae_abs_Z
  have hae_abs_U : ∀ᵐ U ∂μU,
      ∀ d : ℕ, simBP U y d = [] → simBP U y (d + 1) = [] := by
    simpa [μU] using ae_of_ae_map (measurable_simBP y).aemeasurable hae_abs_Z
  have hae_ext_Z : ∀ᵐ Z ∂(bpTrajectory ρ hρ ν y), ∃ N : ℕ, Z N = [] :=
    critical_bp_ae_extinction hρ hν_summ hν_pos hcrit y
  rw [← simBP_law ρ hρ ν y] at hae_ext_Z
  have hae_ext_U : ∀ᵐ U ∂μU, ∃ N : ℕ, simBP U y N = [] := by
    simpa [μU] using ae_of_ae_map (measurable_simBP y).aemeasurable hae_ext_Z
  have hsub_ae : {U : List ℕ → ℕ → UrnState × ℕ | (simBPTrunc U K y) ∈ A} ≤ᵐ[μU]
      {U : List ℕ → ℕ → UrnState × ℕ | (simBP U y) ∈ C} := by
    filter_upwards [hae_abs_U, hae_ext_U] with U habs hext hUA
    have htr_le := bpPosHalfVolume_simBPTrunc_le_simBP U K y D
    have hfull_le : (bpPosHalfVolume D (simBP U y) : ℤ) ≤ bpTotalSum (simBP U y) :=
      bpTotalSum_ge_bpPosHalfVolume_of_extinct_absorbed D hD2 habs hext
    have hfull_le_real : ((bpPosHalfVolume D (simBP U y) : ℕ) : ℝ) ≤
        (bpTotalSum (simBP U y) : ℝ) := by
      exact_mod_cast hfull_le
    have htr_le_real : ((bpPosHalfVolume D (simBPTrunc U K y) : ℕ) : ℝ) ≤
        ((bpPosHalfVolume D (simBP U y) : ℕ) : ℝ) := by exact_mod_cast htr_le
    exact hUA.trans (htr_le_real.trans hfull_le_real)
  have hle_real : μU.real {U : List ℕ → ℕ → UrnState × ℕ | (simBPTrunc U K y) ∈ A} ≤
      μU.real {U : List ℕ → ℕ → UrnState × ℕ | (simBP U y) ∈ C} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
  have htr_eq := measureReal_bpTrajectoryTrunc_event_eq_urnArray ρ hρ ν K y
    (P := fun Z => l ≤ ((bpPosHalfVolume D Z : ℕ) : ℝ)) hAm
  have hfull_eq := measureReal_bpTrajectory_event_eq_urnArray ρ hρ ν y
    (P := fun Z => l ≤ (bpTotalSum Z : ℝ)) hCm
  rw [htr_eq, hfull_eq]
  exact hle_real


lemma measurable_bpSumFromOne_real (D : ℕ) :
    Measurable fun Z : ℕ → List ℕ => ((bpSumFromOne D Z : ℕ) : ℝ) := by
  have hEq : (fun Z : ℕ → List ℕ => ((bpSumFromOne D Z : ℕ) : ℝ)) =
      fun Z => ∑ d ∈ Finset.range D, (((Z (d + 1)).sum : ℕ) : ℝ) := by
    funext Z
    simp [bpSumFromOne, Nat.cast_sum]
  rw [hEq]
  refine Finset.measurable_sum (Finset.range D) fun d _ => ?_
  exact (Measurable.of_discrete (f := fun L : List ℕ => ((L.sum : ℕ) : ℝ))).comp
    (measurable_pi_apply (d + 1))

lemma measurable_bpSumFromOne_ennreal (D : ℕ) :
    Measurable fun Z : ℕ → List ℕ => ((bpSumFromOne D Z : ℕ) : ℝ≥0∞) := by
  have hEq : (fun Z : ℕ → List ℕ => ((bpSumFromOne D Z : ℕ) : ℝ≥0∞)) =
      fun Z => ∑ d ∈ Finset.range D, (((Z (d + 1)).sum : ℕ) : ℝ≥0∞) := by
    funext Z
    simp [bpSumFromOne, Nat.cast_sum]
  rw [hEq]
  refine Finset.measurable_sum (Finset.range D) fun d _ => ?_
  exact (Measurable.of_discrete (f := fun L : List ℕ => ((L.sum : ℕ) : ℝ≥0∞))).comp
    (measurable_pi_apply (d + 1))

/-- First-moment identity for `bpSumFromOne` under the full trajectory law. -/
lemma lintegral_bpSumFromOne_eq (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (D i : ℕ) :
    ∫⁻ Z, ((bpSumFromOne D Z : ℕ) : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) =
      ∑ d ∈ Finset.range D,
        ∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν (d + 1) i k := by
  have hcongr : ∫⁻ Z, ((bpSumFromOne D Z : ℕ) : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) =
      ∫⁻ Z, (∑ d ∈ Finset.range D, (((Z (d + 1)).sum : ℕ) : ℝ≥0∞))
        ∂(bpTrajectory ρ hρ ν i) := by
    refine lintegral_congr fun Z => ?_
    simp [bpSumFromOne, Nat.cast_sum]
  rw [hcongr, lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun d _ => ?_
    exact bpTrajectory_sum_expectation ρ hρ ν (d + 1) i
  · intro d _
    exact ((Measurable.of_discrete (f := fun L : List ℕ => ((L.sum : ℕ) : ℝ≥0∞))).comp
      (measurable_pi_apply (d + 1)))

/-- Upper bound on the `lintegral` of `bpSumFromOne` from a weighted row bound. -/
lemma lintegral_bpSumFromOne_le_of_rowBound (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {D i : ℕ} {Cwt t : ℝ}
    (hwt : ∀ (d s : ℕ), (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d s k) ≤
      ENNReal.ofReal (Cwt * t ^ s)) :
    ∫⁻ Z, ((bpSumFromOne D Z : ℕ) : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) ≤
      ENNReal.ofReal ((D : ℝ) * (Cwt * t ^ i)) := by
  rw [lintegral_bpSumFromOne_eq]
  calc (∑ d ∈ Finset.range D,
          ∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν (d + 1) i k)
      ≤ ∑ _d ∈ Finset.range D, ENNReal.ofReal (Cwt * t ^ i) := by
        refine Finset.sum_le_sum fun d _ => ?_
        exact hwt (d + 1) i
    _ = (D : ℝ≥0∞) * ENNReal.ofReal (Cwt * t ^ i) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal ((D : ℝ) * (Cwt * t ^ i)) := by
        rw [← ENNReal.ofReal_natCast D, ← ENNReal.ofReal_mul (Nat.cast_nonneg D)]

/-- Real integral bound for `bpSumFromOne` from the `lintegral` bound. -/
lemma integral_bpSumFromOne_le_of_lintegral_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {D i : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ Z, ((bpSumFromOne D Z : ℕ) : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) ≤
      ENNReal.ofReal B) :
    Integrable (fun Z : ℕ → List ℕ => ((bpSumFromOne D Z : ℕ) : ℝ))
        (bpTrajectory ρ hρ ν i) ∧
      (∫ Z, ((bpSumFromOne D Z : ℕ) : ℝ) ∂(bpTrajectory ρ hρ ν i)) ≤ B := by
  let μ := bpTrajectory ρ hρ ν i
  have hmeas : Measurable fun Z : ℕ → List ℕ => ((bpSumFromOne D Z : ℕ) : ℝ) :=
    measurable_bpSumFromOne_real D
  have hnonneg : ∀ Z : ℕ → List ℕ, 0 ≤ ((bpSumFromOne D Z : ℕ) : ℝ) :=
    fun Z => Nat.cast_nonneg _
  have hint : Integrable (fun Z : ℕ → List ℕ => ((bpSumFromOne D Z : ℕ) : ℝ)) μ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnonneg)]
    have hcongr : (fun Z : ℕ → List ℕ => ENNReal.ofReal ((bpSumFromOne D Z : ℕ) : ℝ)) =
        fun Z : ℕ → List ℕ => ((bpSumFromOne D Z : ℕ) : ℝ≥0∞) := by
      funext Z
      exact ENNReal.ofReal_natCast _
    rw [hcongr]
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have heq : ∫ Z, ((bpSumFromOne D Z : ℕ) : ℝ) ∂μ =
      (∫⁻ Z, ((bpSumFromOne D Z : ℕ) : ℝ≥0∞) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg) hmeas.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun Z => ?_
    exact ENNReal.ofReal_natCast _
  rw [heq]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal hB] at hto


/-- The full survival event as a real measure. -/
lemma measureReal_bpTrajectory_ne_empty_eq_survReal
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) :
    (bpTrajectory ρ hρ ν i).real {Z : ℕ → List ℕ | Z d ≠ []} =
      survReal ρ hρ ν d i := by
  rw [survReal, measureReal_def]
  congr 1
  have hset : {Z : ℕ → List ℕ | Z d ≠ []} =
      {Z : ℕ → List ℕ | (Z d).length ≠ 0} := by
    ext Z
    simp [List.length_eq_zero_iff]
  have hE : survFullE ρ hρ ν d [i] =
      bpTrajectory ρ hρ ν i {Z : ℕ → List ℕ | Z d ≠ []} := by
    unfold survFullE bpTrajectory
    rw [hset, measure_set_length_ne_zero_eq_lint]
  exact hE.symm

set_option maxHeartbeats 1000000 in
/-- **Full-subtree volume window bound for Step 5C.** For every fixed `Y₀`, there exist
`c', c₄ > 0` such that eventually, for all `1 ≤ y ≤ Y₀`,
`P_y(c' D²/log D ≤ Ṽ ≤ D² (log D)^5) ≥ c₄/(D log D)`. -/
theorem eventually_bpTotalSum_window_ge_uniform {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht_lt : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρpos ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (ht_gt1 : 1 < t)
    (hαt : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t)
    (Y₀ : ℕ) :
    ∃ c' c₄ : ℝ, 0 < c' ∧ 0 < c₄ ∧
      ∀ᶠ D : ℕ in atTop, ∀ y : ℕ, 1 ≤ y → y ≤ Y₀ →
        c₄ / ((D : ℝ) * Real.log (D : ℝ)) ≤
          (bpTrajectory ρ hρpos ν y).real
            {Z : ℕ → List ℕ |
              c' * ((D : ℝ) ^ 2 / Real.log (D : ℝ)) ≤ (bpTotalSum Z : ℝ) ∧
                (bpTotalSum Z : ℝ) ≤ (D : ℝ) ^ 2 * (Real.log (D : ℝ)) ^ 5} := by
  have hρ1 : 1 < ρ := by rw [hρ]; linarith
  have htρ : t < ρ := by nlinarith [ht_gt1, ht2]
  obtain ⟨Lcoef, Ucoef, c4, hLpos, hUpos, hc4pos, hWin⟩ :=
    eventually_bpPosHalfVolume_window_ge_uniform (ρ := ρ) (t := t) (C := C) (c := c)
      ν hm hρ hρpos ht_lt ht ht2 hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha
      hC0 hc hclog hC hfin hν_summ hρν hm_pos hcrit ht_gt1 hαt Y₀
  obtain ⟨Csurv, hCsurvpos, hSurv⟩ := survReal_le_pow_mul_log_div (ρ := ρ) hρpos
    hν_summ hm_pos hcrit ht_gt1 ht2 hαt
  obtain ⟨Cwt, hCwtpos, hCwt1, hwt⟩ := critical_tsum_mul_urnMatrixPow_le_geom (ρ := ρ)
    hρpos hν_summ hm_pos hcrit ht_gt1 ht2 hαt
  let Ctail : ℝ := (5 * Csurv + 2 * Cwt) * t ^ Y₀
  have htpos : 0 < t := lt_trans zero_lt_one ht_gt1
  have hCtailpos : 0 < Ctail := by
    dsimp only [Ctail]
    positivity
  refine ⟨Lcoef, c4 / 2, hLpos, by positivity, ?_⟩
  have hlog_big : ∀ᶠ D : ℕ in atTop,
      max 1 (2 * Ctail / c4) ≤ Real.log (D : ℝ) :=
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop (max 1 (2 * Ctail / c4)))
  filter_upwards [hWin, hlog_big, eventually_ge_atTop (16 : ℕ)] with D hWinD hlogbig hD16
  intro y hy1 hyY
  set L : ℝ := Real.log (D : ℝ) with hLdef
  have hlog1 : 1 ≤ L := le_trans (le_max_left _ _) hlogbig
  have hlog_pos : 0 < L := lt_of_lt_of_le zero_lt_one hlog1
  have hlog_ge_ctail : 2 * Ctail / c4 ≤ L := le_trans (le_max_right _ _) hlogbig
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD1 : 1 ≤ D := by omega
  have hD2half : 1 ≤ D / 2 := by omega
  set K : ℕ := ⌈c * Real.log D⌉₊ with hKdef
  let μ := bpTrajectory ρ hρpos ν y
  -- lower event under the truncated law
  let lTr : ℝ := Lcoef * ((D : ℝ) ^ 2 / L)
  let uTr : ℝ := Ucoef * ((D : ℝ) ^ 2 * L)
  have hWinD' := hWinD y hy1 hyY
  have hsub_lower : {Z : ℕ → List ℕ |
        lTr ≤ ((bpPosHalfVolume D Z : ℕ) : ℝ) ∧
          ((bpPosHalfVolume D Z : ℕ) : ℝ) ≤ uTr} ⊆
      {Z : ℕ → List ℕ | lTr ≤ ((bpPosHalfVolume D Z : ℕ) : ℝ)} :=
    fun Z hZ => hZ.1
  have htrunc_lower : c4 / ((D : ℝ) * L) ≤
      (bpTrajectoryTrunc ρ hρpos ν K y).real
        {Z : ℕ → List ℕ | lTr ≤ ((bpPosHalfVolume D Z : ℕ) : ℝ)} := by
    have hle := measureReal_mono (μ := bpTrajectoryTrunc ρ hρpos ν K y) hsub_lower
    have hWinD'' : c4 / ((D : ℝ) * L) ≤
        (bpTrajectoryTrunc ρ hρpos ν K y).real
          {Z : ℕ → List ℕ |
            lTr ≤ ((bpPosHalfVolume D Z : ℕ) : ℝ) ∧
              ((bpPosHalfVolume D Z : ℕ) : ℝ) ≤ uTr} := by
      simpa [lTr, uTr, K, L] using hWinD'
    exact hWinD''.trans hle
  have hfull_lower : c4 / ((D : ℝ) * L) ≤
      μ.real {Z : ℕ → List ℕ | lTr ≤ (bpTotalSum Z : ℝ)} := by
    have htrans := truncated_bpPosHalfVolume_ge_le_bpTotalSum_ge ρ hρpos ν hν_summ hm_pos
      hcrit K y D hD2half (l := lTr)
    exact htrunc_lower.trans (by simpa [μ] using htrans)
  -- upper tail at the large horizon D₂ = ⌈D (log D)^3⌉
  set M : ℕ := ⌈(D : ℝ) * L ^ 3⌉₊ with hMdef
  have hx_ge1 : (1 : ℝ) ≤ (D : ℝ) * L ^ 3 := by
    have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hlog1
    exact le_trans (by norm_num) (mul_le_mul hD1r hL3 (by norm_num) hDpos.le)
  have hM_ge : (D : ℝ) * L ^ 3 ≤ (M : ℝ) := Nat.le_ceil _
  have hM_lt : (M : ℝ) < (D : ℝ) * L ^ 3 + 1 := by
    rw [hMdef]
    exact Nat.ceil_lt_add_one (by have hD0r : 0 ≤ (D : ℝ) := hDpos.le
                                  positivity)
  have hM_le : (M : ℝ) ≤ 2 * ((D : ℝ) * L ^ 3) := by linarith
  have hM_pos : 0 < (M : ℝ) := lt_of_lt_of_le (by linarith) hM_ge
  have hM_two : 2 ≤ M := by
    have h2r : (2 : ℝ) ≤ (M : ℝ) := by
      have hD2r : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 ≤ D)
      have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hlog1
      have hDle : (D : ℝ) ≤ (D : ℝ) * L ^ 3 := by
        simpa using mul_le_mul_of_nonneg_left hL3 hDpos.le
      exact le_trans hD2r (le_trans hDle hM_ge)
    exact_mod_cast h2r
  have hL_le_D : L ≤ (D : ℝ) := by
    have := Real.log_le_sub_one_of_pos hDpos
    linarith
  have hM_le_D4 : (M : ℝ) ≤ 2 * (D : ℝ) ^ 4 := by
    have hL3 : L ^ 3 ≤ (D : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hL_le_D 3
    calc (M : ℝ) ≤ 2 * ((D : ℝ) * L ^ 3) := hM_le
      _ = 2 * (D : ℝ) * L ^ 3 := by ring
      _ ≤ 2 * (D : ℝ) * (D : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hL3 (by positivity)
      _ = 2 * (D : ℝ) ^ 4 := by ring
  have hlogM_le : Real.log (M : ℝ) ≤ 5 * L := by
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this
      exact this
    have hpos2D4 : 0 < 2 * (D : ℝ) ^ 4 := by positivity
    have h1 := Real.log_le_log hM_pos hM_le_D4
    have hlog_mul : Real.log (2 * (D : ℝ) ^ 4) =
        Real.log 2 + Real.log ((D : ℝ) ^ 4) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
    have hlog_pow : Real.log ((D : ℝ) ^ 4) = 4 * L := by
      rw [Real.log_pow]
      dsimp only [L]
      ring
    rw [hlog_mul, hlog_pow] at h1
    nlinarith [h1, hlog2_le, hlog1]
  -- survival upper bound at M
  have hsurv_tail : μ.real {Z : ℕ → List ℕ | Z M ≠ []} ≤
      5 * Csurv * t ^ Y₀ / ((D : ℝ) * L ^ 2) := by
    rw [measureReal_bpTrajectory_ne_empty_eq_survReal]
    have hsurv_real := hSurv M y hM_two
    have htpow : t ^ y ≤ t ^ Y₀ := pow_le_pow_right₀ ht_gt1.le hyY
    have hlogM_nonneg : 0 ≤ Real.log (M : ℝ) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ (M : ℝ) := by linarith [hx_ge1, hM_ge]
      exact this
    have hnum1 : Csurv * t ^ y * Real.log (M : ℝ) ≤
        Csurv * t ^ Y₀ * Real.log (M : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hlogM_nonneg
      exact mul_le_mul_of_nonneg_left htpow hCsurvpos.le
    have hnum2 : Csurv * t ^ Y₀ * Real.log (M : ℝ) ≤
        Csurv * t ^ Y₀ * (5 * L) := by
      exact mul_le_mul_of_nonneg_left hlogM_le (by positivity)
    have hstep1 : Csurv * t ^ y * Real.log (M : ℝ) / (M : ℝ) ≤
        Csurv * t ^ Y₀ * Real.log (M : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_right hnum1 hM_pos.le
    have hstep2 : Csurv * t ^ Y₀ * Real.log (M : ℝ) / (M : ℝ) ≤
        Csurv * t ^ Y₀ * (5 * L) / (M : ℝ) :=
      div_le_div_of_nonneg_right hnum2 hM_pos.le
    have hden_ge : (D : ℝ) * L ^ 3 ≤ (M : ℝ) := hM_ge
    have hnum_nonneg : 0 ≤ Csurv * t ^ Y₀ * (5 * L) := by positivity
    have hstep3 : Csurv * t ^ Y₀ * (5 * L) / (M : ℝ) ≤
        Csurv * t ^ Y₀ * (5 * L) / ((D : ℝ) * L ^ 3) := by
      exact div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden_ge
    calc survReal ρ hρpos ν M y
        ≤ Csurv * t ^ y * Real.log (M : ℝ) / (M : ℝ) := hsurv_real
      _ ≤ Csurv * t ^ Y₀ * Real.log (M : ℝ) / (M : ℝ) := hstep1
      _ ≤ Csurv * t ^ Y₀ * (5 * L) / (M : ℝ) := hstep2
      _ ≤ Csurv * t ^ Y₀ * (5 * L) / ((D : ℝ) * L ^ 3) := hstep3
      _ = 5 * Csurv * t ^ Y₀ / ((D : ℝ) * L ^ 2) := by
          field_simp [hDpos.ne', hlog_pos.ne']
  -- Markov upper bound on the finite sum through M
  let X : (ℕ → List ℕ) → ℝ := fun Z => ((bpSumFromOne M Z : ℕ) : ℝ)
  let U : ℝ := (D : ℝ) ^ 2 * L ^ 5
  have hUpos : 0 < U := by
    dsimp only [U]
    positivity
  have hsum_lin : ∫⁻ Z, ((bpSumFromOne M Z : ℕ) : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((M : ℝ) * (Cwt * t ^ y)) := by
    simpa [μ] using lintegral_bpSumFromOne_le_of_rowBound (ρ := ρ) hρpos ν (D := M) (i := y)
      hwt
  have hint_and := integral_bpSumFromOne_le_of_lintegral_le (ρ := ρ) hρpos ν (D := M) (i := y)
    (B := (M : ℝ) * (Cwt * t ^ y)) (by positivity) (by simpa [μ] using hsum_lin)
  have hint_int : Integrable X μ := by simpa [X, μ] using hint_and.1
  have hint_le : ∫ Z, X Z ∂μ ≤ 2 * Cwt * t ^ Y₀ * (D : ℝ) * L ^ 3 := by
    have hbase : ∫ Z, X Z ∂μ ≤ (M : ℝ) * (Cwt * t ^ y) := by
      simpa [X, μ] using hint_and.2
    have htpow : t ^ y ≤ t ^ Y₀ := pow_le_pow_right₀ ht_gt1.le hyY
    have hCwtty_nonneg : 0 ≤ Cwt * t ^ y := by positivity
    calc ∫ Z, X Z ∂μ
        ≤ (M : ℝ) * (Cwt * t ^ y) := hbase
      _ ≤ (2 * ((D : ℝ) * L ^ 3)) * (Cwt * t ^ Y₀) := by
          have h1 : Cwt * t ^ y ≤ Cwt * t ^ Y₀ :=
            mul_le_mul_of_nonneg_left htpow hCwtpos.le
          exact mul_le_mul hM_le h1 hCwtty_nonneg (by positivity)
      _ = 2 * Cwt * t ^ Y₀ * (D : ℝ) * L ^ 3 := by ring
  have hmarkov_tail : μ.real {Z : ℕ → List ℕ | U < X Z} ≤
      2 * Cwt * t ^ Y₀ / ((D : ℝ) * L ^ 2) := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := X)
      (ae_of_all _ fun Z => by dsimp only [X]; exact Nat.cast_nonneg _) hint_int U
    have hsub_ge : {Z : ℕ → List ℕ | U < X Z} ⊆ {Z : ℕ → List ℕ | U ≤ X Z} :=
      fun Z hZ => show U ≤ X Z from le_of_lt hZ
    have hle1 : μ.real {Z : ℕ → List ℕ | U < X Z} ≤
        μ.real {Z : ℕ → List ℕ | U ≤ X Z} := measureReal_mono hsub_ge
    have hle2 : μ.real {Z : ℕ → List ℕ | U ≤ X Z} ≤
        (2 * Cwt * t ^ Y₀ * (D : ℝ) * L ^ 3) / U := by
      rw [le_div_iff₀ hUpos]
      have hmul : U * μ.real {Z : ℕ → List ℕ | U ≤ X Z} ≤ ∫ Z, X Z ∂μ := hmarkov
      calc μ.real {Z : ℕ → List ℕ | U ≤ X Z} * U
          = U * μ.real {Z : ℕ → List ℕ | U ≤ X Z} := mul_comm _ _
        _ ≤ ∫ Z, X Z ∂μ := hmul
        _ ≤ 2 * Cwt * t ^ Y₀ * (D : ℝ) * L ^ 3 := hint_le
    calc μ.real {Z : ℕ → List ℕ | U < X Z}
        ≤ μ.real {Z : ℕ → List ℕ | U ≤ X Z} := hle1
      _ ≤ (2 * Cwt * t ^ Y₀ * (D : ℝ) * L ^ 3) / U := hle2
      _ = 2 * Cwt * t ^ Y₀ / ((D : ℝ) * L ^ 2) := by
          dsimp only [U]
          field_simp [hDpos.ne', hlog_pos.ne']
  have hupper_total : μ.real {Z : ℕ → List ℕ | U < (bpTotalSum Z : ℝ)} ≤
      Ctail / ((D : ℝ) * L ^ 2) := by
    have hsubset : {Z : ℕ → List ℕ | U < (bpTotalSum Z : ℝ)} ⊆
        {Z : ℕ → List ℕ | Z M ≠ []} ∪ {Z : ℕ → List ℕ | U < ((bpSumFromOne M Z : ℕ) : ℝ)} := by
      intro Z hZ
      by_cases hnil : Z M = []
      · right
        have hle_int := bpTotalSum_le_of_empty Z hnil
        have hle_real : (bpTotalSum Z : ℝ) ≤ ((bpSumFromOne M Z : ℕ) : ℝ) := by
          exact_mod_cast hle_int
        exact lt_of_lt_of_le hZ hle_real
      · exact Or.inl hnil
    have h1 : μ.real {Z : ℕ → List ℕ | U < (bpTotalSum Z : ℝ)} ≤
        μ.real {Z : ℕ → List ℕ | Z M ≠ []} +
          μ.real {Z : ℕ → List ℕ | U < ((bpSumFromOne M Z : ℕ) : ℝ)} :=
      (measureReal_mono hsubset).trans (measureReal_union_le _ _)
    have h2 : μ.real {Z : ℕ → List ℕ | U < ((bpSumFromOne M Z : ℕ) : ℝ)} ≤
        2 * Cwt * t ^ Y₀ / ((D : ℝ) * L ^ 2) := by
      simpa [X] using hmarkov_tail
    calc μ.real {Z : ℕ → List ℕ | U < (bpTotalSum Z : ℝ)}
        ≤ μ.real {Z : ℕ → List ℕ | Z M ≠ []} +
            μ.real {Z : ℕ → List ℕ | U < ((bpSumFromOne M Z : ℕ) : ℝ)} := h1
      _ ≤ 5 * Csurv * t ^ Y₀ / ((D : ℝ) * L ^ 2) +
            2 * Cwt * t ^ Y₀ / ((D : ℝ) * L ^ 2) := add_le_add hsurv_tail h2
      _ = Ctail / ((D : ℝ) * L ^ 2) := by
          dsimp only [Ctail]
          ring
  -- assemble the window lower bound
  have htail_ratio : Ctail / ((D : ℝ) * L ^ 2) ≤ (c4 / 2) / ((D : ℝ) * L) := by
    have hCL : Ctail ≤ (c4 / 2) * L := by
      have hmul : 2 * Ctail ≤ c4 * L := by
        have h := hlog_ge_ctail
        rw [div_le_iff₀ hc4pos] at h
        linarith
      linarith
    have hratio : Ctail / L ≤ c4 / 2 := by
      rw [div_le_iff₀ hlog_pos]
      linarith
    calc Ctail / ((D : ℝ) * L ^ 2)
        = (Ctail / L) / ((D : ℝ) * L) := by
            field_simp [hDpos.ne', hlog_pos.ne']
      _ ≤ (c4 / 2) / ((D : ℝ) * L) :=
            div_le_div_of_nonneg_right hratio (by positivity)
  have hS_le : μ.real {Z : ℕ → List ℕ | lTr ≤ (bpTotalSum Z : ℝ)} ≤
      μ.real {Z : ℕ → List ℕ |
          lTr ≤ (bpTotalSum Z : ℝ) ∧ (bpTotalSum Z : ℝ) ≤ U} +
        μ.real {Z : ℕ → List ℕ | U < (bpTotalSum Z : ℝ)} := by
    have hsubset : {Z : ℕ → List ℕ | lTr ≤ (bpTotalSum Z : ℝ)} ⊆
        {Z : ℕ → List ℕ | lTr ≤ (bpTotalSum Z : ℝ) ∧ (bpTotalSum Z : ℝ) ≤ U} ∪
          {Z : ℕ → List ℕ | U < (bpTotalSum Z : ℝ)} := by
      intro Z hZ
      by_cases hU : U < (bpTotalSum Z : ℝ)
      · exact Or.inr hU
      · exact Or.inl ⟨hZ, le_of_not_gt hU⟩
    exact (measureReal_mono hsubset).trans (measureReal_union_le _ _)
  have hfinal : (c4 / 2) / ((D : ℝ) * L) ≤
      μ.real {Z : ℕ → List ℕ |
        lTr ≤ (bpTotalSum Z : ℝ) ∧ (bpTotalSum Z : ℝ) ≤ U} := by
    have h1 : c4 / ((D : ℝ) * L) ≤
        μ.real {Z : ℕ → List ℕ |
          lTr ≤ (bpTotalSum Z : ℝ) ∧ (bpTotalSum Z : ℝ) ≤ U} +
        Ctail / ((D : ℝ) * L ^ 2) :=
      hfull_lower.trans (hS_le.trans (add_le_add le_rfl hupper_total))
    have hsum_le : c4 / ((D : ℝ) * L) ≤
        μ.real {Z : ℕ → List ℕ |
          lTr ≤ (bpTotalSum Z : ℝ) ∧ (bpTotalSum Z : ℝ) ≤ U} +
        (c4 / 2) / ((D : ℝ) * L) :=
      h1.trans (add_le_add le_rfl htail_ratio)
    have hsplit : c4 / ((D : ℝ) * L) =
        (c4 / 2) / ((D : ℝ) * L) + (c4 / 2) / ((D : ℝ) * L) := by
      field_simp [hDpos.ne', hlog_pos.ne']
      ring
    rw [hsplit] at hsum_le
    linarith only [hsum_le]
  simpa [lTr, U, L] using hfinal

end EJP.P25_EJP1460
