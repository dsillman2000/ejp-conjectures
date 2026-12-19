module

public import EJP.P25_EJP1460.TBRWZeroSide
public import EJP.P25_EJP1460.TBRWProductFourier
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

public section

namespace EJP.P25_EJP1460

open EJP.Lib.Probability
open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-!
# Probability estimates for the side-subtree split (Step 5C)

This module contains the independence/factorization of side subtrees and the
conditional Fourier anti-concentration bound used to transfer the product Fourier
estimate to the random side sum.
-/

lemma nonroot_shifts_simBP_pi_law_var (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) {M : ℕ}
    (c : Fin M → ℕ) (hc : Function.Injective c) (y : Fin M → ℕ) :
    (Measure.infinitePi
        fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν).map
      (fun V => fun j : Fin M => simBP (nonrootShift (c j) V) (y j)) =
      Measure.pi (fun j : Fin M => bpTrajectory ρ hρ ν (y j)) := by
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
    fun W j => simBP (fun w : List ℕ => W (j, w)) (y j)
  let G : (β → X) → (Fin M → (ℕ → List ℕ)) :=
    fun V j => simBP (nonrootShift (c j) V) (y j)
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
    exact (measurable_simBP (y j)).comp har
  have hbase := infinitePi_map_comp_injective (μ := urnTrajectory ρ hρ ν) hf
  have hH_law : Measure.map H (Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν) =
      Measure.pi (fun j : Fin M => bpTrajectory ρ hρ ν (y j)) := by
    let C := MeasurableEquiv.curry (Fin M) (List ℕ) X
    let coord : (Fin M → (List ℕ → X)) → (Fin M → (ℕ → List ℕ)) :=
      fun ω j => simBP (ω j) (y j)
    have hH_eq : H = coord ∘ C := by
      funext W j
      rfl
    have hcoord_meas : Measurable coord := by
      refine Measurable.of_eval fun j => ?_
      exact (measurable_simBP (y j)).comp (measurable_pi_apply j)
    have hcurry : Measure.map C
        (Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν) =
        Measure.pi (fun _ : Fin M => urnArrayMeasure ρ hρ ν) := by
      have h := Measure.infinitePi_map_curry
        (μ := fun (_ : Fin M) (_ : List ℕ) => urnTrajectory ρ hρ ν)
      have hc : Measure.map C
          (Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν) =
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
      _ = Measure.pi (fun j : Fin M => bpTrajectory ρ hρ ν (y j)) := by
          have hpi := Measure.pi_map_pi (μ := fun _ : Fin M => urnArrayMeasure ρ hρ ν)
            (f := fun j : Fin M => fun ar : List ℕ → X => simBP ar (y j))
            (fun j => (measurable_simBP (y j)).aemeasurable)
          have hcoord_eq : coord =
              fun ω : Fin M → (List ℕ → X) => fun j : Fin M => simBP (ω j) (y j) := rfl
          rw [hcoord_eq, hpi]
          congr 1
          funext j
          exact simBP_law ρ hρ ν (y j)
  change Measure.map G (Measure.infinitePi
      fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν) = _
  rw [hG_eq, ← Measure.map_map hH_meas hF_meas, hbase, hH_law]

/-- Selected subtree indices in the nonroot address space. -/
@[expose] def selectedPred {M : ℕ} (c : Fin M → ℕ)
    (v : {w : List ℕ // w ≠ []}) : Prop :=
  ∃ j : Fin M, ∃ w : List ℕ, v.1 = c j :: w

/-- Equivalence between `Fin M × List ℕ` and the subtype of selected indices. -/
@[expose] noncomputable def selectedEquiv {M : ℕ} (c : Fin M → ℕ)
    (hc : Function.Injective c) :
    (Fin M × List ℕ) ≃ {v : {w : List ℕ // w ≠ []} // selectedPred c v} := by
  classical
  let fP : Fin M × List ℕ →
      {v : {w : List ℕ // w ≠ []} // selectedPred c v} :=
    fun p => ⟨⟨c p.1 :: p.2, by simp⟩, ⟨p.1, p.2, rfl⟩⟩
  have hbij : Function.Bijective fP := by
    constructor
    · rintro ⟨j, w⟩ ⟨j', w'⟩ h
      have h1 := congrArg (fun x => x.1.1) h
      simp only [fP] at h1
      rcases List.cons.inj h1 with ⟨hcj, hw⟩
      have hjj : j = j' := hc hcj
      subst hjj
      subst hw
      rfl
    · rintro ⟨v, hv⟩
      rcases hv with ⟨j, w, hw⟩
      refine ⟨(j, w), ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      simpa [fP] using hw.symm
  exact Equiv.ofBijective fP hbij

/-- Law of the branching processes in the selected subtrees. -/
lemma selected_subtrees_simBP_law (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) {M : ℕ}
    (c : Fin M → ℕ) (hc : Function.Injective c) (y : Fin M → ℕ) :
    let Psub := {v : {w : List ℕ // w ≠ []} // selectedPred c v}
    let e := selectedEquiv c hc
    (Measure.infinitePi fun _ : Psub => urnTrajectory ρ hρ ν).map
      (fun W j => simBP (fun w : List ℕ =>
        W (e (j, w))) (y j)) =
      Measure.pi (fun j : Fin M => bpTrajectory ρ hρ ν (y j)) := by
  classical
  intro Psub e
  let X := ℕ → UrnState × ℕ
  let α := Fin M × List ℕ
  -- first relabel the subtype Psub back to α
  have hrelabel :
      (Measure.infinitePi fun _ : Psub => urnTrajectory ρ hρ ν).map
        (fun W : Psub → X => fun a : α => W (e a)) =
        Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν := by
    have h := Measure.infinitePi_map_piCongrLeft
      (μ := fun _ : α => urnTrajectory ρ hρ ν) e.symm
    have hfun : (⇑(MeasurableEquiv.piCongrLeft
        (fun _ : α => X) e.symm) : (Psub → X) → (α → X)) =
        fun W a => W (e a) := by
      funext W a
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rw [hfun] at h
    exact h
  let C := MeasurableEquiv.curry (Fin M) (List ℕ) X
  let coord : (Fin M → (List ℕ → X)) → (Fin M → (ℕ → List ℕ)) :=
    fun ω j => simBP (ω j) (y j)
  have hfun_eq : (fun W : Psub → X => fun j : Fin M =>
        simBP (fun w : List ℕ => W (e (j, w))) (y j)) =
      coord ∘ C ∘ (fun W : Psub → X => fun a : α => W (e a)) := by
    funext W j
    rfl
  have hC_meas : Measurable (fun W : Psub → X => fun a : α => W (e a)) :=
    Measurable.of_eval fun a => measurable_pi_apply (e a)
  have hcoord_meas : Measurable coord := by
    refine Measurable.of_eval fun j => ?_
    exact (measurable_simBP (y j)).comp (measurable_pi_apply j)
  have hcurry : Measure.map C
      (Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν) =
      Measure.pi (fun _ : Fin M => urnArrayMeasure ρ hρ ν) := by
    have h := Measure.infinitePi_map_curry
      (μ := fun (_ : Fin M) (_ : List ℕ) => urnTrajectory ρ hρ ν)
    have hc' : Measure.map C
        (Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν) =
        Measure.infinitePi (fun _ : Fin M => urnArrayMeasure ρ hρ ν) := by
      simpa [C, urnArrayMeasure] using h
    rw [hc']
    exact Measure.infinitePi_eq_pi (μ := fun _ : Fin M => urnArrayMeasure ρ hρ ν)
  calc (Measure.infinitePi fun _ : Psub => urnTrajectory ρ hρ ν).map
        (fun W j => simBP (fun w : List ℕ => W (e (j, w))) (y j))
      = Measure.map (coord ∘ C ∘ (fun W : Psub → X => fun a : α => W (e a)))
          (Measure.infinitePi fun _ : Psub => urnTrajectory ρ hρ ν) := by
          rw [← hfun_eq]
    _ = Measure.map coord (Measure.map C
          (Measure.map (fun W : Psub → X => fun a : α => W (e a))
            (Measure.infinitePi fun _ : Psub => urnTrajectory ρ hρ ν))) := by
          rw [← Measure.map_map hcoord_meas (C.measurable.comp hC_meas),
            ← Measure.map_map C.measurable hC_meas]
    _ = Measure.map coord (Measure.map C
          (Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν)) := by
          rw [hrelabel]
    _ = Measure.map coord (Measure.pi (fun _ : Fin M => urnArrayMeasure ρ hρ ν)) := by
          rw [hcurry]
    _ = Measure.pi (fun j : Fin M => bpTrajectory ρ hρ ν (y j)) := by
          have hpi := Measure.pi_map_pi (μ := fun _ : Fin M => urnArrayMeasure ρ hρ ν)
            (f := fun j : Fin M => fun ar : List ℕ → X => simBP ar (y j))
            (fun j => (measurable_simBP (y j)).aemeasurable)
          have hcoord_eq : coord =
              fun ω : Fin M → (List ℕ → X) => fun j : Fin M => simBP (ω j) (y j) := rfl
          rw [hcoord_eq, hpi]
          congr 1
          funext j
          exact simBP_law ρ hρ ν (y j)


/-- Fourier inversion bound for a sum of independent integer-valued variables with
possibly different laws. -/
lemma measureReal_pi_sum_int_eq_le_integral_charFun_var
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [MeasurableSpace α] (μ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)]
    (X : ι → α → ℤ) (hX : ∀ i, Measurable (X i)) (a : ℤ) :
    (Measure.pi μ).real
        {ω : ι → α | (∑ i, X i (ω i)) = a} ≤
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∏ i, ‖MeasureTheory.charFun ((μ i).map (fun x => (X i x : ℝ))) θ‖ := by
  classical
  let Ω := ι → α
  let μΩ : Measure Ω := Measure.pi μ
  let Y : Ω → ℤ := fun ω => ∑ i, X i (ω i)
  have hY : Measurable Y :=
    Finset.measurable_sum _ fun i _ => (hX i).comp (measurable_pi_apply i)
  have : IsProbabilityMeasure μΩ := by
    dsimp [μΩ]
    infer_instance
  have hbound := measureReal_int_eq_le_integral_charFun (μ := μΩ) Y hY a
  have hchar : ∀ θ : ℝ,
      MeasureTheory.charFun (μΩ.map (fun ω => (Y ω : ℝ))) θ =
        ∏ i, MeasureTheory.charFun ((μ i).map (fun x => (X i x : ℝ))) θ := by
    intro θ
    dsimp [μΩ, Y]
    exact charFun_pi_sum_int μ X hX θ
  have hint_eq :
      (∫ θ in (-Real.pi)..Real.pi,
          ‖MeasureTheory.charFun (μΩ.map (fun ω => (Y ω : ℝ))) θ‖) =
        ∫ θ in (-Real.pi)..Real.pi,
          ∏ i, ‖MeasureTheory.charFun ((μ i).map (fun x => (X i x : ℝ))) θ‖ := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [hchar θ, norm_prod]
  rw [hint_eq] at hbound
  simpa [μΩ, Y] using hbound

/-- Split the nonroot urn array into selected subtree indices and their complement. -/
lemma infinitePi_split_selected {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) {M : ℕ}
    (c : Fin M → ℕ) :
    let β := {w : List ℕ // w ≠ []}
    let Psub := {v : β // selectedPred c v}
    let Qsub := {v : β // ¬ selectedPred c v}
    (Measure.infinitePi fun _ : β => urnTrajectory ρ hρ ν).map
        (fun V : β → ℕ → UrnState × ℕ =>
          ((fun p : Psub => V p.1), (fun q : Qsub => V q.1))) =
      (Measure.infinitePi fun _ : Psub => urnTrajectory ρ hρ ν).prod
        (Measure.infinitePi fun _ : Qsub => urnTrajectory ρ hρ ν) := by
  classical
  intro β Psub Qsub
  exact infinitePi_split (urnTrajectory ρ hρ ν) (fun v : β => selectedPred c v)


/-- Sum of the branching local times in the selected subtrees. -/
@[expose] noncomputable def selectedBpSum {M : ℕ} (c : Fin M → ℕ)
    (hc : Function.Injective c) (y : Fin M → ℕ)
    (W : {v : {w : List ℕ // w ≠ []} // selectedPred c v} → ℕ → UrnState × ℕ) : ℤ :=
  ∑ j : Fin M,
    bpTotalSum (simBP (fun w : List ℕ => W (selectedEquiv c hc (j, w))) (y j))

lemma measurable_selectedBpSum {M : ℕ} (c : Fin M → ℕ)
    (hc : Function.Injective c) (y : Fin M → ℕ) :
    Measurable (selectedBpSum c hc y) := by
  classical
  unfold selectedBpSum
  refine Finset.measurable_sum _ fun j _ => ?_
  have heval : Measurable fun W :
      {v : {w : List ℕ // w ≠ []} // selectedPred c v} → ℕ → UrnState × ℕ =>
      (fun w : List ℕ => W (selectedEquiv c hc (j, w))) := by
    refine Measurable.of_eval fun w => ?_
    exact measurable_pi_apply (selectedEquiv c hc (j, w))
  exact measurable_bpTotalSum.comp ((measurable_simBP (y j)).comp heval)

/-- Atom bound for the sum in selected subtrees, reducing to the product Fourier
integral bound. -/
lemma selected_sum_atom_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) {M : ℕ}
    (c : Fin M → ℕ) (hc : Function.Injective c) (y : Fin M → ℕ) (a : ℤ)
    {B : ℝ}
    (hB : (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∏ j : Fin M,
            ‖MeasureTheory.charFun
              ((bpTrajectory ρ hρ ν (y j)).map
                (fun Z => (bpTotalSum Z : ℝ))) θ‖ ≤ B) :
    (Measure.infinitePi fun _ : {v : {w : List ℕ // w ≠ []} // selectedPred c v} =>
        urnTrajectory ρ hρ ν).real
      {W | selectedBpSum c hc y W = a} ≤ B := by
  classical
  let Psub := {v : {w : List ℕ // w ≠ []} // selectedPred c v}
  let μSel : Measure (Psub → ℕ → UrnState × ℕ) :=
    Measure.infinitePi fun _ : Psub => urnTrajectory ρ hρ ν
  let mapVec : (Psub → ℕ → UrnState × ℕ) → (Fin M → (ℕ → List ℕ)) :=
    fun W j => simBP (fun w : List ℕ => W (selectedEquiv c hc (j, w))) (y j)
  have hmapVec_meas : Measurable mapVec := by
    refine Measurable.of_eval fun j => ?_
    have heval : Measurable fun W : Psub → ℕ → UrnState × ℕ =>
        (fun w : List ℕ => W (selectedEquiv c hc (j, w))) := by
      refine Measurable.of_eval fun w => ?_
      exact measurable_pi_apply (selectedEquiv c hc (j, w))
    exact (measurable_simBP (y j)).comp heval
  have hlaw : μSel.map mapVec = Measure.pi (fun j : Fin M => bpTrajectory ρ hρ ν (y j)) := by
    simpa [Psub, μSel, mapVec] using selected_subtrees_simBP_law ρ hρ ν c hc y
  let sumZ : (Fin M → (ℕ → List ℕ)) → ℤ := fun Z => ∑ j : Fin M, bpTotalSum (Z j)
  have hsumZ_meas : Measurable sumZ := by
    unfold sumZ
    exact Finset.measurable_sum _ fun j _ =>
      measurable_bpTotalSum.comp (measurable_pi_apply j)
  have hpre : mapVec ⁻¹' {Z | sumZ Z = a} =
      {W : Psub → ℕ → UrnState × ℕ | selectedBpSum c hc y W = a} := by
    ext W
    rfl
  have hset_meas : MeasurableSet {Z : Fin M → (ℕ → List ℕ) | sumZ Z = a} :=
    hsumZ_meas (measurableSet_singleton a)
  have hmeasure : μSel.real {W : Psub → ℕ → UrnState × ℕ |
        selectedBpSum c hc y W = a} =
      (Measure.pi fun j : Fin M => bpTrajectory ρ hρ ν (y j)).real
        {Z : Fin M → (ℕ → List ℕ) | sumZ Z = a} := by
    rw [measureReal_def, measureReal_def]
    congr 1
    rw [← hpre, ← Measure.map_apply hmapVec_meas hset_meas, hlaw]
  rw [hmeasure]
  have hbound := measureReal_pi_sum_int_eq_le_integral_charFun_var
    (μ := fun j : Fin M => bpTrajectory ρ hρ ν (y j))
    (X := fun _ Z => bpTotalSum Z) (fun _ => measurable_bpTotalSum) a
  have hfun_eq : (fun Z : Fin M → (ℕ → List ℕ) =>
      ∑ j : Fin M, bpTotalSum (Z j) = a) = fun Z => sumZ Z = a := rfl
  have hbound' := hbound
  simpa [sumZ] using hbound'.trans hB


/-- Root-child side colours, as a function of the root urn trajectory only. -/
@[expose] noncomputable def rootSideColors (x : ℕ → UrnState × ℕ) (b : Bool) (m : ℕ) :
    Finset ℕ :=
  (Finset.Icc 1 (urnColorsAtZeroTime x m)).filter fun c => sideColor b c

lemma sideColors_joinRoot (x : ℕ → UrnState × ℕ)
    (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) (b : Bool) (m : ℕ) :
    sideColors (joinRoot x V) b m = rootSideColors x b m := by
  classical
  ext c
  simp [sideColors, rootColors, rootSideColors, joinRoot]

/-- Side-`b` local-time sum expressed on the nonroot array with a fixed root row. -/
@[expose] noncomputable def sideBpTotalFromRoot (x : ℕ → UrnState × ℕ) (b : Bool) (m : ℕ)
    (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) : ℤ :=
  ∑ c ∈ rootSideColors x b m,
    bpTotalSum (simBP (nonrootShift c V) (urnColorCount x m c))

lemma sideBpTotal_eq_fromRoot (x : ℕ → UrnState × ℕ)
    (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) (b : Bool) (m : ℕ) :
    sideBpTotal (joinRoot x V) b m = sideBpTotalFromRoot x b m V := by
  classical
  unfold sideBpTotal sideBpTotalFromRoot
  rw [sideColors_joinRoot]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [shiftUrnArray_joinRoot]
  simp [joinRoot]

/-- A row of the non-selected array at a given nonroot address, with a harmless
fallback if the address happens to be selected. -/
@[expose] noncomputable def qRowAt {M : ℕ} (c : Fin M → ℕ)
    (Q : {v : {w : List ℕ // w ≠ []} // ¬ selectedPred c v} →
      ℕ → UrnState × ℕ) (v : {w : List ℕ // w ≠ []}) : ℕ → UrnState × ℕ := by
  classical
  exact if h : ¬ selectedPred c v then Q ⟨v, h⟩ else fun _ => (initialUrn, 0)

/-- The complement-side contribution to the side local-time sum, as a function of
the non-selected coordinates. -/
@[expose] noncomputable def restSideBpTotal {M : ℕ} (x : ℕ → UrnState × ℕ)
    (b : Bool) (m : ℕ) (c : Fin M → ℕ)
    (Q : {v : {w : List ℕ // w ≠ []} // ¬ selectedPred c v} →
      ℕ → UrnState × ℕ) : ℤ :=
  ∑ c' ∈ (rootSideColors x b m \ Finset.univ.image c),
    bpTotalSum (simBP (fun w : List ℕ =>
      qRowAt c Q ⟨c' :: w, by simp⟩) (urnColorCount x m c'))

/-- Reconstruct the whole nonroot array from selected and non-selected pieces. -/
@[expose] noncomputable def joinSelected {M : ℕ} (c : Fin M → ℕ)
    (W : {v : {w : List ℕ // w ≠ []} // selectedPred c v} → ℕ → UrnState × ℕ)
    (Q : {v : {w : List ℕ // w ≠ []} // ¬ selectedPred c v} →
      ℕ → UrnState × ℕ) :
    {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ := by
  classical
  exact fun v => if h : selectedPred c v then W ⟨v, h⟩ else Q ⟨v, h⟩

lemma splitSelected_joinSelected {M : ℕ} (c : Fin M → ℕ)
    (W : {v : {w : List ℕ // w ≠ []} // selectedPred c v} → ℕ → UrnState × ℕ)
    (Q : {v : {w : List ℕ // w ≠ []} // ¬ selectedPred c v} →
      ℕ → UrnState × ℕ) :
    (fun p : {v : {w : List ℕ // w ≠ []} // selectedPred c v} =>
        joinSelected c W Q p.1) = W ∧
    (fun q : {v : {w : List ℕ // w ≠ []} // ¬ selectedPred c v} =>
        joinSelected c W Q q.1) = Q := by
  classical
  constructor
  · funext p
    have hp : selectedPred c p.1 := p.2
    simp only [joinSelected]
    rw [dite_eq_left hp]
  · funext q
    have hq : ¬ selectedPred c q.1 := q.2
    simp only [joinSelected]
    rw [dite_eq_right hq]


lemma qRowAt_eq_of_not {M : ℕ} (c : Fin M → ℕ)
    (Q : {v : {w : List ℕ // w ≠ []} // ¬ selectedPred c v} →
      ℕ → UrnState × ℕ) {v : {w : List ℕ // w ≠ []}}
    (h : ¬ selectedPred c v) :
    qRowAt c Q v = Q ⟨v, h⟩ := by
  classical
  unfold qRowAt
  rw [dite_eq_left h]

lemma selected_not_mem_of_cons_notMem {M : ℕ} (c : Fin M → ℕ) {c' : ℕ}
    (hc' : c' ∉ Finset.univ.image c) (w : List ℕ) :
    ¬ selectedPred c (⟨c' :: w, by simp⟩ : {w : List ℕ // w ≠ []}) := by
  intro hsel
  rcases hsel with ⟨j, w', hw'⟩
  have hhead : c' = c j := (List.cons.inj hw').1
  exact hc' (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hhead.symm⟩)

lemma sideBpTotalFromRoot_joinSelected {M : ℕ} (x : ℕ → UrnState × ℕ)
    (b : Bool) (m : ℕ) (c : Fin M → ℕ) (hc : Function.Injective c)
    (hmem : ∀ j : Fin M, c j ∈ rootSideColors x b m)
    (W : {v : {w : List ℕ // w ≠ []} // selectedPred c v} → ℕ → UrnState × ℕ)
    (Q : {v : {w : List ℕ // w ≠ []} // ¬ selectedPred c v} →
      ℕ → UrnState × ℕ) :
    sideBpTotalFromRoot x b m (joinSelected c W Q) =
      selectedBpSum c hc (fun j => urnColorCount x m (c j)) W +
        restSideBpTotal x b m c Q := by
  classical
  let R := rootSideColors x b m
  let I : Finset ℕ := Finset.univ.image c
  have hI_sub : I ⊆ R := by
    intro c' hc'
    rcases Finset.mem_image.mp hc' with ⟨j, _, rfl⟩
    exact hmem j
  let f : ℕ → ℤ := fun c' =>
    bpTotalSum (simBP (nonrootShift c' (joinSelected c W Q))
      (urnColorCount x m c'))
  have hsplit : ∑ c' ∈ R, f c' = ∑ c' ∈ I, f c' + ∑ c' ∈ R \ I, f c' := by
    have hsum := Finset.sum_sdiff hI_sub (f := f)
    rw [← hsum, add_comm]
  have hI_sum : ∑ c' ∈ I, f c' =
      selectedBpSum c hc (fun j => urnColorCount x m (c j)) W := by
    dsimp only [I]
    rw [Finset.sum_image (fun j _ j' _ hjj => hc hjj)]
    unfold selectedBpSum
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrow : nonrootShift (c j) (joinSelected c W Q) =
        fun w : List ℕ => W (selectedEquiv c hc (j, w)) := by
      funext w
      classical
      unfold nonrootShift
      show joinSelected c W Q ⟨c j :: w, by simp⟩ =
        W (selectedEquiv c hc (j, w))
      unfold joinSelected
      have hp : selectedPred c (⟨c j :: w, by simp⟩ :
          {w : List ℕ // w ≠ []}) := ⟨j, w, rfl⟩
      rw [dite_eq_left hp]
      congr 1
    dsimp only [f]
    rw [hrow]
  have hrest_sum : ∑ c' ∈ R \ I, f c' = restSideBpTotal x b m c Q := by
    unfold restSideBpTotal
    refine Finset.sum_congr rfl fun c' hc' => ?_
    have hc'not : c' ∉ I := (Finset.mem_sdiff.mp hc').2
    have hrow : nonrootShift c' (joinSelected c W Q) =
        fun w : List ℕ => qRowAt c Q ⟨c' :: w, by simp⟩ := by
      funext w
      classical
      unfold nonrootShift
      let v : {w : List ℕ // w ≠ []} := ⟨c' :: w, by simp⟩
      have hns : ¬ selectedPred c v := selected_not_mem_of_cons_notMem c hc'not w
      show joinSelected c W Q v = qRowAt c Q v
      unfold joinSelected qRowAt
      rw [dite_eq_right hns, dite_eq_left hns]
    dsimp only [f]
    rw [hrow]
  unfold sideBpTotalFromRoot
  change ∑ c' ∈ R, f c' =
    selectedBpSum c hc (fun j => urnColorCount x m (c j)) W +
      restSideBpTotal x b m c Q
  rw [hsplit, hI_sum, hrest_sum]


@[expose] noncomputable def splitSelected {M : ℕ} (c : Fin M → ℕ)
    (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :
    ({v : {w : List ℕ // w ≠ []} // selectedPred c v} → ℕ → UrnState × ℕ) ×
      ({v : {w : List ℕ // w ≠ []} // ¬ selectedPred c v} →
        ℕ → UrnState × ℕ) :=
  (fun p => V p.1, fun q => V q.1)


lemma measurable_splitSelected {M : ℕ} (c : Fin M → ℕ) :
    Measurable (splitSelected c) := by
  classical
  have h1 : Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      (splitSelected c V).1 := by
    refine Measurable.of_eval fun p => ?_
    exact measurable_pi_apply p.1
  have h2 : Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      (splitSelected c V).2 := by
    refine Measurable.of_eval fun q => ?_
    exact measurable_pi_apply q.1
  exact h1.prodMk h2

lemma measurable_joinSelected {M : ℕ} (c : Fin M → ℕ) :
    Measurable fun p :
      ({v : {w : List ℕ // w ≠ []} // selectedPred c v} → ℕ → UrnState × ℕ) ×
        ({v : {w : List ℕ // w ≠ []} // ¬ selectedPred c v} →
          ℕ → UrnState × ℕ) =>
      joinSelected c p.1 p.2 := by
  classical
  refine Measurable.of_eval fun v => ?_
  refine Measurable.of_eval fun n => ?_
  by_cases h : selectedPred c v
  · have hfun : (fun p :
        ({v : {w : List ℕ // w ≠ []} // selectedPred c v} → ℕ → UrnState × ℕ) ×
          ({v : {w : List ℕ // w ≠ []} // ¬ selectedPred c v} →
            ℕ → UrnState × ℕ) =>
        joinSelected c p.1 p.2 v n) =
        fun p => p.1 ⟨v, h⟩ n := by
      funext p
      simp only [joinSelected]
      rw [dite_eq_left h]
    rw [hfun]
    exact (measurable_pi_apply n).comp
      ((measurable_pi_apply (⟨v, h⟩ : {v : {w : List ℕ // w ≠ []} //
        selectedPred c v})).comp measurable_fst)
  · have hfun : (fun p :
        ({v : {w : List ℕ // w ≠ []} // selectedPred c v} → ℕ → UrnState × ℕ) ×
          ({v : {w : List ℕ // w ≠ []} // ¬ selectedPred c v} →
            ℕ → UrnState × ℕ) =>
        joinSelected c p.1 p.2 v n) =
        fun p => p.2 ⟨v, h⟩ n := by
      funext p
      simp only [joinSelected]
      rw [dite_eq_right h]
    rw [hfun]
    exact (measurable_pi_apply n).comp
      ((measurable_pi_apply (⟨v, h⟩ : {v : {w : List ℕ // w ≠ []} //
        ¬ selectedPred c v})).comp measurable_snd)

lemma joinSelected_splitSelected {M : ℕ} (c : Fin M → ℕ)
    (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :
    joinSelected c (splitSelected c V).1 (splitSelected c V).2 = V := by
  classical
  funext v n
  unfold joinSelected splitSelected
  by_cases h : selectedPred c v
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]

lemma measurable_sideBpTotalFromRoot (x : ℕ → UrnState × ℕ)
    (b : Bool) (m : ℕ) :
    Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      sideBpTotalFromRoot x b m V := by
  classical
  unfold sideBpTotalFromRoot
  refine Finset.measurable_sum _ fun c _ => ?_
  exact measurable_bpTotalSum.comp
    ((measurable_simBP (urnColorCount x m c)).comp
      (measurable_nonrootShift_map c))

lemma prod_le_one_of_nonneg_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
      have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
      have hs_le : ∏ i ∈ s, f i ≤ 1 :=
        ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      have hs_nonneg : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      nlinarith

set_option maxHeartbeats 1000000 in
/-- Fourier-inversion atom bound for a finite family of distinct root-child subtrees. -/
lemma nonroot_sum_atom_le_integral (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) {K : ℕ}
    (c : Fin K → ℕ) (hc : Function.Injective c) (y : Fin K → ℕ) (a : ℤ) :
    (Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
        urnTrajectory ρ hρ ν).real
      {V | (∑ j : Fin K,
          bpTotalSum (simBP (nonrootShift (c j) V) (y j))) = a} ≤
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∏ j : Fin K,
            ‖MeasureTheory.charFun
              ((bpTrajectory ρ hρ ν (y j)).map
                (fun Z => (bpTotalSum Z : ℝ))) θ‖ := by
  classical
  let β := {w : List ℕ // w ≠ []}
  let μnr : Measure (β → ℕ → UrnState × ℕ) :=
    Measure.infinitePi fun _ : β => urnTrajectory ρ hρ ν
  let mapVec : (β → ℕ → UrnState × ℕ) → (Fin K → (ℕ → List ℕ)) :=
    fun V j => simBP (nonrootShift (c j) V) (y j)
  have hmapVec_meas : Measurable mapVec := by
    refine Measurable.of_eval fun j => ?_
    exact (measurable_simBP (y j)).comp (measurable_nonrootShift_map (c j))
  have hlaw : μnr.map mapVec =
      Measure.pi (fun j : Fin K => bpTrajectory ρ hρ ν (y j)) := by
    simpa [β, μnr, mapVec] using nonroot_shifts_simBP_pi_law_var ρ hρ ν c hc y
  let sumZ : (Fin K → (ℕ → List ℕ)) → ℤ := fun Z => ∑ j : Fin K, bpTotalSum (Z j)
  have hsumZ_meas : Measurable sumZ := by
    unfold sumZ
    exact Finset.measurable_sum _ fun j _ =>
      measurable_bpTotalSum.comp (measurable_pi_apply j)
  have hpre : mapVec ⁻¹' {Z | sumZ Z = a} =
      {V : β → ℕ → UrnState × ℕ |
        (∑ j : Fin K, bpTotalSum (simBP (nonrootShift (c j) V) (y j))) = a} := by
    ext V
    rfl
  have hset_meas : MeasurableSet {Z : Fin K → (ℕ → List ℕ) | sumZ Z = a} :=
    hsumZ_meas (measurableSet_singleton a)
  have hmeasure : μnr.real {V : β → ℕ → UrnState × ℕ |
        (∑ j : Fin K, bpTotalSum (simBP (nonrootShift (c j) V) (y j))) = a} =
      (Measure.pi fun j : Fin K => bpTrajectory ρ hρ ν (y j)).real
        {Z : Fin K → (ℕ → List ℕ) | sumZ Z = a} := by
    rw [measureReal_def, measureReal_def]
    congr 1
    rw [← hpre, ← Measure.map_apply hmapVec_meas hset_meas, hlaw]
  rw [hmeasure]
  have hbound := measureReal_pi_sum_int_eq_le_integral_charFun_var
    (μ := fun j : Fin K => bpTrajectory ρ hρ ν (y j))
    (X := fun _ Z => bpTotalSum Z) (fun _ => measurable_bpTotalSum) a
  simpa [sumZ] using hbound

set_option maxHeartbeats 1000000 in
/-- Atom bound for the full side local-time sum under a fixed root row, provided
the selected subtree colours lie in the side set. -/
theorem sideBpTotalFromRoot_atom_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (x : ℕ → UrnState × ℕ) (b : Bool) (m : ℕ) {M : ℕ}
    (c : Fin M → ℕ) (hc : Function.Injective c)
    (hmem : ∀ j : Fin M, c j ∈ rootSideColors x b m)
    (a : ℤ) {B : ℝ}
    (hB : (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∏ j : Fin M,
            ‖MeasureTheory.charFun
              ((bpTrajectory ρ hρ ν (urnColorCount x m (c j))).map
                (fun Z => (bpTotalSum Z : ℝ))) θ‖ ≤ B) :
    (Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
        urnTrajectory ρ hρ ν).real
      {V | sideBpTotalFromRoot x b m V = a} ≤ B := by
  classical
  let β := {w : List ℕ // w ≠ []}
  let μnr : Measure (β → ℕ → UrnState × ℕ) :=
    Measure.infinitePi fun _ : β => urnTrajectory ρ hρ ν
  let R : Finset ℕ := rootSideColors x b m
  let K : ℕ := R.card
  let eR : R ≃ Fin K := Finset.equivFin R
  let cK : Fin K → ℕ := fun j => (eR.symm j).1
  have hcK_inj : Function.Injective cK := by
    intro j j' h
    have h' : (eR.symm j).1 = (eR.symm j').1 := h
    have heq : eR.symm j = eR.symm j' := Subtype.ext h'
    exact eR.symm.injective heq
  let yK : Fin K → ℕ := fun j => urnColorCount x m (cK j)
  have hsum_eq : ∀ V : β → ℕ → UrnState × ℕ,
      sideBpTotalFromRoot x b m V =
        ∑ j : Fin K, bpTotalSum (simBP (nonrootShift (cK j) V) (yK j)) := by
    intro V
    unfold sideBpTotalFromRoot
    change ∑ c' ∈ R,
      bpTotalSum (simBP (nonrootShift c' V) (urnColorCount x m c')) = _
    rw [@Finset.sum_subtype ℕ ℤ _ (fun c' => c' ∈ R) (Finset.Subtype.fintype R)
      R (fun c' => Iff.rfl)
      (fun c' => bpTotalSum (simBP (nonrootShift c' V) (urnColorCount x m c')))]
    have hcomp := Equiv.sum_comp eR
      (fun j : Fin K => bpTotalSum (simBP (nonrootShift (cK j) V) (yK j)))
    rw [← hcomp]
    simp [cK, yK]
  have hset_eq : {V : β → ℕ → UrnState × ℕ | sideBpTotalFromRoot x b m V = a} =
      {V : β → ℕ → UrnState × ℕ |
        (∑ j : Fin K,
          bpTotalSum (simBP (nonrootShift (cK j) V) (yK j))) = a} := by
    ext V
    change sideBpTotalFromRoot x b m V = a ↔
      (∑ j : Fin K,
        bpTotalSum (simBP (nonrootShift (cK j) V) (yK j))) = a
    rw [hsum_eq V]
  rw [hset_eq]
  let φ : ℕ → ℝ → ℝ := fun y θ =>
    ‖MeasureTheory.charFun
      ((bpTrajectory ρ hρ ν y).map (fun Z => (bpTotalSum Z : ℝ))) θ‖
  have hφ_nonneg : ∀ y θ, 0 ≤ φ y θ := fun y θ => norm_nonneg _
  have hφ_le1 : ∀ y θ, φ y θ ≤ 1 := fun y θ =>
    MeasureTheory.norm_charFun_le_one θ
  have hφ_continuous : ∀ y, Continuous (φ y) := by
    intro y
    unfold φ
    exact (MeasureTheory.continuous_charFun (μ :=
      (bpTrajectory ρ hρ ν y).map (fun Z => (bpTotalSum Z : ℝ)))).norm
  have hpoint : ∀ θ : ℝ,
      (∏ j : Fin K, φ (yK j) θ) ≤ ∏ j : Fin M, φ (urnColorCount x m (c j)) θ := by
    intro θ
    -- rewrite product over Fin K as product over R
    have hprodK : (∏ j : Fin K, φ (yK j) θ) =
        ∏ c' ∈ R, φ (urnColorCount x m c') θ := by
      symm
      rw [@Finset.prod_subtype ℕ ℝ _ (fun c' => c' ∈ R) (Finset.Subtype.fintype R)
        R (fun c' => Iff.rfl)
        (fun c' => φ (urnColorCount x m c') θ)]
      have hcomp := Equiv.prod_comp eR
        (fun j : Fin K => φ (urnColorCount x m (cK j)) θ)
      rw [← hcomp]
      simp [cK]
    rw [hprodK]
    let I : Finset ℕ := Finset.univ.image c
    have hI_sub : I ⊆ R := by
      intro c' hc'
      rcases Finset.mem_image.mp hc' with ⟨j, _, rfl⟩
      exact hmem j
    have hsplit : (∏ c' ∈ R, φ (urnColorCount x m c') θ) =
        (∏ c' ∈ R \ I, φ (urnColorCount x m c') θ) *
          (∏ c' ∈ I, φ (urnColorCount x m c') θ) := by
      have h := Finset.prod_sdiff hI_sub
        (f := fun c' => φ (urnColorCount x m c') θ)
      exact h.symm
    rw [hsplit]
    have hrest_le : (∏ c' ∈ R \ I, φ (urnColorCount x m c') θ) ≤ 1 := by
      refine prod_le_one_of_nonneg_le_one _ _ ?_ ?_
      · intro c' _; exact hφ_nonneg _ θ
      · intro c' _; exact hφ_le1 _ θ
    have hrest_nonneg : 0 ≤ ∏ c' ∈ R \ I, φ (urnColorCount x m c') θ :=
      Finset.prod_nonneg fun c' _ => hφ_nonneg _ θ
    have hI_prod : (∏ c' ∈ I, φ (urnColorCount x m c') θ) =
        ∏ j : Fin M, φ (urnColorCount x m (c j)) θ := by
      dsimp only [I]
      rw [Finset.prod_image (g := c) (f := fun c' => φ (urnColorCount x m c') θ)
        (fun j _ j' _ hjj => hc hjj)]
    rw [hI_prod]
    have hI_nonneg : 0 ≤ ∏ j : Fin M, φ (urnColorCount x m (c j)) θ :=
      Finset.prod_nonneg fun j _ => hφ_nonneg _ θ
    nlinarith
  have hint_le : (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          (∏ j : Fin K, φ (yK j) θ) ≤
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          (∏ j : Fin M, φ (urnColorCount x m (c j)) θ) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have cont_prod : ∀ (K' : ℕ) (g : Fin K' → ℕ),
        (∀ j, Continuous (φ (g j))) →
        Continuous fun θ : ℝ => ∏ j : Fin K', φ (g j) θ := by
      intro K' g hg
      have hmain : Continuous fun θ : ℝ => ∏ j ∈ (Finset.univ : Finset (Fin K')),
          φ (g j) θ := by
        classical
        induction (Finset.univ : Finset (Fin K')) using Finset.induction_on with
        | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))
        | insert a s ha ih =>
            have ha' : Continuous fun θ : ℝ => φ (g a) θ := hg a
            have hmul := ha'.mul ih
            convert hmul using 1
            ext θ
            simp [Finset.prod_insert ha]
      simpa using hmain
    have hKcont : Continuous fun θ : ℝ => ∏ j : Fin K, φ (yK j) θ :=
      cont_prod K yK fun j => hφ_continuous (yK j)
    have hMcont : Continuous fun θ : ℝ => ∏ j : Fin M, φ (urnColorCount x m (c j)) θ :=
      cont_prod M (fun j => urnColorCount x m (c j)) fun j => hφ_continuous _
    exact intervalIntegral.integral_mono_on (μ := volume)
      (by linarith [Real.pi_pos])
      (hKcont.intervalIntegrable (-Real.pi) Real.pi)
      (hMcont.intervalIntegrable (-Real.pi) Real.pi)
      (fun θ _ => hpoint θ)
  have hatom := nonroot_sum_atom_le_integral ρ hρ ν cK hcK_inj yK a
  have hhatom : (Measure.infinitePi fun _ : β => urnTrajectory ρ hρ ν).real
      {V : β → ℕ → UrnState × ℕ |
        (∑ j : Fin K,
          bpTotalSum (simBP (nonrootShift (cK j) V) (yK j))) = a} ≤
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          (∏ j : Fin K, φ (yK j) θ) := by
    simpa [φ] using hatom
  exact hhatom.trans (hint_le.trans hB)

/-- General law of `simBP` in subtrees indexed by an injective map from
`Fin M × List ℕ` into an arbitrary index type. -/
lemma indexed_shifts_simBP_pi_law {ι : Type*} (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) {M : ℕ}
    (f : Fin M × List ℕ → ι) (hf : Function.Injective f) (y : Fin M → ℕ) :
    (Measure.infinitePi fun _ : ι => urnTrajectory ρ hρ ν).map
      (fun V j => simBP (fun w : List ℕ => V (f (j, w))) (y j)) =
      Measure.pi (fun j : Fin M => bpTrajectory ρ hρ ν (y j)) := by
  let X := ℕ → UrnState × ℕ
  let α := Fin M × List ℕ
  let F : (ι → X) → (α → X) := fun V p => V (f p)
  let H : (α → X) → (Fin M → (ℕ → List ℕ)) :=
    fun W j => simBP (fun w : List ℕ => W (j, w)) (y j)
  let G : (ι → X) → (Fin M → (ℕ → List ℕ)) :=
    fun V j => simBP (fun w : List ℕ => V (f (j, w))) (y j)
  have hG_eq : G = H ∘ F := by
    funext V j
    rfl
  have hF_meas : Measurable F :=
    Measurable.of_eval fun p => measurable_pi_apply (f p)
  have hH_meas : Measurable H := by
    refine Measurable.of_eval fun j => ?_
    have har : Measurable fun W : α → X => fun w : List ℕ => W (j, w) :=
      Measurable.of_eval fun w => measurable_pi_apply (j, w)
    exact (measurable_simBP (y j)).comp har
  have hbase := infinitePi_map_comp_injective (μ := urnTrajectory ρ hρ ν) hf
  have hH_law : Measure.map H (Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν) =
      Measure.pi (fun j : Fin M => bpTrajectory ρ hρ ν (y j)) := by
    let C := MeasurableEquiv.curry (Fin M) (List ℕ) X
    let coord : (Fin M → (List ℕ → X)) → (Fin M → (ℕ → List ℕ)) :=
      fun ω j => simBP (ω j) (y j)
    have hH_eq : H = coord ∘ C := by
      funext W j
      rfl
    have hcoord_meas : Measurable coord := by
      refine Measurable.of_eval fun j => ?_
      exact (measurable_simBP (y j)).comp (measurable_pi_apply j)
    have hcurry : Measure.map C
        (Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν) =
        Measure.pi (fun _ : Fin M => urnArrayMeasure ρ hρ ν) := by
      have h := Measure.infinitePi_map_curry
        (μ := fun (_ : Fin M) (_ : List ℕ) => urnTrajectory ρ hρ ν)
      have hc : Measure.map C
          (Measure.infinitePi fun _ : α => urnTrajectory ρ hρ ν) =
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
      _ = Measure.pi (fun j : Fin M => bpTrajectory ρ hρ ν (y j)) := by
          have hpi := Measure.pi_map_pi (μ := fun _ : Fin M => urnArrayMeasure ρ hρ ν)
            (f := fun j : Fin M => fun ar : List ℕ → X => simBP ar (y j))
            (fun j => (measurable_simBP (y j)).aemeasurable)
          have hcoord_eq : coord =
              fun ω : Fin M → (List ℕ → X) => fun j : Fin M => simBP (ω j) (y j) := rfl
          rw [hcoord_eq, hpi]
          congr 1
          funext j
          exact simBP_law ρ hρ ν (y j)
  change Measure.map G (Measure.infinitePi fun _ : ι => urnTrajectory ρ hρ ν) = _
  rw [hG_eq, ← Measure.map_map hH_meas hF_meas, hbase, hH_law]

set_option maxHeartbeats 1000000 in
/-- Fourier-inversion atom bound for a finite family of subtree coordinates indexed
inside an arbitrary product space. -/
lemma indexed_sum_atom_le_integral {ι : Type*} (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {K : ℕ} (f : Fin K × List ℕ → ι) (hf : Function.Injective f)
    (y : Fin K → ℕ) (a : ℤ) :
    (Measure.infinitePi fun _ : ι => urnTrajectory ρ hρ ν).real
      {V | (∑ j : Fin K,
          bpTotalSum (simBP (fun w : List ℕ => V (f (j, w))) (y j))) = a} ≤
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∏ j : Fin K,
            ‖MeasureTheory.charFun
              ((bpTrajectory ρ hρ ν (y j)).map
                (fun Z => (bpTotalSum Z : ℝ))) θ‖ := by
  classical
  let μ := Measure.infinitePi fun _ : ι => urnTrajectory ρ hρ ν
  let mapVec : (ι → ℕ → UrnState × ℕ) → (Fin K → (ℕ → List ℕ)) :=
    fun V j => simBP (fun w : List ℕ => V (f (j, w))) (y j)
  have hmapVec_meas : Measurable mapVec := by
    refine Measurable.of_eval fun j => ?_
    have har : Measurable fun V : ι → ℕ → UrnState × ℕ =>
        (fun w : List ℕ => V (f (j, w))) :=
      Measurable.of_eval fun w => measurable_pi_apply (f (j, w))
    exact (measurable_simBP (y j)).comp har
  have hlaw : μ.map mapVec =
      Measure.pi (fun j : Fin K => bpTrajectory ρ hρ ν (y j)) := by
    simpa [μ, mapVec] using indexed_shifts_simBP_pi_law ρ hρ ν f hf y
  let sumZ : (Fin K → (ℕ → List ℕ)) → ℤ := fun Z => ∑ j : Fin K, bpTotalSum (Z j)
  have hsumZ_meas : Measurable sumZ := by
    unfold sumZ
    exact Finset.measurable_sum _ fun j _ =>
      measurable_bpTotalSum.comp (measurable_pi_apply j)
  have hpre : mapVec ⁻¹' {Z | sumZ Z = a} =
      {V : ι → ℕ → UrnState × ℕ |
        (∑ j : Fin K,
          bpTotalSum (simBP (fun w : List ℕ => V (f (j, w))) (y j))) = a} := by
    ext V
    rfl
  have hset_meas : MeasurableSet {Z : Fin K → (ℕ → List ℕ) | sumZ Z = a} :=
    hsumZ_meas (measurableSet_singleton a)
  have hmeasure : μ.real {V : ι → ℕ → UrnState × ℕ |
        (∑ j : Fin K,
          bpTotalSum (simBP (fun w : List ℕ => V (f (j, w))) (y j))) = a} =
      (Measure.pi fun j : Fin K => bpTrajectory ρ hρ ν (y j)).real
        {Z : Fin K → (ℕ → List ℕ) | sumZ Z = a} := by
    rw [measureReal_def, measureReal_def]
    congr 1
    rw [← hpre, ← Measure.map_apply hmapVec_meas hset_meas, hlaw]
  rw [hmeasure]
  have hbound := measureReal_pi_sum_int_eq_le_integral_charFun_var
    (μ := fun j : Fin K => bpTrajectory ρ hρ ν (y j))
    (X := fun _ Z => bpTotalSum Z) (fun _ => measurable_bpTotalSum) a
  simpa [sumZ] using hbound


lemma rootSideColors_sideColor {x : ℕ → UrnState × ℕ} {b : Bool} {m c : ℕ}
    (hc : c ∈ rootSideColors x b m) : sideColor b c := by
  have hc' := hc
  simp only [rootSideColors, Finset.mem_filter, Finset.mem_Icc] at hc'
  exact hc'.2

/-- A row of the side array at an address, with a harmless fallback if the
address is not on side `b`. -/
@[expose] noncomputable def sideRowAt (b : Bool)
    (W : {v : {w : List ℕ // w ≠ []} // isSide b v.1} → ℕ → UrnState × ℕ)
    (v : {w : List ℕ // w ≠ []}) : ℕ → UrnState × ℕ := by
  classical
  exact if h : isSide b v.1 then W ⟨v, h⟩ else fun _ => (initialUrn, 0)

lemma sideRowAt_eq {b : Bool}
    (W : {v : {w : List ℕ // w ≠ []} // isSide b v.1} → ℕ → UrnState × ℕ)
    {v : {w : List ℕ // w ≠ []}} (h : isSide b v.1) :
    sideRowAt b W v = W ⟨v, h⟩ := by
  classical
  unfold sideRowAt
  rw [dite_eq_left h]

/-- Side-`b` local-time sum as a function of the side rows only. -/
@[expose] noncomputable def sideBpTotalFromSideRows (x : ℕ → UrnState × ℕ)
    (b : Bool) (m : ℕ)
    (W : {v : {w : List ℕ // w ≠ []} // isSide b v.1} → ℕ → UrnState × ℕ) : ℤ :=
  ∑ c ∈ rootSideColors x b m,
    bpTotalSum (simBP (fun w : List ℕ =>
      sideRowAt b W ⟨c :: w, by simp⟩) (urnColorCount x m c))

set_option maxHeartbeats 1000000 in
/-- Atom bound for the side local-time sum under the side-row product measure. -/
theorem sideBpTotalFromSideRows_atom_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (x : ℕ → UrnState × ℕ) (b : Bool) (m : ℕ) {M : ℕ}
    (c : Fin M → ℕ) (hc : Function.Injective c)
    (hmem : ∀ j : Fin M, c j ∈ rootSideColors x b m)
    (a : ℤ) {B : ℝ}
    (hB : (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∏ j : Fin M,
            ‖MeasureTheory.charFun
              ((bpTrajectory ρ hρ ν (urnColorCount x m (c j))).map
                (fun Z => (bpTotalSum Z : ℝ))) θ‖ ≤ B) :
    (Measure.infinitePi fun _ : {v : {w : List ℕ // w ≠ []} // isSide b v.1} =>
        urnTrajectory ρ hρ ν).real
      {W | sideBpTotalFromSideRows x b m W = a} ≤ B := by
  classical
  let β := {w : List ℕ // w ≠ []}
  let SideIdx := {v : β // isSide b v.1}
  let μSide : Measure (SideIdx → ℕ → UrnState × ℕ) :=
    Measure.infinitePi fun _ : SideIdx => urnTrajectory ρ hρ ν
  let R : Finset ℕ := rootSideColors x b m
  let K : ℕ := R.card
  let eR : R ≃ Fin K := Finset.equivFin R
  let cK : Fin K → ℕ := fun j => (eR.symm j).1
  have hcK_inj : Function.Injective cK := by
    intro j j' h
    have h' : (eR.symm j).1 = (eR.symm j').1 := h
    have heq : eR.symm j = eR.symm j' := Subtype.ext h'
    exact eR.symm.injective heq
  let yK : Fin K → ℕ := fun j => urnColorCount x m (cK j)
  let sideMemK : ∀ j : Fin K, sideColor b (cK j) := by
    intro j
    exact rootSideColors_sideColor (eR.symm j).2
  let f : Fin K × List ℕ → SideIdx := fun p =>
    ⟨⟨cK p.1 :: p.2, by simp⟩,
      (isSide_cons_iff (b := b) (c := cK p.1) (w := p.2)).mpr (sideMemK p.1)⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨j, w⟩ ⟨j', w'⟩ h
    have h1 := congrArg (fun x => x.1.1) h
    simp only [f] at h1
    rcases List.cons.inj h1 with ⟨hcj, hw⟩
    have hjj : j = j' := hcK_inj hcj
    subst hjj
    subst hw
    rfl
  have hsum_eq : ∀ W : SideIdx → ℕ → UrnState × ℕ,
      sideBpTotalFromSideRows x b m W =
        ∑ j : Fin K,
          bpTotalSum (simBP (fun w : List ℕ => W (f (j, w))) (yK j)) := by
    intro W
    unfold sideBpTotalFromSideRows
    change ∑ c' ∈ R,
      bpTotalSum (simBP (fun w : List ℕ =>
        sideRowAt b W ⟨c' :: w, by simp⟩) (urnColorCount x m c')) = _
    rw [@Finset.sum_subtype ℕ ℤ _ (fun c' => c' ∈ R) (Finset.Subtype.fintype R)
      R (fun c' => Iff.rfl)
      (fun c' => bpTotalSum (simBP (fun w : List ℕ =>
        sideRowAt b W ⟨c' :: w, by simp⟩) (urnColorCount x m c')))]
    have hcomp := Equiv.sum_comp eR
      (fun j : Fin K => bpTotalSum (simBP (fun w : List ℕ => W (f (j, w))) (yK j)))
    rw [← hcomp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hy : yK (eR i) = urnColorCount x m (i : R).1 := by
      simp [yK, cK]
    rw [hy]
    have hrow : (fun w : List ℕ => sideRowAt b W ⟨(i : R).1 :: w, by simp⟩) =
        (fun w : List ℕ => W (f (eR i, w))) := by
      funext w
      have hside : isSide b (((⟨(i : R).1 :: w, by simp⟩ :
          {w : List ℕ // w ≠ []}).1)) :=
        (isSide_cons_iff (b := b) (c := (i : R).1) (w := w)).mpr
          (rootSideColors_sideColor (i : R).2)
      rw [sideRowAt_eq W hside]
      simp only [f, cK, Equiv.symm_apply_apply]
    rw [hrow]
  have hset_eq : {W : SideIdx → ℕ → UrnState × ℕ |
        sideBpTotalFromSideRows x b m W = a} =
      {W : SideIdx → ℕ → UrnState × ℕ |
        (∑ j : Fin K,
          bpTotalSum (simBP (fun w : List ℕ => W (f (j, w))) (yK j))) = a} := by
    ext W
    change sideBpTotalFromSideRows x b m W = a ↔
      (∑ j : Fin K,
        bpTotalSum (simBP (fun w : List ℕ => W (f (j, w))) (yK j))) = a
    rw [hsum_eq W]
  rw [hset_eq]
  let φ : ℕ → ℝ → ℝ := fun y θ =>
    ‖MeasureTheory.charFun
      ((bpTrajectory ρ hρ ν y).map (fun Z => (bpTotalSum Z : ℝ))) θ‖
  have hφ_nonneg : ∀ y θ, 0 ≤ φ y θ := fun y θ => norm_nonneg _
  have hφ_le1 : ∀ y θ, φ y θ ≤ 1 := fun y θ =>
    MeasureTheory.norm_charFun_le_one θ
  have hφ_continuous : ∀ y, Continuous (φ y) := by
    intro y
    unfold φ
    exact (MeasureTheory.continuous_charFun (μ :=
      (bpTrajectory ρ hρ ν y).map (fun Z => (bpTotalSum Z : ℝ)))).norm
  have hpoint : ∀ θ : ℝ,
      (∏ j : Fin K, φ (yK j) θ) ≤ ∏ j : Fin M, φ (urnColorCount x m (c j)) θ := by
    intro θ
    have hprodK : (∏ j : Fin K, φ (yK j) θ) =
        ∏ c' ∈ R, φ (urnColorCount x m c') θ := by
      symm
      rw [@Finset.prod_subtype ℕ ℝ _ (fun c' => c' ∈ R) (Finset.Subtype.fintype R)
        R (fun c' => Iff.rfl)
        (fun c' => φ (urnColorCount x m c') θ)]
      have hcomp := Equiv.prod_comp eR
        (fun j : Fin K => φ (urnColorCount x m (cK j)) θ)
      rw [← hcomp]
      simp only [cK, Equiv.symm_apply_apply]
    rw [hprodK]
    let I : Finset ℕ := Finset.univ.image c
    have hI_sub : I ⊆ R := by
      intro c' hc'
      rcases Finset.mem_image.mp hc' with ⟨j, _, rfl⟩
      exact hmem j
    have hsplit : (∏ c' ∈ R, φ (urnColorCount x m c') θ) =
        (∏ c' ∈ R \ I, φ (urnColorCount x m c') θ) *
          (∏ c' ∈ I, φ (urnColorCount x m c') θ) := by
      exact (Finset.prod_sdiff hI_sub
        (f := fun c' => φ (urnColorCount x m c') θ)).symm
    rw [hsplit]
    have hrest_le : (∏ c' ∈ R \ I, φ (urnColorCount x m c') θ) ≤ 1 := by
      refine prod_le_one_of_nonneg_le_one _ _ ?_ ?_
      · intro c' _; exact hφ_nonneg _ θ
      · intro c' _; exact hφ_le1 _ θ
    have hrest_nonneg : 0 ≤ ∏ c' ∈ R \ I, φ (urnColorCount x m c') θ :=
      Finset.prod_nonneg fun c' _ => hφ_nonneg _ θ
    have hI_prod : (∏ c' ∈ I, φ (urnColorCount x m c') θ) =
        ∏ j : Fin M, φ (urnColorCount x m (c j)) θ := by
      dsimp only [I]
      rw [Finset.prod_image (g := c) (f := fun c' => φ (urnColorCount x m c') θ)
        (fun j _ j' _ hjj => hc hjj)]
    rw [hI_prod]
    have hI_nonneg : 0 ≤ ∏ j : Fin M, φ (urnColorCount x m (c j)) θ :=
      Finset.prod_nonneg fun j _ => hφ_nonneg _ θ
    nlinarith
  have hint_le : (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          (∏ j : Fin K, φ (yK j) θ) ≤
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          (∏ j : Fin M, φ (urnColorCount x m (c j)) θ) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have cont_prod : ∀ (K' : ℕ) (g : Fin K' → ℕ),
        (∀ j, Continuous (φ (g j))) →
        Continuous fun θ : ℝ => ∏ j : Fin K', φ (g j) θ := by
      intro K' g hg
      have hmain : Continuous fun θ : ℝ => ∏ j ∈ (Finset.univ : Finset (Fin K')),
          φ (g j) θ := by
        classical
        induction (Finset.univ : Finset (Fin K')) using Finset.induction_on with
        | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))
        | insert a s ha ih =>
            have ha' : Continuous fun θ : ℝ => φ (g a) θ := hg a
            have hmul := ha'.mul ih
            convert hmul using 1
            ext θ
            simp [Finset.prod_insert ha]
      simpa using hmain
    have hKcont : Continuous fun θ : ℝ => ∏ j : Fin K, φ (yK j) θ :=
      cont_prod K yK fun j => hφ_continuous (yK j)
    have hMcont : Continuous fun θ : ℝ => ∏ j : Fin M, φ (urnColorCount x m (c j)) θ :=
      cont_prod M (fun j => urnColorCount x m (c j)) fun j => hφ_continuous _
    exact intervalIntegral.integral_mono_on (μ := volume)
      (by linarith [Real.pi_pos])
      (hKcont.intervalIntegrable (-Real.pi) Real.pi)
      (hMcont.intervalIntegrable (-Real.pi) Real.pi)
      (fun θ _ => hpoint θ)
  have hatom := indexed_sum_atom_le_integral (ι := SideIdx) ρ hρ ν f hf_inj yK a
  have hhatom : (Measure.infinitePi fun _ : SideIdx => urnTrajectory ρ hρ ν).real
      {W : SideIdx → ℕ → UrnState × ℕ |
        (∑ j : Fin K,
          bpTotalSum (simBP (fun w : List ℕ => W (f (j, w))) (yK j))) = a} ≤
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          (∏ j : Fin K, φ (yK j) θ) := by
    simpa [φ] using hatom
  exact hhatom.trans (hint_le.trans hB)


lemma sideBpTotalFromRoot_eq_sideRows (x : ℕ → UrnState × ℕ) (b : Bool) (m : ℕ)
    (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :
    sideBpTotalFromRoot x b m V =
      sideBpTotalFromSideRows x b m
        (fun p : {v : {w : List ℕ // w ≠ []} // isSide b v.1} => V p.1) := by
  classical
  unfold sideBpTotalFromRoot sideBpTotalFromSideRows
  refine Finset.sum_congr rfl fun c hc => ?_
  have hrow : nonrootShift c V =
      (fun w : List ℕ => sideRowAt b
        (fun p : {v : {w : List ℕ // w ≠ []} // isSide b v.1} => V p.1)
        ⟨c :: w, by simp⟩) := by
    funext w
    have hside : isSide b ((⟨c :: w, by simp⟩ : {w : List ℕ // w ≠ []}).1) :=
      (isSide_cons_iff (b := b) (c := c) (w := w)).mpr (rootSideColors_sideColor hc)
    unfold nonrootShift
    rw [sideRowAt_eq _ hside]
  rw [hrow]

@[expose] noncomputable def splitSideRest (b : Bool)
    (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :
    ({v : {w : List ℕ // w ≠ []} // isSide b v.1} → ℕ → UrnState × ℕ) ×
      ({v : {w : List ℕ // w ≠ []} // ¬ isSide b v.1} → ℕ → UrnState × ℕ) :=
  (fun p => V p.1, fun q => V q.1)

lemma measurable_splitSideRest (b : Bool) : Measurable (splitSideRest b) := by
  classical
  have h1 : Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      (splitSideRest b V).1 := by
    refine Measurable.of_eval fun p => ?_
    exact measurable_pi_apply p.1
  have h2 : Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      (splitSideRest b V).2 := by
    refine Measurable.of_eval fun q => ?_
    exact measurable_pi_apply q.1
  exact h1.prodMk h2

lemma infinitePi_split_sideRest {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (b : Bool) :
    let β := {w : List ℕ // w ≠ []}
    (Measure.infinitePi fun _ : β => urnTrajectory ρ hρ ν).map (splitSideRest b) =
      (Measure.infinitePi fun _ : {v : β // isSide b v.1} => urnTrajectory ρ hρ ν).prod
        (Measure.infinitePi fun _ : {v : β // ¬ isSide b v.1} => urnTrajectory ρ hρ ν) := by
  classical
  intro β
  have h := infinitePi_split (urnTrajectory ρ hρ ν) (fun v : β => isSide b v.1)
  unfold splitSideRest
  exact h

lemma measurable_sideBpTotalFromSideRows (x : ℕ → UrnState × ℕ) (b : Bool) (m : ℕ) :
    Measurable fun W : {v : {w : List ℕ // w ≠ []} // isSide b v.1} →
      ℕ → UrnState × ℕ => sideBpTotalFromSideRows x b m W := by
  classical
  unfold sideBpTotalFromSideRows
  refine Finset.measurable_sum _ fun c _ => ?_
  have hsim : Measurable fun W : {v : {w : List ℕ // w ≠ []} // isSide b v.1} →
      ℕ → UrnState × ℕ =>
      simBP (fun w : List ℕ => sideRowAt b W ⟨c :: w, by simp⟩)
        (urnColorCount x m c) := by
    refine (measurable_simBP (urnColorCount x m c)).comp ?_
    refine Measurable.of_eval fun w => ?_
    by_cases hside : isSide b ((⟨c :: w, by simp⟩ : {w : List ℕ // w ≠ []}).1)
    · have hfun : (fun W : {v : {w : List ℕ // w ≠ []} // isSide b v.1} →
          ℕ → UrnState × ℕ =>
          sideRowAt b W ⟨c :: w, by simp⟩) =
          fun W => W ⟨⟨c :: w, by simp⟩, hside⟩ := by
        funext W
        exact sideRowAt_eq W hside
      rw [hfun]
      exact measurable_pi_apply _
    · have hfun : (fun W : {v : {w : List ℕ // w ≠ []} // isSide b v.1} →
          ℕ → UrnState × ℕ =>
          sideRowAt b W ⟨c :: w, by simp⟩) =
          fun _ => (fun _ : ℕ => (initialUrn, 0)) := by
        funext W
        unfold sideRowAt
        rw [dite_eq_right hside]
      rw [hfun]
      exact measurable_const
  exact measurable_bpTotalSum.comp hsim


/-- Measurability in the side rows of one child's urn array. -/
lemma measurable_sideRowFamily (b : Bool) (c : ℕ) :
    Measurable fun W : {v : {w : List ℕ // w ≠ []} // isSide b v.1} →
      ℕ → UrnState × ℕ =>
      (fun w : List ℕ => sideRowAt b W ⟨c :: w, by simp⟩) := by
  classical
  refine Measurable.of_eval fun w => ?_
  by_cases hside : isSide b ((⟨c :: w, by simp⟩ : {w : List ℕ // w ≠ []}).1)
  · have hfun : (fun W : {v : {w : List ℕ // w ≠ []} // isSide b v.1} →
        ℕ → UrnState × ℕ =>
        sideRowAt b W ⟨c :: w, by simp⟩) =
        fun W => W ⟨⟨c :: w, by simp⟩, hside⟩ := by
      funext W
      exact sideRowAt_eq W hside
    rw [hfun]
    exact measurable_pi_apply _
  · have hfun : (fun W : {v : {w : List ℕ // w ≠ []} // isSide b v.1} →
        ℕ → UrnState × ℕ =>
        sideRowAt b W ⟨c :: w, by simp⟩) =
        fun _ => (fun _ : ℕ => (initialUrn, 0)) := by
      funext W
      unfold sideRowAt
      rw [dite_eq_right hside]
    rw [hfun]
    exact measurable_const

/-- Measurability of `simBP` when the starting type and the urn array depend
measurably on a parameter. -/
lemma measurable_simBP_var {α : Type*} [MeasurableSpace α]
    {U : α → List ℕ → ℕ → UrnState × ℕ} (hU : Measurable U)
    {t : α → ℕ} (ht : Measurable t) :
    Measurable fun a => simBP (U a) (t a) := by
  classical
  refine measurable_pi_iff.mpr fun d => ?_
  refine measurable_to_countable' fun L => ?_
  have hset : {a | (simBP (U a) (t a)) d = L} =
      ⋃ k : ℕ, ({a | t a = k} ∩ {a | (simBP (U a) k) d = L}) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro ha; exact ⟨t a, rfl, ha⟩
    · rintro ⟨k, hk, ha⟩; rw [hk]; exact ha
  change MeasurableSet {a | (simBP (U a) (t a)) d = L}
  rw [hset]
  refine MeasurableSet.iUnion fun k => ?_
  refine (ht (measurableSet_singleton k)).inter ?_
  exact (((measurable_pi_apply d).comp ((measurable_simBP k).comp hU))
    (measurableSet_singleton L))

set_option maxHeartbeats 1000000 in
/-- Joint measurability of the side local-time sum in the root row and side rows. -/
lemma measurable_sideBpTotalFromSideRows_joint (b : Bool) (m : ℕ) :
    Measurable fun p : (ℕ → UrnState × ℕ) ×
        ({v : {w : List ℕ // w ≠ []} // isSide b v.1} → ℕ → UrnState × ℕ) =>
      sideBpTotalFromSideRows p.1 b m p.2 := by
  classical
  let α := (ℕ → UrnState × ℕ) ×
    ({v : {w : List ℕ // w ≠ []} // isSide b v.1} → ℕ → UrnState × ℕ)
  let f : α → ℤ := fun p => sideBpTotalFromSideRows p.1 b m p.2
  have hUmeas : Measurable fun x : ℕ → UrnState × ℕ => urnColorsAtZeroTime x m :=
    measurable_urnColorsAtZeroTime'' m
  have hsum_fixed : ∀ k : ℕ,
      Measurable fun p : α =>
        ∑ c ∈ (Finset.Icc 1 k).filter (fun c => sideColor b c),
          bpTotalSum (simBP (fun w : List ℕ =>
            sideRowAt b p.2 ⟨c :: w, by simp⟩) (urnColorCount p.1 m c)) := by
    intro k
    refine Finset.measurable_sum _ fun c _ => ?_
    refine measurable_bpTotalSum.comp ?_
    have hU : Measurable fun p : α =>
        (fun w : List ℕ => sideRowAt b p.2 ⟨c :: w, by simp⟩) := by
      exact (measurable_sideRowFamily b c).comp measurable_snd
    have ht : Measurable fun p : α => urnColorCount p.1 m c :=
      (measurable_urnColorCount m c).comp measurable_fst
    exact measurable_simBP_var hU ht
  have hset_eq : ∀ z : ℤ, {p : α | f p = z} =
      ⋃ k : ℕ, ({p : α | urnColorsAtZeroTime p.1 m = k} ∩
        {p : α | (∑ c ∈ (Finset.Icc 1 k).filter (fun c => sideColor b c),
          bpTotalSum (simBP (fun w : List ℕ =>
            sideRowAt b p.2 ⟨c :: w, by simp⟩) (urnColorCount p.1 m c))) = z}) := by
    intro z
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hp
      refine ⟨urnColorsAtZeroTime p.1 m, rfl, ?_⟩
      rw [← hp]
      unfold f sideBpTotalFromSideRows rootSideColors
      rfl
    · rintro ⟨k, hk, hsum⟩
      have hf_eq : f p =
          ∑ c ∈ (Finset.Icc 1 k).filter (fun c => sideColor b c),
            bpTotalSum (simBP (fun w : List ℕ =>
              sideRowAt b p.2 ⟨c :: w, by simp⟩) (urnColorCount p.1 m c)) := by
        unfold f sideBpTotalFromSideRows rootSideColors
        rw [hk]
      exact hf_eq.trans hsum
  have hf_meas : Measurable f := by
    refine measurable_to_countable' fun z => ?_
    change MeasurableSet {p : α | f p = z}
    rw [hset_eq z]
    refine MeasurableSet.iUnion fun k => ?_
    refine ((hUmeas.comp measurable_fst) (measurableSet_singleton k)).inter ?_
    exact (hsum_fixed k) (measurableSet_singleton z)
  simpa [α, f] using hf_meas


abbrev NonrootIdx : Type := {w : List ℕ // w ≠ []}
abbrev SideIdx (b : Bool) : Type := {v : NonrootIdx // isSide b v.1}
abbrev RestIdx (b : Bool) : Type := {v : NonrootIdx // ¬ isSide b v.1}
abbrev RowSpace := ℕ → UrnState × ℕ
abbrev SideRowSpace (b : Bool) := SideIdx b → RowSpace
abbrev RestRowSpace (b : Bool) := RestIdx b → RowSpace

set_option maxHeartbeats 2000000 in
/-- Conditional atom bound: under a fixed root row and condition depending only on
the root and the non-side rows, the side sum can equal a fixed target only with
conditional probability bounded by `B`, uniformly on the good root event. -/
theorem measureReal_side_atom_inter_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (b : Bool) (m M : ℕ) {Y0 : ℕ} (a : ℤ) {B : ℝ} (hB_nonneg : 0 ≤ B)
    (RootGood : (ℕ → UrnState × ℕ) → Prop)
    (hGood : ∀ x, RootGood x → ∃ (c : Fin M → ℕ) (_hc : Function.Injective c),
      (∀ j : Fin M, c j ∈ rootSideColors x b m) ∧
      (∀ j : Fin M, 1 ≤ urnColorCount x m (c j) ∧
        urnColorCount x m (c j) ≤ Y0))
    (hUniform : ∀ y : Fin M → ℕ, (∀ j, 1 ≤ y j) → (∀ j, y j ≤ Y0) →
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∏ j : Fin M,
            ‖MeasureTheory.charFun
              ((bpTrajectory ρ hρ ν (y j)).map
                (fun Z => (bpTotalSum Z : ℝ))) θ‖ ≤ B)
    (Q : Set ((ℕ → UrnState × ℕ) × RestRowSpace b))
    (hQ_meas : MeasurableSet Q)
    (hQ_good : ∀ x R, (x, R) ∈ Q → RootGood x) :
    let μU := urnArrayMeasure ρ hρ ν
    let μroot := urnTrajectory ρ hρ ν
    let μRest : Measure (RestRowSpace b) :=
      Measure.infinitePi fun _ : RestIdx b => urnTrajectory ρ hρ ν
    μU.real {U : List ℕ → ℕ → UrnState × ℕ |
        ((U [], fun q : RestIdx b => U q.1.1) ∈ Q) ∧
        sideBpTotalFromSideRows (U []) b m
          (fun p : SideIdx b => U p.1.1) = a} ≤
      B * (μroot.prod μRest).real Q := by
  classical
  intro μU μroot μRest
  let β := NonrootIdx
  let SIdx := SideIdx b
  let RIdx := RestIdx b
  let μNr : Measure (β → RowSpace) :=
    Measure.infinitePi fun _ : β => urnTrajectory ρ hρ ν
  let μSide : Measure (SideRowSpace b) :=
    Measure.infinitePi fun _ : SIdx => urnTrajectory ρ hρ ν
  have hrootLaw : μU.map (fun U : List ℕ → ℕ → UrnState × ℕ =>
      (U [], fun v : β => U v.1)) = μroot.prod μNr := by
    simpa [μU, μroot, μNr, β] using urnArrayMeasure_map_split_root (ρ := ρ) hρ ν
  have hroot_meas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      (U [], fun v : β => U v.1) := by
    refine Measurable.prodMk (measurable_pi_apply ([] : List ℕ)) ?_
    refine Measurable.of_eval fun v => ?_
    exact measurable_pi_apply v.1
  have hsideRestLaw : μNr.map (splitSideRest b) = μSide.prod μRest := by
    simpa [μNr, μSide, μRest, β, SIdx, RIdx] using
      infinitePi_split_sideRest (ρ := ρ) hρ ν b
  have hsideRest_meas : Measurable (splitSideRest b) := measurable_splitSideRest b
  let restRows : (β → RowSpace) → RestRowSpace b :=
    fun V q => V q.1
  have hrest_meas : Measurable restRows := by
    refine Measurable.of_eval fun q => ?_
    exact measurable_pi_apply q.1
  let sideRows : (β → RowSpace) → SideRowSpace b :=
    fun V p => V p.1
  have hside_meas : Measurable sideRows := by
    refine Measurable.of_eval fun p => ?_
    exact measurable_pi_apply p.1
  let Sroot : Set ((ℕ → UrnState × ℕ) × (β → RowSpace)) :=
    {p | ((p.1, restRows p.2) ∈ Q) ∧
      sideBpTotalFromSideRows p.1 b m (sideRows p.2) = a}
  have hQ_pre_meas : MeasurableSet
      {p : (ℕ → UrnState × ℕ) × (β → RowSpace) |
        (p.1, restRows p.2) ∈ Q} :=
    hQ_meas.preimage (measurable_fst.prodMk (hrest_meas.comp measurable_snd))
  have hsum_joint : Measurable fun p : (ℕ → UrnState × ℕ) × (β → RowSpace) =>
      sideBpTotalFromSideRows p.1 b m (sideRows p.2) := by
    have hj := measurable_sideBpTotalFromSideRows_joint b m
    exact hj.comp (measurable_fst.prodMk (hside_meas.comp measurable_snd))
  have hSroot_meas : MeasurableSet Sroot :=
    hQ_pre_meas.inter (hsum_joint (measurableSet_singleton a))
  have hE_pre : (fun U : List ℕ → ℕ → UrnState × ℕ =>
        (U [], fun v : β => U v.1)) ⁻¹' Sroot =
      {U : List ℕ → ℕ → UrnState × ℕ |
        ((U [], fun q : RestIdx b => U q.1.1) ∈ Q) ∧
        sideBpTotalFromSideRows (U []) b m
          (fun p : SideIdx b => U p.1.1) = a} := by
    ext U
    rfl
  have hmeasure_root : μU.real {U : List ℕ → ℕ → UrnState × ℕ |
        ((U [], fun q : RestIdx b => U q.1.1) ∈ Q) ∧
        sideBpTotalFromSideRows (U []) b m
          (fun p : SideIdx b => U p.1.1) = a} =
      (μroot.prod μNr).real Sroot := by
    rw [measureReal_def, measureReal_def]
    congr 1
    rw [← hE_pre, ← Measure.map_apply hroot_meas hSroot_meas, hrootLaw]
  rw [hmeasure_root]
  have hprod_apply : (μroot.prod μNr) Sroot =
      ∫⁻ x : ℕ → UrnState × ℕ,
        μNr ((fun V => (x, V)) ⁻¹' Sroot) ∂μroot :=
    Measure.prod_apply hSroot_meas
  let Qsec : (ℕ → UrnState × ℕ) → Set (RestRowSpace b) :=
    fun x => {R | (x, R) ∈ Q}
  have hQsec_meas : ∀ x, MeasurableSet (Qsec x) := by
    intro x
    exact hQ_meas.preimage (measurable_const.prodMk measurable_id)
  let Tx : (ℕ → UrnState × ℕ) → Set (SideRowSpace b × RestRowSpace b) :=
    fun x => {p | (x, p.2) ∈ Q ∧ sideBpTotalFromSideRows x b m p.1 = a}
  have hTx_meas : ∀ x, MeasurableSet (Tx x) := by
    intro x
    have hQpart : MeasurableSet
        {p : SideRowSpace b × RestRowSpace b | (x, p.2) ∈ Q} :=
      hQ_meas.preimage (measurable_const.prodMk measurable_snd)
    have hSpart : MeasurableSet
        {p : SideRowSpace b × RestRowSpace b |
          sideBpTotalFromSideRows x b m p.1 = a} :=
      ((measurable_sideBpTotalFromSideRows x b m).comp measurable_fst)
        (measurableSet_singleton a)
    exact hQpart.inter hSpart
  have hfiber_pre : ∀ x : ℕ → UrnState × ℕ,
      (fun V : β → RowSpace => (x, V)) ⁻¹' Sroot =
        (splitSideRest b) ⁻¹' (Tx x) := by
    intro x
    ext V
    rfl
  have hQsec_meas : ∀ x, MeasurableSet (Qsec x) := by
    intro x
    have hmap : Measurable fun R : RestRowSpace b =>
        ((x, R) : (ℕ → UrnState × ℕ) × RestRowSpace b) :=
      measurable_const.prodMk measurable_id
    have h := hQ_meas.preimage hmap
    exact h
  have hfiber_bound : ∀ x : ℕ → UrnState × ℕ,
      μNr ((fun V => (x, V)) ⁻¹' Sroot) ≤
        ENNReal.ofReal B * μRest (Qsec x) := by
    intro x
    have hmeasure_split : μNr ((fun V => (x, V)) ⁻¹' Sroot) =
        (μSide.prod μRest) (Tx x) := by
      rw [hfiber_pre x, ← Measure.map_apply hsideRest_meas (hTx_meas x), hsideRestLaw]
    rw [hmeasure_split]
    have hprod_apply : (μSide.prod μRest) (Tx x) =
        ∫⁻ R : RestRowSpace b,
          μSide ((fun W => (W, R)) ⁻¹' Tx x) ∂μRest :=
      Measure.prod_apply_symm (hTx_meas x)
    rw [hprod_apply]
    have hpoint : ∀ R : RestRowSpace b,
        μSide ((fun W => (W, R)) ⁻¹' Tx x) ≤
          ENNReal.ofReal B * (Qsec x).indicator (fun _ => (1 : ℝ≥0∞)) R := by
      intro R
      by_cases hQR : (x, R) ∈ Q
      · have hxgood : RootGood x := hQ_good x R hQR
        obtain ⟨c, hc, hmem, hyb⟩ := hGood x hxgood
        let y : Fin M → ℕ := fun j => urnColorCount x m (c j)
        have hy1 : ∀ j, 1 ≤ y j := fun j => (hyb j).1
        have hyY : ∀ j, y j ≤ Y0 := fun j => (hyb j).2
        have hBprod : (1 / (2 * Real.pi)) *
            ∫ θ in (-Real.pi)..Real.pi,
              ∏ j : Fin M,
                ‖MeasureTheory.charFun
                  ((bpTrajectory ρ hρ ν (y j)).map
                    (fun Z => (bpTotalSum Z : ℝ))) θ‖ ≤ B :=
          hUniform y hy1 hyY
        have hatom := sideBpTotalFromSideRows_atom_le ρ hρ ν x b m c hc hmem a hBprod
        have hfiber_eq : (fun W : SideRowSpace b => (W, R)) ⁻¹' Tx x =
            {W : SideRowSpace b | sideBpTotalFromSideRows x b m W = a} := by
          ext W
          change ((x, R) ∈ Q ∧ sideBpTotalFromSideRows x b m W = a) ↔
            sideBpTotalFromSideRows x b m W = a
          constructor
          · rintro ⟨_, h⟩; exact h
          · intro h; exact ⟨hQR, h⟩
        have hset_meas : MeasurableSet {W : SideRowSpace b |
            sideBpTotalFromSideRows x b m W = a} :=
          (measurable_sideBpTotalFromSideRows x b m) (measurableSet_singleton a)
        have hneqtop : μSide {W : SideRowSpace b |
            sideBpTotalFromSideRows x b m W = a} ≠ ⊤ := measure_ne_top _ _
        have hQind : (Qsec x).indicator (fun _ => (1 : ℝ≥0∞)) R = 1 := by
          have hRmem : R ∈ Qsec x := hQR
          simpa using Set.indicator_of_mem hRmem (fun _ => (1 : ℝ≥0∞))
        rw [hQind, mul_one]
        calc μSide ((fun W => (W, R)) ⁻¹' Tx x)
            = μSide {W : SideRowSpace b | sideBpTotalFromSideRows x b m W = a} := by
              rw [hfiber_eq]
          _ = ENNReal.ofReal (μSide.real {W : SideRowSpace b |
                sideBpTotalFromSideRows x b m W = a}) := by
              rw [measureReal_def, ENNReal.ofReal_toReal hneqtop]
          _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hatom
      · have hempty : (fun W : SideRowSpace b => (W, R)) ⁻¹' Tx x = ∅ := by
          ext W
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          change ¬ ((x, R) ∈ Q ∧ sideBpTotalFromSideRows x b m W = a)
          intro h; exact hQR h.1
        rw [hempty]
        have hQind : (Qsec x).indicator (fun _ => (1 : ℝ≥0∞)) R = 0 := by
          have hRnot : R ∉ Qsec x := hQR
          simpa using Set.indicator_of_notMem hRnot (fun _ => (1 : ℝ≥0∞))
        rw [hQind, mul_zero]
        simp
    calc ∫⁻ R : RestRowSpace b,
          μSide ((fun W => (W, R)) ⁻¹' Tx x) ∂μRest
        ≤ ∫⁻ R : RestRowSpace b,
          ENNReal.ofReal B * (Qsec x).indicator (fun _ => (1 : ℝ≥0∞)) R ∂μRest :=
          lintegral_mono hpoint
      _ = ENNReal.ofReal B *
            ∫⁻ R : RestRowSpace b,
              (Qsec x).indicator (fun _ => (1 : ℝ≥0∞)) R ∂μRest :=
          lintegral_const_mul _ ((measurable_const :
            Measurable fun _ : RestRowSpace b => (1 : ℝ≥0∞)).indicator (hQsec_meas x))
      _ = ENNReal.ofReal B * μRest (Qsec x) := by
          congr 1
          exact lintegral_indicator_one (hQsec_meas x)
  have hQsec_integral : ∫⁻ x : ℕ → UrnState × ℕ, μRest (Qsec x) ∂μroot =
      (μroot.prod μRest) Q := by
    rw [Measure.prod_apply hQ_meas]
    congr 1
  have hENN_bound : μU {U : List ℕ → ℕ → UrnState × ℕ |
        ((U [], fun q : RestIdx b => U q.1.1) ∈ Q) ∧
        sideBpTotalFromSideRows (U []) b m
          (fun p : SideIdx b => U p.1.1) = a} ≤
      ENNReal.ofReal B * (μroot.prod μRest) Q := by
    calc μU {U : List ℕ → ℕ → UrnState × ℕ |
          ((U [], fun q : RestIdx b => U q.1.1) ∈ Q) ∧
          sideBpTotalFromSideRows (U []) b m
            (fun p : SideIdx b => U p.1.1) = a}
        = (μroot.prod μNr) Sroot := by
          rw [← hE_pre, ← Measure.map_apply hroot_meas hSroot_meas, hrootLaw]
      _ = ∫⁻ x : ℕ → UrnState × ℕ,
            μNr ((fun V => (x, V)) ⁻¹' Sroot) ∂μroot := hprod_apply
      _ ≤ ∫⁻ x : ℕ → UrnState × ℕ,
            ENNReal.ofReal B * μRest (Qsec x) ∂μroot :=
          lintegral_mono hfiber_bound
      _ = ENNReal.ofReal B *
            ∫⁻ x : ℕ → UrnState × ℕ, μRest (Qsec x) ∂μroot :=
          lintegral_const_mul _ (by
            change Measurable fun x : ℕ → UrnState × ℕ =>
              μRest {R : RestRowSpace b | (x, R) ∈ Q}
            exact measurable_measure_prodMk_left (ν := μRest) hQ_meas)
      _ = ENNReal.ofReal B * (μroot.prod μRest) Q := by
          rw [hQsec_integral]
  -- final conversion
  rw [← hmeasure_root]
  rw [measureReal_def, measureReal_def]
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hENN_bound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB_nonneg] at hto
  exact hto

end EJP.P25_EJP1460
