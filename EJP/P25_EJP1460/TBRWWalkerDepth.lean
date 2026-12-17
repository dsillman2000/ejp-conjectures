module

public import EJP.P25_EJP1460.TBRWSideSeen

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-!
# Fixed-time walker-depth bound (Step 5C, Question 1.5)

Assembly infrastructure for the Step 5C union bound: reconstruct the zero-side
array from `(root row, non-side rows)` and expose the candidate-time condition.
-/

/-- Reconstruct the `zeroSide` array from the root row and the non-side rows. -/
@[expose] noncomputable def reconstructZeroSide (b : Bool)
    (p : (ℕ → UrnState × ℕ) × RestRowSpace b) :
    List ℕ → ℕ → UrnState × ℕ := by
  classical
  intro w
  by_cases hside : isSide b w
  · exact constZeroUrn
  · by_cases hnil : w = []
    · subst hnil
      exact p.1
    · exact p.2 ⟨⟨w, by simp [hnil]⟩, hside⟩

lemma reconstructZeroSide_side {b : Bool}
    (p : (ℕ → UrnState × ℕ) × RestRowSpace b) {w : List ℕ} (h : isSide b w) :
    reconstructZeroSide b p w = constZeroUrn := by
  classical
  unfold reconstructZeroSide
  rw [dite_eq_left h]

lemma reconstructZeroSide_root {b : Bool}
    (p : (ℕ → UrnState × ℕ) × RestRowSpace b) :
    reconstructZeroSide b p [] = p.1 := by
  classical
  unfold reconstructZeroSide
  have hns : ¬ isSide b [] := not_isSide_nil b
  rw [dite_eq_right hns]
  simp

lemma reconstructZeroSide_rest {b : Bool}
    (p : (ℕ → UrnState × ℕ) × RestRowSpace b) {w : List ℕ}
    (hne : w ≠ []) (hns : ¬ isSide b w) :
    reconstructZeroSide b p w =
      p.2 ⟨⟨w, by simp [hne]⟩, hns⟩ := by
  classical
  unfold reconstructZeroSide
  rw [dite_eq_right hns]
  simp [hne]

lemma zeroSide_eq_reconstructZeroSide {U : List ℕ → ℕ → UrnState × ℕ} (b : Bool) :
    zeroSide b U =
      reconstructZeroSide b (U [], fun q : RestIdx b => U q.1.1) := by
  classical
  funext w
  by_cases hside : isSide b w
  · exact (zeroSide_of_isSide (U := U) hside).trans
      (reconstructZeroSide_side _ hside).symm
  · by_cases hnil : w = []
    · subst hnil
      rw [zeroSide_of_not_isSide (not_isSide_nil b)]
      exact (reconstructZeroSide_root (b := b) (p := (U [], fun q : RestIdx b => U q.1.1))).symm
    · rw [zeroSide_of_not_isSide hside]
      have h := reconstructZeroSide_rest
        (p := (U [], fun q : RestIdx b => U q.1.1)) hnil hside
      simpa using h.symm

lemma measurable_reconstructZeroSide (b : Bool) :
    Measurable (reconstructZeroSide b) := by
  classical
  refine Measurable.of_eval fun w => ?_
  refine Measurable.of_eval fun n => ?_
  by_cases hside : isSide b w
  · have hfun : (fun p : (ℕ → UrnState × ℕ) × RestRowSpace b =>
        reconstructZeroSide b p w n) =
        fun _ => (initialUrn, 0) := by
      funext p
      simp [reconstructZeroSide_side p hside, constZeroUrn]
    rw [hfun]
    exact measurable_const
  · by_cases hnil : w = []
    · subst hnil
      have hfun : (fun p : (ℕ → UrnState × ℕ) × RestRowSpace b =>
          reconstructZeroSide b p [] n) = fun p => p.1 n := by
        funext p
        simp [reconstructZeroSide_root]
      rw [hfun]
      exact (measurable_pi_apply n).comp measurable_fst
    · have hfun : (fun p : (ℕ → UrnState × ℕ) × RestRowSpace b =>
          reconstructZeroSide b p w n) =
          fun p => p.2 ⟨⟨w, by simp [hnil]⟩, hside⟩ n := by
        funext p
        simp [reconstructZeroSide_rest p hnil hside]
      rw [hfun]
      exact (measurable_pi_apply n).comp
        ((measurable_pi_apply (⟨⟨w, by simp [hnil]⟩, hside⟩ :
          RestIdx b)).comp measurable_snd)

/-! ## Measurability and the fixed-`n` root-good condition -/

lemma measurable_urnColors (m : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => (x m).1.colors :=
  (measurable_from_top (f := fun u : UrnState => u.colors)).comp
    (measurable_fst.comp (measurable_pi_apply m))

lemma measurable_urnDraw (m : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => (x m).2 :=
  measurable_snd.comp (measurable_pi_apply m)

lemma measurableSet_urnGood :
    MeasurableSet {x : ℕ → UrnState × ℕ | UrnGood x} := by
  classical
  have h0 : MeasurableSet
      {x : ℕ → UrnState × ℕ | x 0 = (initialUrn, 0)} :=
    (measurable_pi_apply (0 : ℕ)) (measurableSet_singleton _)
  have hstep : MeasurableSet
      {x : ℕ → UrnState × ℕ | ∀ m : ℕ,
        (x m).1.colors ≤ (x (m + 1)).1.colors ∧
          (x (m + 1)).2 < (x (m + 1)).1.colors} := by
    have hset : {x : ℕ → UrnState × ℕ | ∀ m : ℕ,
        (x m).1.colors ≤ (x (m + 1)).1.colors ∧
          (x (m + 1)).2 < (x (m + 1)).1.colors} =
        ⋂ m : ℕ, {x : ℕ → UrnState × ℕ |
          (x m).1.colors ≤ (x (m + 1)).1.colors ∧
            (x (m + 1)).2 < (x (m + 1)).1.colors} := by
      ext x; simp
    rw [hset]
    refine MeasurableSet.iInter fun m => ?_
    have hle : MeasurableSet {x : ℕ → UrnState × ℕ |
        (x m).1.colors ≤ (x (m + 1)).1.colors} :=
      measurableSet_le (measurable_urnColors m) (measurable_urnColors (m + 1))
    have hlt : MeasurableSet {x : ℕ → UrnState × ℕ |
        (x (m + 1)).2 < (x (m + 1)).1.colors} :=
      measurableSet_lt (measurable_urnDraw (m + 1)) (measurable_urnColors (m + 1))
    exact hle.inter hlt
  have hzero : MeasurableSet
      {x : ℕ → UrnState × ℕ | ∀ k : ℕ, 1 ≤ k → urnZeroTime x k ≠ ⊤} := by
    have hset : {x : ℕ → UrnState × ℕ | ∀ k : ℕ, 1 ≤ k → urnZeroTime x k ≠ ⊤} =
        ⋂ k : ℕ, {x : ℕ → UrnState × ℕ | 1 ≤ k → urnZeroTime x k ≠ ⊤} := by
      ext x; simp
    rw [hset]
    refine MeasurableSet.iInter fun k => ?_
    by_cases hk : 1 ≤ k
    · have heq : {x : ℕ → UrnState × ℕ | 1 ≤ k → urnZeroTime x k ≠ ⊤} =
          {x : ℕ → UrnState × ℕ | urnZeroTime x k = ⊤}ᶜ := by
        ext x
        simp [hk]
      rw [heq]
      exact (measurableSet_urnZeroTime_eq_top'' k).compl
    · have heq : {x : ℕ → UrnState × ℕ | 1 ≤ k → urnZeroTime x k ≠ ⊤} = Set.univ := by
        ext x; simp [hk]
      rw [heq]
      exact MeasurableSet.univ
  have hset : {x : ℕ → UrnState × ℕ | UrnGood x} =
      {x : ℕ → UrnState × ℕ | x 0 = (initialUrn, 0)} ∩
        {x : ℕ → UrnState × ℕ | ∀ m : ℕ,
          (x m).1.colors ≤ (x (m + 1)).1.colors ∧
            (x (m + 1)).2 < (x (m + 1)).1.colors} ∩
        {x : ℕ → UrnState × ℕ | ∀ k : ℕ, 1 ≤ k → urnZeroTime x k ≠ ⊤} := by
    ext x; simp [UrnGood, and_assoc]
  rw [hset]
  exact (h0.inter hstep).inter hzero

/-- Root-good event for the Step 5C union bound: root validity plus the uniform
side-seen lower bound on `[m_min, R2]`. -/
@[expose] def depthRootGood (b : Bool) (m_min R2 : ℕ) (c0 : ℝ)
    (x : ℕ → UrnState × ℕ) : Prop :=
  UrnGood x ∧
    ∀ m ∈ Finset.Icc m_min R2,
      c0 * (m : ℝ) ≤ ((urnSeenSide b x m).card : ℝ)

lemma measurableSet_depthRootGood (b : Bool) (m_min R2 : ℕ) (c0 : ℝ) :
    MeasurableSet {x : ℕ → UrnState × ℕ | depthRootGood b m_min R2 c0 x} := by
  classical
  have hseen : ∃ S : Finset ℕ, S = Finset.Icc m_min R2 := ⟨_, rfl⟩
  let S := Finset.Icc m_min R2
  have hcond : MeasurableSet {x : ℕ → UrnState × ℕ |
      ∀ m ∈ S, c0 * (m : ℝ) ≤ ((urnSeenSide b x m).card : ℝ)} := by
    have hset : {x : ℕ → UrnState × ℕ |
        ∀ m ∈ S, c0 * (m : ℝ) ≤ ((urnSeenSide b x m).card : ℝ)} =
        ⋂ m : S, {x : ℕ → UrnState × ℕ |
          c0 * (((m : ℕ) : ℝ)) ≤ ((urnSeenSide b x m.1).card : ℝ)} := by
      ext x; simp
    rw [hset]
    refine MeasurableSet.iInter fun m : S => ?_
    have hcard : Measurable fun x : ℕ → UrnState × ℕ =>
        ((urnSeenSide b x m.1).card : ℝ) :=
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        (measurable_urnSeenSide_card b m.1)
    exact measurableSet_le measurable_const hcard
  have hset : {x : ℕ → UrnState × ℕ | depthRootGood b m_min R2 c0 x} =
      {x | UrnGood x} ∩ {x | ∀ m ∈ S,
        c0 * (m : ℝ) ≤ ((urnSeenSide b x m).card : ℝ)} := by
    ext x; simp [depthRootGood, S]
  rw [hset]
  exact measurableSet_urnGood.inter hcond


lemma zeroSide_reconstructZeroSide (b : Bool)
    (p : (ℕ → UrnState × ℕ) × RestRowSpace b) :
    zeroSide b (reconstructZeroSide b p) = reconstructZeroSide b p := by
  classical
  funext w
  by_cases hside : isSide b w
  · rw [zeroSide_of_isSide hside, reconstructZeroSide_side p hside]
  · rw [zeroSide_of_not_isSide hside]

lemma sideBpTotal_eq_sideRows (U : List ℕ → ℕ → UrnState × ℕ)
    (b : Bool) (m : ℕ) :
    sideBpTotal U b m =
      sideBpTotalFromSideRows (U []) b m
        (fun p : SideIdx b => U p.1.1) := by
  classical
  let x : ℕ → UrnState × ℕ := U []
  let V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ := fun w => U w.1
  have hU : joinRoot x V = U := by
    funext w
    by_cases hw : w = []
    · subst hw; simp [joinRoot, x]
    · simp [joinRoot, V, hw]
  calc sideBpTotal U b m
      = sideBpTotal (joinRoot x V) b m := by rw [hU]
    _ = sideBpTotalFromRoot x b m V := sideBpTotal_eq_fromRoot x V b m
    _ = sideBpTotalFromSideRows x b m
          (fun p : {v : {w : List ℕ // w ≠ []} // isSide b v.1} => V p.1) :=
        sideBpTotalFromRoot_eq_sideRows x b m V
    _ = sideBpTotalFromSideRows (U []) b m
          (fun p : SideIdx b => U p.1.1) := rfl

lemma measurable_candTimes_mem (b : Bool) (n k H m_min t : ℕ) :
    MeasurableSet {Z : List ℕ → ℕ → UrnState × ℕ |
      t ∈ candTimes b Z n k H m_min} := by
  classical
  have hset : {Z : List ℕ → ℕ → UrnState × ℕ |
      t ∈ candTimes b Z n k H m_min} =
      {Z | t ≤ n} ∩
      {Z | rootLoopCount (simTBRW (zeroSide b Z)) t < k} ∩
      {Z | walkerDepth (simTBRW (zeroSide b Z) t) < H} ∩
      {Z | ¬ isSide b ((simTrace (zeroSide b Z) t).addr
        (simTrace (zeroSide b Z) t).tbrw.2.2.val)} ∩
      {Z | m_min ≤ rootVisitCount (zeroSide b Z) t} := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_candTimes]
    tauto
  rw [hset]
  have hZmeas : Measurable fun Z : List ℕ → ℕ → UrnState × ℕ => zeroSide b Z := by
    have h : (fun Z : List ℕ → ℕ → UrnState × ℕ => zeroSide b Z) =
        fun Z => reconstructZeroSide b (Z [], fun q : RestIdx b => Z q.1.1) := by
      funext Z; exact zeroSide_eq_reconstructZeroSide (U := Z) b
    rw [h]
    exact (measurable_reconstructZeroSide b).comp
      (Measurable.prodMk (measurable_pi_apply ([] : List ℕ)) (by
        refine Measurable.of_eval fun q => ?_
        exact measurable_pi_apply q.1.1))
  have h1 : MeasurableSet {Z : List ℕ → ℕ → UrnState × ℕ | t ≤ n} :=
    measurableSet_le measurable_const measurable_const
  have h2 : MeasurableSet {Z : List ℕ → ℕ → UrnState × ℕ |
      rootLoopCount (simTBRW (zeroSide b Z)) t < k} := by
    have hm : Measurable fun Z : List ℕ → ℕ → UrnState × ℕ =>
        rootLoopCount (simTBRW (zeroSide b Z)) t :=
      ((measurable_rootLoopCount t).comp measurable_simTBRW).comp hZmeas
    exact measurableSet_lt hm measurable_const
  have h3 : MeasurableSet {Z : List ℕ → ℕ → UrnState × ℕ |
      walkerDepth (simTBRW (zeroSide b Z) t) < H} := by
    have hwd : Measurable fun s : TBRWState => walkerDepth s :=
      measurable_from_top (f := fun s : TBRWState => walkerDepth s)
    have hm : Measurable fun Z : List ℕ → ℕ → UrnState × ℕ =>
        walkerDepth (simTBRW (zeroSide b Z) t) :=
      (hwd.comp ((measurable_pi_apply t).comp measurable_simTBRW)).comp hZmeas
    exact measurableSet_lt hm measurable_const
  have h4 : MeasurableSet {Z : List ℕ → ℕ → UrnState × ℕ |
      ¬ isSide b ((simTrace (zeroSide b Z) t).addr
        (simTrace (zeroSide b Z) t).tbrw.2.2.val)} := by
    have hpre := measurableSet_simTrace_pred t
      (p := fun st : SimState => ¬ isSide b (st.addr st.tbrw.2.2.val))
    exact hpre.preimage hZmeas
  have h5 : MeasurableSet {Z : List ℕ → ℕ → UrnState × ℕ |
      m_min ≤ rootVisitCount (zeroSide b Z) t} := by
    have hpre := measurableSet_simTrace_pred t
      (p := fun st : SimState => m_min ≤ st.visits [])
    exact hpre.preimage hZmeas
  exact (((h1.inter h2).inter h3).inter h4).inter h5

lemma measurableSet_rootVisitCount_eq (b : Bool) (t m : ℕ) :
    MeasurableSet {Z : List ℕ → ℕ → UrnState × ℕ |
      rootVisitCount (zeroSide b Z) t = m} := by
  have hpre := measurableSet_simTrace_pred t
    (p := fun st : SimState => st.visits [] = m)
  have hZmeas : Measurable fun Z : List ℕ → ℕ → UrnState × ℕ => zeroSide b Z := by
    have h : (fun Z : List ℕ → ℕ → UrnState × ℕ => zeroSide b Z) =
        fun Z => reconstructZeroSide b (Z [], fun q : RestIdx b => Z q.1.1) := by
      funext Z; exact zeroSide_eq_reconstructZeroSide (U := Z) b
    rw [h]
    exact (measurable_reconstructZeroSide b).comp
      (Measurable.prodMk (measurable_pi_apply ([] : List ℕ)) (by
        refine Measurable.of_eval fun q => ?_
        exact measurable_pi_apply q.1.1))
  exact hpre.preimage hZmeas

/-- Candidate compressed times without the internal `zeroSide` application,
so the same `Finset` can be evaluated on a `zeroSide` array. -/
@[expose] noncomputable def candTimesZ (b : Bool)
    (Z : List ℕ → ℕ → UrnState × ℕ) (n k H m_min : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter fun t =>
    rootLoopCount (simTBRW Z) t < k ∧
    walkerDepth (simTBRW Z t) < H ∧
    ¬ isSide b ((simTrace Z t).addr (simTrace Z t).tbrw.2.2.val) ∧
    m_min ≤ rootVisitCount Z t

lemma mem_candTimesZ {b : Bool} {Z : List ℕ → ℕ → UrnState × ℕ} {n k H m_min t : ℕ} :
    t ∈ candTimesZ b Z n k H m_min ↔
      t ≤ n ∧
      rootLoopCount (simTBRW Z) t < k ∧
      walkerDepth (simTBRW Z t) < H ∧
      ¬ isSide b ((simTrace Z t).addr (simTrace Z t).tbrw.2.2.val) ∧
      m_min ≤ rootVisitCount Z t := by
  classical
  unfold candTimesZ
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨ht, h1, h2, h3, h4⟩
    exact ⟨by omega, h1, h2, h3, h4⟩
  · rintro ⟨ht, h1, h2, h3, h4⟩
    exact ⟨by omega, h1, h2, h3, h4⟩

lemma candTimes_eq_candTimesZ (b : Bool) (U : List ℕ → ℕ → UrnState × ℕ)
    (n k H m_min : ℕ) :
    candTimes b U n k H m_min =
      candTimesZ b (zeroSide b U) n k H m_min := by
  classical
  unfold candTimes candTimesZ
  rfl

lemma measurable_candTimesZ_mem (b : Bool) (n k H m_min t : ℕ) :
    MeasurableSet {Z : List ℕ → ℕ → UrnState × ℕ |
      t ∈ candTimesZ b Z n k H m_min} := by
  classical
  have hset : {Z : List ℕ → ℕ → UrnState × ℕ |
      t ∈ candTimesZ b Z n k H m_min} =
      {Z | t ≤ n} ∩
      {Z | rootLoopCount (simTBRW Z) t < k} ∩
      {Z | walkerDepth (simTBRW Z t) < H} ∩
      {Z | ¬ isSide b ((simTrace Z t).addr (simTrace Z t).tbrw.2.2.val)} ∩
      {Z | m_min ≤ rootVisitCount Z t} := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_candTimesZ]
    tauto
  rw [hset]
  have h1 : MeasurableSet {Z : List ℕ → ℕ → UrnState × ℕ | t ≤ n} :=
    measurableSet_le measurable_const measurable_const
  have h2 : MeasurableSet {Z : List ℕ → ℕ → UrnState × ℕ |
      rootLoopCount (simTBRW Z) t < k} := by
    have hm : Measurable fun Z : List ℕ → ℕ → UrnState × ℕ =>
        rootLoopCount (simTBRW Z) t :=
      (measurable_rootLoopCount t).comp measurable_simTBRW
    exact measurableSet_lt hm measurable_const
  have h3 : MeasurableSet {Z : List ℕ → ℕ → UrnState × ℕ |
      walkerDepth (simTBRW Z t) < H} := by
    have hwd : Measurable fun s : TBRWState => walkerDepth s :=
      measurable_from_top (f := fun s : TBRWState => walkerDepth s)
    have hm : Measurable fun Z : List ℕ → ℕ → UrnState × ℕ =>
        walkerDepth (simTBRW Z t) :=
      hwd.comp ((measurable_pi_apply t).comp measurable_simTBRW)
    exact measurableSet_lt hm measurable_const
  have h4 : MeasurableSet {Z : List ℕ → ℕ → UrnState × ℕ |
      ¬ isSide b ((simTrace Z t).addr (simTrace Z t).tbrw.2.2.val)} :=
    measurableSet_simTrace_pred t
      (p := fun st : SimState => ¬ isSide b (st.addr st.tbrw.2.2.val))
  have h5 : MeasurableSet {Z : List ℕ → ℕ → UrnState × ℕ |
      m_min ≤ rootVisitCount Z t} :=
    measurableSet_simTrace_pred t (p := fun st : SimState => m_min ≤ st.visits [])
  exact (((h1.inter h2).inter h3).inter h4).inter h5

@[expose] noncomputable def depthQ (b : Bool) (n k H m_min R2 : ℕ) (c0 : ℝ)
    (t m : ℕ) : Set ((ℕ → UrnState × ℕ) × RestRowSpace b) := by
  classical
  exact {p | let Z := reconstructZeroSide b p
    p.1 ∈ {x | depthRootGood b m_min R2 c0 x} ∧
    t ∈ candTimesZ b Z n k H m_min ∧
    rootVisitCount Z t = m ∧
    n = t + 2 * ((n - t) / 2)}

lemma measurableSet_depthQ (b : Bool) (n k H m_min R2 : ℕ) (c0 : ℝ)
    (t m : ℕ) :
    MeasurableSet (depthQ b n k H m_min R2 c0 t m) := by
  classical
  have hZmeas : Measurable fun p : (ℕ → UrnState × ℕ) × RestRowSpace b =>
      reconstructZeroSide b p := measurable_reconstructZeroSide b
  have h1 : MeasurableSet {p : (ℕ → UrnState × ℕ) × RestRowSpace b |
      p.1 ∈ {x : ℕ → UrnState × ℕ | depthRootGood b m_min R2 c0 x}} :=
    measurable_fst (measurableSet_depthRootGood b m_min R2 c0)
  have h2 : MeasurableSet {p : (ℕ → UrnState × ℕ) × RestRowSpace b |
      t ∈ candTimesZ b (reconstructZeroSide b p) n k H m_min} :=
    (measurable_candTimesZ_mem b n k H m_min t).preimage hZmeas
  have h3 : MeasurableSet {p : (ℕ → UrnState × ℕ) × RestRowSpace b |
      rootVisitCount (reconstructZeroSide b p) t = m} := by
    have hZside : (fun p : (ℕ → UrnState × ℕ) × RestRowSpace b =>
        zeroSide b (reconstructZeroSide b p)) =
        fun p => reconstructZeroSide b p := by
      funext p; exact zeroSide_reconstructZeroSide b p
    have hset : {p : (ℕ → UrnState × ℕ) × RestRowSpace b |
        rootVisitCount (reconstructZeroSide b p) t = m} =
        {p | rootVisitCount (zeroSide b (reconstructZeroSide b p)) t = m} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      rw [show zeroSide b (reconstructZeroSide b p) = reconstructZeroSide b p from congrFun hZside p]
    rw [hset]
    exact (measurableSet_rootVisitCount_eq b t m).preimage hZmeas
  have h4 : MeasurableSet {p : (ℕ → UrnState × ℕ) × RestRowSpace b |
      n = t + 2 * ((n - t) / 2)} := by
    by_cases hpar : n = t + 2 * ((n - t) / 2)
    · have hu : {p : (ℕ → UrnState × ℕ) × RestRowSpace b |
          n = t + 2 * ((n - t) / 2)} = Set.univ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact hpar
      rw [hu]; exact MeasurableSet.univ
    · have hu : {p : (ℕ → UrnState × ℕ) × RestRowSpace b |
          n = t + 2 * ((n - t) / 2)} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact hpar
      rw [hu]; exact MeasurableSet.empty
  have hset : depthQ b n k H m_min R2 c0 t m =
      {p | p.1 ∈ {x : ℕ → UrnState × ℕ | depthRootGood b m_min R2 c0 x}} ∩
      {p | t ∈ candTimesZ b (reconstructZeroSide b p) n k H m_min} ∩
      {p | rootVisitCount (reconstructZeroSide b p) t = m} ∩
      {p | n = t + 2 * ((n - t) / 2)} := by
    ext p
    change (depthRootGood b m_min R2 c0 p.1 ∧
      t ∈ candTimesZ b (reconstructZeroSide b p) n k H m_min ∧
      rootVisitCount (reconstructZeroSide b p) t = m ∧
      n = t + 2 * ((n - t) / 2)) ↔
      (((depthRootGood b m_min R2 c0 p.1 ∧
        t ∈ candTimesZ b (reconstructZeroSide b p) n k H m_min) ∧
        rootVisitCount (reconstructZeroSide b p) t = m) ∧
        n = t + 2 * ((n - t) / 2))
    tauto
  rw [hset]
  exact ((h1.inter h2).inter h3).inter h4

lemma depthQ_disjoint_fixed_t (b : Bool) (n k H m_min R2 : ℕ) (c0 : ℝ)
    (t : ℕ) {m m' : ℕ} (hne : m ≠ m') :
    Disjoint (depthQ b n k H m_min R2 c0 t m)
      (depthQ b n k H m_min R2 c0 t m') := by
  classical
  rw [Set.disjoint_left]
  intro p hp hp'
  simp only [depthQ, Set.mem_ofPred_eq] at hp hp'
  exact hne (hp.2.2.1.symm.trans hp'.2.2.1)

@[expose] noncomputable def depthRootCandSet (b : Bool) (n k H m_min R2 : ℕ) (c0 : ℝ)
    (t : ℕ) : Set ((ℕ → UrnState × ℕ) × RestRowSpace b) := by
  classical
  exact {p | p.1 ∈ {x : ℕ → UrnState × ℕ | depthRootGood b m_min R2 c0 x} ∧
    t ∈ candTimesZ b (reconstructZeroSide b p) n k H m_min}

lemma measurableSet_depthRootCandSet (b : Bool) (n k H m_min R2 : ℕ) (c0 : ℝ)
    (t : ℕ) :
    MeasurableSet (depthRootCandSet b n k H m_min R2 c0 t) := by
  classical
  have hZmeas : Measurable fun p : (ℕ → UrnState × ℕ) × RestRowSpace b =>
      reconstructZeroSide b p := measurable_reconstructZeroSide b
  have h1 : MeasurableSet {p : (ℕ → UrnState × ℕ) × RestRowSpace b |
      p.1 ∈ {x : ℕ → UrnState × ℕ | depthRootGood b m_min R2 c0 x}} :=
    measurable_fst (measurableSet_depthRootGood b m_min R2 c0)
  have h2 : MeasurableSet {p : (ℕ → UrnState × ℕ) × RestRowSpace b |
      t ∈ candTimesZ b (reconstructZeroSide b p) n k H m_min} :=
    (measurable_candTimesZ_mem b n k H m_min t).preimage hZmeas
  have hset : depthRootCandSet b n k H m_min R2 c0 t =
      {p | p.1 ∈ {x : ℕ → UrnState × ℕ | depthRootGood b m_min R2 c0 x}} ∩
      {p | t ∈ candTimesZ b (reconstructZeroSide b p) n k H m_min} := by
    ext p; simp [depthRootCandSet]
  rw [hset]
  exact h1.inter h2

lemma depthQ_subset_depthRootCandSet (b : Bool) (n k H m_min R2 : ℕ) (c0 : ℝ)
    (t m : ℕ) :
    depthQ b n k H m_min R2 c0 t m ⊆
      depthRootCandSet b n k H m_min R2 c0 t := by
  classical
  intro p hp
  simp only [depthQ, depthRootCandSet, Set.mem_ofPred_eq] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

lemma exists_boundedSideChildren_of_rootGood {x : ℕ → UrnState × ℕ}
    (b : Bool) (m_min R2 Y0 M : ℕ) {c0 : ℝ}
    (hc0 : 0 < c0) (hc0le : c0 ≤ 1)
    (hY0 : 2 ≤ c0 * ((Y0 : ℝ) + 1))
    (hM : (M : ℝ) ≤ c0 / 2 * (m_min : ℝ))
    {m : ℕ} (hm : m ∈ Finset.Icc m_min R2)
    (hx : depthRootGood b m_min R2 c0 x) :
    ∃ (c : Fin M → ℕ) (_hc : Function.Injective c),
      (∀ j, c j ∈ rootSideColors x b m) ∧
      (∀ j, 1 ≤ urnColorCount x m (c j) ∧ urnColorCount x m (c j) ≤ Y0) := by
  classical
  have hxgood : UrnGood x := hx.1
  have hseen : c0 * (m : ℝ) ≤ ((urnSeenSide b x m).card : ℝ) := hx.2 m hm
  have hcard := card_boundedSideChildren_ge hxgood b m Y0 hc0 hc0le hY0 hseen
  have hm_ge : (m_min : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hM_le_real : (M : ℝ) ≤ ((boundedSideChildren x b m Y0).card : ℝ) := by
    calc (M : ℝ) ≤ c0 / 2 * (m_min : ℝ) := hM
      _ ≤ c0 / 2 * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hm_ge (by linarith)
      _ ≤ ((boundedSideChildren x b m Y0).card : ℝ) := hcard
  have hM_le : M ≤ (boundedSideChildren x b m Y0).card := by
    exact_mod_cast hM_le_real
  obtain ⟨c, hc_inj, hc_prop⟩ :=
    exists_injective_boundedSideChildren b m Y0 M hM_le
  refine ⟨c, hc_inj, fun j => (hc_prop j).1, fun j => ?_⟩
  exact ⟨(hc_prop j).2.1, (hc_prop j).2.2⟩

@[expose] noncomputable def depthSideEvent (b : Bool) (n k H m_min R2 : ℕ) (c0 : ℝ)
    (t m : ℕ) : Set (List ℕ → ℕ → UrnState × ℕ) := by
  classical
  exact {U | ((U [], fun q : RestIdx b => U q.1.1) ∈
      depthQ b n k H m_min R2 c0 t m) ∧
    sideBpTotalFromSideRows (U []) b m
      (fun p : SideIdx b => U p.1.1) = (((n - t) / 2 : ℕ) : ℤ)}

lemma depthSideEvent_measure_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (b : Bool) (n k H m_min R2 Y0 M : ℕ) (c0 : ℝ)
    (hc0 : 0 < c0) (hc0le : c0 ≤ 1)
    (hY0 : 2 ≤ c0 * ((Y0 : ℝ) + 1))
    (hM : (M : ℝ) ≤ c0 / 2 * (m_min : ℝ))
    {Breal : ℝ} (hB_nonneg : 0 ≤ Breal)
    (hUniform : ∀ y : Fin M → ℕ, (∀ j, 1 ≤ y j) → (∀ j, y j ≤ Y0) →
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∏ j : Fin M,
            ‖MeasureTheory.charFun
              ((bpTrajectory ρ hρ ν (y j)).map
                (fun Z => (bpTotalSum Z : ℝ))) θ‖ ≤ Breal)
    (t m : ℕ) (hm : m ∈ Finset.Icc m_min R2) :
    let μU := urnArrayMeasure ρ hρ ν
    let μroot := urnTrajectory ρ hρ ν
    let μRest : Measure (RestRowSpace b) :=
      Measure.infinitePi fun _ : RestIdx b => urnTrajectory ρ hρ ν
    μU.real (depthSideEvent b n k H m_min R2 c0 t m) ≤
      Breal * (μroot.prod μRest).real
        (depthQ b n k H m_min R2 c0 t m) := by
  classical
  intro μU μroot μRest
  have hGood : ∀ x, depthRootGood b m_min R2 c0 x →
      ∃ (c : Fin M → ℕ) (_hc : Function.Injective c),
        (∀ j, c j ∈ rootSideColors x b m) ∧
        (∀ j, 1 ≤ urnColorCount x m (c j) ∧
          urnColorCount x m (c j) ≤ Y0) := by
    intro x hx
    exact exists_boundedSideChildren_of_rootGood b m_min R2 Y0 M hc0 hc0le hY0 hM hm hx
  have hQgood : ∀ x R, (x, R) ∈ depthQ b n k H m_min R2 c0 t m →
      depthRootGood b m_min R2 c0 x := by
    intro x R hp
    exact hp.1
  have h := measureReal_side_atom_inter_le ρ hρ ν b m M
    (((n - t) / 2 : ℕ) : ℤ) hB_nonneg
    (depthRootGood b m_min R2 c0)
    hGood hUniform
    (depthQ b n k H m_min R2 c0 t m)
    (measurableSet_depthQ b n k H m_min R2 c0 t m)
    hQgood
  simpa [depthSideEvent, μU, μroot, μRest] using h

lemma sum_depthQ_real_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (b : Bool) (n k H m_min R2 : ℕ) (c0 : ℝ) (t : ℕ) :
    let μroot := urnTrajectory ρ hρ ν
    let μRest : Measure (RestRowSpace b) :=
      Measure.infinitePi fun _ : RestIdx b => urnTrajectory ρ hρ ν
    let μprod := μroot.prod μRest
    ∑ m ∈ Finset.Icc m_min R2, μprod.real (depthQ b n k H m_min R2 c0 t m) ≤
      μprod.real (depthRootCandSet b n k H m_min R2 c0 t) := by
  classical
  intro μroot μRest μprod
  let s := Finset.Icc m_min R2
  let f : {m // m ∈ s} → Set ((ℕ → UrnState × ℕ) × RestRowSpace b) :=
    fun i => depthQ b n k H m_min R2 c0 t i.1
  have hdisj : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    have hval : i.1 ≠ j.1 := by
      intro hval
      exact hij (Subtype.ext hval)
    exact depthQ_disjoint_fixed_t b n k H m_min R2 c0 t hval
  have hmeas : ∀ i, MeasurableSet (f i) := fun i =>
    measurableSet_depthQ b n k H m_min R2 c0 t i.1
  have hunion := measureReal_iUnion_fintype (μ := μprod) hdisj hmeas
  have hsum_eq : (∑ m ∈ s, μprod.real (depthQ b n k H m_min R2 c0 t m)) =
      ∑ i : {m // m ∈ s}, μprod.real (f i) := by
    rw [← Finset.sum_attach s (fun m => μprod.real (depthQ b n k H m_min R2 c0 t m))]
    rfl
  rw [hsum_eq]
  have hsub : (⋃ i : {m // m ∈ s}, f i) ⊆ depthRootCandSet b n k H m_min R2 c0 t := by
    intro p hp
    rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
    exact depthQ_subset_depthRootCandSet b n k H m_min R2 c0 t i.1 hi
  calc ∑ i : {m // m ∈ s}, μprod.real (f i)
      = μprod.real (⋃ i : {m // m ∈ s}, f i) := hunion.symm
    _ ≤ μprod.real (depthRootCandSet b n k H m_min R2 c0 t) :=
        measureReal_mono hsub

theorem depth_side_union_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (b : Bool) (n k H m_min R2 Y0 : ℕ) (c0 : ℝ) (M : ℕ)
    (hc0 : 0 < c0) (hc0le : c0 ≤ 1)
    (hY0 : 2 ≤ c0 * ((Y0 : ℝ) + 1))
    (hM : (M : ℝ) ≤ c0 / 2 * (m_min : ℝ))
    {Breal : ℝ} (hB_nonneg : 0 ≤ Breal)
    (hUniform : ∀ y : Fin M → ℕ, (∀ j, 1 ≤ y j) → (∀ j, y j ≤ Y0) →
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∏ j : Fin M,
            ‖MeasureTheory.charFun
              ((bpTrajectory ρ hρ ν (y j)).map
                (fun Z => (bpTotalSum Z : ℝ))) θ‖ ≤ Breal) :
    let μU := urnArrayMeasure ρ hρ ν
    let μroot := urnTrajectory ρ hρ ν
    let μRest : Measure (RestRowSpace b) :=
      Measure.infinitePi fun _ : RestIdx b => urnTrajectory ρ hρ ν
    let μprod := μroot.prod μRest
    μU.real (⋃ t ∈ Finset.range (n + 1),
        ⋃ m ∈ Finset.Icc m_min R2, depthSideEvent b n k H m_min R2 c0 t m) ≤
      Breal * ∑ t ∈ Finset.range (n + 1),
        μprod.real (depthRootCandSet b n k H m_min R2 c0 t) := by
  classical
  intro μU μroot μRest μprod
  let s := Finset.Icc m_min R2
  let T := Finset.range (n + 1)
  have hE_le : ∀ t m, m ∈ s →
      μU.real (depthSideEvent b n k H m_min R2 c0 t m) ≤
        Breal * μprod.real (depthQ b n k H m_min R2 c0 t m) := by
    intro t m hm
    have h := depthSideEvent_measure_le ρ hρ ν b n k H m_min R2 Y0 M c0
      hc0 hc0le hY0 hM hB_nonneg hUniform t m hm
    simpa [μU, μroot, μRest, μprod] using h
  calc μU.real (⋃ t ∈ T, ⋃ m ∈ s, depthSideEvent b n k H m_min R2 c0 t m)
      ≤ ∑ t ∈ T, μU.real (⋃ m ∈ s, depthSideEvent b n k H m_min R2 c0 t m) :=
        measureReal_biUnion_finset_le T (fun t => ⋃ m ∈ s,
          depthSideEvent b n k H m_min R2 c0 t m)
    _ ≤ ∑ t ∈ T, ∑ m ∈ s, μU.real (depthSideEvent b n k H m_min R2 c0 t m) := by
        refine Finset.sum_le_sum fun t _ => ?_
        exact measureReal_biUnion_finset_le s (fun m =>
          depthSideEvent b n k H m_min R2 c0 t m)
    _ ≤ ∑ t ∈ T, ∑ m ∈ s, Breal * μprod.real (depthQ b n k H m_min R2 c0 t m) := by
        refine Finset.sum_le_sum fun t _ => ?_
        refine Finset.sum_le_sum fun m hm => ?_
        exact hE_le t m hm
    _ = ∑ t ∈ T, Breal * ∑ m ∈ s, μprod.real (depthQ b n k H m_min R2 c0 t m) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ t ∈ T, Breal * μprod.real (depthRootCandSet b n k H m_min R2 c0 t) := by
        refine Finset.sum_le_sum fun t _ => ?_
        exact mul_le_mul_of_nonneg_left
          (sum_depthQ_real_le ρ hρ ν b n k H m_min R2 c0 t) hB_nonneg
    _ = Breal * ∑ t ∈ T, μprod.real (depthRootCandSet b n k H m_min R2 c0 t) := by
        rw [Finset.mul_sum]

lemma urnArrayMeasure_map_root_rest (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (b : Bool) :
    let μU := urnArrayMeasure ρ hρ ν
    let μroot := urnTrajectory ρ hρ ν
    let μRest : Measure (RestRowSpace b) :=
      Measure.infinitePi fun _ : RestIdx b => urnTrajectory ρ hρ ν
    μU.map (fun U : List ℕ → ℕ → UrnState × ℕ =>
        (U [], fun q : RestIdx b => U q.1.1)) = μroot.prod μRest := by
  classical
  intro μU μroot μRest
  let β := NonrootIdx
  let μNr : Measure (β → RowSpace) :=
    Measure.infinitePi fun _ : β => urnTrajectory ρ hρ ν
  let μSide : Measure (SideRowSpace b) :=
    Measure.infinitePi fun _ : SideIdx b => urnTrajectory ρ hρ ν
  have hrootLaw : μU.map (fun U : List ℕ → ℕ → UrnState × ℕ =>
      (U [], fun v : β => U v.1)) = μroot.prod μNr := by
    simpa [μU, μroot, μNr, β] using urnArrayMeasure_map_split_root (ρ := ρ) hρ ν
  have hsideRestLaw : μNr.map (splitSideRest b) = μSide.prod μRest := by
    simpa [μNr, μSide, μRest, β] using infinitePi_split_sideRest (ρ := ρ) hρ ν b
  let g : (β → RowSpace) → RestRowSpace b := fun V q => V q.1
  have hg : Measurable g := by
    refine Measurable.of_eval fun q => ?_
    exact measurable_pi_apply q.1
  have hrest_var : μNr.map g = μRest := by
    have hcomp : g = Prod.snd ∘ splitSideRest b := by
      funext V q
      rfl
    rw [hcomp, ← Measure.map_map measurable_snd (measurable_splitSideRest b),
      hsideRestLaw]
    have huniv : μSide Set.univ = 1 := by
      simp [μSide]
    rw [Measure.map_snd_prod, huniv, one_smul]
  have hprod_map : μroot.prod (μNr.map g) =
      (μroot.prod μNr).map (fun p => (p.1, g p.2)) := by
    have hfun : Prod.map id g = (fun p : (ℕ → UrnState × ℕ) × (β → RowSpace) =>
        (p.1, g p.2)) := by
      funext p; rfl
    have h := Measure.map_prod_map μroot μNr measurable_id hg
    simpa [hfun] using h
  have hfroot : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      (U [], fun v : β => U v.1) := by
    refine Measurable.prodMk (measurable_pi_apply ([] : List ℕ)) ?_
    refine Measurable.of_eval fun v => ?_
    exact measurable_pi_apply v.1
  have hsplit_map : μU.map (fun U : List ℕ → ℕ → UrnState × ℕ =>
      (U [], fun q : RestIdx b => U q.1.1)) =
      (μroot.prod μNr).map (fun p => (p.1, g p.2)) := by
    have hcomp : (fun U : List ℕ → ℕ → UrnState × ℕ =>
        (U [], fun q : RestIdx b => U q.1.1)) =
        (fun p : (ℕ → UrnState × ℕ) × (β → RowSpace) => (p.1, g p.2)) ∘
          (fun U : List ℕ → ℕ → UrnState × ℕ =>
            (U [], fun v : β => U v.1)) := by
      funext U; rfl
    have hlam : Measurable fun p : (ℕ → UrnState × ℕ) × (β → RowSpace) =>
        (p.1, g p.2) := measurable_fst.prodMk (hg.comp measurable_snd)
    rw [hcomp, ← Measure.map_map hlam hfroot, hrootLaw]
  rw [hsplit_map, ← hprod_map, hrest_var]

lemma zeroSide_idem (b : Bool) (U : List ℕ → ℕ → UrnState × ℕ) :
    zeroSide b (zeroSide b U) = zeroSide b U := by
  classical
  funext w
  by_cases h : isSide b w
  · rw [zeroSide_of_isSide h, zeroSide_of_isSide h]
  · rw [zeroSide_of_not_isSide h, zeroSide_of_not_isSide h]

lemma sideBpTotal_eq_div_of_two_mul {n t : ℕ} {a : ℤ}
    (ht : t ≤ n) (h2 : 2 * a = (n : ℤ) - (t : ℤ)) (ha : 0 ≤ a) :
    a = (((n - t) / 2 : ℕ) : ℤ) ∧ n = t + 2 * ((n - t) / 2) := by
  have hd : ((n - t : ℕ) : ℤ) = (n : ℤ) - (t : ℤ) := by omega
  have h2' : 2 * a = ((n - t : ℕ) : ℤ) := by rw [h2, hd]
  have htoNat : a.toNat = (n - t) / 2 := by
    have hcast : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha
    have h2nat : 2 * a.toNat = n - t := by
      have : ((2 * a.toNat : ℕ) : ℤ) = ((n - t : ℕ) : ℤ) := by
        push_cast
        rw [hcast]
        exact h2'
      exact_mod_cast this
    omega
  have ha_eq : a = (((n - t) / 2 : ℕ) : ℤ) := by
    have hcast : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha
    rw [← hcast, htoNat]
  refine ⟨ha_eq, ?_⟩
  have h2nat : 2 * a.toNat = n - t := by
    have hcast : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha
    have : ((2 * a.toNat : ℕ) : ℤ) = ((n - t : ℕ) : ℤ) := by
      push_cast
      rw [hcast]
      exact h2'
    exact_mod_cast this
  rw [htoNat] at h2nat
  omega

lemma mem_depthSideEvent_union_of_good
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U)
    (b : Bool) {n k H m_min R2 : ℕ} {c0 : ℝ}
    (hclosed : ¬ isSide b ((simTrace U n).addr (simTrace U n).tbrw.2.2.val))
    (hrootLoop : rootLoopCount (simTBRW U) n < k)
    (hdepth : walkerDepth (simTBRW U n) < H)
    (hm_min : m_min ≤ rootVisitCount U n)
    (hm_R2 : rootVisitCount U n ≤ R2)
    (hgood : depthRootGood b m_min R2 c0 (U [])) :
    U ∈ ⋃ t ∈ Finset.range (n + 1),
        ⋃ m ∈ Finset.Icc m_min R2, depthSideEvent b n k H m_min R2 c0 t m := by
  classical
  let t := zTime U b n
  let m := rootVisitCount U n
  have ht_le : t ≤ n := zTime_le_n hU b n hclosed
  have hm_mem : m ∈ Finset.Icc m_min R2 :=
    Finset.mem_Icc.mpr ⟨hm_min, hm_R2⟩
  have hev := event_mem_candTimes hU b hclosed hrootLoop hdepth hm_min
  have hcand : t ∈ candTimes b U n k H m_min := hev.1
  have htime := hev.2
  have hroot_m : rootVisitCount (zeroSide b U) t = m :=
    rootVisitCount_zeroSide_correspond hU b hclosed
  have htime_m : 2 * sideBpTotal U b m = (n : ℤ) - (t : ℤ) := by
    dsimp [m, t]
    rw [rootVisitCount_zeroSide_correspond hU b hclosed] at htime
    exact htime
  have ha_nonneg : 0 ≤ sideBpTotal U b m := sideBpTotal_nonneg U b m
  have hdiv := sideBpTotal_eq_div_of_two_mul ht_le htime_m ha_nonneg
  have hZ : zeroSide b U =
      reconstructZeroSide b (U [], fun q : RestIdx b => U q.1.1) :=
    zeroSide_eq_reconstructZeroSide (U := U) b
  have hQ : ((U [], fun q : RestIdx b => U q.1.1) ∈
      depthQ b n k H m_min R2 c0 t m) := by
    change depthRootGood b m_min R2 c0 (U []) ∧
      t ∈ candTimesZ b (reconstructZeroSide b (U [], fun q : RestIdx b => U q.1.1))
        n k H m_min ∧
      rootVisitCount (reconstructZeroSide b (U [], fun q : RestIdx b => U q.1.1)) t = m ∧
      n = t + 2 * ((n - t) / 2)
    refine ⟨hgood, ?_, ?_, hdiv.2⟩
    · rw [← hZ]
      rw [← candTimes_eq_candTimesZ]
      exact hcand
    · rw [← hZ]
      exact hroot_m
  have hside : sideBpTotalFromSideRows (U []) b m
      (fun p : SideIdx b => U p.1.1) = (((n - t) / 2 : ℕ) : ℤ) := by
    rw [← sideBpTotal_eq_sideRows U b m]
    exact hdiv.1
  have hmem : U ∈ depthSideEvent b n k H m_min R2 c0 t m := ⟨hQ, hside⟩
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨t, Finset.mem_range.mpr (by omega), m, hm_mem, hmem⟩

end EJP.P25_EJP1460
