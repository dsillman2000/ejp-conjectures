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

/-- Root-good event for the Step 5C union bound: root validity, an extra root
predicate (used for the Step 3B good-root event), and the uniform side-seen lower
bound on `[m_min, R2]`. -/
@[expose] def depthRootGood (b : Bool) (m_min R2 : ℕ) (c0 : ℝ)
    (Extra : (ℕ → UrnState × ℕ) → Prop) (x : ℕ → UrnState × ℕ) : Prop :=
  UrnGood x ∧ Extra x ∧
    ∀ m ∈ Finset.Icc m_min R2,
      c0 * (m : ℝ) ≤ ((urnSeenSide b x m).card : ℝ)

lemma measurableSet_depthRootGood (b : Bool) (m_min R2 : ℕ) (c0 : ℝ)
    (Extra : (ℕ → UrnState × ℕ) → Prop)
    (hExtra : MeasurableSet {x : ℕ → UrnState × ℕ | Extra x}) :
    MeasurableSet {x : ℕ → UrnState × ℕ | depthRootGood b m_min R2 c0 Extra x} := by
  classical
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
  have hset : {x : ℕ → UrnState × ℕ | depthRootGood b m_min R2 c0 Extra x} =
      {x | UrnGood x} ∩ {x | Extra x} ∩ {x | ∀ m ∈ S,
        c0 * (m : ℝ) ≤ ((urnSeenSide b x m).card : ℝ)} := by
    ext x; simp [depthRootGood, S, and_assoc]
  rw [hset]
  exact (measurableSet_urnGood.inter hExtra).inter hcond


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

/-- Candidate compressed times with a measurable root-dependent stopping
threshold `kFun`, evaluated on a `zeroSide` array. -/
@[expose] noncomputable def candTimesZ (b : Bool)
    (Z : List ℕ → ℕ → UrnState × ℕ) (n : ℕ)
    (kFun : (ℕ → UrnState × ℕ) → ℕ) (H m_min : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter fun t =>
    rootLoopCount (simTBRW Z) t < kFun (Z []) ∧
    walkerDepth (simTBRW Z t) < H ∧
    ¬ isSide b ((simTrace Z t).addr (simTrace Z t).tbrw.2.2.val) ∧
    m_min ≤ rootVisitCount Z t

lemma mem_candTimesZ {b : Bool} {Z : List ℕ → ℕ → UrnState × ℕ} {n H m_min t : ℕ}
    {kFun : (ℕ → UrnState × ℕ) → ℕ} :
    t ∈ candTimesZ b Z n kFun H m_min ↔
      t ≤ n ∧
      rootLoopCount (simTBRW Z) t < kFun (Z []) ∧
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
    (n : ℕ) (kFun : (ℕ → UrnState × ℕ) → ℕ) (H m_min : ℕ) :
    candTimes b U n (kFun (U [])) H m_min =
      candTimesZ b (zeroSide b U) n kFun H m_min := by
  classical
  unfold candTimes candTimesZ
  rw [zeroSide_root]

lemma measurable_candTimesZ_mem (b : Bool) (n : ℕ)
    (kFun : (ℕ → UrnState × ℕ) → ℕ) (hkFun : Measurable kFun)
    (H m_min t : ℕ) :
    MeasurableSet {Z : List ℕ → ℕ → UrnState × ℕ |
      t ∈ candTimesZ b Z n kFun H m_min} := by
  classical
  have hset : {Z : List ℕ → ℕ → UrnState × ℕ |
      t ∈ candTimesZ b Z n kFun H m_min} =
      {Z | t ≤ n} ∩
      {Z | rootLoopCount (simTBRW Z) t < kFun (Z [])} ∩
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
      rootLoopCount (simTBRW Z) t < kFun (Z [])} := by
    have hm : Measurable fun Z : List ℕ → ℕ → UrnState × ℕ =>
        rootLoopCount (simTBRW Z) t :=
      (measurable_rootLoopCount t).comp measurable_simTBRW
    have hkfZ : Measurable fun Z : List ℕ → ℕ → UrnState × ℕ => kFun (Z []) :=
      hkFun.comp (measurable_pi_apply ([] : List ℕ))
    exact measurableSet_lt hm hkfZ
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

@[expose] noncomputable def depthQ (b : Bool) (n : ℕ)
    (kFun : (ℕ → UrnState × ℕ) → ℕ) (H m_min R2 : ℕ) (c0 : ℝ)
    (Extra : (ℕ → UrnState × ℕ) → Prop) (t m : ℕ) :
    Set ((ℕ → UrnState × ℕ) × RestRowSpace b) := by
  classical
  exact {p | let Z := reconstructZeroSide b p
    p.1 ∈ {x | depthRootGood b m_min R2 c0 Extra x} ∧
    t ∈ candTimesZ b Z n kFun H m_min ∧
    rootVisitCount Z t = m ∧
    n = t + 2 * ((n - t) / 2)}

lemma measurableSet_depthQ (b : Bool) (n : ℕ)
    (kFun : (ℕ → UrnState × ℕ) → ℕ) (hkFun : Measurable kFun)
    (H m_min R2 : ℕ) (c0 : ℝ)
    (Extra : (ℕ → UrnState × ℕ) → Prop)
    (hExtra : MeasurableSet {x : ℕ → UrnState × ℕ | Extra x}) (t m : ℕ) :
    MeasurableSet (depthQ b n kFun H m_min R2 c0 Extra t m) := by
  classical
  have hZmeas : Measurable fun p : (ℕ → UrnState × ℕ) × RestRowSpace b =>
      reconstructZeroSide b p := measurable_reconstructZeroSide b
  have h1 : MeasurableSet {p : (ℕ → UrnState × ℕ) × RestRowSpace b |
      p.1 ∈ {x : ℕ → UrnState × ℕ | depthRootGood b m_min R2 c0 Extra x}} :=
    measurable_fst (measurableSet_depthRootGood b m_min R2 c0 Extra hExtra)
  have h2 : MeasurableSet {p : (ℕ → UrnState × ℕ) × RestRowSpace b |
      t ∈ candTimesZ b (reconstructZeroSide b p) n kFun H m_min} :=
    (measurable_candTimesZ_mem b n kFun hkFun H m_min t).preimage hZmeas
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
  have hset : depthQ b n kFun H m_min R2 c0 Extra t m =
      {p | p.1 ∈ {x : ℕ → UrnState × ℕ | depthRootGood b m_min R2 c0 Extra x}} ∩
      {p | t ∈ candTimesZ b (reconstructZeroSide b p) n kFun H m_min} ∩
      {p | rootVisitCount (reconstructZeroSide b p) t = m} ∩
      {p | n = t + 2 * ((n - t) / 2)} := by
    ext p
    change (depthRootGood b m_min R2 c0 Extra p.1 ∧
      t ∈ candTimesZ b (reconstructZeroSide b p) n kFun H m_min ∧
      rootVisitCount (reconstructZeroSide b p) t = m ∧
      n = t + 2 * ((n - t) / 2)) ↔
      (((depthRootGood b m_min R2 c0 Extra p.1 ∧
        t ∈ candTimesZ b (reconstructZeroSide b p) n kFun H m_min) ∧
        rootVisitCount (reconstructZeroSide b p) t = m) ∧
        n = t + 2 * ((n - t) / 2))
    tauto
  rw [hset]
  exact ((h1.inter h2).inter h3).inter h4

lemma depthQ_disjoint_fixed_t (b : Bool) (n : ℕ)
    (kFun : (ℕ → UrnState × ℕ) → ℕ) (H m_min R2 : ℕ) (c0 : ℝ)
    (Extra : (ℕ → UrnState × ℕ) → Prop) (t : ℕ) {m m' : ℕ} (hne : m ≠ m') :
    Disjoint (depthQ b n kFun H m_min R2 c0 Extra t m)
      (depthQ b n kFun H m_min R2 c0 Extra t m') := by
  classical
  rw [Set.disjoint_left]
  intro p hp hp'
  simp only [depthQ, Set.mem_ofPred_eq] at hp hp'
  exact hne (hp.2.2.1.symm.trans hp'.2.2.1)

@[expose] noncomputable def depthRootCandSet (b : Bool) (n : ℕ)
    (kFun : (ℕ → UrnState × ℕ) → ℕ) (H m_min R2 : ℕ) (c0 : ℝ)
    (Extra : (ℕ → UrnState × ℕ) → Prop) (t : ℕ) :
    Set ((ℕ → UrnState × ℕ) × RestRowSpace b) := by
  classical
  exact {p | p.1 ∈ {x : ℕ → UrnState × ℕ | depthRootGood b m_min R2 c0 Extra x} ∧
    t ∈ candTimesZ b (reconstructZeroSide b p) n kFun H m_min}

lemma measurableSet_depthRootCandSet (b : Bool) (n : ℕ)
    (kFun : (ℕ → UrnState × ℕ) → ℕ) (hkFun : Measurable kFun)
    (H m_min R2 : ℕ) (c0 : ℝ)
    (Extra : (ℕ → UrnState × ℕ) → Prop)
    (hExtra : MeasurableSet {x : ℕ → UrnState × ℕ | Extra x}) (t : ℕ) :
    MeasurableSet (depthRootCandSet b n kFun H m_min R2 c0 Extra t) := by
  classical
  have hZmeas : Measurable fun p : (ℕ → UrnState × ℕ) × RestRowSpace b =>
      reconstructZeroSide b p := measurable_reconstructZeroSide b
  have h1 : MeasurableSet {p : (ℕ → UrnState × ℕ) × RestRowSpace b |
      p.1 ∈ {x : ℕ → UrnState × ℕ | depthRootGood b m_min R2 c0 Extra x}} :=
    measurable_fst (measurableSet_depthRootGood b m_min R2 c0 Extra hExtra)
  have h2 : MeasurableSet {p : (ℕ → UrnState × ℕ) × RestRowSpace b |
      t ∈ candTimesZ b (reconstructZeroSide b p) n kFun H m_min} :=
    (measurable_candTimesZ_mem b n kFun hkFun H m_min t).preimage hZmeas
  have hset : depthRootCandSet b n kFun H m_min R2 c0 Extra t =
      {p | p.1 ∈ {x : ℕ → UrnState × ℕ | depthRootGood b m_min R2 c0 Extra x}} ∩
      {p | t ∈ candTimesZ b (reconstructZeroSide b p) n kFun H m_min} := by
    ext p; simp [depthRootCandSet]
  rw [hset]
  exact h1.inter h2

lemma depthQ_subset_depthRootCandSet (b : Bool) (n : ℕ)
    (kFun : (ℕ → UrnState × ℕ) → ℕ) (H m_min R2 : ℕ) (c0 : ℝ)
    (Extra : (ℕ → UrnState × ℕ) → Prop) (t m : ℕ) :
    depthQ b n kFun H m_min R2 c0 Extra t m ⊆
      depthRootCandSet b n kFun H m_min R2 c0 Extra t := by
  classical
  intro p hp
  simp only [depthQ, depthRootCandSet, Set.mem_ofPred_eq] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

lemma exists_boundedSideChildren_of_rootGood {x : ℕ → UrnState × ℕ}
    (b : Bool) (m_min R2 Y0 M : ℕ) {c0 : ℝ}
    (Extra : (ℕ → UrnState × ℕ) → Prop)
    (hc0 : 0 < c0) (hc0le : c0 ≤ 1)
    (hY0 : 2 ≤ c0 * ((Y0 : ℝ) + 1))
    (hM : (M : ℝ) ≤ c0 / 2 * (m_min : ℝ))
    {m : ℕ} (hm : m ∈ Finset.Icc m_min R2)
    (hx : depthRootGood b m_min R2 c0 Extra x) :
    ∃ (c : Fin M → ℕ) (_hc : Function.Injective c),
      (∀ j, c j ∈ rootSideColors x b m) ∧
      (∀ j, 1 ≤ urnColorCount x m (c j) ∧ urnColorCount x m (c j) ≤ Y0) := by
  classical
  have hxgood : UrnGood x := hx.1
  have hseen : c0 * (m : ℝ) ≤ ((urnSeenSide b x m).card : ℝ) := hx.2.2 m hm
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

@[expose] noncomputable def depthSideEvent (b : Bool) (n : ℕ)
    (kFun : (ℕ → UrnState × ℕ) → ℕ) (H m_min R2 : ℕ) (c0 : ℝ)
    (Extra : (ℕ → UrnState × ℕ) → Prop) (t m : ℕ) :
    Set (List ℕ → ℕ → UrnState × ℕ) := by
  classical
  exact {U | ((U [], fun q : RestIdx b => U q.1.1) ∈
      depthQ b n kFun H m_min R2 c0 Extra t m) ∧
    sideBpTotalFromSideRows (U []) b m
      (fun p : SideIdx b => U p.1.1) = (((n - t) / 2 : ℕ) : ℤ)}

lemma depthSideEvent_measure_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (b : Bool) (n : ℕ) (kFun : (ℕ → UrnState × ℕ) → ℕ)
    (hkFun : Measurable kFun) (H m_min R2 Y0 M : ℕ) (c0 : ℝ)
    (Extra : (ℕ → UrnState × ℕ) → Prop)
    (hExtra : MeasurableSet {x : ℕ → UrnState × ℕ | Extra x})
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
    μU.real (depthSideEvent b n kFun H m_min R2 c0 Extra t m) ≤
      Breal * (μroot.prod μRest).real
        (depthQ b n kFun H m_min R2 c0 Extra t m) := by
  classical
  intro μU μroot μRest
  have hGood : ∀ x, depthRootGood b m_min R2 c0 Extra x →
      ∃ (c : Fin M → ℕ) (_hc : Function.Injective c),
        (∀ j, c j ∈ rootSideColors x b m) ∧
        (∀ j, 1 ≤ urnColorCount x m (c j) ∧
          urnColorCount x m (c j) ≤ Y0) := by
    intro x hx
    exact exists_boundedSideChildren_of_rootGood b m_min R2 Y0 M Extra hc0 hc0le hY0 hM hm hx
  have hQgood : ∀ x R, (x, R) ∈ depthQ b n kFun H m_min R2 c0 Extra t m →
      depthRootGood b m_min R2 c0 Extra x := by
    intro x R hp
    exact hp.1
  have h := measureReal_side_atom_inter_le ρ hρ ν b m M
    (((n - t) / 2 : ℕ) : ℤ) hB_nonneg
    (fun x => depthRootGood b m_min R2 c0 Extra x)
    hGood hUniform
    (depthQ b n kFun H m_min R2 c0 Extra t m)
    (measurableSet_depthQ b n kFun hkFun H m_min R2 c0 Extra hExtra t m)
    hQgood
  simpa [depthSideEvent, μU, μroot, μRest] using h

lemma sum_depthQ_real_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (b : Bool) (n : ℕ) (kFun : (ℕ → UrnState × ℕ) → ℕ)
    (hkFun : Measurable kFun) (H m_min R2 : ℕ) (c0 : ℝ)
    (Extra : (ℕ → UrnState × ℕ) → Prop)
    (hExtra : MeasurableSet {x : ℕ → UrnState × ℕ | Extra x}) (t : ℕ) :
    let μroot := urnTrajectory ρ hρ ν
    let μRest : Measure (RestRowSpace b) :=
      Measure.infinitePi fun _ : RestIdx b => urnTrajectory ρ hρ ν
    let μprod := μroot.prod μRest
    ∑ m ∈ Finset.Icc m_min R2, μprod.real (depthQ b n kFun H m_min R2 c0 Extra t m) ≤
      μprod.real (depthRootCandSet b n kFun H m_min R2 c0 Extra t) := by
  classical
  intro μroot μRest μprod
  let s := Finset.Icc m_min R2
  let f : {m // m ∈ s} → Set ((ℕ → UrnState × ℕ) × RestRowSpace b) :=
    fun i => depthQ b n kFun H m_min R2 c0 Extra t i.1
  have hdisj : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    have hval : i.1 ≠ j.1 := by
      intro hval
      exact hij (Subtype.ext hval)
    exact depthQ_disjoint_fixed_t b n kFun H m_min R2 c0 Extra t hval
  have hmeas : ∀ i, MeasurableSet (f i) := fun i =>
    measurableSet_depthQ b n kFun hkFun H m_min R2 c0 Extra hExtra t i.1
  have hunion := measureReal_iUnion_fintype (μ := μprod) hdisj hmeas
  have hsum_eq : (∑ m ∈ s, μprod.real (depthQ b n kFun H m_min R2 c0 Extra t m)) =
      ∑ i : {m // m ∈ s}, μprod.real (f i) := by
    rw [← Finset.sum_attach s (fun m => μprod.real (depthQ b n kFun H m_min R2 c0 Extra t m))]
    rfl
  rw [hsum_eq]
  have hsub : (⋃ i : {m // m ∈ s}, f i) ⊆ depthRootCandSet b n kFun H m_min R2 c0 Extra t := by
    intro p hp
    rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
    exact depthQ_subset_depthRootCandSet b n kFun H m_min R2 c0 Extra t i.1 hi
  calc ∑ i : {m // m ∈ s}, μprod.real (f i)
      = μprod.real (⋃ i : {m // m ∈ s}, f i) := hunion.symm
    _ ≤ μprod.real (depthRootCandSet b n kFun H m_min R2 c0 Extra t) :=
        measureReal_mono hsub

theorem depth_side_union_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (b : Bool) (n : ℕ) (kFun : (ℕ → UrnState × ℕ) → ℕ)
    (hkFun : Measurable kFun) (H m_min R2 Y0 : ℕ) (c0 : ℝ)
    (Extra : (ℕ → UrnState × ℕ) → Prop)
    (hExtra : MeasurableSet {x : ℕ → UrnState × ℕ | Extra x}) (M : ℕ)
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
        ⋃ m ∈ Finset.Icc m_min R2, depthSideEvent b n kFun H m_min R2 c0 Extra t m) ≤
      Breal * ∑ t ∈ Finset.range (n + 1),
        μprod.real (depthRootCandSet b n kFun H m_min R2 c0 Extra t) := by
  classical
  intro μU μroot μRest μprod
  let s := Finset.Icc m_min R2
  let T := Finset.range (n + 1)
  have hE_le : ∀ t m, m ∈ s →
      μU.real (depthSideEvent b n kFun H m_min R2 c0 Extra t m) ≤
        Breal * μprod.real (depthQ b n kFun H m_min R2 c0 Extra t m) := by
    intro t m hm
    have h := depthSideEvent_measure_le ρ hρ ν b n kFun hkFun H m_min R2 Y0 M c0
      Extra hExtra hc0 hc0le hY0 hM hB_nonneg hUniform t m hm
    simpa [μU, μroot, μRest, μprod] using h
  calc μU.real (⋃ t ∈ T, ⋃ m ∈ s, depthSideEvent b n kFun H m_min R2 c0 Extra t m)
      ≤ ∑ t ∈ T, μU.real (⋃ m ∈ s, depthSideEvent b n kFun H m_min R2 c0 Extra t m) :=
        measureReal_biUnion_finset_le T (fun t => ⋃ m ∈ s,
          depthSideEvent b n kFun H m_min R2 c0 Extra t m)
    _ ≤ ∑ t ∈ T, ∑ m ∈ s, μU.real (depthSideEvent b n kFun H m_min R2 c0 Extra t m) := by
        refine Finset.sum_le_sum fun t _ => ?_
        exact measureReal_biUnion_finset_le s (fun m =>
          depthSideEvent b n kFun H m_min R2 c0 Extra t m)
    _ ≤ ∑ t ∈ T, ∑ m ∈ s, Breal * μprod.real (depthQ b n kFun H m_min R2 c0 Extra t m) := by
        refine Finset.sum_le_sum fun t _ => ?_
        refine Finset.sum_le_sum fun m hm => ?_
        exact hE_le t m hm
    _ = ∑ t ∈ T, Breal * ∑ m ∈ s, μprod.real (depthQ b n kFun H m_min R2 c0 Extra t m) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ t ∈ T, Breal * μprod.real (depthRootCandSet b n kFun H m_min R2 c0 Extra t) := by
        refine Finset.sum_le_sum fun t _ => ?_
        exact mul_le_mul_of_nonneg_left
          (sum_depthQ_real_le ρ hρ ν b n kFun hkFun H m_min R2 c0 Extra hExtra t) hB_nonneg
    _ = Breal * ∑ t ∈ T, μprod.real (depthRootCandSet b n kFun H m_min R2 c0 Extra t) := by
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
    (b : Bool) {n H m_min R2 : ℕ} {kFun : (ℕ → UrnState × ℕ) → ℕ} {c0 : ℝ}
    {Extra : (ℕ → UrnState × ℕ) → Prop}
    (hclosed : ¬ isSide b ((simTrace U n).addr (simTrace U n).tbrw.2.2.val))
    (hrootLoop : rootLoopCount (simTBRW U) n < kFun (U []))
    (hdepth : walkerDepth (simTBRW U n) < H)
    (hm_min : m_min ≤ rootVisitCount U n)
    (hm_R2 : rootVisitCount U n ≤ R2)
    (hgood : depthRootGood b m_min R2 c0 Extra (U [])) :
    U ∈ ⋃ t ∈ Finset.range (n + 1),
        ⋃ m ∈ Finset.Icc m_min R2, depthSideEvent b n kFun H m_min R2 c0 Extra t m := by
  classical
  let t := zTime U b n
  let m := rootVisitCount U n
  have ht_le : t ≤ n := zTime_le_n hU b n hclosed
  have hm_mem : m ∈ Finset.Icc m_min R2 :=
    Finset.mem_Icc.mpr ⟨hm_min, hm_R2⟩
  have hev := event_mem_candTimes hU b hclosed (k := kFun (U [])) hrootLoop hdepth hm_min
  have hcand : t ∈ candTimes b U n (kFun (U [])) H m_min := hev.1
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
      depthQ b n kFun H m_min R2 c0 Extra t m) := by
    change depthRootGood b m_min R2 c0 Extra (U []) ∧
      t ∈ candTimesZ b (reconstructZeroSide b (U [], fun q : RestIdx b => U q.1.1))
        n kFun H m_min ∧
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
  have hmem : U ∈ depthSideEvent b n kFun H m_min R2 c0 Extra t m := ⟨hQ, hside⟩
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨t, Finset.mem_range.mpr (by omega), m, hm_mem, hmem⟩

lemma measurableSet_urnZeroTime_le_coe_local (k T : ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ | urnZeroTime x k ≤ (T : WithTop ℕ)} := by
  have hset : {x : ℕ → UrnState × ℕ | urnZeroTime x k ≤ (T : WithTop ℕ)} =
      ⋃ n ∈ Finset.range (T + 1), {x : ℕ → UrnState × ℕ |
        urnZeroTime x k = (n : WithTop ℕ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro hle
      have hne : urnZeroTime x k ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
      have hle' : n ≤ T := WithTop.coe_le_coe.mp (by rw [hn]; exact hle)
      exact ⟨n, Nat.lt_succ_of_le hle', hn.symm⟩
    · rintro ⟨n, hnlt, hτ⟩
      rw [hτ]
      exact WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp hnlt)
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun n _ => measurableSet_urnZeroTime_eq k n

lemma measurableSet_urnZeroTime_urnStopIndex_le_local (M T : ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ |
      urnZeroTime x (urnStopIndex x M) ≤ (T : WithTop ℕ)} := by
  have hset : {x : ℕ → UrnState × ℕ |
      urnZeroTime x (urnStopIndex x M) ≤ (T : WithTop ℕ)} =
      ⋃ k : ℕ, ({x : ℕ → UrnState × ℕ | urnStopIndex x M = k} ∩
        {x : ℕ → UrnState × ℕ | urnZeroTime x k ≤ (T : WithTop ℕ)}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hle
      exact ⟨urnStopIndex x M, rfl, hle⟩
    · rintro ⟨k, hk, hle⟩
      rw [hk]
      exact hle
  rw [hset]
  exact MeasurableSet.iUnion fun k =>
    ((measurable_urnStopIndex M) (measurableSet_singleton k)).inter
      (measurableSet_urnZeroTime_le_coe_local k T)

/-- Step 3B root-good predicate: the root-urn envelope is good and the
`M`-th-colour stopping time occurs no later than `R2`. -/
@[expose] def depthStep3BGood (R0 : ℕ) (c1 : ℝ) (R2 M : ℕ)
    (x : ℕ → UrnState × ℕ) : Prop :=
  goodColor x R0 c1 R2 ∧
    urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ)

lemma measurableSet_depthStep3BGood (R0 : ℕ) (c1 : ℝ) (R2 M : ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ | depthStep3BGood R0 c1 R2 M x} :=
  (measurableSet_goodColor R0 c1 R2).inter
    (measurableSet_urnZeroTime_urnStopIndex_le_local M R2)

/-- Root-dependent stopping threshold `urnStopIndex · M`. -/
@[expose] noncomputable def depthStopKFun (M : ℕ)
    (x : ℕ → UrnState × ℕ) : ℕ :=
  urnStopIndex x M

lemma measurable_depthStopKFun (M : ℕ) : Measurable (depthStopKFun M) :=
  measurable_urnStopIndex M

lemma lintegral_finset_sum_ennreal {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ≥0∞)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfa : Measurable (f a) :=
        hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, Measurable (f i) :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hfun : (fun x => ∑ i ∈ insert a s, f i x) =
          fun x => f a x + ∑ i ∈ s, f i x := by
        funext x; rw [Finset.sum_insert ha]
      rw [hfun, lintegral_add_left hfa, ih hfs, Finset.sum_insert ha]

lemma measurableSet_depthRootCandPreimage (b : Bool) (n : ℕ)
    (kFun : (ℕ → UrnState × ℕ) → ℕ) (hkFun : Measurable kFun)
    (H m_min R2 : ℕ) (c0 : ℝ)
    (Extra : (ℕ → UrnState × ℕ) → Prop)
    (hExtra : MeasurableSet {x : ℕ → UrnState × ℕ | Extra x}) (t : ℕ) :
    MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ |
      depthRootGood b m_min R2 c0 Extra (U []) ∧
      t ∈ candTimes b U n (kFun (U [])) H m_min} := by
  classical
  have hroot : Measurable fun U : List ℕ → ℕ → UrnState × ℕ => U [] :=
    measurable_pi_apply ([] : List ℕ)
  have hgood : MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ |
      depthRootGood b m_min R2 c0 Extra (U [])} :=
    hroot (measurableSet_depthRootGood b m_min R2 c0 Extra hExtra)
  have hZmeas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ => zeroSide b U := by
    have h : (fun U : List ℕ → ℕ → UrnState × ℕ => zeroSide b U) =
        fun U => reconstructZeroSide b (U [], fun q : RestIdx b => U q.1.1) := by
      funext U; exact zeroSide_eq_reconstructZeroSide (U := U) b
    rw [h]
    exact (measurable_reconstructZeroSide b).comp
      (Measurable.prodMk (measurable_pi_apply ([] : List ℕ)) (by
        refine Measurable.of_eval fun q => ?_
        exact measurable_pi_apply q.1.1))
  have hcand : MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ |
      t ∈ candTimes b U n (kFun (U [])) H m_min} := by
    have hset : {U : List ℕ → ℕ → UrnState × ℕ |
        t ∈ candTimes b U n (kFun (U [])) H m_min} =
        {U | t ∈ candTimesZ b (zeroSide b U) n kFun H m_min} := by
      ext U
      simp only [Set.mem_ofPred_eq]
      rw [candTimes_eq_candTimesZ b U n kFun H m_min]
    rw [hset]
    exact (measurable_candTimesZ_mem b n kFun hkFun H m_min t).preimage hZmeas
  exact hgood.inter hcand

lemma measureReal_depthRootCandSet_eq_preimage
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (b : Bool) (n : ℕ) (kFun : (ℕ → UrnState × ℕ) → ℕ)
    (hkFun : Measurable kFun) (H m_min R2 : ℕ) (c0 : ℝ)
    (Extra : (ℕ → UrnState × ℕ) → Prop)
    (hExtra : MeasurableSet {x : ℕ → UrnState × ℕ | Extra x}) (t : ℕ) :
    let μU := urnArrayMeasure ρ hρ ν
    let μroot := urnTrajectory ρ hρ ν
    let μRest : Measure (RestRowSpace b) :=
      Measure.infinitePi fun _ : RestIdx b => urnTrajectory ρ hρ ν
    ((μroot.prod μRest).real
        (depthRootCandSet b n kFun H m_min R2 c0 Extra t)) =
      μU.real {U : List ℕ → ℕ → UrnState × ℕ |
        depthRootGood b m_min R2 c0 Extra (U []) ∧
        t ∈ candTimes b U n (kFun (U [])) H m_min} := by
  classical
  intro μU μroot μRest
  have hmap := urnArrayMeasure_map_root_rest ρ hρ ν b
  have hroot_meas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      (U [], fun q : RestIdx b => U q.1.1) := by
    refine Measurable.prodMk (measurable_pi_apply ([] : List ℕ)) ?_
    refine Measurable.of_eval fun q => ?_
    exact measurable_pi_apply q.1.1
  have hmeas := measurableSet_depthRootCandSet b n kFun hkFun H m_min R2 c0 Extra hExtra t
  have hpre : (fun U : List ℕ → ℕ → UrnState × ℕ =>
        (U [], fun q : RestIdx b => U q.1.1)) ⁻¹'
      (depthRootCandSet b n kFun H m_min R2 c0 Extra t) =
      {U : List ℕ → ℕ → UrnState × ℕ |
        depthRootGood b m_min R2 c0 Extra (U []) ∧
        t ∈ candTimes b U n (kFun (U [])) H m_min} := by
    ext U
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, depthRootCandSet]
    constructor
    · rintro ⟨hgood, hcand⟩
      have hZ : zeroSide b U =
          reconstructZeroSide b (U [], fun q : RestIdx b => U q.1.1) :=
        zeroSide_eq_reconstructZeroSide (U := U) b
      refine ⟨hgood, ?_⟩
      rw [candTimes_eq_candTimesZ b U n kFun H m_min]
      rwa [← hZ] at hcand
    · rintro ⟨hgood, hcand⟩
      have hZ : zeroSide b U =
          reconstructZeroSide b (U [], fun q : RestIdx b => U q.1.1) :=
        zeroSide_eq_reconstructZeroSide (U := U) b
      refine ⟨hgood, ?_⟩
      rw [candTimes_eq_candTimesZ b U n kFun H m_min] at hcand
      rwa [hZ] at hcand
  -- measure via map
  calc (μroot.prod μRest).real
        (depthRootCandSet b n kFun H m_min R2 c0 Extra t)
      = (μU.map (fun U : List ℕ → ℕ → UrnState × ℕ =>
          (U [], fun q : RestIdx b => U q.1.1))).real
          (depthRootCandSet b n kFun H m_min R2 c0 Extra t) := by rw [hmap]
    _ = (μU ((fun U : List ℕ → ℕ → UrnState × ℕ =>
          (U [], fun q : RestIdx b => U q.1.1)) ⁻¹'
          (depthRootCandSet b n kFun H m_min R2 c0 Extra t))).toReal := by
        rw [measureReal_def, Measure.map_apply hroot_meas hmeas]
    _ = μU.real {U : List ℕ → ℕ → UrnState × ℕ |
        depthRootGood b m_min R2 c0 Extra (U []) ∧
        t ∈ candTimes b U n (kFun (U [])) H m_min} := by
        rw [hpre, measureReal_def]

theorem sum_depthRootCandSet_real_eq_lintegral
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (b : Bool) (n : ℕ) (kFun : (ℕ → UrnState × ℕ) → ℕ)
    (hkFun : Measurable kFun) (H m_min R2 : ℕ) (c0 : ℝ)
    (Extra : (ℕ → UrnState × ℕ) → Prop)
    (hExtra : MeasurableSet {x : ℕ → UrnState × ℕ | Extra x}) :
    let μU := urnArrayMeasure ρ hρ ν
    let μroot := urnTrajectory ρ hρ ν
    let μRest : Measure (RestRowSpace b) :=
      Measure.infinitePi fun _ : RestIdx b => urnTrajectory ρ hρ ν
    let μprod := μroot.prod μRest
    (∑ t ∈ Finset.range (n + 1),
        μprod.real (depthRootCandSet b n kFun H m_min R2 c0 Extra t)) =
      (∫⁻ U : List ℕ → ℕ → UrnState × ℕ,
        ({U | depthRootGood b m_min R2 c0 Extra (U [])}.indicator (fun _ => (1 : ℝ≥0∞)) U) *
          ((candTimes b U n (kFun (U [])) H m_min).card : ℝ≥0∞)
        ∂μU).toReal := by
  classical
  intro μU μroot μRest μprod
  let T := Finset.range (n + 1)
  let G : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | depthRootGood b m_min R2 c0 Extra (U [])}
  let S : ℕ → Set (List ℕ → ℕ → UrnState × ℕ) := fun t =>
    {U | depthRootGood b m_min R2 c0 Extra (U []) ∧
      t ∈ candTimes b U n (kFun (U [])) H m_min}
  have hSmeas : ∀ t, MeasurableSet (S t) := fun t =>
    measurableSet_depthRootCandPreimage b n kFun hkFun H m_min R2 c0 Extra hExtra t
  have hpre_eq : ∀ t, μprod.real
        (depthRootCandSet b n kFun H m_min R2 c0 Extra t) = μU.real (S t) := by
    intro t
    have h := measureReal_depthRootCandSet_eq_preimage ρ hρ ν b n kFun hkFun
      H m_min R2 c0 Extra hExtra t
    simpa [μU, μroot, μRest, μprod, S] using h
  have hsum_pre : (∑ t ∈ T, μprod.real
        (depthRootCandSet b n kFun H m_min R2 c0 Extra t)) =
      ∑ t ∈ T, μU.real (S t) := by
    refine Finset.sum_congr rfl fun t _ => hpre_eq t
  have hsum_toReal : (∑ t ∈ T, μU.real (S t)) =
      (∑ t ∈ T, μU (S t)).toReal := by
    simp only [measureReal_def]
    rw [ENNReal.toReal_sum (fun t _ => measure_ne_top μU (S t))]
  have hint : (∫⁻ U : List ℕ → ℕ → UrnState × ℕ,
        (∑ t ∈ T, (S t).indicator (fun _ => (1 : ℝ≥0∞)) U) ∂μU) =
      ∑ t ∈ T, μU (S t) := by
    rw [lintegral_finset_sum_ennreal μU T
      (fun t U => (S t).indicator (fun _ => (1 : ℝ≥0∞)) U)
      (fun t _ => measurable_const.indicator (hSmeas t))]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact lintegral_indicator_one (hSmeas t)
  have hpoint : (fun U : List ℕ → ℕ → UrnState × ℕ =>
        ∑ t ∈ T, (S t).indicator (fun _ => (1 : ℝ≥0∞)) U) =
      fun U => G.indicator (fun _ => (1 : ℝ≥0∞)) U *
        ((candTimes b U n (kFun (U [])) H m_min).card : ℝ≥0∞) := by
    funext U
    let C := candTimes b U n (kFun (U [])) H m_min
    have hsub : C ⊆ T := by
      intro t ht
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le (mem_candTimes.mp ht).1)
    have hfilter : T.filter (fun t => t ∈ C) = C := by
      ext t
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, ht⟩; exact ht
      · intro ht; exact ⟨hsub ht, ht⟩
    by_cases hG : U ∈ G
    · have hterm : ∀ t ∈ T,
          (S t).indicator (fun _ => (1 : ℝ≥0∞)) U =
            if t ∈ C then (1 : ℝ≥0∞) else 0 := by
        intro t _
        rw [Set.indicator_apply]
        by_cases ht : t ∈ C
        · have hmemS : U ∈ S t := ⟨hG, ht⟩
          rw [ite_eq_left hmemS, ite_eq_left ht]
        · have hnotS : U ∉ S t := fun h => ht h.2
          rw [ite_eq_right hnotS, ite_eq_right ht]
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_boole]
      rw [hfilter]
      rw [Set.indicator_of_mem hG]
      simp [C]
    · have hterm : ∀ t ∈ T,
          (S t).indicator (fun _ => (1 : ℝ≥0∞)) U = 0 := by
        intro t _
        rw [Set.indicator_apply]
        have hnotS : U ∉ S t := fun h => hG h.1
        rw [ite_eq_right hnotS]
      rw [Finset.sum_eq_zero hterm]
      rw [Set.indicator_of_notMem hG]
      simp
  calc (∑ t ∈ T, μprod.real
        (depthRootCandSet b n kFun H m_min R2 c0 Extra t))
      = ∑ t ∈ T, μU.real (S t) := hsum_pre
    _ = (∑ t ∈ T, μU (S t)).toReal := hsum_toReal
    _ = (∫⁻ U : List ℕ → ℕ → UrnState × ℕ,
          (∑ t ∈ T, (S t).indicator (fun _ => (1 : ℝ≥0∞)) U) ∂μU).toReal := by
        rw [hint]
    _ = (∫⁻ U : List ℕ → ℕ → UrnState × ℕ,
          ({U | depthRootGood b m_min R2 c0 Extra (U [])}.indicator (fun _ => (1 : ℝ≥0∞)) U) *
            ((candTimes b U n (kFun (U [])) H m_min).card : ℝ≥0∞)
          ∂μU).toReal := by
        rw [hpoint]

lemma measurable_simBP_range_sum_local (k D : ℕ) :
    Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      ∑ d ∈ Finset.range D, (simBP U k d).sum := by
  have hG : Measurable fun Z : ℕ → List ℕ =>
      ∑ d ∈ Finset.range D, (Z d).sum := by
    have hEq : (fun Z : ℕ → List ℕ => ∑ d ∈ Finset.range D, (Z d).sum) =
        fun Z => (Finset.range D).sum (fun d => (Z d).sum) := rfl
    rw [hEq]
    exact Finset.measurable_sum _ fun d _ =>
      (Measurable.of_discrete (f := fun L : List ℕ => L.sum)).comp
        (measurable_pi_apply d)
  exact hG.comp (measurable_simBP k)

lemma measurable_simBP_rootStopIndex_range_sum_local (M D : ℕ) :
    Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      ∑ d ∈ Finset.range D, (simBP U (rootStopIndex U M) d).sum := by
  classical
  let g : (List ℕ → ℕ → UrnState × ℕ) → ℕ := fun U =>
    ∑ d ∈ Finset.range D, (simBP U (rootStopIndex U M) d).sum
  have hg : Measurable g := by
    refine measurable_to_countable' (f := g) (fun m => ?_)
    have hset : {U : List ℕ → ℕ → UrnState × ℕ | g U = m} =
        ⋃ k : ℕ, ({U : List ℕ → ℕ → UrnState × ℕ | rootStopIndex U M = k} ∩
          {U | ∑ d ∈ Finset.range D, (simBP U k d).sum = m}) := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨rootStopIndex U M, rfl, h⟩
      · rintro ⟨k, hk, h⟩
        simpa [g, hk] using h
    change MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ | g U = m}
    rw [hset]
    refine MeasurableSet.iUnion fun k => ?_
    exact (measurable_rootStopIndex M (measurableSet_singleton k)).inter
      ((measurable_simBP_range_sum_local k D) (measurableSet_singleton m))
  exact hg

lemma measurableSet_mem_candTimes_rootStop (b : Bool) (n M H m_min t : ℕ) :
    MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ |
      t ∈ candTimes b U n (rootStopIndex U M) H m_min} := by
  classical
  have hkf := measurable_candTimesZ_mem b n (depthStopKFun M)
    (measurable_depthStopKFun M) H m_min t
  have hZmeas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ => zeroSide b U := by
    have h : (fun U : List ℕ → ℕ → UrnState × ℕ => zeroSide b U) =
        fun U => reconstructZeroSide b (U [], fun q : RestIdx b => U q.1.1) := by
      funext U; exact zeroSide_eq_reconstructZeroSide (U := U) b
    rw [h]
    exact (measurable_reconstructZeroSide b).comp
      (Measurable.prodMk (measurable_pi_apply ([] : List ℕ)) (by
        refine Measurable.of_eval fun q => ?_
        exact measurable_pi_apply q.1.1))
  have hset : {U : List ℕ → ℕ → UrnState × ℕ |
      t ∈ candTimes b U n (rootStopIndex U M) H m_min} =
      {U | t ∈ candTimesZ b (zeroSide b U) n (depthStopKFun M) H m_min} := by
    ext U
    simp only [Set.mem_ofPred_eq]
    have hks : rootStopIndex U M = depthStopKFun M (U []) := rfl
    rw [hks, candTimes_eq_candTimesZ b U n (depthStopKFun M) H m_min]
  rw [hset]
  exact hkf.preimage hZmeas

lemma measurable_candTimes_card_rootStop (b : Bool) (n M H m_min : ℕ) :
    Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      (candTimes b U n (rootStopIndex U M) H m_min).card := by
  classical
  have hEq : (fun U : List ℕ → ℕ → UrnState × ℕ =>
      (candTimes b U n (rootStopIndex U M) H m_min).card) =
      fun U => ∑ t ∈ Finset.range (n + 1),
        if t ∈ candTimes b U n (rootStopIndex U M) H m_min then 1 else 0 := by
    funext U
    let C := candTimes b U n (rootStopIndex U M) H m_min
    have hsub : C ⊆ Finset.range (n + 1) := by
      intro t ht
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_candTimes.mp ht).1)
    have hfilter : (Finset.range (n + 1)).filter (fun t => t ∈ C) = C := by
      ext t
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    calc C.card = ∑ t ∈ C, 1 := by rw [Finset.card_eq_sum_ones]
      _ = ∑ t ∈ (Finset.range (n + 1)).filter (fun t => t ∈ C), 1 := by
          rw [hfilter]
      _ = ∑ t ∈ Finset.range (n + 1), if t ∈ C then (1 : ℕ) else 0 := by
          rw [Finset.sum_filter]
  rw [hEq]
  refine Finset.measurable_sum _ fun t _ => ?_
  exact Measurable.ite (measurableSet_mem_candTimes_rootStop b n M H m_min t)
    measurable_const measurable_const

set_option maxHeartbeats 1000000 in
/-- Candidate-cardinality integral bound on the Step 3B good-root event. -/
lemma lintegral_candTimes_good_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (b : Bool)
    (n H m_min R2 M_hi R0 : ℕ) (c0 c1 C' Cmass : ℝ)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {m : ℝ} (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    (hm : 0 < m)
    {t : ℝ} (ht : 1 ≤ t) (hCge1 : 1 ≤ C')
    (hrow : ∀ (d i : ℕ),
      (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d i k) ≤
        ENNReal.ofReal (C' * t ^ i))
    (hR0R2 : R0 ≤ R2) (hR01 : 1 ≤ R0)
    (hc1 : 0 < c1) (hη : (t - 1) / c1 < 1)
    (hCmass_nn : 0 ≤ Cmass)
    (hCmass_big : 2 * m ≤ (1 - (t - 1) / c1) * Cmass)
    (hCmass_base : (R0 : ℝ) * m * (1 + (t - 1) / ρ) ^ R0 ≤ Cmass * (R0 : ℝ)) :
    let μU := urnArrayMeasure ρ hρ ν
    (∫⁻ U : List ℕ → ℕ → UrnState × ℕ,
      ({U | depthRootGood b m_min R2 c0
          (depthStep3BGood R0 c1 R2 M_hi) (U [])}.indicator
            (fun _ => (1 : ℝ≥0∞)) U) *
        ((candTimes b U n (rootStopIndex U M_hi) H m_min).card : ℝ≥0∞)
      ∂μU)
      ≤ ENNReal.ofReal
          (1 + 2 * C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) *
            (Cmass * (R2 : ℝ))) := by
  classical
  intro μU
  let μroot := urnTrajectory ρ hρ ν
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  have hprob_root : IsProbabilityMeasure μroot := by
    dsimp [μroot]; infer_instance
  have hprob_nr : IsProbabilityMeasure μnr := by
    dsimp [μnr]; infer_instance
  let G : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | depthRootGood b m_min R2 c0 (depthStep3BGood R0 c1 R2 M_hi) (U [])}
  have hGmeas : MeasurableSet G := by
    change MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ |
      depthRootGood b m_min R2 c0 (depthStep3BGood R0 c1 R2 M_hi) (U [])}
    have hroot_eval : Measurable fun U : List ℕ → ℕ → UrnState × ℕ => U [] :=
      measurable_pi_apply ([] : List ℕ)
    exact hroot_eval (measurableSet_depthRootGood b m_min R2 c0
      (depthStep3BGood R0 c1 R2 M_hi)
      (measurableSet_depthStep3BGood R0 c1 R2 M_hi))
  let S : (List ℕ → ℕ → UrnState × ℕ) → ℕ := fun U =>
    ∑ d ∈ Finset.range (H + 1),
      (simBP U (rootStopIndex U M_hi) d).sum
  have hSmeas : Measurable S :=
    measurable_simBP_rootStopIndex_range_sum_local M_hi (H + 1)
  have hSenn : Measurable fun U : List ℕ → ℕ → UrnState × ℕ => (S U : ℝ≥0∞) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp hSmeas
  have hcardNat : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      (candTimes b U n (rootStopIndex U M_hi) H m_min).card :=
    measurable_candTimes_card_rootStop b n M_hi H m_min
  have hcardENN : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      ((candTimes b U n (rootStopIndex U M_hi) H m_min).card : ℝ≥0∞) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp hcardNat
  let gfun : (List ℕ → ℕ → UrnState × ℕ) → ℝ≥0∞ :=
    G.indicator (fun _ => (1 : ℝ≥0∞))
  have hgfun : Measurable gfun := measurable_const.indicator hGmeas
  have hpoint : ∀ᵐ U ∂μU,
      gfun U * ((candTimes b U n (rootStopIndex U M_hi) H m_min).card : ℝ≥0∞) ≤
        gfun U * (1 + 2 * (S U : ℝ≥0∞)) := by
    filter_upwards [ae_validUrnArray (ρ := ρ) hρ (ν := ν) hν_summ hρν] with U hU
    by_cases hGU : U ∈ G
    · rw [show gfun U = 1 from Set.indicator_of_mem hGU _]
      rw [one_mul, one_mul]
      have hcard := card_candTimes_le_bp hU b n (rootStopIndex U M_hi) H m_min
      have hsumzero : (∑ d ∈ Finset.range (H + 1),
            (simBP (zeroSide b U) (rootStopIndex U M_hi) d).sum) ≤ S U := by
        refine Finset.sum_le_sum fun d _ => ?_
        exact simBP_zeroSide_sum_le (U := U) b (rootStopIndex U M_hi) d
      have hcard_le : (candTimes b U n (rootStopIndex U M_hi) H m_min).card ≤
          1 + 2 * S U := by
        by_cases hk : rootStopIndex U M_hi = 0
        · have hle0 := hcard
          rw [ite_eq_left hk] at hle0
          have hzero : (candTimes b U n (rootStopIndex U M_hi) H m_min).card = 0 := by omega
          omega
        · rw [ite_eq_right hk] at hcard
          omega
      calc ((candTimes b U n (rootStopIndex U M_hi) H m_min).card : ℝ≥0∞)
          ≤ ((1 + 2 * S U : ℕ) : ℝ≥0∞) := by exact_mod_cast hcard_le
        _ = 1 + 2 * (S U : ℝ≥0∞) := by push_cast; ring
    · have hnotnorm : G.indicator (fun _ => (1 : ℝ≥0∞)) U = 0 :=
        Set.indicator_of_notMem hGU _
      rw [show gfun U = 0 from hnotnorm, zero_mul, zero_mul]
  have hle_major : ∫⁻ U, gfun U *
        ((candTimes b U n (rootStopIndex U M_hi) H m_min).card : ℝ≥0∞) ∂μU ≤
      ∫⁻ U, gfun U * (1 + 2 * (S U : ℝ≥0∞)) ∂μU :=
    lintegral_mono_ae hpoint
  have hmajor_eq : ∫⁻ U, gfun U * (1 + 2 * (S U : ℝ≥0∞)) ∂μU =
      ∫⁻ U, gfun U ∂μU + 2 * ∫⁻ U, gfun U * (S U : ℝ≥0∞) ∂μU := by
    have hfun : (fun U : List ℕ → ℕ → UrnState × ℕ =>
        gfun U * (1 + 2 * (S U : ℝ≥0∞))) =
        fun U => gfun U + 2 * (gfun U * (S U : ℝ≥0∞)) := by
      funext U
      calc gfun U * (1 + 2 * (S U : ℝ≥0∞))
          = gfun U * 1 + gfun U * (2 * (S U : ℝ≥0∞)) := by rw [mul_add]
        _ = gfun U + 2 * (gfun U * (S U : ℝ≥0∞)) := by
            rw [mul_one, mul_left_comm]
    rw [hfun]
    have hgS : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
        gfun U * (S U : ℝ≥0∞) := hgfun.mul hSenn
    have h1 : ∫⁻ U, (gfun U + 2 * (gfun U * (S U : ℝ≥0∞))) ∂μU =
        ∫⁻ U, gfun U ∂μU + ∫⁻ U, 2 * (gfun U * (S U : ℝ≥0∞)) ∂μU := by
      simpa only [Pi.add_apply] using lintegral_add_left hgfun
        (fun U : List ℕ → ℕ → UrnState × ℕ => 2 * (gfun U * (S U : ℝ≥0∞)))
    have h2 : ∫⁻ U, 2 * (gfun U * (S U : ℝ≥0∞)) ∂μU =
        2 * ∫⁻ U, gfun U * (S U : ℝ≥0∞) ∂μU := by
      simpa only [Pi.mul_apply] using
        lintegral_const_mul (μ := μU) (r := (2 : ℝ≥0∞))
          (f := fun U : List ℕ → ℕ → UrnState × ℕ => gfun U * (S U : ℝ≥0∞)) hgS
    rw [h1, h2]
  have hgfun_int : ∫⁻ U, gfun U ∂μU = μU G := lintegral_indicator_one hGmeas
  have hmuG_le : μU G ≤ 1 := by
    calc μU G ≤ μU Set.univ := measure_mono (Set.subset_univ G)
      _ = 1 := measure_univ
  -- the side-sum integral after pushforward
  let Fjoin : ((ℕ → UrnState × ℕ) ×
      ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ)) → ℝ≥0∞ :=
    fun p => gfun (joinRoot p.1 p.2) * (S (joinRoot p.1 p.2) : ℝ≥0∞)
  have hFjoin_meas : Measurable Fjoin :=
    (hgfun.comp measurable_joinRoot).mul
      ((hSenn.comp measurable_joinRoot))
  have hjoin_prod : (μroot.prod μnr).map
      (fun p : (ℕ → UrnState × ℕ) ×
        ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) => joinRoot p.1 p.2) = μU := by
    let fr : (List ℕ → ℕ → UrnState × ℕ) →
        (ℕ → UrnState × ℕ) × ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :=
      fun U => (U [], fun w => U w.1)
    have hfr : Measurable fr := by
      refine Measurable.prodMk (measurable_pi_apply ([] : List ℕ)) ?_
      refine Measurable.of_eval fun w => ?_
      exact measurable_pi_apply w.1
    have hsplit : μU.map fr = μroot.prod μnr := by
      simpa [fr, μU, μroot, μnr] using urnArrayMeasure_map_split_root (ρ := ρ) hρ ν
    have hjoin_split : ∀ U : List ℕ → ℕ → UrnState × ℕ,
        joinRoot (U []) (fun w : {w : List ℕ // w ≠ []} => U w.1) = U := by
      intro U
      funext w
      by_cases hw : w = []
      · subst hw; simp [joinRoot]
      · simp [joinRoot, hw]
    calc (μroot.prod μnr).map (fun p => joinRoot p.1 p.2)
        = (μU.map fr).map (fun p => joinRoot p.1 p.2) := by rw [hsplit]
      _ = μU.map ((fun p => joinRoot p.1 p.2) ∘ fr) :=
          Measure.map_map measurable_joinRoot hfr
      _ = μU := by
          have hcomp : (fun p => joinRoot p.1 p.2) ∘ fr = id := by
            funext U; exact hjoin_split U
          rw [hcomp, Measure.map_id]
  have hIS_eq_prod : ∫⁻ U, gfun U * (S U : ℝ≥0∞) ∂μU =
      ∫⁻ p, Fjoin p ∂(μroot.prod μnr) := by
    rw [← hjoin_prod]
    exact lintegral_map (μ := μroot.prod μnr)
      (f := fun U : List ℕ → ℕ → UrnState × ℕ => gfun U * (S U : ℝ≥0∞))
      (g := fun p : (ℕ → UrnState × ℕ) ×
        ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) => joinRoot p.1 p.2)
      (hgfun.mul hSenn) measurable_joinRoot
  let weightA : ℝ := (((H + 1 : ℕ)) : ℝ) * C' * (1 + 1 / c1)
  have hweightA_nn : 0 ≤ weightA := by
    have hHnn : 0 ≤ (((H + 1 : ℕ)) : ℝ) := Nat.cast_nonneg _
    have hc1inv : 0 ≤ 1 / c1 := by positivity
    dsimp [weightA]
    positivity
  have hgoodMass_bound :
      ∫⁻ x : ℕ → UrnState × ℕ,
        ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x ∂μroot
        ≤ ENNReal.ofReal (Cmass * (R2 : ℝ)) := by
    have hbase := goodMass_base_le (ρ := ρ) hρ ν (m := m) hmean hmean_top hm.le ht R0 c1
    have hbase_bound :
        ∫⁻ x : ℕ → UrnState × ℕ,
          ENNReal.ofReal (colorA t x R0) * goodInd R0 c1 R0 x ∂μroot
          ≤ ENNReal.ofReal (Cmass * (R0 : ℝ)) :=
      hbase.trans (ENNReal.ofReal_le_ofReal hCmass_base)
    exact goodMass_le_linear (ρ := ρ) hρ ν (m := m) hmean hmean_top hm.le ht hR01
      hc1 hη hCmass_nn hCmass_big hbase_bound R2 hR0R2
  have hinner_ae : ∀ᵐ x ∂μroot,
      ∫⁻ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
          Fjoin (x, V) ∂μnr ≤
        ENNReal.ofReal weightA *
          (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) := by
    filter_upwards [urnTrajectory_ae_good (ρ := ρ) hρ (ν := ν) hν_summ hρν]
      with x hxgood
    by_cases hxG : depthRootGood b m_min R2 c0
        (depthStep3BGood R0 c1 R2 M_hi) x
    · have hxColor : goodColor x R0 c1 R2 := hxG.2.1.1
      have hxLe : urnZeroTime x (urnStopIndex x M_hi) ≤ (R2 : WithTop ℕ) :=
        hxG.2.1.2
      have hjoinG : ∀ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
          gfun (joinRoot x V) = 1 := by
        intro V
        have hmem : joinRoot x V ∈ G := by
          show depthRootGood b m_min R2 c0 (depthStep3BGood R0 c1 R2 M_hi)
            (joinRoot x V [])
          simpa [joinRoot] using hxG
        exact Set.indicator_of_mem hmem _
      have hF_eq : ∀ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
          Fjoin (x, V) = (((∑ d ∈ Finset.range (H + 1),
            (simBP (joinRoot x V) (urnStopIndex x M_hi) d).sum : ℕ)) : ℝ≥0∞) := by
        intro V
        dsimp [Fjoin]
        rw [hjoinG V, one_mul]
        rfl
      calc ∫⁻ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
            Fjoin (x, V) ∂μnr
          = ∫⁻ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
              (((∑ d ∈ Finset.range (H + 1),
                (simBP (joinRoot x V) (urnStopIndex x M_hi) d).sum : ℕ)) : ℝ≥0∞)
              ∂μnr := by
              refine lintegral_congr fun V => hF_eq V
        _ ≤ ENNReal.ofReal (weightA * colorA t x R2) :=
              lintegral_occupation_cond_le (ρ := ρ) hρ ν (t := t) ht hCge1 hrow x
                hR0R2 hc1 hxgood hxColor hxLe
        _ = ENNReal.ofReal weightA *
              (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) := by
              have hgoodInd : goodInd R0 c1 R2 x = 1 := by
                unfold goodInd goodSet
                exact Set.indicator_of_mem (show goodColor x R0 c1 R2 from hxColor) _
              rw [hgoodInd, mul_one, ENNReal.ofReal_mul hweightA_nn]
    · have hzero : ∀ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
          Fjoin (x, V) = 0 := by
        intro V
        have hnotmem : joinRoot x V ∉ G := by
          intro hmem
          apply hxG
          have hroot : (joinRoot x V) [] = x := by simp [joinRoot]
          exact hmem
        dsimp [Fjoin, gfun]
        rw [Set.indicator_of_notMem hnotmem, zero_mul]
      have hzeroInt : ∫⁻ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
          Fjoin (x, V) ∂μnr = 0 := by
        have hfun : (fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
            Fjoin (x, V)) = fun _ => 0 := by
          funext V; exact hzero V
        rw [hfun]; simp
      rw [hzeroInt]
      exact bot_le
  have hIS_bound : ∫⁻ U, gfun U * (S U : ℝ≥0∞) ∂μU ≤
      ENNReal.ofReal (weightA * (Cmass * (R2 : ℝ))) := by
    calc ∫⁻ U, gfun U * (S U : ℝ≥0∞) ∂μU
        = ∫⁻ p, Fjoin p ∂(μroot.prod μnr) := hIS_eq_prod
      _ = ∫⁻ x, ∫⁻ V, Fjoin (x, V) ∂μnr ∂μroot := by
          rw [lintegral_prod _ hFjoin_meas.aemeasurable]
      _ ≤ ∫⁻ x, ENNReal.ofReal weightA *
            (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) ∂μroot :=
          lintegral_mono_ae hinner_ae
      _ = ENNReal.ofReal weightA *
            ∫⁻ x, ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x ∂μroot := by
          rw [lintegral_const_mul (r := ENNReal.ofReal weightA)
            (f := fun x => ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x)
            ((measurable_colorA_prod t R2).mul (measurable_goodInd R0 c1 R2))]
      _ ≤ ENNReal.ofReal weightA * ENNReal.ofReal (Cmass * (R2 : ℝ)) :=
          mul_le_mul' le_rfl hgoodMass_bound
      _ = ENNReal.ofReal (weightA * (Cmass * (R2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul hweightA_nn]
  have hstep :
      ∫⁻ U, gfun U *
          ((candTimes b U n (rootStopIndex U M_hi) H m_min).card : ℝ≥0∞) ∂μU ≤
        (1 : ℝ≥0∞) + 2 * ENNReal.ofReal (weightA * (Cmass * (R2 : ℝ))) := by
    calc ∫⁻ U, gfun U *
          ((candTimes b U n (rootStopIndex U M_hi) H m_min).card : ℝ≥0∞) ∂μU
        ≤ ∫⁻ U, gfun U * (1 + 2 * (S U : ℝ≥0∞)) ∂μU := hle_major
      _ = ∫⁻ U, gfun U ∂μU + 2 * ∫⁻ U, gfun U * (S U : ℝ≥0∞) ∂μU := hmajor_eq
      _ = μU G + 2 * ∫⁻ U, gfun U * (S U : ℝ≥0∞) ∂μU := by rw [hgfun_int]
      _ ≤ 1 + 2 * ENNReal.ofReal (weightA * (Cmass * (R2 : ℝ))) :=
          add_le_add hmuG_le
            (mul_le_mul' le_rfl hIS_bound)
  have hfinal_eq : (1 : ℝ≥0∞) + 2 * ENNReal.ofReal (weightA * (Cmass * (R2 : ℝ))) =
      ENNReal.ofReal (1 + 2 * C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) *
        (Cmass * (R2 : ℝ))) := by
    have hprod_nn : 0 ≤ weightA * (Cmass * (R2 : ℝ)) :=
      mul_nonneg hweightA_nn (mul_nonneg hCmass_nn (Nat.cast_nonneg R2))
    have h2nonneg : (0 : ℝ) ≤ 2 * (weightA * (Cmass * (R2 : ℝ))) := by positivity
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← ENNReal.ofReal_add zero_le_one h2nonneg]
    congr 1
    dsimp [weightA]
    ring
  rw [← hfinal_eq]
  exact hstep

end EJP.P25_EJP1460
