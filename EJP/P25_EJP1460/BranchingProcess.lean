module

public import EJP.Lib.Probability.CountableMarkov
public import EJP.P25_EJP1460.UrnMatrix

/-!
# Multitype Branching Process `Z` on `List ℕ`

Defines the multitype branching process `Z` (Section 3 of
Blanc-Renaudie–Cazaux–Conchon-Kerjan–Lions–Singh, EJP 31 (2026), article 23)
on state space `List ℕ`, where each particle of type `i` independently draws
offspring types from the urn draw-count list `offspringList x i` at `urnZeroTime x i`.

Proves:
- `bpTrajectory_count_expectation`: `E_i[Z_n(k)] = urnMatrixPow ρ hρ ν n i k`
- Subcritical (`1 + 2 * νMean < ρ`): finite expected total progeny & local time,
  and almost sure extinction (`∃ n, Z n = []` a.s.)
- Critical (`ρ = 1 + 2 * νMean`, `0 < νMean`): uniform-in-`n` expected progeny
  and local-time bounds
-/

public section

namespace EJP.P25_EJP1460

open EJP.Lib.Probability
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

/-! ### Offspring law from `urnTrajectory` -/

/-- List of draw counts `Y_i^1, ..., Y_i^{N_i}` of the non-zero colors present at `τ_i`. -/
@[expose] noncomputable def offspringList (x : ℕ → UrnState × ℕ) (i : ℕ) : List ℕ :=
  (List.range (urnColorsAtZeroTime x i)).map fun m => urnDrawCountAtZeroTime x i (m + 1)

private lemma measurableSet_urnZeroTime_eq_top' (k : ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ | urnZeroTime x k = ⊤} := by
  have hset : {x : ℕ → UrnState × ℕ | urnZeroTime x k = ⊤} =
      ⋂ n : ℕ, {x : ℕ → UrnState × ℕ | urnZeroTime x k = (n : WithTop ℕ)}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · intro htop n hne
      rw [htop] at hne
      exact WithTop.top_ne_coe hne
    · intro h
      by_contra hne
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
      exact h n hn.symm
  rw [hset]
  exact MeasurableSet.iInter fun n => (measurableSet_urnZeroTime_eq k n).compl

private lemma measurable_urnZeroTime_untopD' (r : ℕ) :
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
    exact (measurableSet_urnZeroTime_eq r 0).union (measurableSet_urnZeroTime_eq_top' r)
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

private lemma measurable_urnColorsAtZeroTime' (r : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => urnColorsAtZeroTime x r) := by
  refine measurable_to_countable' fun m => ?_
  have hset : {x : ℕ → UrnState × ℕ | urnColorsAtZeroTime x r = m} =
      ⋃ t : ℕ, ({x | (urnZeroTime x r).untopD 0 = t} ∩ {x | (x t).1.colors - 1 = m}) := by
    ext x
    simp [urnColorsAtZeroTime]
  change MeasurableSet {x : ℕ → UrnState × ℕ | urnColorsAtZeroTime x r = m}
  rw [hset]
  refine MeasurableSet.iUnion fun t => MeasurableSet.inter ?_ ?_
  · exact (measurable_urnZeroTime_untopD' r) (measurableSet_singleton t)
  · have hm : Measurable fun x : ℕ → UrnState × ℕ => (x t).1.colors - 1 :=
      (measurable_from_top (f := fun u : UrnState => u.colors - 1)).comp
        (measurable_fst.comp (measurable_pi_apply t))
    exact hm (measurableSet_singleton m)

private lemma measurable_urnDrawCountAtZeroTime' (n ℓ : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => urnDrawCountAtZeroTime x n ℓ) := by
  refine measurable_to_countable' fun m => ?_
  have hset : {x : ℕ → UrnState × ℕ | urnDrawCountAtZeroTime x n ℓ = m} =
      ⋃ t : ℕ, ({x | (urnZeroTime x n).untopD 0 = t} ∩ {x | urnColorCount x t ℓ = m}) := by
    ext x
    simp [urnDrawCountAtZeroTime]
  change MeasurableSet {x : ℕ → UrnState × ℕ | urnDrawCountAtZeroTime x n ℓ = m}
  rw [hset]
  refine MeasurableSet.iUnion fun t => MeasurableSet.inter ?_ ?_
  · exact (measurable_urnZeroTime_untopD' n) (measurableSet_singleton t)
  · exact (measurable_urnColorCount t ℓ) (measurableSet_singleton m)

instance : MeasurableSpace (List ℕ) := ⊤
instance : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ => trivial⟩

lemma measurable_offspringList (i : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => offspringList x i) := by
  refine measurable_to_countable' fun L => ?_
  have hset : {x : ℕ → UrnState × ℕ | offspringList x i = L} =
      {x | urnColorsAtZeroTime x i = L.length} ∩
        ⋂ j : Fin L.length, {x | urnDrawCountAtZeroTime x i (j.1 + 1) = L[j]} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, offspringList]
    constructor
    · intro h
      have hlen : urnColorsAtZeroTime x i = L.length := by
        have := congrArg List.length h
        simpa using this
      refine ⟨hlen, fun j => ?_⟩
      have hj : j.1 < urnColorsAtZeroTime x i := by omega
      have helem := congrArg (fun M : List ℕ => M[j.1]?) h
      rw [List.getElem?_map, List.getElem?_range hj, Option.map_some,
        List.getElem?_eq_getElem j.isLt] at helem
      exact Option.some.inj helem
    · rintro ⟨hlen, hj⟩
      refine List.ext_getElem (by simp [hlen]) fun m hm1 hm2 => ?_
      simp only [List.getElem_map, List.getElem_range]
      exact hj ⟨m, hm2⟩
  change MeasurableSet {x : ℕ → UrnState × ℕ | offspringList x i = L}
  rw [hset]
  refine MeasurableSet.inter
    ((measurable_urnColorsAtZeroTime' i) (measurableSet_singleton L.length)) ?_
  exact MeasurableSet.iInter fun j =>
    (measurable_urnDrawCountAtZeroTime' i (j.1 + 1)) (measurableSet_singleton L[j])

/-- Offspring distribution of a type-`i` particle as a `PMF (List ℕ)`. -/
@[expose] noncomputable def offspringPMF (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i : ℕ) :
    PMF (List ℕ) :=
  letI : IsProbabilityMeasure ((urnTrajectory ρ hρ ν).map (fun x => offspringList x i)) :=
    ⟨by
      rw [Measure.map_apply (measurable_offspringList i) MeasurableSet.univ]
      unfold urnTrajectory urnTrajectoryFrom
      simp⟩
  ((urnTrajectory ρ hρ ν).map (fun x => offspringList x i)).toPMF

private lemma offspringList_count_eq_sum (x : ℕ → UrnState × ℕ) (i k : ℕ) :
    ((offspringList x i).count k : ℝ≥0∞) =
      ∑ ℓ ∈ Finset.Icc 1 (urnColorsAtZeroTime x i),
        if urnDrawCountAtZeroTime x i ℓ = k then 1 else 0 := by
  unfold offspringList
  generalize urnColorsAtZeroTime x i = N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.count_append,
      List.count_singleton, Nat.cast_add, ih, Finset.sum_Icc_succ_top (Nat.succ_pos N)]
    congr 1
    simp [beq_iff_eq]

/-- Expected number of type-`k` children of a type-`i` particle equals `urnMatrixEntry`. -/
theorem offspringPMF_count_expectation (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i k : ℕ) :
    ∑' cs : List ℕ, offspringPMF ρ hρ ν i cs * (cs.count k : ℝ≥0∞) =
      urnMatrixEntry ρ hρ ν i k := by
  have hm_map : IsProbabilityMeasure ((urnTrajectory ρ hρ ν).map (fun x => offspringList x i)) :=
    ⟨by
      rw [Measure.map_apply (measurable_offspringList i) MeasurableSet.univ]
      unfold urnTrajectory urnTrajectoryFrom
      simp⟩
  have h1 : (∑' cs : List ℕ, offspringPMF ρ hρ ν i cs * (cs.count k : ℝ≥0∞)) =
      ∫⁻ cs, (cs.count k : ℝ≥0∞) ∂((urnTrajectory ρ hρ ν).map (fun x => offspringList x i)) := by
    rw [lintegral_countable']
    refine tsum_congr fun cs => ?_
    unfold offspringPMF
    rw [Measure.toPMF_apply _ cs, mul_comm]
  rw [h1, lintegral_map Measurable.of_discrete (measurable_offspringList i)]
  unfold urnMatrixEntry
  refine lintegral_congr fun x => ?_
  exact offspringList_count_eq_sum x i k

/-! ### One-step branching transition `bpStepPMF` and trajectory `bpTrajectory` -/

/-- One-generation transition of the multitype branching process on `List ℕ`:
each particle `i` in the current list independently produces offspring `cs ~ offspringPMF i`,
and all offspring lists are concatenated. -/
@[expose] noncomputable def bpStepPMF (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    List ℕ → PMF (List ℕ)
  | [] => PMF.pure []
  | i :: rest => (offspringPMF ρ hρ ν i).bind fun cs =>
      (bpStepPMF ρ hρ ν rest).map fun rs => cs ++ rs

/-- Trajectory law of the multitype branching process `Z` starting from a single type-`i` particle. -/
@[expose] noncomputable def bpTrajectory (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i : ℕ) :
    Measure (ℕ → List ℕ) :=
  trajFrom (bpStepPMF ρ hρ ν) [i]

instance bpTrajectory_isProbabilityMeasure (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i : ℕ) :
    IsProbabilityMeasure (bpTrajectory ρ hρ ν i) := by
  unfold bpTrajectory
  infer_instance

/-- One-step expected count of type `k` from state `s : List ℕ`. -/
theorem bpStepPMF_count_expectation (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (s : List ℕ) (k : ℕ) :
    ∑' s' : List ℕ, bpStepPMF ρ hρ ν s s' * (s'.count k : ℝ≥0∞) =
      (s.map fun i => urnMatrixEntry ρ hρ ν i k).sum := by
  induction s with
  | nil =>
    simp only [bpStepPMF, List.map_nil, List.sum_nil]
    rw [tsum_eq_single []]
    · simp
    · intro s' hs'
      simp [PMF.pure_apply, hs']
  | cons i rest ih =>
    simp only [bpStepPMF, List.map_cons, List.sum_cons]
    have hbind : ∀ s' : List ℕ,
        ((offspringPMF ρ hρ ν i).bind fun cs =>
            (bpStepPMF ρ hρ ν rest).map fun rs => cs ++ rs) s' * (s'.count k : ℝ≥0∞) =
          ∑' cs : List ℕ, offspringPMF ρ hρ ν i cs *
            ∑' rs : List ℕ, bpStepPMF ρ hρ ν rest rs *
              (if cs ++ rs = s' then (s'.count k : ℝ≥0∞) else 0) := by
      intro s'
      rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun cs => ?_
      rw [mul_assoc]
      refine congrArg (offspringPMF ρ hρ ν i cs * ·) ?_
      rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun rs => ?_
      by_cases h : cs ++ rs = s'
      · subst h; simp
      · have h' : s' ≠ cs ++ rs := Ne.symm h
        simp [h, h']
    simp_rw [hbind]
    rw [tsum_comm]
    have hswap1 : (∑' cs : List ℕ, ∑' s' : List ℕ, offspringPMF ρ hρ ν i cs *
          ∑' rs : List ℕ, bpStepPMF ρ hρ ν rest rs *
            (if cs ++ rs = s' then (s'.count k : ℝ≥0∞) else 0)) =
        ∑' cs : List ℕ, offspringPMF ρ hρ ν i cs *
          ∑' rs : List ℕ, bpStepPMF ρ hρ ν rest rs * ((cs ++ rs).count k : ℝ≥0∞) := by
      refine tsum_congr fun cs => ?_
      calc (∑' s' : List ℕ, offspringPMF ρ hρ ν i cs *
              ∑' rs : List ℕ, bpStepPMF ρ hρ ν rest rs *
                (if cs ++ rs = s' then (s'.count k : ℝ≥0∞) else 0))
          = offspringPMF ρ hρ ν i cs *
              ∑' s' : List ℕ, ∑' rs : List ℕ, bpStepPMF ρ hρ ν rest rs *
                (if cs ++ rs = s' then (s'.count k : ℝ≥0∞) else 0) := by
            rw [ENNReal.tsum_mul_left]
        _ = offspringPMF ρ hρ ν i cs *
              ∑' rs : List ℕ, ∑' s' : List ℕ, bpStepPMF ρ hρ ν rest rs *
                (if cs ++ rs = s' then (s'.count k : ℝ≥0∞) else 0) := by
            rw [tsum_comm]
        _ = offspringPMF ρ hρ ν i cs *
              ∑' rs : List ℕ, bpStepPMF ρ hρ ν rest rs * ((cs ++ rs).count k : ℝ≥0∞) := by
            refine congrArg (offspringPMF ρ hρ ν i cs * ·) (tsum_congr fun rs => ?_)
            rw [ENNReal.tsum_mul_left]
            refine congrArg (bpStepPMF ρ hρ ν rest rs * ·) ?_
            rw [tsum_eq_single (cs ++ rs)]
            · simp
            · intro s' hs'
              exact ite_eq_right_iff.mpr fun h => absurd h.symm hs'
    rw [hswap1]
    have hsplit : ∀ cs : List ℕ,
        offspringPMF ρ hρ ν i cs *
            ∑' rs : List ℕ, bpStepPMF ρ hρ ν rest rs * ((cs ++ rs).count k : ℝ≥0∞) =
          offspringPMF ρ hρ ν i cs * (cs.count k : ℝ≥0∞) +
            offspringPMF ρ hρ ν i cs *
              ∑' rs : List ℕ, bpStepPMF ρ hρ ν rest rs * (rs.count k : ℝ≥0∞) := by
      intro cs
      have hadd : ∀ rs : List ℕ,
          bpStepPMF ρ hρ ν rest rs * ((cs ++ rs).count k : ℝ≥0∞) =
            bpStepPMF ρ hρ ν rest rs * (cs.count k : ℝ≥0∞) +
              bpStepPMF ρ hρ ν rest rs * (rs.count k : ℝ≥0∞) := by
        intro rs
        rw [List.count_append, Nat.cast_add, left_distrib]
      simp_rw [hadd, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
        ENNReal.tsum_mul_right, (bpStepPMF ρ hρ ν rest).tsum_coe, one_mul, left_distrib]
    simp_rw [hsplit, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
      ENNReal.tsum_mul_right, (offspringPMF ρ hρ ν i).tsum_coe, one_mul,
      offspringPMF_count_expectation, ih]

private lemma list_map_sum_eq_tsum_count (s : List ℕ) (f : ℕ → ℝ≥0∞) :
    (s.map f).sum = ∑' k : ℕ, (s.count k : ℝ≥0∞) * f k := by
  induction s with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hterm : ∀ k : ℕ,
        (((a :: rest).count k : ℝ≥0∞) * f k) =
          (if k = a then f a else 0) + (rest.count k : ℝ≥0∞) * f k := by
      intro k
      rw [List.count_cons, Nat.cast_add, right_distrib, add_comm]
      congr 1
      by_cases h : a = k
      · subst h; simp
      · have h' : k ≠ a := Ne.symm h
        simp [h, h']
    simp_rw [hterm, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    congr 1
    rw [tsum_eq_single a]
    · simp
    · intro k hk
      exact ite_eq_right_iff.mpr fun h => absurd h hk

private lemma urnMatrixPow_succ_left (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (n i k : ℕ) :
    urnMatrixPow ρ hρ ν (n + 1) i k =
      ∑' j : ℕ, urnMatrixEntry ρ hρ ν i j * urnMatrixPow ρ hρ ν n j k := by
  induction n generalizing i k with
  | zero =>
    simp only [urnMatrixPow_succ, urnMatrixPow_zero]
    have hL : (∑' j : ℕ, (if i = j then 1 else 0) * urnMatrixEntry ρ hρ ν j k) =
        urnMatrixEntry ρ hρ ν i k := by
      rw [tsum_eq_single i]
      · simp
      · intro j hj
        simp [Ne.symm hj]
    have hR : (∑' j : ℕ, urnMatrixEntry ρ hρ ν i j * (if j = k then 1 else 0)) =
        urnMatrixEntry ρ hρ ν i k := by
      rw [tsum_eq_single k]
      · simp
      · intro j hj
        exact mul_eq_zero.mpr (Or.inr (ite_eq_right_iff.mpr fun h => absurd h hj))
    rw [hL, hR]
  | succ n ih =>
    rw [urnMatrixPow_succ]
    have h1 : ∀ j : ℕ,
        urnMatrixPow ρ hρ ν (n + 1) i j * urnMatrixEntry ρ hρ ν j k =
          ∑' m : ℕ, urnMatrixEntry ρ hρ ν i m *
            (urnMatrixPow ρ hρ ν n m j * urnMatrixEntry ρ hρ ν j k) := by
      intro j
      rw [ih i j, ← ENNReal.tsum_mul_right]
      congr 1
      ext m
      ring
    simp_rw [h1]
    rw [tsum_comm]
    refine tsum_congr fun m => ?_
    rw [urnMatrixPow_succ, ENNReal.tsum_mul_left]

/-- Generation-`n` expected count of type `k` starting from any state `s : List ℕ`. -/
theorem trajFrom_bp_count_expectation (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (n : ℕ) (s : List ℕ) (k : ℕ) :
    ∫⁻ Z, ((Z n).count k : ℝ≥0∞) ∂(trajFrom (bpStepPMF ρ hρ ν) s) =
      (s.map fun i => urnMatrixPow ρ hρ ν n i k).sum := by
  induction n generalizing s with
  | zero =>
    have hae : ∀ᵐ Z ∂(trajFrom (bpStepPMF ρ hρ ν) s),
        ((Z 0).count k : ℝ≥0∞) = (s.count k : ℝ≥0∞) := by
      filter_upwards [trajFrom_ae_zero (bpStepPMF ρ hρ ν) s] with Z hZ0
      rw [hZ0]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
    clear hae
    induction s with
    | nil => simp
    | cons a rest ih' =>
      simp only [List.map_cons, List.sum_cons, urnMatrixPow_zero, List.count_cons, Nat.cast_add,
        ih']
      by_cases h : a = k
      · subst h; simp [add_comm]
      · simp [h]
  | succ n ih =>
    have hm_succ : Measurable fun Z : ℕ → List ℕ => ((Z (n + 1)).count k : ℝ≥0∞) :=
      (Measurable.of_discrete (f := fun L : List ℕ => (L.count k : ℝ≥0∞))).comp
        (measurable_pi_apply (n + 1))
    rw [lintegral_trajFrom (bpStepPMF ρ hρ ν) s hm_succ]
    have hinner : ∀ s₁ : List ℕ,
        (∫⁻ Y, (((mcCons s Y) (n + 1)).count k : ℝ≥0∞) ∂(trajFrom (bpStepPMF ρ hρ ν) s₁)) =
          (s₁.map fun j => urnMatrixPow ρ hρ ν n j k).sum := by
      intro s₁
      exact ih s₁
    simp_rw [hinner, list_map_sum_eq_tsum_count _ (fun j => urnMatrixPow ρ hρ ν n j k),
      ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    have hswap : ∀ j : ℕ,
        (∑' s₁ : List ℕ, bpStepPMF ρ hρ ν s s₁ *
            ((s₁.count j : ℝ≥0∞) * urnMatrixPow ρ hρ ν n j k)) =
          (s.map fun i => urnMatrixEntry ρ hρ ν i j * urnMatrixPow ρ hρ ν n j k).sum := by
      intro j
      have hmul : ∀ s₁ : List ℕ,
          bpStepPMF ρ hρ ν s s₁ * ((s₁.count j : ℝ≥0∞) * urnMatrixPow ρ hρ ν n j k) =
            (bpStepPMF ρ hρ ν s s₁ * (s₁.count j : ℝ≥0∞)) * urnMatrixPow ρ hρ ν n j k := by
        intro s₁; ring
      simp_rw [hmul, ENNReal.tsum_mul_right, bpStepPMF_count_expectation]
      clear hm_succ hinner hmul
      induction s with
      | nil => simp
      | cons a rest ihr =>
        simp only [List.map_cons, List.sum_cons, right_distrib, ihr]
    simp_rw [hswap]
    clear hswap hinner
    induction s with
    | nil => simp
    | cons a rest ihr =>
      simp only [List.map_cons, List.sum_cons,
        Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, ihr]
      congr 1
      exact (urnMatrixPow_succ_left ρ hρ ν n a k).symm

/-- Generation-`n` expected count of type `k` in `bpTrajectory`:
`E_i[Z_n(k)] = urnMatrixPow ρ hρ ν n i k`. -/
theorem bpTrajectory_count_expectation (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (n i k : ℕ) :
    ∫⁻ Z, ((Z n).count k : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) =
      urnMatrixPow ρ hρ ν n i k := by
  unfold bpTrajectory
  simpa using trajFrom_bp_count_expectation ρ hρ ν n [i] k

/-! ### Transfer of subcritical and critical bounds to `Z` -/

private lemma list_length_eq_tsum_count (L : List ℕ) :
    (L.length : ℝ≥0∞) = ∑' k : ℕ, (L.count k : ℝ≥0∞) := by
  simpa using list_map_sum_eq_tsum_count L (fun _ => (1 : ℝ≥0∞))

private lemma list_sum_eq_tsum_mul_count (L : List ℕ) :
    (L.sum : ℝ≥0∞) = ∑' k : ℕ, (k : ℝ≥0∞) * (L.count k : ℝ≥0∞) := by
  have h : (L.sum : ℝ≥0∞) = (L.map fun k : ℕ => (k : ℝ≥0∞)).sum := by
    induction L with
    | nil => simp
    | cons a rest ih => simp [ih]
  rw [h, list_map_sum_eq_tsum_count]
  refine tsum_congr fun k => mul_comm _ _
/-- Expected value of the sum of types in generation `n`, started from type `i`. -/
theorem bpTrajectory_sum_expectation (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (n i : ℕ) :
    ∫⁻ Z, ((Z n).sum : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) =
      ∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν n i k := by
  have hmeas : ∀ k : ℕ, Measurable fun Z : ℕ → List ℕ =>
      ((Z n).count k : ℝ≥0∞) := fun k =>
    (Measurable.of_discrete (f := fun L : List ℕ => (L.count k : ℝ≥0∞))).comp
      (measurable_pi_apply n)
  have hcongr : ∀ Z : ℕ → List ℕ,
      ((Z n).sum : ℝ≥0∞) =
        ∑' k : ℕ, (k : ℝ≥0∞) * ((Z n).count k : ℝ≥0∞) := fun Z =>
    list_sum_eq_tsum_mul_count (Z n)
  calc ∫⁻ Z, ((Z n).sum : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i)
      = ∫⁻ Z, (∑' k : ℕ, (k : ℝ≥0∞) * ((Z n).count k : ℝ≥0∞))
          ∂(bpTrajectory ρ hρ ν i) := lintegral_congr fun Z => hcongr Z
    _ = ∑' k : ℕ, ∫⁻ Z, (k : ℝ≥0∞) * ((Z n).count k : ℝ≥0∞)
          ∂(bpTrajectory ρ hρ ν i) := by
        refine lintegral_tsum fun k => ?_
        exact (measurable_const.mul (hmeas k)).aemeasurable
    _ = ∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν n i k := by
        refine tsum_congr fun k => ?_
        have hk := lintegral_const_mul (μ := bpTrajectory ρ hρ ν i)
          (r := (k : ℝ≥0∞)) (f := fun Z : ℕ → List ℕ => ((Z n).count k : ℝ≥0∞)) (hmeas k)
        rw [hk, bpTrajectory_count_expectation]


/-- Subcritical (`1 + 2 * νMean < ρ`): finite expected total progeny of `Z`. -/
theorem subcritical_bp_expected_total_progeny_lt_top {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hsub : 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (i : ℕ) :
    ∫⁻ Z, (∑' n : ℕ, ((Z n).length : ℝ≥0∞)) ∂(bpTrajectory ρ hρ ν i) < ⊤ := by
  have hm_len : ∀ n : ℕ, Measurable fun Z : ℕ → List ℕ => ((Z n).length : ℝ≥0∞) := fun n =>
    (Measurable.of_discrete (f := fun L : List ℕ => (L.length : ℝ≥0∞))).comp
      (measurable_pi_apply n)
  have hm_cnt : ∀ n k : ℕ, Measurable fun Z : ℕ → List ℕ => ((Z n).count k : ℝ≥0∞) := fun n k =>
    (Measurable.of_discrete (f := fun L : List ℕ => (L.count k : ℝ≥0∞))).comp
      (measurable_pi_apply n)
  rw [lintegral_tsum fun n => (hm_len n).aemeasurable]
  have hlen : ∀ n : ℕ,
      ∫⁻ Z, ((Z n).length : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) =
        ∑' k : ℕ, urnMatrixPow ρ hρ ν n i k := by
    intro n
    have hcongr : ∫⁻ Z, ((Z n).length : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) =
        ∫⁻ Z, (∑' k : ℕ, ((Z n).count k : ℝ≥0∞)) ∂(bpTrajectory ρ hρ ν i) :=
      lintegral_congr fun Z => list_length_eq_tsum_count (Z n)
    rw [hcongr, lintegral_tsum fun k => (hm_cnt n k).aemeasurable]
    exact tsum_congr fun k => bpTrajectory_count_expectation ρ hρ ν n i k
  simp_rw [hlen]
  exact subcritical_tsum_urnMatrixPow_lt_top hρ hν_summ hsub i

/-- Subcritical (`1 + 2 * νMean < ρ`): almost sure extinction of `Z`. -/
theorem subcritical_bp_ae_extinction {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hsub : 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (i : ℕ) :
    ∀ᵐ Z ∂(bpTrajectory ρ hρ ν i), ∃ n : ℕ, Z n = [] := by
  have hlt := subcritical_bp_expected_total_progeny_lt_top hρ hν_summ hsub i
  have hmeas_sum : Measurable fun Z : ℕ → List ℕ => ∑' n : ℕ, ((Z n).length : ℝ≥0∞) := by
    have heq : (fun Z : ℕ → List ℕ => ∑' n : ℕ, ((Z n).length : ℝ≥0∞)) =
        fun Z => ⨆ N : ℕ, ∑ n ∈ Finset.range N, ((Z n).length : ℝ≥0∞) := by
      ext Z; exact ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ =>
      (Measurable.of_discrete (f := fun L : List ℕ => (L.length : ℝ≥0∞))).comp
        (measurable_pi_apply n)
  have hae_fin : ∀ᵐ Z ∂(bpTrajectory ρ hρ ν i),
      (∑' n : ℕ, ((Z n).length : ℝ≥0∞)) < ⊤ :=
    ae_lt_top hmeas_sum hlt.ne
  filter_upwards [hae_fin] with Z hZ
  by_contra hno
  push Not at hno
  have hge1 : ∀ n : ℕ, (1 : ℝ≥0∞) ≤ ((Z n).length : ℝ≥0∞) := by
    intro n
    have hpos : 1 ≤ (Z n).length := List.length_pos_of_ne_nil (hno n)
    exact_mod_cast hpos
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hZ.ne
  have hle : (N : ℝ≥0∞) ≤ ∑' n : ℕ, ((Z n).length : ℝ≥0∞) := by
    have hs : Summable fun n : ℕ => ((Z n).length : ℝ≥0∞) := CompleteLattice.summable
    calc (N : ℝ≥0∞)
        = ∑ _ ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ n ∈ Finset.range N, ((Z n).length : ℝ≥0∞) :=
          Finset.sum_le_sum fun n _ => hge1 n
      _ ≤ ∑' n : ℕ, ((Z n).length : ℝ≥0∞) :=
          hs.sum_le_tsum (Finset.range N) (fun _ _ => bot_le)
  exact not_lt_of_ge hle hN

/-- Subcritical (`1 + 2 * νMean < ρ`): finite expected total local time of `Z`. -/
theorem subcritical_bp_expected_total_localTime_lt_top {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hsub : 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (i : ℕ) :
    ∫⁻ Z, (∑' n : ℕ, ((Z n).sum : ℝ≥0∞)) ∂(bpTrajectory ρ hρ ν i) < ⊤ := by
  have hm_sum : ∀ n : ℕ, Measurable fun Z : ℕ → List ℕ => ((Z n).sum : ℝ≥0∞) := fun n =>
    (Measurable.of_discrete (f := fun L : List ℕ => (L.sum : ℝ≥0∞))).comp
      (measurable_pi_apply n)
  have hm_mul : ∀ n k : ℕ, Measurable fun Z : ℕ → List ℕ =>
      (k : ℝ≥0∞) * ((Z n).count k : ℝ≥0∞) := fun n k =>
    (Measurable.of_discrete (f := fun L : List ℕ => (k : ℝ≥0∞) * (L.count k : ℝ≥0∞))).comp
      (measurable_pi_apply n)
  have hm_cnt : ∀ n k : ℕ, Measurable fun Z : ℕ → List ℕ => ((Z n).count k : ℝ≥0∞) := fun n k =>
    (Measurable.of_discrete (f := fun L : List ℕ => (L.count k : ℝ≥0∞))).comp
      (measurable_pi_apply n)
  rw [lintegral_tsum fun n => (hm_sum n).aemeasurable]
  have hsum : ∀ n : ℕ,
      ∫⁻ Z, ((Z n).sum : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) =
        ∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν n i k := by
    intro n
    have hcongr : ∫⁻ Z, ((Z n).sum : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) =
        ∫⁻ Z, (∑' k : ℕ, (k : ℝ≥0∞) * ((Z n).count k : ℝ≥0∞)) ∂(bpTrajectory ρ hρ ν i) :=
      lintegral_congr fun Z => list_sum_eq_tsum_mul_count (Z n)
    rw [hcongr, lintegral_tsum fun k => (hm_mul n k).aemeasurable]
    refine tsum_congr fun k => ?_
    rw [lintegral_const_mul _ (hm_cnt n k), bpTrajectory_count_expectation]
  simp_rw [hsum]
  exact subcritical_tsum_mul_urnMatrixPow_lt_top hρ hν_summ hsub i

/-- Critical (`ρ = 1 + 2 * νMean`, `0 < νMean`): uniform-in-`n` bound on expected
generation-`n` progeny of `Z`. -/
theorem critical_bp_expected_progeny_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) (n i : ℕ) :
    ∫⁻ Z, ((Z n).length : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) ≤
      ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) := by
  have hcongr : ∫⁻ Z, ((Z n).length : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) =
      ∫⁻ Z, (∑' k : ℕ, ((Z n).count k : ℝ≥0∞)) ∂(bpTrajectory ρ hρ ν i) :=
    lintegral_congr fun Z => list_length_eq_tsum_count (Z n)
  have hm_cnt : ∀ k : ℕ, Measurable fun Z : ℕ → List ℕ => ((Z n).count k : ℝ≥0∞) := fun k =>
    (Measurable.of_discrete (f := fun L : List ℕ => (L.count k : ℝ≥0∞))).comp
      (measurable_pi_apply n)
  rw [hcongr, lintegral_tsum fun k => (hm_cnt k).aemeasurable]
  simp_rw [bpTrajectory_count_expectation]
  exact critical_tsum_urnMatrixPow_le hρ hν_summ hν_pos hcrit n i

/-- Critical (`ρ = 1 + 2 * νMean`, `0 < νMean`): uniform-in-`n` bound on expected
generation-`n` local time of `Z`. -/
theorem critical_bp_expected_localTime_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) (n i : ℕ) :
    ∫⁻ Z, ((Z n).sum : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) ≤
      ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1) ^ 2) := by
  have hcongr : ∫⁻ Z, ((Z n).sum : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) =
      ∫⁻ Z, (∑' k : ℕ, (k : ℝ≥0∞) * ((Z n).count k : ℝ≥0∞)) ∂(bpTrajectory ρ hρ ν i) :=
    lintegral_congr fun Z => list_sum_eq_tsum_mul_count (Z n)
  have hm_mul : ∀ k : ℕ, Measurable fun Z : ℕ → List ℕ =>
      (k : ℝ≥0∞) * ((Z n).count k : ℝ≥0∞) := fun k =>
    (Measurable.of_discrete (f := fun L : List ℕ => (k : ℝ≥0∞) * (L.count k : ℝ≥0∞))).comp
      (measurable_pi_apply n)
  have hm_cnt : ∀ k : ℕ, Measurable fun Z : ℕ → List ℕ => ((Z n).count k : ℝ≥0∞) := fun k =>
    (Measurable.of_discrete (f := fun L : List ℕ => (L.count k : ℝ≥0∞))).comp
      (measurable_pi_apply n)
  rw [hcongr, lintegral_tsum fun k => (hm_mul k).aemeasurable]
  have hterm : ∀ k : ℕ,
      ∫⁻ Z, (k : ℝ≥0∞) * ((Z n).count k : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) =
        (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν n i k := fun k => by
    rw [lintegral_const_mul _ (hm_cnt k), bpTrajectory_count_expectation]
  simp_rw [hterm]
  exact critical_tsum_mul_urnMatrixPow_le hρ hν_summ hν_pos hcrit n i

/-! ### Milestone 3A: Critical almost sure extinction (`critical_bp_ae_extinction`) -/

private lemma urnTrajectoryFrom_all_zero_draws_pos {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} :
    ∀ (i : ℕ) (u : UrnState) (d : ℕ),
      0 < (urnTrajectoryFrom ρ hρ ν (u, d))
        {x | ∀ m ∈ Finset.Icc 1 i, (x m).2 = 0} := by
  intro i
  induction i with
  | zero =>
    intro u d
    have hset : {x : ℕ → UrnState × ℕ | ∀ m ∈ Finset.Icc 1 0, (x m).2 = 0} = Set.univ := by
      ext x; simp
    rw [hset]
    unfold urnTrajectoryFrom
    simp
  | succ i ih =>
    intro u d
    have hν_pos : ∃ j : ℕ, 0 < ν j := by
      by_contra h
      push Not at h
      have h0 : ∀ j : ℕ, ν j = 0 := fun j => le_antisymm (h j) bot_le
      have hsum := ν.tsum_coe
      simp [h0] at hsum
    rcases hν_pos with ⟨j, hj⟩
    have hset : MeasurableSet {x : ℕ → UrnState × ℕ |
        ∀ m ∈ Finset.Icc 1 (i + 1), (x m).2 = 0} := by
      have heq : {x : ℕ → UrnState × ℕ | ∀ m ∈ Finset.Icc 1 (i + 1), (x m).2 = 0} =
          ⋂ m ∈ Finset.Icc 1 (i + 1), {x | (x m).2 = 0} := by ext x; simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun m _ =>
        (measurable_snd.comp (measurable_pi_apply m)) (measurableSet_singleton 0)
    let ind : (ℕ → UrnState × ℕ) → ℝ≥0∞ :=
      ({x : ℕ → UrnState × ℕ | ∀ m ∈ Finset.Icc 1 (i + 1), (x m).2 = 0}).indicator (fun _ => 1)
    have hmeas : Measurable ind := measurable_const.indicator hset
    have hμ : (urnTrajectoryFrom ρ hρ ν (u, d))
          {x | ∀ m ∈ Finset.Icc 1 (i + 1), (x m).2 = 0} =
        ∫⁻ x, ind x ∂(urnTrajectoryFrom ρ hρ ν (u, d)) := by
      rw [← lintegral_indicator_one hset]
      rfl
    rw [hμ, lintegral_urnTrajectoryFrom ρ hρ ν (u, d) hmeas]
    let c₀ : Fin (addColors j u).colors := ⟨0, by have := (addColors j u).one_le; omega⟩
    let s₁ : UrnState × ℕ := (addColors j u, 0)
    have hle : urnStepPMF ρ hρ ν u s₁ *
          (∫⁻ y, ind (urnCons (u, d) y) ∂(urnTrajectoryFrom ρ hρ ν s₁)) ≤
        ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
          ∫⁻ y, ind (urnCons (u, d) y) ∂(urnTrajectoryFrom ρ hρ ν s') :=
      le_tsum (fun s' => urnStepPMF ρ hρ ν u s' *
        ∫⁻ y, ind (urnCons (u, d) y) ∂(urnTrajectoryFrom ρ hρ ν s')) s₁
    refine lt_of_lt_of_le ?_ hle
    have hstep_pos : 0 < urnStepPMF ρ hρ ν u s₁ := by
      unfold urnStepPMF
      rw [PMF.bind_apply]
      have hterm : ν j * (PMF.map (fun i' : Fin (addColors j u).colors =>
          (addColors j u, i'.val)) (urnDraw ρ hρ (addColors j u))) s₁ ≤
          ∑' j' : ℕ, ν j' * (PMF.map (fun i' : Fin (addColors j' u).colors =>
            (addColors j' u, i'.val)) (urnDraw ρ hρ (addColors j' u))) s₁ :=
        le_tsum (fun j' => ν j' * (PMF.map (fun i' : Fin (addColors j' u).colors =>
          (addColors j' u, i'.val)) (urnDraw ρ hρ (addColors j' u))) s₁) j
      refine lt_of_lt_of_le (ENNReal.mul_pos hj.ne' ?_) hterm
      rw [PMF.map_apply]
      classical
      have hc_le : urnDraw ρ hρ (addColors j u) c₀ ≤
          ∑' c : Fin (addColors j u).colors,
            if s₁ = (addColors j u, c.val) then urnDraw ρ hρ (addColors j u) c else 0 := by
        have hle' := le_tsum (fun c : Fin (addColors j u).colors =>
          if s₁ = (addColors j u, c.val) then urnDraw ρ hρ (addColors j u) c else 0) c₀
        simpa [s₁, c₀] using hle'
      convert (lt_of_lt_of_le ?_ hc_le).ne'
      dsimp only [c₀]
      rw [urnDraw_zero]
      have htot_pos : 0 < urnTotal ρ (addColors j u) := by
        unfold urnTotal
        positivity
      refine ENNReal.div_pos (ENNReal.ofReal_pos.mpr hρ).ne' ?_
      unfold urnTotal
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.natCast_ne_top _⟩
    have hint_pos : 0 < ∫⁻ y, ind (urnCons (u, d) y) ∂(urnTrajectoryFrom ρ hρ ν s₁) := by
      have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν s₁
      let ind_i : (ℕ → UrnState × ℕ) → ℝ≥0∞ :=
        ({y : ℕ → UrnState × ℕ | ∀ m ∈ Finset.Icc 1 i, (y m).2 = 0}).indicator (fun _ => 1)
      have hcongr : ∫⁻ y, ind (urnCons (u, d) y) ∂(urnTrajectoryFrom ρ hρ ν s₁) =
          ∫⁻ y, ind_i y ∂(urnTrajectoryFrom ρ hρ ν s₁) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae0] with y hy0
        have hy0_2 : (y 0).2 = 0 := congrArg Prod.snd hy0
        have hiff : (∀ m ∈ Finset.Icc 1 (i + 1), (urnCons (u, d) y m).2 = 0) ↔
            (∀ m ∈ Finset.Icc 1 i, (y m).2 = 0) := by
          constructor
          · intro h m hm
            rw [Finset.mem_Icc] at hm
            have hm' : m + 1 ∈ Finset.Icc 1 (i + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            exact h (m + 1) hm'
          · intro h m hm
            rw [Finset.mem_Icc] at hm
            rcases m with _ | m'
            · omega
            · rcases m' with _ | m''
              · exact hy0_2
              · exact h (m'' + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        dsimp only [ind, ind_i]
        by_cases hx : ∀ m ∈ Finset.Icc 1 i, (y m).2 = 0
        · rw [Set.indicator_of_mem (show urnCons (u, d) y ∈ _ from hiff.mpr hx),
            Set.indicator_of_mem (show y ∈ _ from hx)]
        · rw [Set.indicator_of_notMem (show urnCons (u, d) y ∉ _ from fun h => hx (hiff.mp h)),
            Set.indicator_of_notMem (show y ∉ _ from hx)]
      rw [hcongr]
      have hset_i : MeasurableSet {y : ℕ → UrnState × ℕ | ∀ m ∈ Finset.Icc 1 i, (y m).2 = 0} := by
        have heq : {y : ℕ → UrnState × ℕ | ∀ m ∈ Finset.Icc 1 i, (y m).2 = 0} =
            ⋂ m ∈ Finset.Icc 1 i, {y | (y m).2 = 0} := by ext y; simp
        rw [heq]
        exact Finset.measurableSet_biInter _ fun m _ =>
          (measurable_snd.comp (measurable_pi_apply m)) (measurableSet_singleton 0)
      have hμ' : (urnTrajectoryFrom ρ hρ ν s₁) {y | ∀ m ∈ Finset.Icc 1 i, (y m).2 = 0} =
          ∫⁻ y, ind_i y ∂(urnTrajectoryFrom ρ hρ ν s₁) := by
        rw [← lintegral_indicator_one hset_i]
        rfl
      rw [← hμ']
      exact ih (addColors j u) 0
    exact ENNReal.mul_pos hstep_pos.ne' hint_pos.ne'

/-- There is an all-zero offspring list of a type-`i` particle with positive probability. -/
lemma offspringPMF_all_zeros_pos (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i : ℕ) :
    ∃ cs : List ℕ, (∀ c ∈ cs, c = 0) ∧ 0 < offspringPMF ρ hρ ν i cs := by
  classical
  have hpos := urnTrajectoryFrom_all_zero_draws_pos hρ (ν := ν) i initialUrn 0
  have hsub : {x : ℕ → UrnState × ℕ | ∀ m ∈ Finset.Icc 1 i, (x m).2 = 0} ⊆
      {x : ℕ → UrnState × ℕ | ∀ c ∈ offspringList x i, c = 0} := by
    intro x hx c hc
    unfold offspringList at hc
    rw [List.mem_map] at hc
    rcases hc with ⟨m, hm, rfl⟩
    rw [List.mem_range] at hm
    unfold urnDrawCountAtZeroTime urnColorCount urnZeroTime
    have hzc : ∀ k ≤ i, urnZeroCount x k = k := by
      intro k hk
      unfold urnZeroCount
      have hfilt : (Finset.Icc 1 k).filter (fun m' => (x m').2 = 0) = Finset.Icc 1 k := by
        rw [Finset.filter_eq_self]
        intro m' hm'
        rw [Finset.mem_Icc] at hm'
        exact hx m' (Finset.mem_Icc.mpr ⟨hm'.1, hm'.2.trans hk⟩)
      rw [hfilt, Nat.card_Icc]
      omega
    have hex : ∃ n, urnZeroCount x n = i := ⟨i, hzc i le_rfl⟩
    have hfind : Nat.find hex = i := by
      refine le_antisymm (Nat.find_min' hex (hzc i le_rfl)) ?_
      by_contra hlt
      push Not at hlt
      have hspec := Nat.find_spec hex
      rw [hzc _ hlt.le] at hspec
      omega
    have hzt_untop : (urnZeroTime x i).untopD 0 = i := by
      unfold urnZeroTime
      have hfind : Nat.find hex = i := by
        refine le_antisymm (Nat.find_min' hex (hzc i le_rfl)) ?_
        by_contra hlt
        push Not at hlt
        have hspec := Nat.find_spec hex
        rw [hzc _ hlt.le] at hspec
        omega
      split_ifs
      change Nat.find _ = i
      exact hfind
    change (Finset.filter (fun m' => (x m').2 = m + 1)
      (Finset.Icc 1 ((urnZeroTime x i).untopD 0))).card = 0
    rw [hzt_untop]
    have hfilt0 : (Finset.Icc 1 i).filter (fun m' => (x m').2 = m + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m' hm'
      rw [Finset.mem_Icc] at hm'
      have h0 := hx m' (Finset.mem_Icc.mpr hm')
      omega
    rw [hfilt0, Finset.card_empty]
  have hmeas_all : MeasurableSet {x : ℕ → UrnState × ℕ | ∀ c ∈ offspringList x i, c = 0} :=
    (measurable_offspringList i) (MeasurableSet.of_discrete (s := {cs : List ℕ | ∀ c ∈ cs, c = 0}))
  have hpos_all : 0 < (urnTrajectory ρ hρ ν) {x | ∀ c ∈ offspringList x i, c = 0} :=
    lt_of_lt_of_le hpos (measure_mono hsub)
  have hmap_pos : 0 < ((urnTrajectory ρ hρ ν).map (fun x => offspringList x i))
      {cs : List ℕ | ∀ c ∈ cs, c = 0} := by
    rw [Measure.map_apply (measurable_offspringList i) MeasurableSet.of_discrete]
    exact hpos_all
  have hsum_pos : 0 < ∑' cs : List ℕ,
      if ∀ c ∈ cs, c = 0 then offspringPMF ρ hρ ν i cs else 0 := by
    have hmeas_map : ((urnTrajectory ρ hρ ν).map (fun x => offspringList x i))
        {cs : List ℕ | ∀ c ∈ cs, c = 0} =
        ∑' cs : List ℕ, if ∀ c ∈ cs, c = 0 then offspringPMF ρ hρ ν i cs else 0 := by
      have hm_map : IsProbabilityMeasure ((urnTrajectory ρ hρ ν).map (fun x => offspringList x i)) :=
        ⟨by
          rw [Measure.map_apply (measurable_offspringList i) MeasurableSet.univ]
          unfold urnTrajectory urnTrajectoryFrom
          simp⟩
      rw [← lintegral_indicator_one (MeasurableSet.of_discrete (s := {cs : List ℕ | ∀ c ∈ cs, c = 0})),
        lintegral_countable']
      refine tsum_congr fun cs => ?_
      unfold offspringPMF
      rw [Measure.toPMF_apply _ cs, mul_comm]
      by_cases hcs : ∀ c ∈ cs, c = 0
      · rw [Set.indicator_of_mem (show cs ∈ {cs : List ℕ | ∀ c ∈ cs, c = 0} from hcs),
          Pi.one_apply, mul_one, ite_eq_left_iff.mpr fun h => absurd hcs h]
      · rw [Set.indicator_of_notMem (show cs ∉ {cs : List ℕ | ∀ c ∈ cs, c = 0} from hcs),
          mul_zero, ite_eq_right_iff.mpr fun h => absurd h hcs]
    rwa [← hmeas_map]
  by_contra hnone
  push Not at hnone
  have hzero : (∑' cs : List ℕ, if ∀ c ∈ cs, c = 0 then offspringPMF ρ hρ ν i cs else 0) = 0 := by
    refine tsum_eq_zero_iff.mpr fun cs => ?_
    by_cases hcs : ∀ c ∈ cs, c = 0
    · have h0 := le_antisymm (hnone cs hcs) bot_le
      simp [h0]
    · simp [hcs]
  rw [hzero] at hsum_pos
  exact lt_irrefl 0 hsum_pos

/-- A type-`0` particle has no offspring: `offspringPMF 0 = pure []`. -/
lemma offspringPMF_zero_eq_pure (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    offspringPMF ρ hρ ν 0 = PMF.pure [] := by
  ext cs
  have hae : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), offspringList x 0 = [] := by
    filter_upwards [urnTrajectory_ae_zero ρ hρ ν] with x hx0
    simp [offspringList, urnColorsAtZeroTime, urnZeroTime_zero, hx0, initialUrn]
  have h1 : offspringPMF ρ hρ ν 0 [] = 1 := by
    have hm_map : IsProbabilityMeasure ((urnTrajectory ρ hρ ν).map (fun x => offspringList x 0)) :=
      ⟨by
        rw [Measure.map_apply (measurable_offspringList 0) MeasurableSet.univ]
        unfold urnTrajectory urnTrajectoryFrom
        simp⟩
    unfold offspringPMF
    rw [Measure.toPMF_apply _ [], Measure.map_apply (measurable_offspringList 0)
      (measurableSet_singleton [])]
    have hcomp : (urnTrajectory ρ hρ ν) ((fun x => offspringList x 0) ⁻¹' {[]})ᶜ = 0 := by
      have heq : ((fun x => offspringList x 0) ⁻¹' {[]})ᶜ =
          {x : ℕ → UrnState × ℕ | ¬ offspringList x 0 = []} := rfl
      rw [heq, ← ae_iff]
      exact hae
    have : IsProbabilityMeasure (urnTrajectory ρ hρ ν) := by
      unfold urnTrajectory urnTrajectoryFrom; infer_instance
    exact (prob_compl_eq_zero_iff ((measurable_offspringList 0) (measurableSet_singleton []))).mp hcomp
  by_cases hcs : cs = []
  · subst hcs; simp [h1]
  · have h0 : offspringPMF ρ hρ ν 0 cs = 0 := by
      by_contra hne
      have hsum : (1 : ℝ≥0∞) < offspringPMF ρ hρ ν 0 [] + offspringPMF ρ hρ ν 0 cs := by
        rw [h1]
        exact ENNReal.lt_add_right ENNReal.one_ne_top hne
      have hle : offspringPMF ρ hρ ν 0 [] + offspringPMF ρ hρ ν 0 cs ≤
          ∑' c : List ℕ, offspringPMF ρ hρ ν 0 c := by
        have hpair : ({[], cs} : Finset (List ℕ)).sum (offspringPMF ρ hρ ν 0) =
            offspringPMF ρ hρ ν 0 [] + offspringPMF ρ hρ ν 0 cs := by
          rw [Finset.sum_pair (Ne.symm hcs)]
        rw [← hpair]
        exact (CompleteLattice.summable (f := offspringPMF ρ hρ ν 0)).sum_le_tsum
          {[], cs} (fun _ _ => bot_le)
      rw [(offspringPMF ρ hρ ν 0).tsum_coe] at hle
      exact not_lt_of_ge hle hsum
    simp [PMF.pure_apply, hcs, h0]

/-- If every type in `s` is `0`, one branching step sends `s` to `[]` surely. -/
lemma bpStepPMF_all_zeros_eq_pure (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {s : List ℕ} (hs : ∀ c ∈ s, c = 0) :
    bpStepPMF ρ hρ ν s = PMF.pure [] := by
  induction s with
  | nil => rfl
  | cons a rest ih =>
    have ha : a = 0 := hs a List.mem_cons_self
    have hrest : ∀ c ∈ rest, c = 0 := fun c hc => hs c (List.mem_cons_of_mem _ hc)
    subst ha
    simp only [bpStepPMF, offspringPMF_zero_eq_pure, ih hrest, PMF.pure_bind, List.nil_append]
    ext cs
    simp only [PMF.map_apply, PMF.pure_apply]
    rw [tsum_eq_single []]
    · simp
    · intro a ha
      simp [ha]

/-- From any state there is an all-zero next state of positive probability. -/
lemma bpStepPMF_to_all_zeros_pos (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (s : List ℕ) :
    ∃ s₁ : List ℕ, (∀ c ∈ s₁, c = 0) ∧ 0 < bpStepPMF ρ hρ ν s s₁ := by
  induction s with
  | nil => exact ⟨[], fun _ hc => by simp at hc, by simp [bpStepPMF]⟩
  | cons i rest ih =>
    rcases offspringPMF_all_zeros_pos ρ hρ ν i with ⟨cs, hcs0, hcs_pos⟩
    rcases ih with ⟨rs, hrs0, hrs_pos⟩
    refine ⟨cs ++ rs, ?_, ?_⟩
    · intro c hc
      rw [List.mem_append] at hc
      rcases hc with hc | hc
      · exact hcs0 c hc
      · exact hrs0 c hc
    · simp only [bpStepPMF, PMF.bind_apply]
      have hle : offspringPMF ρ hρ ν i cs *
            (PMF.map (fun rs' => cs ++ rs') (bpStepPMF ρ hρ ν rest)) (cs ++ rs) ≤
          ∑' cs' : List ℕ, offspringPMF ρ hρ ν i cs' *
            (PMF.map (fun rs' => cs' ++ rs') (bpStepPMF ρ hρ ν rest)) (cs ++ rs) :=
        le_tsum (fun cs' => offspringPMF ρ hρ ν i cs' *
          (PMF.map (fun rs' => cs' ++ rs') (bpStepPMF ρ hρ ν rest)) (cs ++ rs)) cs
      refine lt_of_lt_of_le (ENNReal.mul_pos hcs_pos.ne' (lt_of_lt_of_le hrs_pos ?_).ne') hle
      rw [PMF.map_apply]
      convert le_tsum (fun rs' : List ℕ =>
        if cs ++ rs = cs ++ rs' then bpStepPMF ρ hρ ν rest rs' else 0) rs
      simp

private lemma trajFrom_bp_two_step_extinct_pos (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (s : List ℕ) :
    0 < (trajFrom (bpStepPMF ρ hρ ν) s) {Z | Z 2 = []} := by
  rcases bpStepPMF_to_all_zeros_pos ρ hρ ν s with ⟨s₁, hs₁0, hs₁_pos⟩
  have hset2 : MeasurableSet {Z : ℕ → List ℕ | Z 2 = ([] : List ℕ)} :=
    (measurable_pi_apply (X := fun _ : ℕ => List ℕ) 2) (measurableSet_singleton ([] : List ℕ))
  have hmeas2 : Measurable (fun Z : ℕ → List ℕ => if Z 2 = ([] : List ℕ) then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite hset2 measurable_const measurable_const
  have hμ : (trajFrom (bpStepPMF ρ hρ ν) s) {Z | Z 2 = ([] : List ℕ)} =
      ∫⁻ Z, (if Z 2 = ([] : List ℕ) then (1 : ℝ≥0∞) else 0) ∂(trajFrom (bpStepPMF ρ hρ ν) s) := by
    rw [← lintegral_indicator_one hset2]
    refine lintegral_congr fun Z => ?_
    by_cases hZ : Z 2 = []
    · have hmem : Z ∈ {Z : ℕ → List ℕ | Z 2 = []} := hZ
      rw [Set.indicator_of_mem hmem]
      exact (ite_eq_left_iff.mpr fun h => absurd hZ h).symm
    · have hnot : Z ∉ {Z : ℕ → List ℕ | Z 2 = []} := hZ
      rw [Set.indicator_of_notMem hnot]
      exact (ite_eq_right_iff.mpr fun h => absurd h hZ).symm
  rw [hμ, lintegral_trajFrom (bpStepPMF ρ hρ ν) s hmeas2]
  have hle : bpStepPMF ρ hρ ν s s₁ *
        (∫⁻ Y, (if mcCons s Y 2 = [] then (1 : ℝ≥0∞) else 0)
          ∂(trajFrom (bpStepPMF ρ hρ ν) s₁)) ≤
      ∑' s' : List ℕ, bpStepPMF ρ hρ ν s s' *
        (∫⁻ Y, (if mcCons s Y 2 = [] then (1 : ℝ≥0∞) else 0)
          ∂(trajFrom (bpStepPMF ρ hρ ν) s')) :=
    le_tsum (fun s' => bpStepPMF ρ hρ ν s s' *
      ∫⁻ Y, (if mcCons s Y 2 = [] then (1 : ℝ≥0∞) else 0)
        ∂(trajFrom (bpStepPMF ρ hρ ν) s')) s₁
  refine lt_of_lt_of_le ?_ hle
  have hmeas1 : Measurable (fun Y : ℕ → List ℕ => if Y 1 = ([] : List ℕ) then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite
      ((measurable_pi_apply (X := fun _ : ℕ => List ℕ) 1) (measurableSet_singleton ([] : List ℕ)))
      measurable_const measurable_const
  have hstep2 : (∫⁻ Y, (if mcCons s Y 2 = [] then (1 : ℝ≥0∞) else 0)
        ∂(trajFrom (bpStepPMF ρ hρ ν) s₁)) = 1 := by
    change ∫⁻ Y, (if Y 1 = [] then (1 : ℝ≥0∞) else 0) ∂(trajFrom (bpStepPMF ρ hρ ν) s₁) = 1
    rw [lintegral_trajFrom (bpStepPMF ρ hρ ν) s₁ hmeas1,
      bpStepPMF_all_zeros_eq_pure ρ hρ ν hs₁0, tsum_eq_single []]
    · simp only [PMF.pure_apply, ↓reduceIte, one_mul]
      have hae : ∀ᵐ W ∂(trajFrom (bpStepPMF ρ hρ ν) []),
          (if mcCons s₁ W 1 = [] then (1 : ℝ≥0∞) else 0) = 1 := by
        filter_upwards [trajFrom_ae_zero (bpStepPMF ρ hρ ν) []] with W hW
        change (if W 0 = [] then (1 : ℝ≥0∞) else 0) = 1
        simp [hW]
      rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
    · intro s₂ hs₂
      simp [PMF.pure_apply, hs₂]
  rw [hstep2, mul_one]
  exact hs₁_pos

private def bpBox (M : ℕ) : Set (List ℕ) :=
  {s : List ℕ | s.length + s.sum ≤ M}

private lemma bpBox_finite (M : ℕ) : (bpBox M).Finite := by
  induction M with
  | zero =>
    have hsub : bpBox 0 ⊆ {[]} := by
      intro s hs
      have hlen : s.length = 0 := by
        unfold bpBox at hs
        rw [Set.mem_ofPred_eq] at hs
        omega
      exact List.length_eq_zero_iff.mp hlen
    exact (Set.finite_singleton []).subset hsub
  | succ M ih =>
    have hsub : bpBox (M + 1) ⊆
        {[]} ∪ ⋃ a ∈ Finset.range (M + 1), (fun s => a :: s) '' bpBox M := by
      intro s hs
      cases s with
      | nil => exact Or.inl rfl
      | cons a rest =>
        refine Or.inr (Set.mem_iUnion₂.mpr ⟨a, Finset.mem_range.mpr ?_, rest, ?_, rfl⟩)
        · unfold bpBox at hs
          rw [Set.mem_ofPred_eq, List.length_cons, List.sum_cons] at hs
          omega
        · unfold bpBox at hs ⊢
          rw [Set.mem_ofPred_eq, List.length_cons, List.sum_cons] at hs
          rw [Set.mem_ofPred_eq]
          omega
    refine (Set.Finite.union (Set.finite_singleton []) ?_).subset hsub
    exact (Finset.finite_toSet _).biUnion fun a _ => ih.image _

private lemma bpBox_unif_extinct_pos (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (M : ℕ) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≤ 1 ∧
      ∀ s ∈ bpBox M, δ ≤ (trajFrom (bpStepPMF ρ hρ ν) s) {Z | Z 2 = []} := by
  let hfin := (bpBox_finite M).toFinset
  have hne : hfin.Nonempty := by
    refine ⟨[], ?_⟩
    dsimp only [hfin]
    rw [Set.Finite.mem_toFinset]
    simp [bpBox]
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := hfin.exists_min_image
    (fun s => (trajFrom (bpStepPMF ρ hρ ν) s) {Z | Z 2 = []}) hne
  refine ⟨(trajFrom (bpStepPMF ρ hρ ν) s₀) {Z | Z 2 = []},
    trajFrom_bp_two_step_extinct_pos ρ hρ ν s₀, prob_le_one, fun s hs => ?_⟩
  exact hs₀_min s (by dsimp only [hfin]; exact (Set.Finite.mem_toFinset _).mpr hs)

private noncomputable def bpVisitTime (M : ℕ) : ℕ → (ℕ → List ℕ) → WithTop ℕ
  | 0, Z => by
    classical
    exact if h : ∃ t, Z t ∈ bpBox M then (Nat.find h : WithTop ℕ) else ⊤
  | m + 1, Z => by
    classical
    exact match bpVisitTime M m Z with
    | ⊤ => ⊤
    | (t₀ : ℕ) => if h : ∃ t, t₀ + 2 ≤ t ∧ Z t ∈ bpBox M then (Nat.find h : WithTop ℕ) else ⊤

private lemma bpVisitTime_eq_iff_frestrictLe (M m t : ℕ) :
    ∃ p : (Π _ : Finset.Iic t, List ℕ) → Prop,
      ∀ Z : ℕ → List ℕ, bpVisitTime M m Z = (t : WithTop ℕ) ↔ p (Preorder.frestrictLe t Z) := by
  induction m generalizing t with
  | zero =>
    classical
    refine ⟨fun f => f ⟨t, Finset.mem_Iic.mpr le_rfl⟩ ∈ bpBox M ∧
        ∀ k (hk : k < t), f ⟨k, Finset.mem_Iic.mpr hk.le⟩ ∉ bpBox M, fun Z => ?_⟩
    unfold bpVisitTime
    constructor
    · intro h
      split_ifs at h with hex
      · have hfind : Nat.find hex = t := WithTop.coe_inj.mp h
        have hspec := Nat.find_spec hex
        rw [hfind] at hspec
        refine ⟨hspec, fun k hk => ?_⟩
        exact Nat.find_min hex (hfind ▸ hk)
      · exact absurd h WithTop.top_ne_coe
    · rintro ⟨ht, hk⟩
      split_ifs with h'
      · congr 1
        refine le_antisymm (Nat.find_min' h' ht) ?_
        by_contra hlt
        push Not at hlt
        exact hk (Nat.find h') hlt (Nat.find_spec h')
      · exact absurd ⟨t, ht⟩ h'
  | succ m ih =>
    classical
    choose p hp using ih
    refine ⟨fun f => ∃ t₀ : ℕ, ∃ ht₀ : t₀ + 2 ≤ t,
        p t₀ (fun ⟨k, hk⟩ => f ⟨k, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hk).trans (by omega))⟩) ∧
        f ⟨t, Finset.mem_Iic.mpr le_rfl⟩ ∈ bpBox M ∧
        ∀ k (hk1 : t₀ + 2 ≤ k) (hk2 : k < t),
          f ⟨k, Finset.mem_Iic.mpr hk2.le⟩ ∉ bpBox M, fun Z => ?_⟩
    unfold bpVisitTime
    constructor
    · intro h
      rcases eq_or_ne (bpVisitTime M m Z) ⊤ with htop | hfin
      · rw [htop] at h
        exact absurd h WithTop.top_ne_coe
      · obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp hfin
        rw [← ht₀] at h
        dsimp only at h
        split_ifs at h with hex
        · have hfind : Nat.find hex = t := WithTop.coe_inj.mp h
          have hspec := Nat.find_spec hex
          rw [hfind] at hspec
          have hp0 : p t₀ (Preorder.frestrictLe t₀ Z) := (hp t₀ Z).mp ht₀.symm
          refine ⟨t₀, hspec.1, hp0, hspec.2, fun k hk1 hk2 => ?_⟩
          have hmin := Nat.find_min hex (hfind ▸ hk2)
          exact fun hmem => hmin ⟨hk1, hmem⟩
        · exact absurd h WithTop.top_ne_coe
    · rintro ⟨t₀, ht₀, hp0, ht, hk⟩
      have htm : bpVisitTime M m Z = (t₀ : WithTop ℕ) := (hp t₀ Z).mpr hp0
      have hex : ∃ n, t₀ + 2 ≤ n ∧ Z n ∈ bpBox M := ⟨t, ht₀, ht⟩
      change (match bpVisitTime M m Z with
        | ⊤ => ⊤
        | (t₀' : ℕ) => if h : ∃ n, t₀' + 2 ≤ n ∧ Z n ∈ bpBox M then (Nat.find h : WithTop ℕ) else ⊤) =
        (t : WithTop ℕ)
      rw [htm]
      change (if h : ∃ n, t₀ + 2 ≤ n ∧ Z n ∈ bpBox M then (Nat.find h : WithTop ℕ) else ⊤) =
        (t : WithTop ℕ)
      split_ifs
      · congr 1
        refine le_antisymm (Nat.find_min' _ ⟨ht₀, ht⟩) ?_
        by_contra hlt
        push Not at hlt
        have hspec := Nat.find_spec ‹∃ n, t₀ + 2 ≤ n ∧ Z n ∈ bpBox M›
        exact hk (Nat.find _) hspec.1 hlt hspec.2

private lemma bpVisitTime_succ_le (M m : ℕ) (Z : ℕ → List ℕ)
    (hfin : bpVisitTime M (m + 1) Z ≠ ⊤) :
    bpVisitTime M m Z ≠ ⊤ ∧
      (bpVisitTime M m Z).untopD 0 + 2 ≤ (bpVisitTime M (m + 1) Z).untopD 0 := by
  classical
  rcases eq_or_ne (bpVisitTime M m Z) ⊤ with htop | hfin_m
  · exfalso; apply hfin; unfold bpVisitTime; rw [htop]
  · refine ⟨hfin_m, ?_⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin_m
    have hvt_m : (bpVisitTime M m Z).untopD 0 = t := by rw [← ht]; rfl
    rw [hvt_m]
    unfold bpVisitTime at hfin ⊢
    rw [← ht] at hfin ⊢
    dsimp only at hfin ⊢
    split_ifs at hfin ⊢ with hex
    · exact (Nat.find_spec hex).1
    · exact absurd rfl hfin

private lemma bpVisitTime_mem_box (M m : ℕ) (Z : ℕ → List ℕ)
    (hfin : bpVisitTime M m Z ≠ ⊤) :
    Z ((bpVisitTime M m Z).untopD 0) ∈ bpBox M := by
  classical
  cases m with
  | zero =>
    unfold bpVisitTime at hfin ⊢
    split_ifs at hfin ⊢ with hex
    · exact Nat.find_spec hex
    · exact absurd rfl hfin
  | succ m =>
    have hfin_m := (bpVisitTime_succ_le M m Z hfin).1
    obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp hfin_m
    unfold bpVisitTime at hfin ⊢
    rw [← ht₀] at hfin ⊢
    dsimp only at hfin ⊢
    split_ifs at hfin ⊢ with hex
    · exact (Nat.find_spec hex).2
    · exact absurd rfl hfin

private lemma bp_surv_visit_prob_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (s₀ : List ℕ) (M : ℕ) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≤ 1 ∧ ∀ m : ℕ,
      (trajFrom (bpStepPMF ρ hρ ν) s₀)
        {Z | bpVisitTime M m Z ≠ ⊤ ∧ ∀ k ≤ (bpVisitTime M m Z).untopD 0, Z k ≠ []} ≤
        (1 - δ) ^ m := by
  rcases bpBox_unif_extinct_pos ρ hρ ν M with ⟨δ, hδ0, hδ1, hbox⟩
  refine ⟨δ, hδ0, hδ1, fun m => ?_⟩
  let μ := trajFrom (bpStepPMF ρ hρ ν) s₀
  induction m with
  | zero =>
    simp only [pow_zero]
    exact prob_le_one
  | succ m ih =>
    let τ : (ℕ → List ℕ) → WithTop ℕ := fun Z =>
      if ∀ k ≤ (bpVisitTime M m Z).untopD 0, Z k ≠ [] then bpVisitTime M m Z else ⊤
    have hτ : ∀ t : ℕ, ∃ p : (Π _ : Finset.Iic t, List ℕ) → Prop,
        ∀ Z : ℕ → List ℕ, τ Z = (t : WithTop ℕ) ↔ p (Preorder.frestrictLe t Z) := by
      intro t
      rcases bpVisitTime_eq_iff_frestrictLe M m t with ⟨p, hp⟩
      refine ⟨fun f => p f ∧ ∀ k (hk : k ≤ t), f ⟨k, Finset.mem_Iic.mpr hk⟩ ≠ [], fun Z => ?_⟩
      dsimp only [τ]
      constructor
      · intro h
        split_ifs at h with hne
        · refine ⟨(hp Z).mp h, fun k hk => hne k ?_⟩
          have huntop : (bpVisitTime M m Z).untopD 0 = t := by
            rw [h]; exact WithTop.untopD_coe 0 t
          rwa [huntop]
        · exact absurd h WithTop.top_ne_coe
      · rintro ⟨hpZ, hne⟩
        have hvt : bpVisitTime M m Z = (t : WithTop ℕ) := (hp Z).mpr hpZ
        have huntop : (bpVisitTime M m Z).untopD 0 = t := by
          rw [hvt]; exact WithTop.untopD_coe 0 t
        split_ifs with hnot
        · exact hvt
        · exact absurd (fun k hk => hne k (huntop ▸ hk)) hnot
    let g : (ℕ → List ℕ) → ℝ≥0∞ := fun Y => if Y 2 ≠ [] then (1 : ℝ≥0∞) else 0
    have hg : Measurable g :=
      Measurable.ite
        ((measurable_pi_apply (X := fun _ : ℕ => List ℕ) 2)
          (measurableSet_singleton ([] : List ℕ))).compl
        measurable_const measurable_const
    have hsub_ev : {Z : ℕ → List ℕ | bpVisitTime M (m + 1) Z ≠ ⊤ ∧
          ∀ k ≤ (bpVisitTime M (m + 1) Z).untopD 0, Z k ≠ []} ⊆
        {Z | τ Z ≠ ⊤ ∧ g (mcDrop ((τ Z).untopD 0) Z) = 1} := by
      intro Z ⟨hfin1, hne1⟩
      have hle := bpVisitTime_succ_le M m Z hfin1
      have hne_m : ∀ k ≤ (bpVisitTime M m Z).untopD 0, Z k ≠ [] :=
        fun k hk => hne1 k (hk.trans (by omega))
      have hτ_eq : τ Z = bpVisitTime M m Z := ite_eq_left_iff.mpr fun h => absurd hne_m h
      refine ⟨?_, ?_⟩
      · rw [hτ_eq]; exact hle.1
      · dsimp only [g, mcDrop]
        rw [hτ_eq]
        have h2 : Z (2 + (bpVisitTime M m Z).untopD 0) ≠ [] :=
          hne1 _ (by omega)
        exact ite_eq_left_iff.mpr fun h => absurd h2 h
    have hmeas_ev1 : MeasurableSet {Z : ℕ → List ℕ | bpVisitTime M (m + 1) Z ≠ ⊤ ∧
        ∀ k ≤ (bpVisitTime M (m + 1) Z).untopD 0, Z k ≠ []} := by
      have heq : {Z : ℕ → List ℕ | bpVisitTime M (m + 1) Z ≠ ⊤ ∧
            ∀ k ≤ (bpVisitTime M (m + 1) Z).untopD 0, Z k ≠ []} =
          ⋃ t : ℕ, {Z | bpVisitTime M (m + 1) Z = (t : WithTop ℕ)} ∩
            ⋂ k ∈ Finset.Iic t, {Z | Z k ≠ []} := by
        ext Z
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Iic,
          Set.mem_iInter]
        constructor
        · rintro ⟨hfin, hne⟩
          obtain ⟨t', ht'⟩ := WithTop.ne_top_iff_exists.mp hfin
          have huntop : (bpVisitTime M (m + 1) Z).untopD 0 = t' := by rw [← ht']; rfl
          exact ⟨t', ht'.symm, fun k hk => hne k (huntop ▸ hk)⟩
        · rintro ⟨t, ht, hne⟩
          have huntop : (bpVisitTime M (m + 1) Z).untopD 0 = t := by
            rw [ht]; exact WithTop.untopD_coe 0 t
          refine ⟨by rw [ht]; exact WithTop.coe_ne_top, fun k hk => hne k ?_⟩
          rwa [← huntop]
      rw [heq]
      refine MeasurableSet.iUnion fun t => MeasurableSet.inter ?_ ?_
      · rcases bpVisitTime_eq_iff_frestrictLe M (m + 1) t with ⟨p, hp⟩
        have hset : {Z : ℕ → List ℕ | bpVisitTime M (m + 1) Z = (t : WithTop ℕ)} =
            (Preorder.frestrictLe t) ⁻¹' {f | p f} := by ext Z; exact hp Z
        rw [hset]
        exact (Preorder.measurable_frestrictLe t) (Set.to_countable _).measurableSet
      · exact Finset.measurableSet_biInter _ fun k _ =>
          ((measurable_pi_apply (X := fun _ : ℕ => List ℕ) k)
            (measurableSet_singleton ([] : List ℕ))).compl
    have hmeas_τ : MeasurableSet {Z : ℕ → List ℕ | τ Z ≠ ⊤} := by
      have heq : {Z : ℕ → List ℕ | τ Z ≠ ⊤} =
          ⋃ t : ℕ, {Z | τ Z = (t : WithTop ℕ)} := by
        ext Z
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hfin
          obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
          exact ⟨t, ht.symm⟩
        · rintro ⟨t, ht⟩
          rw [ht]; exact WithTop.coe_ne_top
      rw [heq]
      refine MeasurableSet.iUnion fun t => ?_
      rcases hτ t with ⟨p, hp⟩
      have hset : {Z : ℕ → List ℕ | τ Z = (t : WithTop ℕ)} =
          (Preorder.frestrictLe t) ⁻¹' {f | p f} := by ext Z; exact hp Z
      rw [hset]
      exact (Preorder.measurable_frestrictLe t) (Set.to_countable _).measurableSet
    calc μ {Z | bpVisitTime M (m + 1) Z ≠ ⊤ ∧
            ∀ k ≤ (bpVisitTime M (m + 1) Z).untopD 0, Z k ≠ []}
        ≤ ∫⁻ Z, (if τ Z ≠ ⊤ then g (mcDrop ((τ Z).untopD 0) Z) else 0) ∂μ := by
          rw [← lintegral_indicator_one hmeas_ev1]
          refine lintegral_mono fun Z => ?_
          by_cases hZ : Z ∈ {Z : ℕ → List ℕ | bpVisitTime M (m + 1) Z ≠ ⊤ ∧
              ∀ k ≤ (bpVisitTime M (m + 1) Z).untopD 0, Z k ≠ []}
          · rw [Set.indicator_of_mem hZ]
            change (1 : ℝ≥0∞) ≤ _
            obtain ⟨hτZ, hgZ⟩ := hsub_ev hZ
            rw [ite_eq_left_iff.mpr fun h => absurd hτZ h, hgZ]
          · rw [Set.indicator_of_notMem hZ]
            exact bot_le
      _ = ∫⁻ Z, (if τ Z ≠ ⊤ then
            ∫⁻ Y, g Y ∂(trajFrom (bpStepPMF ρ hρ ν) (Z ((τ Z).untopD 0))) else 0) ∂μ :=
          lintegral_trajFrom_shift_stopping (bpStepPMF ρ hρ ν) s₀ hτ hg
      _ ≤ ∫⁻ Z, (if τ Z ≠ ⊤ then 1 - δ else 0) ∂μ := by
          refine lintegral_mono fun Z => ?_
          by_cases hτZ : τ Z = ⊤
          · simp [hτZ]
          · rw [ite_eq_left_iff.mpr fun h => absurd hτZ h,
              ite_eq_left_iff.mpr fun h => absurd hτZ h]
            have hvt_fin : bpVisitTime M m Z ≠ ⊤ := by
              intro htop
              apply hτZ
              dsimp only [τ]
              split_ifs <;> [exact htop; rfl]
            have hτ_eq : τ Z = bpVisitTime M m Z := by
              dsimp only [τ] at hτZ ⊢
              split_ifs at hτZ ⊢ <;> [rfl; exact absurd rfl hτZ]
            have hmem : Z ((τ Z).untopD 0) ∈ bpBox M := by
              rw [hτ_eq]
              exact bpVisitTime_mem_box M m Z hvt_fin
            have hbox_Z := hbox (Z ((τ Z).untopD 0)) hmem
            have hg_eq : (∫⁻ Y, g Y ∂(trajFrom (bpStepPMF ρ hρ ν) (Z ((τ Z).untopD 0)))) =
                1 - (trajFrom (bpStepPMF ρ hρ ν) (Z ((τ Z).untopD 0))) {Y | Y 2 = []} := by
              have hset2 : MeasurableSet {Y : ℕ → List ℕ | Y 2 = ([] : List ℕ)} :=
                (measurable_pi_apply (X := fun _ : ℕ => List ℕ) 2)
                  (measurableSet_singleton ([] : List ℕ))
              have hcompl : (∫⁻ Y, g Y ∂(trajFrom (bpStepPMF ρ hρ ν) (Z ((τ Z).untopD 0)))) =
                  (trajFrom (bpStepPMF ρ hρ ν) (Z ((τ Z).untopD 0))) {Y | Y 2 = []}ᶜ := by
                rw [← lintegral_indicator_one hset2.compl]
                refine lintegral_congr fun Y => ?_
                by_cases hY : Y 2 = []
                · have hnot : Y ∉ ({Y : ℕ → List ℕ | Y 2 = []} : Set (ℕ → List ℕ))ᶜ := by
                    simp [hY]
                  rw [Set.indicator_of_notMem hnot]
                  exact ite_eq_right_iff.mpr fun h => absurd hY h
                · have hmem' : Y ∈ ({Y : ℕ → List ℕ | Y 2 = []} : Set (ℕ → List ℕ))ᶜ := hY
                  rw [Set.indicator_of_mem hmem']
                  exact ite_eq_left_iff.mpr fun h => absurd hY h
              rw [hcompl, measure_compl hset2 (measure_ne_top _ _), measure_univ]
            rw [hg_eq]
            exact tsub_le_tsub_left hbox_Z 1
      _ = (1 - δ) * μ {Z | τ Z ≠ ⊤} := by
          have h1 : (1 - δ) * μ {Z | τ Z ≠ ⊤} =
              ∫⁻ Z, ({Z | τ Z ≠ ⊤} : Set (ℕ → List ℕ)).indicator (fun _ => 1 - δ) Z ∂μ := by
            rw [lintegral_indicator hmeas_τ, setLIntegral_const, mul_comm]
          rw [h1]
          refine lintegral_congr fun Z => ?_
          by_cases hZ : Z ∈ {Z : ℕ → List ℕ | τ Z ≠ ⊤}
          · rw [Set.indicator_of_mem hZ]
            exact ite_eq_left_iff.mpr fun h => absurd hZ h
          · rw [Set.indicator_of_notMem hZ]
            exact ite_eq_right_iff.mpr fun h => absurd h hZ
      _ = (1 - δ) * μ {Z | bpVisitTime M m Z ≠ ⊤ ∧
            ∀ k ≤ (bpVisitTime M m Z).untopD 0, Z k ≠ []} := by
          congr 2
          ext Z
          dsimp only [τ]
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro h
            split_ifs at h with hne
            · exact ⟨h, hne⟩
            · exact absurd rfl h
          · rintro ⟨hfin, hne⟩
            rwa [ite_eq_left_iff.mpr fun h' => absurd hne h']
      _ ≤ (1 - δ) * (1 - δ) ^ m := by gcongr
      _ = (1 - δ) ^ (m + 1) := by rw [pow_succ']

/-- **Milestone 3A — Critical almost sure extinction**:
At criticality `ρ = 1 + 2 * νMean` with `0 < νMean`, `Z` goes extinct almost surely. -/
theorem critical_bp_ae_extinction {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) (i : ℕ) :
    ∀ᵐ Z ∂(bpTrajectory ρ hρ ν i), ∃ n : ℕ, Z n = [] := by
  let μ := bpTrajectory ρ hρ ν i
  let Surv : Set (ℕ → List ℕ) := {Z | ∀ n : ℕ, Z n ≠ ([] : List ℕ)}
  have hmeas_Surv : MeasurableSet Surv := by
    have heq : Surv = ⋂ n : ℕ, {Z : ℕ → List ℕ | Z n ≠ ([] : List ℕ)} := by
      ext Z; simp [Surv]
    rw [heq]
    exact MeasurableSet.iInter fun n =>
      ((measurable_pi_apply (X := fun _ : ℕ => List ℕ) n)
        (measurableSet_singleton ([] : List ℕ))).compl
  have hae_escape : ∀ M : ℕ, ∀ᵐ Z ∂μ, Z ∈ Surv → ∃ t₀ : ℕ, ∀ t ≥ t₀, Z t ∉ bpBox M := by
    intro M
    rcases bp_surv_visit_prob_le ρ hρ ν [i] M with ⟨δ, hδ0, hδ1, hm_le⟩
    have hinf_zero : μ (⋂ m : ℕ, {Z | bpVisitTime M m Z ≠ ⊤ ∧
        ∀ k ≤ (bpVisitTime M m Z).untopD 0, Z k ≠ []}) = 0 := by
      refine le_antisymm ?_ bot_le
      have hle_pow : ∀ m : ℕ, μ (⋂ m' : ℕ, {Z | bpVisitTime M m' Z ≠ ⊤ ∧
          ∀ k ≤ (bpVisitTime M m' Z).untopD 0, Z k ≠ []}) ≤ (1 - δ) ^ m := fun m =>
        (measure_mono (Set.iInter_subset _ m)).trans (hm_le m)
      have h1δ : 1 - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ0.ne'
      have htend : Filter.Tendsto (fun m : ℕ => (1 - δ) ^ m) Filter.atTop (nhds 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1δ
      exact ge_of_tendsto htend (Filter.Eventually.of_forall hle_pow)
    have hae_not_inf : ∀ᵐ Z ∂μ, Z ∉ ⋂ m : ℕ, {Z | bpVisitTime M m Z ≠ ⊤ ∧
        ∀ k ≤ (bpVisitTime M m Z).untopD 0, Z k ≠ []} := by
      have hcompl : {Z : ℕ → List ℕ | ¬ Z ∉ ⋂ m : ℕ, {Z | bpVisitTime M m Z ≠ ⊤ ∧
          ∀ k ≤ (bpVisitTime M m Z).untopD 0, Z k ≠ []}} =
          ⋂ m : ℕ, {Z | bpVisitTime M m Z ≠ ⊤ ∧
            ∀ k ≤ (bpVisitTime M m Z).untopD 0, Z k ≠ []} := by
        ext Z; simp
      rw [ae_iff, hcompl, hinf_zero]
    filter_upwards [hae_not_inf] with Z hZ hSurv
    by_contra hno
    push Not at hno
    apply hZ
    rw [Set.mem_iInter]
    intro m
    have hfin : bpVisitTime M m Z ≠ ⊤ := by
      induction m with
      | zero =>
        obtain ⟨t, _, ht⟩ := hno 0
        unfold bpVisitTime
        split_ifs with h'
        · exact WithTop.coe_ne_top
        · exact absurd ⟨t, ht⟩ h'
      | succ m ih =>
        obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp ih
        obtain ⟨t, ht_ge, ht⟩ := hno (t₀ + 2)
        unfold bpVisitTime
        rw [← ht₀]
        dsimp only
        split_ifs with h'
        · exact WithTop.coe_ne_top
        · exact absurd ⟨t, ht_ge, ht⟩ h'
    exact ⟨hfin, fun k _ => hSurv k⟩
  have hae_all : ∀ᵐ Z ∂μ, ∀ M : ℕ, Z ∈ Surv → ∃ t₀ : ℕ, ∀ t ≥ t₀, Z t ∉ bpBox M :=
    ae_all_iff.mpr hae_escape
  have hae_liminf : ∀ᵐ Z ∂μ, Z ∈ Surv →
      Filter.liminf (fun n : ℕ => ((Z n).length + (Z n).sum : ℝ≥0∞)) Filter.atTop = ⊤ := by
    filter_upwards [hae_all] with Z hZ hSurv
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hc.ne
    obtain ⟨t₀, ht₀⟩ := hZ M hSurv
    refine lt_of_lt_of_le hM ?_
    refine Filter.le_liminf_of_le
      (Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨⊤, Filter.Eventually.of_forall fun _ => le_top⟩) ?_
    rw [Filter.eventually_atTop]
    refine ⟨t₀, fun t ht => ?_⟩
    have hnot := ht₀ t ht
    unfold bpBox at hnot
    rw [Set.mem_ofPred_eq, not_le] at hnot
    exact_mod_cast hnot.le
  have hfatou : ∫⁻ Z, Filter.liminf (fun n : ℕ => ((Z n).length + (Z n).sum : ℝ≥0∞))
        Filter.atTop ∂μ < ⊤ := by
    have hm_meas : ∀ n : ℕ, Measurable (fun Z : ℕ → List ℕ =>
        ((Z n).length + (Z n).sum : ℝ≥0∞)) := fun n =>
      (Measurable.of_discrete (f := fun L : List ℕ => (L.length + L.sum : ℝ≥0∞))).comp
        (measurable_pi_apply n)
    refine lt_of_le_of_lt (lintegral_liminf_le hm_meas) ?_
    have hbd : ∀ n : ℕ,
        ∫⁻ Z, ((Z n).length + (Z n).sum : ℝ≥0∞) ∂μ ≤
          ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) +
            ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1) ^ 2) := by
      intro n
      have hadd : ∫⁻ Z, ((Z n).length + (Z n).sum : ℝ≥0∞) ∂μ =
          ∫⁻ Z, ((Z n).length : ℝ≥0∞) ∂μ + ∫⁻ Z, ((Z n).sum : ℝ≥0∞) ∂μ :=
        lintegral_add_left
          ((Measurable.of_discrete (f := fun L : List ℕ => (L.length : ℝ≥0∞))).comp
            (measurable_pi_apply n)) _
      rw [hadd]
      exact add_le_add
        (critical_bp_expected_progeny_le hρ hν_summ hν_pos hcrit n i)
        (critical_bp_expected_localTime_le hρ hν_summ hν_pos hcrit n i)
    refine lt_of_le_of_lt
      (Filter.liminf_le_of_le
        (a := ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) +
          ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1) ^ 2))
        ⟨0, Filter.Eventually.of_forall fun _ => bot_le⟩ ?_)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
    intro b hb
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
    exact (hN N le_rfl).trans (hbd N)
  have htop_Surv : ⊤ * μ Surv ≤
      ∫⁻ Z, Filter.liminf (fun n : ℕ => ((Z n).length + (Z n).sum : ℝ≥0∞)) Filter.atTop ∂μ := by
    have h1 : ⊤ * μ Surv = ∫⁻ Z, Surv.indicator (fun _ => (⊤ : ℝ≥0∞)) Z ∂μ := by
      rw [lintegral_indicator hmeas_Surv, setLIntegral_const]
    rw [h1]
    refine lintegral_mono_ae ?_
    filter_upwards [hae_liminf] with Z hZ
    by_cases hS : Z ∈ Surv
    · rw [Set.indicator_of_mem hS, hZ hS]
    · rw [Set.indicator_of_notMem hS]
      exact bot_le
  have hμSurv : μ Surv = 0 := by
    by_contra hne
    have hlt := lt_of_le_of_lt htop_Surv hfatou
    rw [ENNReal.top_mul hne] at hlt
    exact lt_irrefl ⊤ hlt
  have hae_not_Surv : ∀ᵐ Z ∂μ, Z ∉ Surv := ae_iff.mpr (by simpa using hμSurv)
  filter_upwards [hae_not_Surv] with Z hZ
  by_contra hno
  push Not at hno
  exact hZ hno

end EJP.P25_EJP1460
