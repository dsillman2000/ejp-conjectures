module

public import EJP.P25_EJP1460.MarkovChain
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

end EJP.P25_EJP1460
