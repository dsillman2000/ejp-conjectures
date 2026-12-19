module

public import EJP.P25_EJP1460.TBRWVolumeTransfer
public import EJP.Lib.Probability.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public section

namespace EJP.P25_EJP1460

open EJP.Lib.Probability
open MeasureTheory Filter Topology Complex
open scoped BigOperators ENNReal

/-!
# Aperiodicity of the subtree local time `Ṽ` (Step 5C, Question 1.5)

For `ν 0 < 1` and every fixed type cutoff `Y₀`, this module proves that the
law of the subtree local time `Ṽ = bpTotalSum` is aperiodic: there exists
`c₆ > 0` such that for all `1 ≤ y ≤ Y₀` and all `θ` with `|θ| ∈ [π/2, π]`,
`‖E_y[e^{i θ Ṽ}]‖ ≤ 1 - c₆`.

The proof constructs positive-probability branching trajectories with
`Ṽ = 0` and `Ṽ = 1` (using explicit positive-probability urn cylinder events),
extracts uniform positive lower bounds over the finite range `1 ≤ y ≤ Y₀`,
and feeds them into the two-copy Fourier identity
`norm_sq_charFun_int_eq_one_sub_integral_cos`.
-/

/-- Measurability of a finite-coordinate cylinder in the urn trajectory space. -/
private lemma urnCylinder_measurable (m : ℕ) (s : ℕ → UrnState × ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ | ∀ k ∈ Finset.Icc 1 m, x k = s k} := by
  have hEq : {x : ℕ → UrnState × ℕ | ∀ k ∈ Finset.Icc 1 m, x k = s k} =
      ⋂ k ∈ Finset.Icc 1 m, {x : ℕ → UrnState × ℕ | x k = s k} := by
    ext x
    simp
  rw [hEq]
  exact Finset.measurableSet_biInter _ fun k _ =>
    (measurable_pi_apply (X := fun _ : ℕ => UrnState × ℕ) k)
      (measurableSet_singleton (s k))

/-- Every finite-coordinate cylinder with positive one-step transition
probabilities has positive `urnTrajectoryFrom` measure. -/
private lemma urnTrajectoryFrom_cylinder_pos (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    ∀ (m : ℕ) (s : ℕ → UrnState × ℕ),
      (∀ k < m, 0 < urnStepPMF ρ hρ ν (s k).1 (s (k + 1))) →
      0 < (urnTrajectoryFrom ρ hρ ν (s 0))
        {x : ℕ → UrnState × ℕ | ∀ k ∈ Finset.Icc 1 m, x k = s k} := by
  intro m
  induction m with
  | zero =>
    intro s _
    have hset : {x : ℕ → UrnState × ℕ | ∀ k ∈ Finset.Icc 1 0, x k = s k} = Set.univ := by
      ext x
      simp
    rw [hset]
    have : IsProbabilityMeasure (urnTrajectoryFrom ρ hρ ν (s 0)) := by
      unfold urnTrajectoryFrom
      infer_instance
    rw [measure_univ]
    norm_num
  | succ m ih =>
    intro s hstep
    let C : Set (ℕ → UrnState × ℕ) := {x | ∀ k ∈ Finset.Icc 1 (m + 1), x k = s k}
    have hCm : MeasurableSet C := urnCylinder_measurable (m + 1) s
    have hμC : (urnTrajectoryFrom ρ hρ ν (s 0)) C =
        ∫⁻ x, C.indicator (fun _ => (1 : ℝ≥0∞)) x ∂(urnTrajectoryFrom ρ hρ ν (s 0)) :=
      (lintegral_indicator_one hCm).symm
    rw [hμC, lintegral_urnTrajectoryFrom ρ hρ ν (s 0) (measurable_const.indicator hCm)]
    let t : ℕ → UrnState × ℕ := fun k => s (k + 1)
    have hstep_t : ∀ k < m, 0 < urnStepPMF ρ hρ ν (t k).1 (t (k + 1)) := by
      intro k hk
      exact hstep (k + 1) (by omega)
    have hinner_pos : 0 <
        ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (urnCons (s 0) y)
          ∂(urnTrajectoryFrom ρ hρ ν (s 1)) := by
      let Cm : Set (ℕ → UrnState × ℕ) :=
        {y | ∀ k ∈ Finset.Icc 1 m, y k = t k}
      have hCmm : MeasurableSet Cm := urnCylinder_measurable m t
      have hcongr : ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (urnCons (s 0) y)
            ∂(urnTrajectoryFrom ρ hρ ν (s 1)) =
          ∫⁻ y, Cm.indicator (fun _ => (1 : ℝ≥0∞)) y
            ∂(urnTrajectoryFrom ρ hρ ν (s 1)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [urnTrajectoryFrom_ae_zero ρ hρ ν (s 1)] with y hy0
        have hmem_iff : urnCons (s 0) y ∈ C ↔ y ∈ Cm := by
          constructor
          · intro hC k hk
            rw [Finset.mem_Icc] at hk
            have hk1 : k + 1 ∈ Finset.Icc 1 (m + 1) :=
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hval := hC (k + 1) hk1
            change y k = s (k + 1)
            simpa [urnCons] using hval
          · intro hCm k hk
            rw [Finset.mem_Icc] at hk
            rcases k with _ | k'
            · omega
            · rcases k' with _ | k''
              · have hy : y 0 = s 1 := hy0
                simpa [urnCons] using hy
              · have hk'' : k'' + 1 ∈ Finset.Icc 1 m := by
                  rw [Finset.mem_Icc]
                  omega
                have hval := hCm (k'' + 1) hk''
                change y (k'' + 1) = s (k'' + 2) at hval
                simpa [urnCons] using hval
        by_cases h : y ∈ Cm
        · have hc : urnCons (s 0) y ∈ C := hmem_iff.mpr h
          rw [Set.indicator_of_mem hc, Set.indicator_of_mem h]
        · have hc : urnCons (s 0) y ∉ C := fun hc => h (hmem_iff.mp hc)
          rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem h]
      rw [hcongr]
      change 0 < ∫⁻ y, Cm.indicator (1 : (ℕ → UrnState × ℕ) → ℝ≥0∞) y
        ∂(urnTrajectoryFrom ρ hρ ν (s 1))
      rw [lintegral_indicator_one hCmm]
      simpa [Cm] using ih t hstep_t
    have hterm_pos : 0 < urnStepPMF ρ hρ ν (s 0).1 (s 1) *
        ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (urnCons (s 0) y)
          ∂(urnTrajectoryFrom ρ hρ ν (s 1)) :=
      ENNReal.mul_pos (hstep 0 (Nat.succ_pos m)).ne' hinner_pos.ne'
    have hle : urnStepPMF ρ hρ ν (s 0).1 (s 1) *
          ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (urnCons (s 0) y)
            ∂(urnTrajectoryFrom ρ hρ ν (s 1)) ≤
        ∑' s₁ : UrnState × ℕ, urnStepPMF ρ hρ ν (s 0).1 s₁ *
          ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (urnCons (s 0) y)
            ∂(urnTrajectoryFrom ρ hρ ν s₁) :=
      le_tsum (fun s₁ => urnStepPMF ρ hρ ν (s 0).1 s₁ *
        ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (urnCons (s 0) y)
          ∂(urnTrajectoryFrom ρ hρ ν s₁)) (s 1)
    exact lt_of_lt_of_le hterm_pos hle

/-- Every color has positive urn draw probability. -/
private lemma urnDraw_pos (ρ : ℝ) (hρ : 0 < ρ) (u : UrnState) (c : Fin u.colors) :
    0 < urnDraw ρ hρ u c := by
  rw [urnDraw, PMF.normalize_apply]
  have hsum_ne : (∑' x : Fin u.colors, urnWeight ρ u x) ≠ 0 := by
    rw [tsum_fintype, sum_urnWeight]
    unfold urnTotal
    exact ne_of_gt (by positivity)
  have hsum_top : (∑' x : Fin u.colors, urnWeight ρ u x) ≠ ⊤ := by
    rw [tsum_fintype, sum_urnWeight]
    unfold urnTotal
    exact (ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.natCast_lt_top _⟩).ne
  have hw_pos : 0 < urnWeight ρ u c := by
    unfold urnWeight urnWeightNat
    by_cases hc : c.val = 0
    · simp [hc, ENNReal.ofReal_pos.mpr hρ]
    · simp [hc]
  exact ENNReal.mul_pos hw_pos.ne' (ENNReal.inv_ne_zero.mpr hsum_top)

/-- A one-step urn transition adding `j` colors and drawing any existing color
has positive probability whenever `ν j > 0`. -/
private lemma urnStepPMF_addColors_pos (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (u : UrnState)
    (j : ℕ) (hj : 0 < ν j) (c : Fin (addColors j u).colors) :
    0 < urnStepPMF ρ hρ ν u (addColors j u, c.val) := by
  classical
  unfold urnStepPMF
  rw [PMF.bind_apply]
  have hle := le_tsum (fun j' : ℕ => ν j' *
    (PMF.map (fun i' : Fin (addColors j' u).colors => (addColors j' u, i'.val))
      (urnDraw ρ hρ (addColors j' u))) (addColors j u, c.val)) j
  refine lt_of_lt_of_le (ENNReal.mul_pos hj.ne' ?_) hle
  rw [PMF.map_apply, tsum_eq_single c]
  · simpa using (urnDraw_pos ρ hρ (addColors j u) c).ne'
  · intro i' hi'
    have hne : (addColors j u, c.val) ≠ (addColors j u, i'.val) := by
      intro h
      exact hi' (Fin.ext (congrArg Prod.snd h).symm)
    simp [hne]

/-- Sum of a mapped `List.range`. -/
private lemma list_sum_map_range (C : ℕ) (f : ℕ → ℕ) :
    ((List.range C).map f).sum = ∑ m ∈ Finset.range C, f m := by
  induction C with
  | zero => simp
  | succ C ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- For every `1 ≤ y`, there exists a positive-probability offspring list of a
type-`y` particle whose total weight is `1`. -/
private lemma exists_offspringPMF_sum_one {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (hν0 : ν 0 < 1) {y : ℕ} (hy : 1 ≤ y) :
    ∃ s₁ : List ℕ, s₁.sum = 1 ∧ 0 < offspringPMF ρ hρ ν y s₁ := by
  classical
  -- pick a positive-mass positive number of new leaves
  have hexj : ∃ j : ℕ, 1 ≤ j ∧ 0 < ν j := by
    by_contra h
    push Not at h
    have hall : ∀ j : ℕ, 1 ≤ j → ν j = 0 := fun j hj => le_antisymm (h j hj) bot_le
    have hsplit := tsum_eq_zero_add_nat (fun j : ℕ => ν j)
    have htail : (∑' j : ℕ, ν (j + 1)) = 0 := by
      refine tsum_eq_zero_iff.mpr fun j => ?_
      exact hall (j + 1) (by omega)
    rw [htail, add_zero] at hsplit
    have hsum : (∑' j : ℕ, ν j) = ν 0 := hsplit.symm
    have h1 : (∑' j : ℕ, ν j) = 1 := ν.tsum_coe
    rw [hsum] at h1
    exact lt_irrefl _ (hν0.trans_eq h1.symm)
  obtain ⟨j₀, hj₀1, hj₀pos⟩ := hexj
  let u : ℕ → UrnState := fun m => addColors (m * j₀) initialUrn
  let seq : ℕ → UrnState × ℕ := fun m => (u m, if m = y then 1 else 0)
  have hu_colors : ∀ m : ℕ, (u m).colors = 1 + m * j₀ := by
    intro m
    dsimp only [u]
    rw [addColors_colors]
    simp [initialUrn]
  have hstep : ∀ k < y + 1, 0 < urnStepPMF ρ hρ ν (seq k).1 (seq (k + 1)) := by
    intro k hk
    let d : ℕ := if k + 1 = y then 1 else 0
    have hd : d < (addColors j₀ (u k)).colors := by
      rw [addColors_colors, hu_colors k]
      dsimp only [d]
      split_ifs with hky
      · have hk0 : 0 ≤ k * j₀ := Nat.zero_le _
        omega
      · have hk0 : 0 ≤ k * j₀ := Nat.zero_le _
        omega
    have hpos := urnStepPMF_addColors_pos ρ hρ ν (u k) j₀ hj₀pos ⟨d, hd⟩
    have hu_next : u (k + 1) = addColors j₀ (u k) := by
      dsimp only [u]
      rw [addColors_add]
      congr 1
      ring
    simpa [seq, d, hu_next] using hpos
  let E : Set (ℕ → UrnState × ℕ) :=
    {x | ∀ k ∈ Finset.Icc 1 (y + 1), x k = seq k}
  have hE : 0 < (urnTrajectoryFrom ρ hρ ν (seq 0)) E :=
    urnTrajectoryFrom_cylinder_pos ρ hρ ν (y + 1) seq hstep
  have hseq0 : seq 0 = (initialUrn, 0) := by
    dsimp only [seq, u]
    have h0y : (0 : ℕ) ≠ y := by omega
    simp [addColors_zero, h0y]
  have hE' : 0 < (urnTrajectory ρ hρ ν) E := by
    simpa [urnTrajectory, hseq0] using hE
  -- main subset argument
  have hsub : E ⊆ {x : ℕ → UrnState × ℕ | (offspringList x y).sum = 1} := by
    intro x hx
    have hzeroCount : ∀ n ≤ y + 1, urnZeroCount x n =
        if n = y + 1 then y else min n (y - 1) := by
      intro n hn
      induction n with
      | zero => simp [urnZeroCount]
      | succ n ih =>
        have hn' : n ≤ y + 1 := by omega
        rw [urnZeroCount_succ]
        have hdraw : (x (n + 1)).2 = if n + 1 = y then 1 else 0 := by
          have hm : n + 1 ∈ Finset.Icc 1 (y + 1) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact congrArg Prod.snd (hx (n + 1) hm)
        rw [ih hn', hdraw]
        by_cases h1 : n = y
        · have h2 : n + 1 ≠ y := by omega
          have h3 : ¬ n = y + 1 := by omega
          have h4 : n + 1 = y + 1 := by omega
          have hmin : min n (y - 1) = y - 1 := by
            rw [h1]
            exact Nat.min_eq_right (by omega)
          have hdraw1 : (if n + 1 = y then (1 : ℕ) else 0) = 0 := ite_eq_right h2
          have hadd1 : (if (0 : ℕ) = 0 then (1 : ℕ) else 0) = 1 := by simp
          rw [ite_eq_right h3, hmin, hdraw1, hadd1]
          rw [ite_eq_left h4]
          omega
        · have hlt : n < y := by omega
          have h4 : n + 1 ≠ y + 1 := by omega
          have h3' : ¬ n = y + 1 := by omega
          by_cases h3 : n + 1 = y
          · have hn_le : n ≤ y - 1 := by omega
            have hmin : min n (y - 1) = n := Nat.min_eq_left hn_le
            have hmin' : min (n + 1) (y - 1) = y - 1 := by
              rw [h3]
              exact Nat.min_eq_right (by omega)
            have hdraw1 : (if n + 1 = y then (1 : ℕ) else 0) = 1 := ite_eq_left h3
            have hadd0 : (if (1 : ℕ) = 0 then (1 : ℕ) else 0) = 0 := by simp
            rw [ite_eq_right h3', hmin, hdraw1, hadd0]
            rw [ite_eq_right h4, hmin']
            omega
          · have hn_le : n ≤ y - 1 := by omega
            have hmin : min n (y - 1) = n := Nat.min_eq_left hn_le
            have hmin' : min (n + 1) (y - 1) = n + 1 := by
              exact Nat.min_eq_left (by omega)
            have hdraw0 : (if n + 1 = y then (1 : ℕ) else 0) = 0 := ite_eq_right h3
            have hadd1 : (if (0 : ℕ) = 0 then (1 : ℕ) else 0) = 1 := by simp
            rw [ite_eq_right h3', hmin, hdraw0, hadd1]
            rw [ite_eq_right h4, hmin']
    have hzeroTime : urnZeroTime x y = ((y + 1 : ℕ) : WithTop ℕ) := by
      rw [urnZeroTime_eq_coe_iff]
      constructor
      · have hc := hzeroCount (y + 1) le_rfl
        simpa using hc
      · intro k hk
        have hle : k ≤ y + 1 := le_of_lt hk
        have hc := hzeroCount k hle
        split_ifs at hc with hkeq
        · omega
        · have hmin : min k (y - 1) ≤ y - 1 := Nat.min_le_right _ _
          omega
    have hun : (urnZeroTime x y).untopD 0 = y + 1 := by
      rw [hzeroTime]
      rfl
    have hstep_y1 : y + 1 ∈ Finset.Icc 1 (y + 1) :=
      Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hx_y1 : x (y + 1) = (u (y + 1), 0) := by
      have := hx (y + 1) hstep_y1
      have hne : y + 1 ≠ y := by omega
      simpa [seq, hne] using this
    have hC : urnColorsAtZeroTime x y = (y + 1) * j₀ := by
      unfold urnColorsAtZeroTime
      rw [hun, hx_y1]
      dsimp only [u]
      rw [addColors_colors]
      simp [initialUrn]
    have hcolorCount_aux : ∀ n ≤ y + 1, ∀ i : ℕ, 1 ≤ i →
        urnColorCount x n i = if i = 1 ∧ y ≤ n then 1 else 0 := by
      intro n hn
      induction n with
      | zero =>
        intro i _
        have hy0 : ¬ y ≤ 0 := by omega
        simp [urnColorCount, hy0]
      | succ n ih =>
        intro i hi
        have hn' : n ≤ y + 1 := by omega
        rw [urnColorCount_succ]
        have hdraw : (x (n + 1)).2 = if n + 1 = y then 1 else 0 := by
          have hm : n + 1 ∈ Finset.Icc 1 (y + 1) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact congrArg Prod.snd (hx (n + 1) hm)
        rw [ih hn' i hi, hdraw]
        have h_lt : n + 1 ≤ y + 1 := by omega
        by_cases hi1 : i = 1
        · subst i
          by_cases hny : n + 1 = y
          · have hnot : ¬ y ≤ n := by omega
            have hdraw1 : (if n + 1 = y then (1 : ℕ) else 0) = 1 := by simp [hny]
            rw [hdraw1]
            simp [hny, hnot]
          · by_cases hyn : y ≤ n
            · have hdraw0 : (if n + 1 = y then (1 : ℕ) else 0) = 0 := by simp [hny]
              have hy_le : y ≤ n + 1 := by omega
              rw [hdraw0]
              simp [hyn, hy_le]
            · have hnot1 : ¬ y ≤ n + 1 := by omega
              have hdraw0 : (if n + 1 = y then (1 : ℕ) else 0) = 0 := by simp [hny]
              rw [hdraw0]
              simp [hyn, hnot1]
        · have hi0 : i ≠ 0 := by omega
          by_cases hny : n + 1 = y
          · have hdraw1 : (if n + 1 = y then (1 : ℕ) else 0) = 1 := by simp [hny]
            have hone : (1 : ℕ) ≠ i := by omega
            have hcond : ¬ (i = 1 ∧ y ≤ n + 1) := by
              intro h; exact hi1 h.1
            have hcond0 : ¬ (i = 1 ∧ y ≤ n) := by
              intro h; exact hi1 h.1
            rw [hdraw1]
            simp [hi1, hone]
          · have hdraw0 : (if n + 1 = y then (1 : ℕ) else 0) = 0 := by simp [hny]
            have hzero_ne : (0 : ℕ) ≠ i := by omega
            rw [hdraw0]
            simp [hi1, hzero_ne]
    have hcolorCount : ∀ i : ℕ, 1 ≤ i →
        urnColorCount x (y + 1) i = if i = 1 then 1 else 0 := by
      intro i hi
      have h := hcolorCount_aux (y + 1) le_rfl i hi
      simpa using h
    have hsum : (offspringList x y).sum = 1 := by
      unfold offspringList
      rw [list_sum_map_range, hC]
      have hCpos : 0 < (y + 1) * j₀ := by positivity
      have hterm : ∀ m : ℕ,
          urnDrawCountAtZeroTime x y (m + 1) =
            if m = 0 then 1 else 0 := by
        intro m
        unfold urnDrawCountAtZeroTime
        rw [hun]
        have h := hcolorCount (m + 1) (by omega)
        rw [h]
        by_cases hm : m = 0
        · simp [hm]
        · simp [hm]
      simp_rw [hterm]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h0
        exact absurd (Finset.mem_range.mpr hCpos) h0
    exact hsum
  have hpre_pos : 0 < (urnTrajectory ρ hρ ν) {x | (offspringList x y).sum = 1} :=
    lt_of_lt_of_le hE' (measure_mono hsub)
  have hmap_pos : 0 < ((urnTrajectory ρ hρ ν).map (fun x => offspringList x y))
      {cs : List ℕ | cs.sum = 1} := by
    rw [Measure.map_apply (measurable_offspringList y) (MeasurableSet.of_discrete)]
    exact hpre_pos
  have hmap_off : (urnTrajectory ρ hρ ν).map (fun x => offspringList x y) =
      (offspringPMF ρ hρ ν y).toMeasure := by
    unfold offspringPMF
    simp
  rw [hmap_off] at hmap_pos
  rw [PMF.toMeasure_apply_eq_tsum] at hmap_pos
  have hex : ∃ s₁ : List ℕ, s₁.sum = 1 ∧ 0 < offspringPMF ρ hρ ν y s₁ := by
    by_contra h
    push Not at h
    have hzero : (∑' cs : List ℕ,
        ({cs : List ℕ | cs.sum = 1}.indicator (offspringPMF ρ hρ ν y)) cs) = 0 := by
      refine tsum_eq_zero_iff.mpr fun cs => ?_
      by_cases hcs : cs.sum = 1
      · have h0 : offspringPMF ρ hρ ν y cs = 0 := le_antisymm (h cs hcs) bot_le
        simp [hcs, h0]
      · simp [hcs]
    rw [hzero] at hmap_pos
    exact lt_irrefl 0 hmap_pos
  exact hex

/-- Measurability of a finite-coordinate cylinder in a discrete trajectory space. -/
private lemma trajectoryCylinder_measurable {S : Type*} [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (m : ℕ) (s : ℕ → S) :
    MeasurableSet {x : ℕ → S | ∀ k ∈ Finset.Icc 1 m, x k = s k} := by
  have hEq : {x : ℕ → S | ∀ k ∈ Finset.Icc 1 m, x k = s k} =
      ⋂ k ∈ Finset.Icc 1 m, {x : ℕ → S | x k = s k} := by
    ext x
    simp
  rw [hEq]
  exact Finset.measurableSet_biInter _ fun k _ =>
    (measurable_pi_apply (X := fun _ : ℕ => S) k) (measurableSet_singleton (s k))

/-- Every finite-coordinate cylinder with positive one-step transition
probabilities has positive `trajFrom` measure. -/
private lemma trajFrom_cylinder_pos {S : Type*} [Countable S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (step : S → PMF S) :
    ∀ (m : ℕ) (s : ℕ → S),
      (∀ k < m, 0 < step (s k) (s (k + 1))) →
      0 < (trajFrom step (s 0)) {x : ℕ → S | ∀ k ∈ Finset.Icc 1 m, x k = s k} := by
  intro m
  induction m with
  | zero =>
    intro s _
    have hset : {x : ℕ → S | ∀ k ∈ Finset.Icc 1 0, x k = s k} = Set.univ := by
      ext x
      simp
    rw [hset, measure_univ]
    norm_num
  | succ m ih =>
    intro s hstep
    let C : Set (ℕ → S) := {x | ∀ k ∈ Finset.Icc 1 (m + 1), x k = s k}
    have hCm : MeasurableSet C := trajectoryCylinder_measurable (m + 1) s
    have hμC : (trajFrom step (s 0)) C =
        ∫⁻ x, C.indicator (fun _ => (1 : ℝ≥0∞)) x ∂(trajFrom step (s 0)) :=
      (lintegral_indicator_one hCm).symm
    rw [hμC, lintegral_trajFrom step (s 0) (measurable_const.indicator hCm)]
    let t : ℕ → S := fun k => s (k + 1)
    have hstep_t : ∀ k < m, 0 < step (t k) (t (k + 1)) := by
      intro k hk
      exact hstep (k + 1) (by omega)
    have hinner_pos : 0 <
        ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (mcCons (s 0) y) ∂(trajFrom step (s 1)) := by
      let Cm : Set (ℕ → S) := {y | ∀ k ∈ Finset.Icc 1 m, y k = t k}
      have hCmm : MeasurableSet Cm := trajectoryCylinder_measurable m t
      have hcongr : ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (mcCons (s 0) y)
            ∂(trajFrom step (s 1)) =
          ∫⁻ y, Cm.indicator (fun _ => (1 : ℝ≥0∞)) y ∂(trajFrom step (s 1)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [trajFrom_ae_zero step (s 1)] with y hy0
        have hmem_iff : mcCons (s 0) y ∈ C ↔ y ∈ Cm := by
          constructor
          · intro hC k hk
            rw [Finset.mem_Icc] at hk
            have hk1 : k + 1 ∈ Finset.Icc 1 (m + 1) :=
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hval := hC (k + 1) hk1
            change y k = s (k + 1)
            simpa [mcCons] using hval
          · intro hCm k hk
            rw [Finset.mem_Icc] at hk
            rcases k with _ | k'
            · omega
            · rcases k' with _ | k''
              · have hy : y 0 = s 1 := hy0
                simpa [mcCons] using hy
              · have hk'' : k'' + 1 ∈ Finset.Icc 1 m := by
                  rw [Finset.mem_Icc]
                  omega
                have hval := hCm (k'' + 1) hk''
                change y (k'' + 1) = s (k'' + 2) at hval
                simpa [mcCons] using hval
        by_cases h : y ∈ Cm
        · have hc : mcCons (s 0) y ∈ C := hmem_iff.mpr h
          rw [Set.indicator_of_mem hc, Set.indicator_of_mem h]
        · have hc : mcCons (s 0) y ∉ C := fun hc => h (hmem_iff.mp hc)
          rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem h]
      rw [hcongr]
      change 0 < ∫⁻ y, Cm.indicator (1 : (ℕ → S) → ℝ≥0∞) y ∂(trajFrom step (s 1))
      rw [lintegral_indicator_one hCmm]
      simpa [Cm] using ih t hstep_t
    have hterm_pos : 0 < step (s 0) (s 1) *
        ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (mcCons (s 0) y)
          ∂(trajFrom step (s 1)) :=
      ENNReal.mul_pos (hstep 0 (Nat.succ_pos m)).ne' hinner_pos.ne'
    have hle : step (s 0) (s 1) *
          ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (mcCons (s 0) y)
            ∂(trajFrom step (s 1)) ≤
        ∑' s₁ : S, step (s 0) s₁ *
          ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (mcCons (s 0) y)
            ∂(trajFrom step s₁) :=
      le_tsum (fun s₁ => step (s 0) s₁ *
        ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (mcCons (s 0) y)
          ∂(trajFrom step s₁)) (s 1)
    exact lt_of_lt_of_le hterm_pos hle

/-- An all-zero list has zero sum. -/
private lemma list_sum_eq_zero_of_all_zero {L : List ℕ} (h : ∀ c ∈ L, c = 0) :
    L.sum = 0 := by
  induction L with
  | nil => simp
  | cons a r ih =>
    have ha : a = 0 := h a List.mem_cons_self
    have hr : ∀ c ∈ r, c = 0 := fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp [ha, ih hr]

/-- Positive probability of `Ṽ = 0` for every type `y`. -/
private lemma bpTrajectory_bpTotalSum_zero_pos (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (y : ℕ) :
    0 < (bpTrajectory ρ hρ ν y).real {Z : ℕ → List ℕ | bpTotalSum Z = 0} := by
  classical
  obtain ⟨s₁, hs₁0, hs₁pos⟩ := bpStepPMF_to_all_zeros_pos ρ hρ ν [y]
  have hs₁nil_pos : 0 < bpStepPMF ρ hρ ν s₁ [] := by
    rw [bpStepPMF_all_zeros_eq_pure ρ hρ ν hs₁0]
    simp [PMF.pure_apply]
  let s : ℕ → List ℕ := fun k =>
    if k = 0 then [y] else if k = 1 then s₁ else []
  have hstep : ∀ k < 2, 0 < bpStepPMF ρ hρ ν (s k) (s (k + 1)) := by
    intro k hk
    interval_cases k
    · simpa [s] using hs₁pos
    · simpa [s] using hs₁nil_pos
  have hcyl : 0 < (bpTrajectory ρ hρ ν y)
      {Z : ℕ → List ℕ | ∀ k ∈ Finset.Icc 1 2, Z k = s k} := by
    have h := trajFrom_cylinder_pos (bpStepPMF ρ hρ ν) 2 s hstep
    simpa [bpTrajectory, s] using h
  have hs₁sum : s₁.sum = 0 := list_sum_eq_zero_of_all_zero hs₁0
  have hsub : {Z : ℕ → List ℕ | ∀ k ∈ Finset.Icc 1 2, Z k = s k} ⊆
      {Z : ℕ → List ℕ | bpTotalSum Z = 0} := by
    intro Z hZ
    have hZ1 : Z 1 = s₁ := by
      have h := hZ 1 (Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
      simpa [s] using h
    have hZ2 : Z 2 = [] := by
      have h := hZ 2 (Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩)
      simpa [s] using h
    have hle := bpTotalSum_le_of_empty Z hZ2
    have hsum2 : bpSumFromOne 2 Z = 0 := by
      unfold bpSumFromOne
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [hZ1, hZ2, hs₁sum]
    have hle0 : bpTotalSum Z ≤ 0 := by
      rw [hsum2] at hle
      simpa using hle
    have hge0 := bpTotalSum_nonneg Z
    exact le_antisymm hle0 hge0
  have hpos : 0 < (bpTrajectory ρ hρ ν y) {Z : ℕ → List ℕ | bpTotalSum Z = 0} :=
    lt_of_lt_of_le hcyl (measure_mono hsub)
  rw [measureReal_def]
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- Positive probability of `Ṽ = 1` for every type `y ≥ 1` when `ν 0 < 1`. -/
private lemma bpTrajectory_bpTotalSum_one_pos {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (hν0 : ν 0 < 1) {y : ℕ} (hy : 1 ≤ y) :
    0 < (bpTrajectory ρ hρ ν y).real {Z : ℕ → List ℕ | bpTotalSum Z = 1} := by
  classical
  obtain ⟨s₁, hs₁sum, hs₁pos⟩ := exists_offspringPMF_sum_one hρ ν hν0 hy
  have hs₁step_pos : 0 < bpStepPMF ρ hρ ν [y] s₁ := by
    rw [bpStepPMF_singleton]
    exact hs₁pos
  obtain ⟨s₂, hs₂0, hs₂pos⟩ := bpStepPMF_to_all_zeros_pos ρ hρ ν s₁
  have hs₂nil_pos : 0 < bpStepPMF ρ hρ ν s₂ [] := by
    rw [bpStepPMF_all_zeros_eq_pure ρ hρ ν hs₂0]
    simp [PMF.pure_apply]
  let s : ℕ → List ℕ := fun k =>
    if k = 0 then [y] else if k = 1 then s₁ else if k = 2 then s₂ else []
  have hstep : ∀ k < 3, 0 < bpStepPMF ρ hρ ν (s k) (s (k + 1)) := by
    intro k hk
    interval_cases k
    · simpa [s] using hs₁step_pos
    · simpa [s] using hs₂pos
    · simpa [s] using hs₂nil_pos
  have hcyl : 0 < (bpTrajectory ρ hρ ν y)
      {Z : ℕ → List ℕ | ∀ k ∈ Finset.Icc 1 3, Z k = s k} := by
    have h := trajFrom_cylinder_pos (bpStepPMF ρ hρ ν) 3 s hstep
    simpa [bpTrajectory, s] using h
  have hs₂sum : s₂.sum = 0 := list_sum_eq_zero_of_all_zero hs₂0
  let μ := bpTrajectory ρ hρ ν y
  have hsub_ae : {Z : ℕ → List ℕ | ∀ k ∈ Finset.Icc 1 3, Z k = s k} ≤ᵐ[μ]
      {Z : ℕ → List ℕ | bpTotalSum Z = 1} := by
    filter_upwards [trajFrom_ae_zero (bpStepPMF ρ hρ ν) [y]] with Z hZ0 hZcyl
    have hZ1 : Z 1 = s₁ := by
      have h := hZcyl 1 (Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
      simpa [s] using h
    have hZ2 : Z 2 = s₂ := by
      have h := hZcyl 2 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
      simpa [s] using h
    have hZ3 : Z 3 = [] := by
      have h := hZcyl 3 (Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩)
      simpa [s] using h
    have hex : ∃ N : ℕ, Z N = [] := ⟨3, hZ3⟩
    let k : ℕ := Nat.find hex
    have hk_spec : Z k = [] := Nat.find_spec hex
    have hk_le : k ≤ 3 := Nat.find_min' hex hZ3
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      rw [hk_eq] at hk_spec
      have hyne : ([y] : List ℕ) ≠ [] := by simp
      exact hyne (hZ0 ▸ hk_spec)
    have hlow : (1 : ℤ) ≤ (bpSumFromOne k Z : ℤ) := by
      have hmem : 0 ∈ Finset.range k := Finset.mem_range.mpr hk_pos
      have hsingle : (Z 1).sum ≤ bpSumFromOne k Z := by
        unfold bpSumFromOne
        have h := Finset.single_le_sum (f := fun d => (Z (d + 1)).sum)
          (fun d _ => Nat.zero_le _) hmem
        simpa using h
      have hZ1sum : (Z 1).sum = 1 := by rw [hZ1]; exact hs₁sum
      have hnat : (1 : ℕ) ≤ bpSumFromOne k Z := by omega
      exact_mod_cast hnat
    have hup : (bpSumFromOne k Z : ℤ) ≤ 1 := by
      have hle_nat : bpSumFromOne k Z ≤ bpSumFromOne 3 Z :=
        bpSumFromOne_mono k 3 Z hk_le
      have hsum3 : bpSumFromOne 3 Z = 1 := by
        unfold bpSumFromOne
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp [hZ1, hZ2, hZ3, hs₁sum, hs₂sum]
      have : (1 : ℕ) ≥ bpSumFromOne k Z := by omega
      exact_mod_cast (show bpSumFromOne k Z ≤ 1 from by omega)
    have heq : bpTotalSum Z = 1 := by
      rw [bpTotalSum_of_exists Z hex]
      exact le_antisymm hup hlow
    exact heq
  have hpos : 0 < μ {Z : ℕ → List ℕ | bpTotalSum Z = 1} :=
    lt_of_lt_of_le hcyl (measure_mono_ae hsub_ae)
  rw [measureReal_def]
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- **Aperiodicity of `Ṽ`.** For `ν 0 < 1`, a fixed cutoff `Y₀ ≥ 1`, and any
angle cutoff `θa ∈ (0, π]`, there exists `c₆ > 0` such that for every
`1 ≤ y ≤ Y₀` and every `θ ∈ [-π, π]` with `|θ| ≥ θa`,
`‖E_y[e^{i θ Ṽ}]‖ ≤ 1 - c₆`. -/
theorem bpTotalSum_aperiodicity_bound (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (hν0 : ν 0 < 1) (Y₀ : ℕ) (hY₀ : 1 ≤ Y₀)
    {θa : ℝ} (hθa0 : 0 < θa) (hθaπ : θa ≤ Real.pi) :
    ∃ c₆ : ℝ, 0 < c₆ ∧
      ∀ y : ℕ, 1 ≤ y → y ≤ Y₀ →
        ∀ θ : ℝ, θa ≤ |θ| → |θ| ≤ Real.pi →
          ‖MeasureTheory.charFun
              ((bpTrajectory ρ hρ ν y).map (fun Z => (bpTotalSum Z : ℝ))) θ‖ ≤ 1 - c₆ := by
  classical
  let μ0 : ℕ → ℝ := fun y =>
    (bpTrajectory ρ hρ ν y).real {Z : ℕ → List ℕ | bpTotalSum Z = 0}
  let μ1 : ℕ → ℝ := fun y =>
    (bpTrajectory ρ hρ ν y).real {Z : ℕ → List ℕ | bpTotalSum Z = 1}
  have hμ0_pos : ∀ y : ℕ, 0 < μ0 y := fun y => bpTrajectory_bpTotalSum_zero_pos ρ hρ ν y
  have hμ1_pos : ∀ y : ℕ, 1 ≤ y → 0 < μ1 y := fun y hy =>
    bpTrajectory_bpTotalSum_one_pos hρ ν hν0 hy
  have hne : (Finset.Icc 1 Y₀).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hY₀⟩⟩
  obtain ⟨y0, hy0mem, hy0min⟩ := Finset.exists_min_image (Finset.Icc 1 Y₀) μ0 hne
  obtain ⟨y1, hy1mem, hy1min⟩ := Finset.exists_min_image (Finset.Icc 1 Y₀) μ1 hne
  have hy0I : 1 ≤ y0 ∧ y0 ≤ Y₀ := Finset.mem_Icc.mp hy0mem
  have hy1I : 1 ≤ y1 ∧ y1 ≤ Y₀ := Finset.mem_Icc.mp hy1mem
  let ε0 : ℝ := μ0 y0
  let ε1 : ℝ := μ1 y1
  have hε0pos : 0 < ε0 := hμ0_pos y0
  have hε1pos : 0 < ε1 := hμ1_pos y1 hy1I.1
  have hμ0_ge : ∀ y : ℕ, 1 ≤ y → y ≤ Y₀ → ε0 ≤ μ0 y := by
    intro y hy1 hyY
    have hmem : y ∈ Finset.Icc 1 Y₀ := Finset.mem_Icc.mpr ⟨hy1, hyY⟩
    exact hy0min y hmem
  have hμ1_ge : ∀ y : ℕ, 1 ≤ y → y ≤ Y₀ → ε1 ≤ μ1 y := by
    intro y hy1 hyY
    have hmem : y ∈ Finset.Icc 1 Y₀ := Finset.mem_Icc.mpr ⟨hy1, hyY⟩
    exact hy1min y hmem
  let d : ℝ := 1 - Real.cos θa
  have hd_pos : 0 < d := by
    have hcos_lt : Real.cos θa < 1 := by
      have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := θa)
        (le_refl (0 : ℝ)) hθaπ hθa0
      simpa using h
    dsimp only [d]
    linarith
  let a : ℝ := ε0 * ε1 * d
  have ha_pos : 0 < a := by positivity
  refine ⟨a / 2, by positivity, ?_⟩
  intro y hy1 hyY θ hθa_le hθpi
  let α : ℝ := |θ|
  have hα_nonneg : 0 ≤ α := abs_nonneg θ
  have hα_ge : θa ≤ α := hθa_le
  have hα_pi : α ≤ Real.pi := hθpi
  -- first prove the bound for the positive angle `α`
  have hpos_bound : ‖MeasureTheory.charFun
        ((bpTrajectory ρ hρ ν y).map (fun Z => (bpTotalSum Z : ℝ))) α‖ ≤ 1 - a / 2 := by
    let μ := bpTrajectory ρ hρ ν y
    let V : (ℕ → List ℕ) → ℤ := bpTotalSum
    let g : (ℕ → List ℕ) × (ℕ → List ℕ) → ℝ := fun p =>
      1 - Real.cos (α * ((V p.1 : ℝ) - (V p.2 : ℝ)))
    have hVreal : Measurable fun Z : ℕ → List ℕ => (V Z : ℝ) :=
      (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp measurable_bpTotalSum
    have hg_meas : Measurable g := by
      dsimp only [g]
      have harg : Measurable fun p : (ℕ → List ℕ) × (ℕ → List ℕ) =>
          α * ((V p.1 : ℝ) - (V p.2 : ℝ)) := by
        refine measurable_const.mul ?_
        exact (hVreal.comp measurable_fst).sub (hVreal.comp measurable_snd)
      exact measurable_const.sub (Real.continuous_cos.measurable.comp harg)
    have hg_nonneg : ∀ p, 0 ≤ g p := fun p =>
      sub_nonneg.mpr (Real.cos_le_one _)
    have hg_bound : ∀ p, ‖g p‖ ≤ 2 := by
      intro p
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg p)]
      have hc1 := Real.neg_one_le_cos (α * ((V p.1 : ℝ) - (V p.2 : ℝ)))
      have hc2 := Real.cos_le_one (α * ((V p.1 : ℝ) - (V p.2 : ℝ)))
      linarith
    have hg_int : Integrable g (μ.prod μ) :=
      (integrable_const (2 : ℝ)).mono' hg_meas.aestronglyMeasurable
        (ae_of_all _ hg_bound)
    let A1 : Set ((ℕ → List ℕ) × (ℕ → List ℕ)) :=
      {Z : ℕ → List ℕ | V Z = 1} ×ˢ {Z : ℕ → List ℕ | V Z = 0}
    have hmeas1 : MeasurableSet {Z : ℕ → List ℕ | V Z = 1} :=
      measurable_bpTotalSum (measurableSet_singleton 1)
    have hmeas0 : MeasurableSet {Z : ℕ → List ℕ | V Z = 0} :=
      measurable_bpTotalSum (measurableSet_singleton 0)
    have hA1m : MeasurableSet A1 := hmeas1.prod hmeas0
    have hpoint : ∀ p : (ℕ → List ℕ) × (ℕ → List ℕ),
        A1.indicator (fun _ => d) p ≤ g p := by
      intro p
      by_cases hp : p ∈ A1
      · rw [Set.indicator_of_mem hp]
        rcases p with ⟨Z₁, Z₂⟩
        simp only [A1, Set.mem_prod, Set.mem_ofPred_eq] at hp
        obtain ⟨h1, h0⟩ := hp
        have hdiff : (V Z₁ : ℝ) - (V Z₂ : ℝ) = 1 := by
          rw [h1, h0]; norm_num
        have hcos : Real.cos (α * ((V Z₁ : ℝ) - (V Z₂ : ℝ))) ≤ Real.cos θa := by
          rw [hdiff, mul_one]
          exact Real.cos_le_cos_of_nonneg_of_le_pi hθa0.le hα_pi hα_ge
        dsimp only [g, d]
        linarith
      · rw [Set.indicator_of_notMem hp]
        exact hg_nonneg p
    have hind_int : Integrable (A1.indicator (fun _ => d)) (μ.prod μ) :=
      (integrable_const d).indicator hA1m
    have hmono := integral_mono hind_int hg_int hpoint
    have hInt_ind : ∫ p, A1.indicator (fun _ => d) p ∂(μ.prod μ) =
        d * (μ.real {Z : ℕ → List ℕ | V Z = 1} *
          μ.real {Z : ℕ → List ℕ | V Z = 0}) := by
      rw [integral_indicator hA1m, setIntegral_const, smul_eq_mul, mul_comm,
        measureReal_prod_prod]
    have hInt_g : ∫ p, g p ∂(μ.prod μ) =
        1 - ‖MeasureTheory.charFun
            (μ.map (fun Z => (V Z : ℝ))) α‖ ^ 2 := by
      have hchar := norm_sq_charFun_int_eq_one_sub_integral_cos (μ := μ) V
        measurable_bpTotalSum α
      dsimp only [g, μ, V]
      linarith
    have hA_ge : a ≤ ∫ p, g p ∂(μ.prod μ) := by
      have h1 : μ.real {Z : ℕ → List ℕ | V Z = 1} = μ1 y := rfl
      have h0 : μ.real {Z : ℕ → List ℕ | V Z = 0} = μ0 y := rfl
      rw [hInt_ind] at hmono
      have hprod : ε0 * ε1 ≤ μ.real {Z : ℕ → List ℕ | V Z = 1} *
          μ.real {Z : ℕ → List ℕ | V Z = 0} := by
        rw [h1, h0, mul_comm (μ1 y) (μ0 y)]
        exact mul_le_mul (hμ0_ge y hy1 hyY) (hμ1_ge y hy1 hyY)
          hε1pos.le measureReal_nonneg
      have hprod_d : ε0 * ε1 * d ≤ d * (μ.real {Z : ℕ → List ℕ | V Z = 1} *
          μ.real {Z : ℕ → List ℕ | V Z = 0}) := by
        have hnonneg : 0 ≤ d := hd_pos.le
        calc ε0 * ε1 * d ≤ (μ.real {Z : ℕ → List ℕ | V Z = 1} *
              μ.real {Z : ℕ → List ℕ | V Z = 0}) * d :=
            mul_le_mul_of_nonneg_right hprod hnonneg
          _ = d * (μ.real {Z : ℕ → List ℕ | V Z = 1} *
              μ.real {Z : ℕ → List ℕ | V Z = 0}) := by ring
      exact hprod_d.trans hmono
    have hineq : 1 - ‖MeasureTheory.charFun
          ((bpTrajectory ρ hρ ν y).map (fun Z => (bpTotalSum Z : ℝ))) α‖ ^ 2 ≥ a := by
      rw [← hInt_g]
      exact hA_ge
    have hx_le1 : ‖MeasureTheory.charFun
          ((bpTrajectory ρ hρ ν y).map (fun Z => (bpTotalSum Z : ℝ))) α‖ ≤ 1 :=
      MeasureTheory.norm_charFun_le_one α
    let x : ℝ := ‖MeasureTheory.charFun
          ((bpTrajectory ρ hρ ν y).map (fun Z => (bpTotalSum Z : ℝ))) α‖
    have hx0 : 0 ≤ x := norm_nonneg _
    have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    have hmul_le : (1 - x) * (1 + x) ≤ 2 * (1 - x) := by
      have h1x : 0 ≤ 1 - x := by linarith
      have hsum_le : 1 + x ≤ 2 := by linarith
      nlinarith
    have hlow : a ≤ (1 - x) * (1 + x) := by rw [← hfac]; exact hineq
    have hx_bound : x ≤ 1 - a / 2 := by linarith
    simpa [x, μ] using hx_bound
  -- transfer from `α = |θ|` to `θ` using evenness of `‖φ‖`
  have hnorm_even : ∀ t : ℝ,
      ‖MeasureTheory.charFun
          ((bpTrajectory ρ hρ ν y).map (fun Z => (bpTotalSum Z : ℝ))) (-t)‖ =
        ‖MeasureTheory.charFun
          ((bpTrajectory ρ hρ ν y).map (fun Z => (bpTotalSum Z : ℝ))) t‖ := by
    intro t
    rw [MeasureTheory.charFun_neg, Complex.norm_conj]
  rcases le_or_gt 0 θ with hθnonneg | hθneg
  · have hα_eq : α = θ := abs_of_nonneg hθnonneg
    rwa [hα_eq] at hpos_bound
  · have hα_eq : α = -θ := abs_of_neg hθneg
    rw [hα_eq] at hpos_bound
    rw [← hnorm_even θ]
    exact hpos_bound

end EJP.P25_EJP1460
