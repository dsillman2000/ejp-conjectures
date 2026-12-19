module

public import EJP.P25_EJP1460.TBRWRootUrnEnvelopes

public section

namespace EJP.P25_EJP1460

open EJP.Lib.Probability
open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-- **Upper half of the critical tree-height exponent.** At criticality, with finite mean
and second moment of `ν`, for every `ε > 0`, almost surely
`heightLogRatio (x n) n ≤ 1/2 + ε` eventually. This proves the limsup half of
Question 1.5 of Blanc-Renaudie–Cazaux–Conchon-Kerjan–Lions–Singh (EJP 31 (2026), art. 23). -/
theorem tbrwTrajectory_ae_heightLogRatio_upper
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hcrit : ρ = 1 + 2 * (leafMean ν).toReal)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν),
      ∀ᶠ n : ℕ in atTop,
        heightLogRatio (x n) n ≤ 1 / 2 + ε := by
  classical
  let m : ℝ := (leafMean ν).toReal
  let m₂ : ℝ := (leafSecondMoment ν).toReal
  have hmean : (leafMean ν).toReal = m := rfl
  have hsecond : (leafSecondMoment ν).toReal = m₂ := rfl
  have hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal :=
    (summable_pmf_mul_natCast ν hmean_top).congr fun j => mul_comm _ _
  have htsum_eq : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) = m := by
    simpa [mul_comm] using tsum_pmf_mul_natCast_eq ν hmean
  have hm_pos : 0 < m := by
    obtain ⟨j0, hj0ne, hνj0⟩ := exists_pos_apply_of_ne_one hν0
    have hνj0R : 0 < (ν j0).toReal :=
      ENNReal.toReal_pos hνj0.ne' (PMF.apply_ne_top _ _)
    have hj0R : 0 < (j0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0ne
    have hterm : 0 < (ν j0).toReal * (j0 : ℝ) := mul_pos hνj0R hj0R
    have hsum_pos : 0 < (∑' j : ℕ, (ν j).toReal * (j : ℝ)) :=
      (summable_pmf_mul_natCast ν hmean_top).tsum_pos
        (fun j => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg j)) j0 hterm
    have hsum_eq : (∑' j : ℕ, (ν j).toReal * (j : ℝ)) = m := by
      simpa [m] using tsum_pmf_mul_natCast_eq ν hmean
    linarith
  have hcritm : ρ = 1 + 2 * m := hcrit
  have hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ := by
    rw [htsum_eq, hcritm]
    linarith
  obtain ⟨t, c1, hαt, ht1m, htsq, htge1, hc1pos, htc1, hc1m⟩ :=
    exists_critical_height_parameters hm_pos hcritm
  let δ : ℝ := ε / 8
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  have htail_summ : Summable fun j : ℕ =>
      (tbrwTrajectory ρ ν).real
        {x : ℕ → TBRWState |
          dyadicPow (1 / 2 + 4 * δ) j ≤ treeHeight (x (2 ^ j))} :=
    dyadic_height_tail_summable ρ hρ ν hν0 hmean hsecond hmean_top hsecond_top
      hm_pos hcritm hν_summ hρν hαt ht1m htsq htge1 hc1pos htc1 hc1m hδpos
  let μ := tbrwTrajectory ρ ν
  let S : ℕ → Set (ℕ → TBRWState) := fun j =>
    {x | dyadicPow (1 / 2 + 4 * δ) j ≤ treeHeight (x (2 ^ j))}
  have hENN_sum : (∑' j : ℕ, μ (S j)) ≠ ⊤ := by
    have hcongr : (fun j : ℕ => μ (S j)) =
        fun j => ENNReal.ofReal (μ.real (S j)) := by
      funext j
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hcongr]
    have hof : (∑' j : ℕ, ENNReal.ofReal (μ.real (S j))) =
        ENNReal.ofReal (∑' j : ℕ, μ.real (S j)) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun j => measureReal_nonneg) htail_summ).symm
    rw [hof]
    exact ENNReal.ofReal_ne_top
  have hae_not : ∀ᵐ x ∂μ, ∀ᶠ j : ℕ in atTop, x ∉ S j :=
    ae_eventually_notMem hENN_sum
  have hdyad : ∀ᵐ x ∂μ, ∀ᶠ j : ℕ in atTop,
      treeHeight (x (2 ^ j)) < dyadicPow (1 / 2 + 4 * δ) j := by
    filter_upwards [hae_not] with x hx
    filter_upwards [hx] with j hj
    exact Nat.lt_of_not_ge hj
  have hmono_ae := tbrwTrajectory_ae_treeHeight_mono ρ ν
  filter_upwards [hdyad, hmono_ae] with x hdyadx hmonox
  have ha_pos : 0 < 1 / 2 + 4 * δ := by linarith only [hδpos]
  have hη_pos : 0 < ε / 2 := by linarith only [hε]
  have hbound := eventually_heightLogRatio_le_of_dyadic hmonox ha_pos hdyadx hη_pos
  have hval : (1 / 2 + 4 * δ) + ε / 2 = 1 / 2 + ε := by
    dsimp [δ]
    ring
  rw [hval] at hbound
  exact hbound


private lemma list_sum_flatMap_nat {α : Type*} (L : List α) (f : α → List ℕ) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [ih]

private lemma list_range_map_sum {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ((List.range N).map f).sum = ∑ m ∈ Finset.range N, f m := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [Finset.sum_range_succ]

private lemma lintegral_nonrootShift_simBP_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (c y d : ℕ) :
    ∫⁻ V, (((simBP (nonrootShift c V) y d).sum : ℕ) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν)
      = ∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d y k := by
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  have hmeasZ : Measurable fun Z : ℕ → List ℕ => ((Z d).sum : ℝ≥0∞) :=
    (Measurable.of_discrete (f := fun L : List ℕ => ((L.sum : ℕ) : ℝ≥0∞))).comp
      (measurable_pi_apply d)
  have hmeasG : Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      simBP (nonrootShift c V) y :=
    (measurable_simBP y).comp (measurable_nonrootShift_map c)
  have hmap : μnr.map (fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      simBP (nonrootShift c V) y) = bpTrajectory ρ hρ ν y :=
    nonrootShift_simBP_law ρ hρ ν c y
  calc ∫⁻ V, ((simBP (nonrootShift c V) y d).sum : ℝ≥0∞) ∂μnr
      = ∫⁻ Z, ((Z d).sum : ℝ≥0∞)
          ∂(μnr.map (fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
            simBP (nonrootShift c V) y)) :=
          (lintegral_map hmeasZ hmeasG).symm
    _ = ∫⁻ Z, ((Z d).sum : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν y) := by rw [hmap]
    _ = ∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d y k :=
          bpTrajectory_sum_expectation ρ hρ ν d y

lemma lintegral_simBP_joinRoot_range_sum_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {t C' : ℝ} (ht : 1 ≤ t) (hC' : 0 ≤ C')
    (hrow : ∀ (d i : ℕ),
      (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d i k) ≤
        ENNReal.ofReal (C' * t ^ i))
    (x : ℕ → UrnState × ℕ) (k D : ℕ) (hD : 1 ≤ D) :
    ∫⁻ V, (((∑ d ∈ Finset.range D,
        (simBP (joinRoot x V) k d).sum : ℕ)) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν)
      ≤ ENNReal.ofReal ((k : ℝ) + ((D - 1 : ℕ) : ℝ) * C' *
          ((offspringList x k).map fun y => t ^ y).sum) := by
  classical
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  let N := urnColorsAtZeroTime x k
  let y : ℕ → ℕ := fun m => urnDrawCountAtZeroTime x k (m + 1)
  have hsim : ∀ (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) (d : ℕ),
      simBP (joinRoot x V) k (d + 1) =
        (List.range N).flatMap fun m =>
          simBP (nonrootShift (m + 1) V) (y m) d := by
    intro V d
    have h := simBP_succ_eq_flatMap_root (joinRoot x V) k d
    simpa [N, y, joinRoot, shiftUrnArray_joinRoot] using h
  have hsum_eq : ∀ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
      (∑ d ∈ Finset.range D, (simBP (joinRoot x V) k d).sum) =
        k + ∑ m ∈ Finset.range N, ∑ d' ∈ Finset.range (D - 1),
          (simBP (nonrootShift (m + 1) V) (y m) d').sum := by
    intro V
    have hDeq : D = (D - 1) + 1 := by omega
    rw [hDeq, Finset.sum_range_succ']
    have h0 : (simBP (joinRoot x V) k 0).sum = k := by
      simp [simBP, simBPTree]
    rw [h0, add_comm]
    congr 1
    have hstep : (∑ d' ∈ Finset.range (D - 1),
          (simBP (joinRoot x V) k (d' + 1)).sum) =
        ∑ d' ∈ Finset.range (D - 1),
          ∑ m ∈ Finset.range N,
            (simBP (nonrootShift (m + 1) V) (y m) d').sum := by
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [hsim V d', list_sum_flatMap_nat, list_range_map_sum]
    rw [hstep, Finset.sum_comm]
    simp
  have hmeasTerm : ∀ (m d' : ℕ),
      Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
        (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞) := by
    intro m d'
    have hmeasZ : Measurable fun Z : ℕ → List ℕ => ((Z d').sum : ℝ≥0∞) :=
      (Measurable.of_discrete (f := fun L : List ℕ => ((L.sum : ℕ) : ℝ≥0∞))).comp
        (measurable_pi_apply d')
    exact hmeasZ.comp ((measurable_simBP (y m)).comp (measurable_nonrootShift_map (m + 1)))
  have hpoint : ∀ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
      (((∑ d ∈ Finset.range D, (simBP (joinRoot x V) k d).sum : ℕ)) : ℝ≥0∞) =
        (k : ℝ≥0∞) + ∑ m ∈ Finset.range N, ∑ d' ∈ Finset.range (D - 1),
          (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞) := by
    intro V
    rw [hsum_eq V]
    simp only [Nat.cast_add, Nat.cast_sum]
  rw [lintegral_congr hpoint]
  have hInt_add :
      ∫⁻ V, ((k : ℝ≥0∞) + ∑ m ∈ Finset.range N, ∑ d' ∈ Finset.range (D - 1),
          (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞)) ∂μnr =
      ∫⁻ V, (k : ℝ≥0∞) ∂μnr +
        ∫⁻ V, (∑ m ∈ Finset.range N, ∑ d' ∈ Finset.range (D - 1),
          (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞)) ∂μnr := by
    rw [lintegral_add_left measurable_const]
  rw [hInt_add, lintegral_const, measure_univ, mul_one]
  have hsingle : ∀ (m d' : ℕ),
      ∫⁻ V, (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞) ∂μnr
        ≤ ENNReal.ofReal (C' * t ^ y m) := by
    intro m d'
    rw [lintegral_nonrootShift_simBP_sum ρ hρ ν (m + 1) (y m) d']
    exact hrow d' (y m)
  have hd_sum : ∀ m : ℕ,
      ∫⁻ V, (∑ d' ∈ Finset.range (D - 1),
          (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞)) ∂μnr
        ≤ ENNReal.ofReal (((D - 1 : ℕ) : ℝ) * (C' * t ^ y m)) := by
    intro m
    rw [lintegral_finsetSum (Finset.range (D - 1)) (fun d' _ => hmeasTerm m d')]
    calc (∑ d' ∈ Finset.range (D - 1),
            ∫⁻ V, (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞) ∂μnr)
          ≤ ∑ _d' ∈ Finset.range (D - 1), ENNReal.ofReal (C' * t ^ y m) :=
            Finset.sum_le_sum fun d' _ => hsingle m d'
        _ = ((D - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C' * t ^ y m) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ENNReal.ofReal (((D - 1 : ℕ) : ℝ) * (C' * t ^ y m)) := by
            rw [← ENNReal.ofReal_natCast (D - 1),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hm_sum : ∫⁻ V, (∑ m ∈ Finset.range N, ∑ d' ∈ Finset.range (D - 1),
        (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞)) ∂μnr
      ≤ ENNReal.ofReal (((D - 1 : ℕ) : ℝ) * C' *
          ∑ m ∈ Finset.range N, t ^ y m) := by
    rw [lintegral_finsetSum (Finset.range N)
      (fun m _ => Finset.measurable_sum _ fun d' _ => hmeasTerm m d')]
    calc (∑ m ∈ Finset.range N,
            ∫⁻ V, (∑ d' ∈ Finset.range (D - 1),
              (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞)) ∂μnr)
          ≤ ∑ m ∈ Finset.range N,
              ENNReal.ofReal (((D - 1 : ℕ) : ℝ) * (C' * t ^ y m)) :=
            Finset.sum_le_sum fun m _ => hd_sum m
        _ = ENNReal.ofReal (∑ m ∈ Finset.range N,
              ((D - 1 : ℕ) : ℝ) * (C' * t ^ y m)) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro m _
            exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC' (pow_nonneg (by linarith) _))
        _ = ENNReal.ofReal (((D - 1 : ℕ) : ℝ) * C' *
              ∑ m ∈ Finset.range N, t ^ y m) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
  have hlist_sum : (∑ m ∈ Finset.range N, t ^ y m) =
      ((offspringList x k).map fun y' => t ^ y').sum := by
    have hlist : (offspringList x k).map (fun y' : ℕ => t ^ y') =
        (List.range N).map (fun m => t ^ y m) := by
      simp [offspringList, N, y, List.map_map, Function.comp_def]
    rw [hlist]
    exact (list_range_map_sum N (fun m => t ^ y m)).symm
  have hD1_nonneg : 0 ≤ (((D - 1 : ℕ) : ℝ) * C' *
      ((offspringList x k).map fun y' => t ^ y').sum) := by
    have hsum_nn : 0 ≤ ((offspringList x k).map fun y' => t ^ y').sum := by
      rw [← hlist_sum]
      exact Finset.sum_nonneg fun m _ => pow_nonneg (by linarith) _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC') hsum_nn
  calc (k : ℝ≥0∞) + ∫⁻ V, (∑ m ∈ Finset.range N, ∑ d' ∈ Finset.range (D - 1),
        (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞)) ∂μnr
      ≤ (k : ℝ≥0∞) + ENNReal.ofReal (((D - 1 : ℕ) : ℝ) * C' *
          ∑ m ∈ Finset.range N, t ^ y m) := add_le_add le_rfl hm_sum
    _ = (k : ℝ≥0∞) + ENNReal.ofReal (((D - 1 : ℕ) : ℝ) * C' *
          ((offspringList x k).map fun y' => t ^ y').sum) := by rw [hlist_sum]
    _ = ENNReal.ofReal ((k : ℝ) + ((D - 1 : ℕ) : ℝ) * C' *
          ((offspringList x k).map fun y' => t ^ y').sum) := by
        rw [← ENNReal.ofReal_natCast k,
          ← ENNReal.ofReal_add (Nat.cast_nonneg k) hD1_nonneg]


private lemma F2_shifted_extinct {U : List ℕ → ℕ → UrnState × ℕ}
    {M H n : ℕ} (hM : 0 < M) (hvalid : ValidUrnArray U)
    (hroot_unb : ∀ M' : ℕ, ∃ k, M' ≤ urnPosCount (U []) k)
    (hF2 : rootStopIndex U M ≤ rootLoopCount (simTBRW U) n ∧
      treeHeight (simTBRW U n) < H) :
    ∀ j : Fin M,
      simBP (shiftUrnArray [activeChildAt (U []) (rootStopIndex U M) j.val] U)
        1 (H + 1) = [] := by
  classical
  let x := U []
  let k := rootStopIndex U M
  have hk_eq : k = urnStopIndex x M := rfl
  have hroot_ex : ∃ k', M ≤ urnPosCount x k' := hroot_unb M
  have hk1 : 1 ≤ k := by
    refine urnStopIndex_pos_of_pos hM ?_ hroot_ex
    simpa [x] using (hvalid []).1
  have hspec : M ≤ urnPosCount x k := by
    rw [hk_eq]
    exact urnStopIndex_spec (x := x) (M := M) hroot_ex
  have hlen : M ≤ (activeChildList x k).length := by
    rw [length_activeChildList]
    exact hspec
  have hτle := rootLoopTime_le_of_le_rootLoopCount hF2.1
  let n0 := (rootLoopTime (simTBRW U) (rootStopIndex U M)).untopD 0
  have hτeq : rootLoopTime (simTBRW U) k = (n0 : WithTop ℕ) := by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hτle.1
    change rootLoopTime (simTBRW U) (rootStopIndex U M) = (n0 : WithTop ℕ)
    have hnt : n0 = t := by
      dsimp [n0]
      rw [← ht]
      exact WithTop.untopD_coe 0 t
    rw [hnt]
    exact ht.symm
  intro j
  by_contra hne
  let c := activeChildAt x k j.val
  have hcprops := activeChildAt_props hlen j
  have hc1 : 1 ≤ c := hcprops.1
  have hcN : c ≤ urnColorsAtZeroTime x k := hcprops.2.1
  have hcy : 1 ≤ urnDrawCountAtZeroTime x k c := hcprops.2.2
  let y := urnDrawCountAtZeroTime (U []) k c
  have hy1 : 1 ≤ y := hcy
  have hvalidShift : ValidUrnArray (shiftUrnArray [c] U) := by
    intro w
    exact hvalid ([c] ++ w)
  have hne_y : simBP (shiftUrnArray [c] U) y (H + 1) ≠ [] := by
    exact simBP_nonempty_mono_type hvalidShift hy1 (by simpa [c, y, x] using hne)
  have htree_ne : simBPTree (shiftUrnArray [c] U) y (H + 1) ≠ [] := by
    intro hnil
    apply hne_y
    unfold simBP
    rw [hnil]
    simp
  obtain ⟨p0, hp0, hp0pos⟩ :=
    exists_pos_type_of_simBPTree_succ_nonempty hvalidShift y H (by simpa using htree_ne)
  have hp' : ([c] ++ p0.1, p0.2) ∈ simBPTree U k (H + 1) := by
    refine simBPTree_mem_prefix_root_child (U := U) (k := k) (c := c) (d := H)
      hc1 ?_ hp0
    simpa [x] using hcN
  have hpos' : 1 ≤ ([c] ++ p0.1, p0.2).2 := by simpa using hp0pos
  have hheight_ge : H + 1 ≤ treeHeight (simTBRW U n0) := by
    simpa [k] using simBPTree_pos_type_treeHeight_ge hvalid hk1 hτeq hp' hpos'
  have hn0le : n0 ≤ n := hτle.2
  have hmono := (simTBRW_treeHeight_mono U) hn0le
  have : H + 1 ≤ treeHeight (simTBRW U n) := le_trans hheight_ge hmono
  omega


set_option maxHeartbeats 1000000 in
private lemma exists_critical_survReal_type_one_lower
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℕ in atTop,
      c / ((D : ℝ) * Real.log (D : ℝ)) ≤ survReal ρ hρ ν D 1 := by
  classical
  have htsum_eq : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) = m := by
    simpa [mul_comm] using tsum_pmf_mul_natCast_eq ν hmean
  have hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal := by
    rw [htsum_eq]; exact hm
  have hcrit' : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) := by
    rw [htsum_eq]; exact hcrit
  obtain ⟨t, c1, hαt, ht1m, htsq, htge1, hc1pos, htc1, hc1m⟩ :=
    exists_critical_height_parameters hm hcrit
  have hρgt1 : 1 < ρ := by rw [hcrit]; linarith
  have hα_gt1 : 1 < ρ / (1 + m) := by
    rw [hcrit, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + m)]
    linarith
  have ht_gt1 : 1 < t := lt_trans hα_gt1 hαt
  have hαt' : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t := by
    rw [htsum_eq]; exact hαt
  obtain ⟨C, hCpos, hCge1, hrow⟩ :=
    critical_tsum_urnMatrixPow_le_geom (ρ := ρ) (t := t) hρ hν_summ hm_pos hcrit'
      ht_gt1 htsq hαt'
  have hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤ := by
    intro d i k
    have hsum : (∑' k' : ℕ, urnMatrixPow ρ hρ ν d i k') ≤
        ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) :=
      critical_tsum_urnMatrixPow_le hρ hν_summ hm_pos hcrit' d i
    have hterm : urnMatrixPow ρ hρ ν d i k ≤
        ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) :=
      (le_tsum (fun k' => urnMatrixPow ρ hρ ν d i k') k).trans hsum
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hterm
  let κ : ℝ := m / (1 + m - t)
  let k1 : ℝ := (t - 1) ^ 2 / (ρ - t ^ 2)
  let Cphi : ℝ := ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t))
  let a0 : ℝ := ((1 + (1 - κ) ^ 2) * m₂
      + (k1 + 2 * (t - 1) * κ * (1 - κ) - 2 * m) * m
      + Cphi + 2 * m * ρ) / (2 * m)
  let a : ℝ := max 0 a0
  have ha : 0 ≤ a := le_max_left _ _
  have hconst :
      (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0 := by
    have hzero := lyapunovPhi_const_eq_zero (m := m) (m₂ := m₂) (t := t) (ρ := ρ)
      (κ := κ) (k1 := k1) hm
    dsimp only at hzero
    have hzero' :
        (1 + (1 - κ) ^ 2) * m₂
          + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a0 - 2 * m) * m
          + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a0 + 2 * m * ρ = 0 := by
      simpa [a0, Cphi] using hzero
    have hdiff :
        (1 + (1 - κ) ^ 2) * m₂
          + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
          + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ =
        ((1 + (1 - κ) ^ 2) * m₂
          + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a0 - 2 * m) * m
          + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a0 + 2 * m * ρ)
          - 2 * m * (a - a0) := by ring
    have ha_ge : 0 ≤ a - a0 := by
      dsimp [a]
      linarith [le_max_right (0 : ℝ) a0]
    nlinarith [hzero', hdiff, ha_ge, hm]
  have htρ : t < ρ := by nlinarith [ht_gt1, htsq]
  have htpos : 0 < t := by linarith
  have hratio_pos : 0 < Real.log (ρ / t) := by
    apply Real.log_pos
    rw [lt_div_iff₀ htpos]
    linarith
  let cA : ℝ := 2 / Real.log (ρ / t)
  have hcApos : 0 < cA := by dsimp [cA]; positivity
  have hclog : 1 < cA * Real.log (ρ / t) := by
    have heq : cA * Real.log (ρ / t) = 2 := by
      dsimp [cA]
      field_simp [hratio_pos.ne']
    linarith
  obtain ⟨c, hcpos, hc⟩ :=
    eventually_survReal_type_one_ge (m := m) (m₂ := m₂) (t := t) (ρ := ρ)
      (κ := κ) (k1 := k1) (a := a) (C := C) (c := cA)
      ν hm hcrit hρ ht1m htge1 htsq rfl rfl hmean hsecond hmean_top hsecond_top
      hconst ha (le_of_lt hCpos) hcApos hclog hrow hfin hν_summ hρν hm_pos hcrit'
  exact ⟨c, hcpos, hc⟩


private lemma real_nonrootShifts_all_extinct_eq (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {M : ℕ} (c : Fin M → ℕ) (hc : Function.Injective c) (D : ℕ) :
    (Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν).real
        {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
          ∀ j : Fin M, simBP (nonrootShift (c j) V) 1 D = []}
      = (1 - survReal ρ hρ ν D 1) ^ M := by
  classical
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  let μ1 := bpTrajectory ρ hρ ν 1
  let F : ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) →
      (Fin M → (ℕ → List ℕ)) :=
    fun V j => simBP (nonrootShift (c j) V) 1
  let S : Set (ℕ → List ℕ) := {Z | Z D = []}
  let Event : Set (Fin M → (ℕ → List ℕ)) := {ω | ∀ j : Fin M, ω j ∈ S}
  have hSmeas : MeasurableSet S := by
    have h := measurableSet_eq_fun
      (f := fun Z : ℕ → List ℕ => Z D) (g := fun _ => ([] : List ℕ))
      (measurable_pi_apply D) measurable_const
    simpa [S] using h
  have hFmeas : Measurable F := by
    refine Measurable.of_eval fun j => ?_
    exact (measurable_simBP 1).comp (measurable_nonrootShift_map (c j))
  have hEvent_eq : Event = Set.univ.pi (fun _ : Fin M => S) := by
    ext ω
    simp [Event]
  have hEvent_meas : MeasurableSet Event := by
    rw [hEvent_eq]
    exact MeasurableSet.univ_pi fun _ => hSmeas
  have hpre : {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
      ∀ j : Fin M, simBP (nonrootShift (c j) V) 1 D = []} = F ⁻¹' Event := rfl
  have hmeas_eq : μnr (F ⁻¹' Event) = (Measure.pi fun _ : Fin M => μ1) Event := by
    rw [← Measure.map_apply hFmeas hEvent_meas, nonroot_shifts_simBP_pi_law ρ hρ ν c hc 1]
  have hpi : (Measure.pi fun _ : Fin M => μ1) Event =
      (μ1 S) ^ M := by
    rw [hEvent_eq, Measure.pi_pi]
    simp [Finset.prod_const, Fintype.card_fin]
  have hSreal : μ1.real S = 1 - survReal ρ hρ ν D 1 := by
    have hcompl : Sᶜ = {Z : ℕ → List ℕ | Z D ≠ []} := by
      ext Z; simp [S]
    have hsurv : (bpTrajectory ρ hρ ν 1).real {Z : ℕ → List ℕ | Z D ≠ []}
        = survReal ρ hρ ν D 1 :=
      (survReal_eq_measureReal hρ ν D 1).symm
    have hc := measureReal_compl (μ := μ1) hSmeas
    rw [hcompl, hsurv, probReal_univ] at hc
    change μ1.real S = 1 - survReal ρ hρ ν D 1
    linarith
  rw [measureReal_def, hpre, hmeas_eq, hpi, ENNReal.toReal_pow]
  change (μ1 S).toReal ^ M = (1 - survReal ρ hρ ν D 1) ^ M
  rw [show (μ1 S).toReal = μ1.real S from rfl, hSreal]


set_option maxHeartbeats 1000000 in
private lemma measureReal_F2_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {M H n : ℕ} (hM : 0 < M) :
    (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          rootStopIndex U M ≤ rootLoopCount (simTBRW U) n ∧
            treeHeight (simTBRW U n) < H}
      ≤ (1 - survReal ρ hρ ν (H + 1) 1) ^ M := by
  classical
  let μU := urnArrayMeasure ρ hρ ν
  let μroot := urnTrajectory ρ hρ ν
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  have hprob_root : IsProbabilityMeasure μroot := by
    dsimp [μroot]; infer_instance
  have hprob_nr : IsProbabilityMeasure μnr := by
    dsimp [μnr]; infer_instance
  let F2 : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | rootStopIndex U M ≤ rootLoopCount (simTBRW U) n ∧
      treeHeight (simTBRW U n) < H}
  have hStopMeas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      rootStopIndex U M := measurable_rootStopIndex M
  have hLoopMeas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      rootLoopCount (simTBRW U) n :=
    (measurable_rootLoopCount n).comp measurable_simTBRW
  have hHeightMeas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      treeHeight (simTBRW U n) :=
    (measurable_from_top (f := fun s : TBRWState => treeHeight s)).comp
      ((measurable_pi_apply n).comp measurable_simTBRW)
  have hF2_meas : MeasurableSet F2 := by
    have h1 : MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ |
        rootStopIndex U M ≤ rootLoopCount (simTBRW U) n} :=
      measurableSet_le hStopMeas hLoopMeas
    have h2 : MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ |
        treeHeight (simTBRW U n) < H} :=
      measurableSet_lt hHeightMeas measurable_const
    have h12 := h1.inter h2
    convert h12 using 1
    ext U
    simp [F2]
  let S : Set ((ℕ → UrnState × ℕ) ×
      ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ)) :=
    {p | joinRoot p.1 p.2 ∈ F2}
  have hS_meas : MeasurableSet S := measurable_joinRoot hF2_meas
  have hμE : μU F2 = (μroot.prod μnr) S := by
    have hpre : splitRoot ⁻¹' S = F2 := by
      ext U
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq]
      rw [joinRoot_splitRoot U]
    calc μU F2 = μU (splitRoot ⁻¹' S) := by rw [hpre]
      _ = (μU.map splitRoot) S := (Measure.map_apply measurable_splitRoot hS_meas).symm
      _ = (μroot.prod μnr) S := by
          have hmap : μU.map splitRoot = μroot.prod μnr := by
            dsimp [μU, μroot, μnr, splitRoot]
            exact urnArrayMeasure_map_split_root (ρ := ρ) hρ ν
          rw [hmap]
  have hroot_ae : ∀ᵐ x ∂μroot, UrnGood x ∧
      (∀ M' : ℕ, ∃ k, M' ≤ urnPosCount x k) := by
    filter_upwards [urnTrajectory_ae_good hρ hν_summ hρν,
      urnTrajectory_ae_urnPosCount_unbounded hρ hν0 hν_summ hρν] with x hx hxu
    exact ⟨hx, hxu⟩
  have hnr_good := ae_nonroot_urnGood (ρ := ρ) hρ (ν := ν) hν_summ hρν
  have hnr_good_all : ∀ᵐ V ∂μnr, ∀ w : {w : List ℕ // w ≠ []}, UrnGood (V w) := by
    simpa [μnr, ae_all_iff] using hnr_good
  have hcond : ∀ᵐ x ∂μroot,
      μnr (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal ((1 - survReal ρ hρ ν (H + 1) 1) ^ M) := by
    filter_upwards [hroot_ae] with x hxgood
    rcases hxgood with ⟨hxgood, hxunb⟩
    let k := urnStopIndex x M
    have hkpos : 1 ≤ k := urnStopIndex_pos_of_pos hM hxgood.1 (hxunb M)
    have hkspec : M ≤ urnPosCount x k := urnStopIndex_spec (x := x) (M := M) (hxunb M)
    have hlen : M ≤ (activeChildList x k).length := by
      rw [length_activeChildList]; exact hkspec
    let c : Fin M → ℕ := fun j => activeChildAt x k j.val
    have hc_inj : Function.Injective c := activeChildAt_injective hlen
    let E : Set ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :=
      {V | ∀ j : Fin M, simBP (nonrootShift (c j) V) 1 (H + 1) = []}
    let BadV : Set ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :=
      {V | ¬ ValidUrnArray (joinRoot x V)}
    have hBadV_zero : μnr BadV = 0 := by
      have hnull : μnr {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
          ∃ w : {w : List ℕ // w ≠ []}, ¬ UrnGood (V w)} = 0 := by
        have h := ae_iff.mp hnr_good_all
        simpa only [not_forall] using h
      refine measure_mono_null ?_ hnull
      intro V hV
      by_contra hnot
      have hnot' : ∀ w : {w : List ℕ // w ≠ []}, UrnGood (V w) := by
        intro w
        by_contra hwbad
        exact hnot ⟨w, hwbad⟩
      apply hV
      refine validUrnArray_of_forall_urnGood ?_
      intro w
      by_cases hw : w = []
      · subst hw
        simpa [joinRoot] using hxgood
      · have hgood := hnot' ⟨w, hw⟩
        simpa [joinRoot, hw] using hgood
    have hsub : Prod.mk x ⁻¹' S ⊆ E ∪ BadV := by
      intro V hV
      by_cases hvalid : ValidUrnArray (joinRoot x V)
      · left
        have hjoinF2 : joinRoot x V ∈ F2 := hV
        have hall := F2_shifted_extinct (U := joinRoot x V) (M := M) (H := H) (n := n)
          hM hvalid (by simpa [joinRoot] using hxunb) hjoinF2
        intro j
        have hj := hall j
        have hshift : shiftUrnArray [activeChildAt (joinRoot x V []) (rootStopIndex (joinRoot x V) M) j.val]
            (joinRoot x V)
            = nonrootShift (c j) V := by
          have hrootval : (joinRoot x V []) = x := by simp [joinRoot]
          have hrootstop : rootStopIndex (joinRoot x V) M = k := by
            simp [rootStopIndex, joinRoot, k]
          rw [hrootval, hrootstop, shiftUrnArray_joinRoot]
        rw [hshift] at hj
        exact hj
      · exact Or.inr hvalid
    have hmeas_le : μnr (Prod.mk x ⁻¹' S) ≤ μnr E := by
      calc μnr (Prod.mk x ⁻¹' S) ≤ μnr (E ∪ BadV) := measure_mono hsub
        _ ≤ μnr E + μnr BadV := measure_union_le _ _
        _ = μnr E := by rw [hBadV_zero, add_zero]
    have hEeq := real_nonrootShifts_all_extinct_eq ρ hρ ν c hc_inj (H + 1)
    calc μnr (Prod.mk x ⁻¹' S) ≤ μnr E := hmeas_le
      _ = ENNReal.ofReal (μnr.real E) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ = ENNReal.ofReal ((1 - survReal ρ hρ ν (H + 1) 1) ^ M) := by
          rw [hEeq]
  have hprod_le : (μroot.prod μnr) S ≤ ENNReal.ofReal ((1 - survReal ρ hρ ν (H + 1) 1) ^ M) := by
    rw [Measure.prod_apply hS_meas]
    calc ∫⁻ x, μnr (Prod.mk x ⁻¹' S) ∂μroot
        ≤ ∫⁻ _x, ENNReal.ofReal ((1 - survReal ρ hρ ν (H + 1) 1) ^ M) ∂μroot :=
          lintegral_mono_ae hcond
      _ = ENNReal.ofReal ((1 - survReal ρ hρ ν (H + 1) 1) ^ M) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hreal_eq : (μroot.prod μnr).real S =
      ENNReal.toReal ((μroot.prod μnr) S) := rfl
  calc μU.real F2 = (μU F2).toReal := rfl
    _ = ((μroot.prod μnr) S).toReal := by rw [hμE]
    _ ≤ ENNReal.toReal (ENNReal.ofReal ((1 - survReal ρ hρ ν (H + 1) 1) ^ M)) :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le
    _ = (1 - survReal ρ hρ ν (H + 1) 1) ^ M := by
        refine ENNReal.toReal_ofReal (pow_nonneg ?_ M)
        have hle : survReal ρ hρ ν (H + 1) 1 ≤ 1 :=
          survReal_le_one ρ hρ ν (H + 1) 1
        linarith


private lemma measurableSet_F1b (M D n : ℕ) :
    MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ |
      n < rootStopIndex U M + 2 * ∑ d ∈ Finset.range D,
        (simBP U (rootStopIndex U M) d).sum} := by
  classical
  have hEq : {U : List ℕ → ℕ → UrnState × ℕ |
      n < rootStopIndex U M + 2 * ∑ d ∈ Finset.range D,
        (simBP U (rootStopIndex U M) d).sum} =
      ⋃ k : ℕ, ({U : List ℕ → ℕ → UrnState × ℕ | rootStopIndex U M = k} ∩
        {U | n < k + 2 * ∑ d ∈ Finset.range D, (simBP U k d).sum}) := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨rootStopIndex U M, rfl, h⟩
    · rintro ⟨k, hk, h⟩
      simpa [hk] using h
  rw [hEq]
  refine MeasurableSet.iUnion fun k => ?_
  refine (measurable_rootStopIndex M (measurableSet_singleton k)).inter ?_
  have hG : Measurable fun Z : ℕ → List ℕ =>
      ∑ d ∈ Finset.range D, (Z d).sum := by
    have hEq2 : (fun Z : ℕ → List ℕ => ∑ d ∈ Finset.range D, (Z d).sum) =
        fun Z => (Finset.range D).sum (fun d => (Z d).sum) := rfl
    rw [hEq2]
    exact Finset.measurable_sum _ fun d _ =>
      (Measurable.of_discrete (f := fun L : List ℕ => L.sum)).comp
        (measurable_pi_apply d)
  have hZmeas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      ∑ d ∈ Finset.range D, (simBP U k d).sum :=
    hG.comp (measurable_simBP k)
  have hset : {U : List ℕ → ℕ → UrnState × ℕ |
      n < k + 2 * ∑ d ∈ Finset.range D, (simBP U k d).sum} =
      (fun U => ∑ d ∈ Finset.range D, (simBP U k d).sum) ⁻¹'
        {z : ℕ | n < k + 2 * z} := rfl
  rw [hset]
  exact hZmeas (MeasurableSet.of_discrete)


set_option maxHeartbeats 1000000 in
lemma measureReal_F1b_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t C' : ℝ} (ht : 1 ≤ t) (hCge1 : 1 ≤ C')
    (hrow : ∀ (d i : ℕ),
      (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d i k) ≤
        ENNReal.ofReal (C' * t ^ i))
    {m : ℝ} (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    (hm : 0 < m)
    {M R2 R0 D n : ℕ} {c1 Cmass : ℝ}
    (hR0R2 : R0 ≤ R2) (hR01 : 1 ≤ R0)
    (hc1 : 0 < c1) (hη : (t - 1) / c1 < 1)
    (hCmass_nn : 0 ≤ Cmass)
    (hCmass_big : 2 * m ≤ (1 - (t - 1) / c1) * Cmass)
    (hCmass_base : (R0 : ℝ) * m * (1 + (t - 1) / ρ) ^ R0 ≤ Cmass * (R0 : ℝ))
    (hD1 : 1 ≤ D) (hR2pos : 0 < R2) (hR2_n4 : R2 ≤ n / 4) :
    (urnArrayMeasure ρ hρ ν).real
      {U : List ℕ → ℕ → UrnState × ℕ |
        n < rootStopIndex U M + 2 * ∑ d ∈ Finset.range D,
          (simBP U (rootStopIndex U M) d).sum}
    ≤ (4 * C' * (1 + 1 / c1) * (D : ℝ) / (n : ℝ)) *
        (Cmass * (R2 : ℝ)) +
      (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | ¬ (goodColor x R0 c1 R2 ∧
          urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ))} := by
  classical
  let μU := urnArrayMeasure ρ hρ ν
  let μroot := urnTrajectory ρ hρ ν
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  have hprob_root : IsProbabilityMeasure μroot := by
    dsimp [μroot]; infer_instance
  have hprob_nr : IsProbabilityMeasure μnr := by
    dsimp [μnr]; infer_instance
  have hnpos_nat : 0 < n := by
    have hR2pos' : 0 < R2 := hR2pos
    omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos_nat
  have hCnonneg : 0 ≤ C' := le_trans zero_le_one hCge1
  let F : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | n < rootStopIndex U M + 2 * ∑ d ∈ Finset.range D,
      (simBP U (rootStopIndex U M) d).sum}
  have hF_meas : MeasurableSet F := measurableSet_F1b M D n
  let Sset : Set ((ℕ → UrnState × ℕ) ×
      ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ)) :=
    {p | joinRoot p.1 p.2 ∈ F}
  have hS_meas : MeasurableSet Sset := measurable_joinRoot hF_meas
  have hμF : μU F = (μroot.prod μnr) Sset := by
    have hpre : splitRoot ⁻¹' Sset = F := by
      ext U
      simp only [Set.mem_preimage, Sset, Set.mem_ofPred_eq]
      rw [joinRoot_splitRoot U]
    calc μU F = μU (splitRoot ⁻¹' Sset) := by rw [hpre]
      _ = (μU.map splitRoot) Sset := (Measure.map_apply measurable_splitRoot hS_meas).symm
      _ = (μroot.prod μnr) Sset := by
          have hmap : μU.map splitRoot = μroot.prod μnr := by
            dsimp [μU, μroot, μnr, splitRoot]
            exact urnArrayMeasure_map_split_root (ρ := ρ) hρ ν
          rw [hmap]
  let Q : Set (ℕ → UrnState × ℕ) :=
    {x | goodColor x R0 c1 R2 ∧
      urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ)}
  have hQ_meas : MeasurableSet Q :=
    (measurableSet_goodColor R0 c1 R2).inter
      (measurableSet_urnZeroTime_urnStopIndex_le M R2)
  let weight : ℝ := 4 * C' * (1 + 1 / c1) * (D : ℝ) / (n : ℝ)
  have hweight_nn : 0 ≤ weight := by
    have hc1inv : 0 ≤ 1 / c1 := by positivity
    have hDnn : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
    dsimp [weight]
    positivity
  have hgoodMass_bound :
      ∫⁻ x, ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x ∂μroot
        ≤ ENNReal.ofReal (Cmass * (R2 : ℝ)) := by
    have hbase := goodMass_base_le hρ ν hmean hmean_top hm.le ht R0 c1
    have hbase_bound :
        ∫⁻ x, ENNReal.ofReal (colorA t x R0) * goodInd R0 c1 R0 x ∂μroot
          ≤ ENNReal.ofReal (Cmass * (R0 : ℝ)) :=
      hbase.trans (ENNReal.ofReal_le_ofReal hCmass_base)
    exact goodMass_le_linear hρ ν hmean hmean_top hm.le ht hR01 hc1 hη
      hCmass_nn hCmass_big hbase_bound R2 hR0R2
  have hpoint_cond : ∀ᵐ x ∂μroot,
      μnr (Prod.mk x ⁻¹' Sset) ≤
        ENNReal.ofReal weight *
            (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) +
          Qᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    filter_upwards [urnTrajectory_ae_good hρ hν_summ hρν] with x hxgood
    by_cases hxQ : x ∈ Q
    · have hxG : goodColor x R0 c1 R2 := hxQ.1
      have hxLe : urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ) := hxQ.2
      let k := urnStopIndex x M
      have hpre_eq : Prod.mk x ⁻¹' Sset =
          {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
            n < k + 2 * ∑ d ∈ Finset.range D,
              (simBP (joinRoot x V) k d).sum} := by
        ext V
        simp [Sset, F, rootStopIndex, joinRoot, k]
      have hfin : urnZeroTime x k ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top hxLe
      have hk_eq : k = urnZeroCount x ((urnZeroTime x k).untopD 0) :=
        (urnZeroCount_untopD_urnZeroTime x hfin).symm
      have hτle : (urnZeroTime x k).untopD 0 ≤ R2 :=
        urnZeroTime_untopD_le_coe hfin hxLe
      have hk_le_R2 : k ≤ R2 := by
        calc k = urnZeroCount x ((urnZeroTime x k).untopD 0) := hk_eq
          _ ≤ (urnZeroTime x k).untopD 0 := urnZeroCount_le_self x _
          _ ≤ R2 := hτle
      have hk_lt_n : k < n := by omega
      have hnk_ge : n / 2 ≤ n - k := by omega
      have hnk_pos_nat : 0 < n - k := Nat.sub_pos_of_lt hk_lt_n
      have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk_pos_nat
      have hA_nonneg : 0 ≤ colorA t x R2 := by
        unfold colorA
        exact Finset.sum_nonneg fun c _ => pow_nonneg (by linarith) _
      have hsum_eq : ((offspringList x k).map fun y => t ^ y).sum =
          colorA t x ((urnZeroTime x k).untopD 0) :=
        offspringList_map_pow_eq_colorA x t k
      have hAmono : colorA t x ((urnZeroTime x k).untopD 0) ≤ colorA t x R2 :=
        colorA_mono_of_step (fun m => (hxgood.2.1 m).1) ht hτle
      have hsum_k_le : ((offspringList x k).map fun y => t ^ y).sum ≤
          colorA t x R2 := hsum_eq ▸ hAmono
      have hA_ge_colorC : (colorC x R2 : ℝ) ≤ colorA t x R2 := by
        unfold colorA
        have hcard : (Finset.Icc 1 (colorC x R2)).card = colorC x R2 := by
          unfold colorC
          rw [Nat.card_Icc]
          omega
        calc (colorC x R2 : ℝ)
            = ((Finset.Icc 1 (colorC x R2)).card : ℝ) := by rw [hcard]
          _ = ∑ c ∈ Finset.Icc 1 (colorC x R2), (1 : ℝ) := by simp
          _ ≤ ∑ c ∈ Finset.Icc 1 (colorC x R2), t ^ urnColorCount x R2 c :=
              Finset.sum_le_sum fun c _ => one_le_pow₀ ht
      have hcolorC_ge : c1 * (R2 : ℝ) ≤ (colorC x R2 : ℝ) :=
        hxG R2 hR0R2 le_rfl
      have hkc1 : c1 * (k : ℝ) ≤ colorA t x R2 := by
        have hkR : (k : ℝ) ≤ (R2 : ℝ) := by exact_mod_cast hk_le_R2
        have h1 : c1 * (k : ℝ) ≤ c1 * (R2 : ℝ) :=
          mul_le_mul_of_nonneg_left hkR hc1.le
        linarith
      have hk_le_A : (k : ℝ) ≤ (1 / c1) * colorA t x R2 := by
        have hdiv : (k : ℝ) ≤ colorA t x R2 / c1 :=
          (le_div_iff₀ hc1).mpr (by simpa [mul_comm] using hkc1)
        calc (k : ℝ) ≤ colorA t x R2 / c1 := hdiv
          _ = (1 / c1) * colorA t x R2 := by ring
      have hDminus_le : (((D - 1 : ℕ)) : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast Nat.sub_le D 1
      have hDge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      have hDC_ge1 : (1 : ℝ) ≤ (D : ℝ) * C' := by nlinarith
      have hcoeff_le : (((D - 1 : ℕ)) : ℝ) * C' ≤ (D : ℝ) * C' :=
        mul_le_mul_of_nonneg_right hDminus_le hCnonneg
      have hkA_le : (k : ℝ) ≤ ((D : ℝ) * C' / c1) * colorA t x R2 := by
        calc (k : ℝ) ≤ (1 / c1) * colorA t x R2 := hk_le_A
          _ ≤ ((D : ℝ) * C' / c1) * colorA t x R2 := by
              refine mul_le_mul_of_nonneg_right ?_ hA_nonneg
              exact div_le_div_of_nonneg_right hDC_ge1 hc1.le
      have hnum_le :
          (k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2 ≤
            ((D : ℝ) * C' * (1 + 1 / c1)) * colorA t x R2 := by
        have h2 : (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2 ≤
            ((D : ℝ) * C') * colorA t x R2 :=
          mul_le_mul_of_nonneg_right hcoeff_le hA_nonneg
        have h3 : ((D : ℝ) * C' / c1) * colorA t x R2 =
            ((D : ℝ) * C') * (1 / c1) * colorA t x R2 := by ring
        rw [h3] at hkA_le
        nlinarith
      let event : Set ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :=
        {V | n < k + 2 * ∑ d ∈ Finset.range D,
          (simBP (joinRoot x V) k d).sum}
      let Sfun : ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) → ℝ≥0∞ :=
        fun V => (((∑ d ∈ Finset.range D, (simBP (joinRoot x V) k d).sum : ℕ)) : ℝ≥0∞)
      have hjoin_meas : Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
          joinRoot x V :=
        measurable_joinRoot.comp (measurable_const.prodMk measurable_id)
      have hSfun_meas : Measurable Sfun := by
        have hZmeas : Measurable fun Z : ℕ → List ℕ =>
            (((∑ d ∈ Finset.range D, (Z d).sum : ℕ)) : ℝ≥0∞) := by
          have hEq : (fun Z : ℕ → List ℕ =>
              (((∑ d ∈ Finset.range D, (Z d).sum : ℕ)) : ℝ≥0∞)) =
              fun Z => ∑ d ∈ Finset.range D, (((Z d).sum : ℕ) : ℝ≥0∞) := by
            funext Z
            simp only [Nat.cast_sum]
          rw [hEq]
          exact Finset.measurable_sum _ fun d _ =>
            (Measurable.of_discrete
              (f := fun L : List ℕ => ((L.sum : ℕ) : ℝ≥0∞))).comp
              (measurable_pi_apply d)
        dsimp [Sfun]
        exact hZmeas.comp ((measurable_simBP k).comp hjoin_meas)
      have hInt := lintegral_simBP_joinRoot_range_sum_le ρ hρ ν ht hCnonneg hrow x k D hD1
      have hInt_le :
          ∫⁻ V, Sfun V ∂μnr ≤
            ENNReal.ofReal (k + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) := by
        refine hInt.trans (ENNReal.ofReal_le_ofReal ?_)
        have hmul_le : ((((D - 1 : ℕ)) : ℝ) * C') *
              ((offspringList x k).map fun y => t ^ y).sum ≤
            ((((D - 1 : ℕ)) : ℝ) * C') * colorA t x R2 :=
          mul_le_mul_of_nonneg_left hsum_k_le
            (mul_nonneg (Nat.cast_nonneg _) hCnonneg)
        linarith
      let ε : ℝ≥0∞ := ENNReal.ofReal (((n - k : ℕ) : ℝ) / 2)
      have hε_nonneg : 0 ≤ ((n - k : ℕ) : ℝ) / 2 := by positivity
      have hε_ne_zero : ε ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]
        push Not
        linarith
      have hε_ne_top : ε ≠ ⊤ := ENNReal.ofReal_ne_top
      have hsub_event : event ⊆ {V | ε ≤ Sfun V} := by
        intro V hV
        change n < k + 2 * ∑ d ∈ Finset.range D,
          (simBP (joinRoot x V) k d).sum at hV
        have hlt : n - k < 2 * (∑ d ∈ Finset.range D,
            (simBP (joinRoot x V) k d).sum) := by
          have h' : k + (n - k) < k + 2 * (∑ d ∈ Finset.range D,
              (simBP (joinRoot x V) k d).sum) := by
            simpa [Nat.add_sub_of_le hk_lt_n.le] using hV
          exact (Nat.add_lt_add_iff_left).mp h'
        have hlt_real : ((n - k : ℕ) : ℝ) / 2 <
            ((∑ d ∈ Finset.range D,
              (simBP (joinRoot x V) k d).sum : ℕ) : ℝ) := by
          have hcast : ((n - k : ℕ) : ℝ) <
              2 * ((∑ d ∈ Finset.range D,
                (simBP (joinRoot x V) k d).sum : ℕ) : ℝ) := by
            exact_mod_cast hlt
          linarith
        exact (ENNReal.ofReal_le_ofReal hlt_real.le).trans_eq
          (ENNReal.ofReal_natCast (∑ d ∈ Finset.range D,
            (simBP (joinRoot x V) k d).sum))
      have hmark : ε * μnr {V | ε ≤ Sfun V} ≤
          ENNReal.ofReal (k + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) :=
        (mul_meas_ge_le_lintegral hSfun_meas ε).trans hInt_le
      have hmul : ε * μnr event ≤
          ENNReal.ofReal (k + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) := by
        calc ε * μnr event ≤ ε * μnr {V | ε ≤ Sfun V} :=
              mul_le_mul' le_rfl (measure_mono hsub_event)
          _ ≤ _ := hmark
      have hrhs_nonneg :
          0 ≤ (k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2 := by
        have hcoef_nn : 0 ≤ ((((D - 1 : ℕ)) : ℝ) * C') :=
          mul_nonneg (Nat.cast_nonneg _) hCnonneg
        have hprod_nn : 0 ≤ ((((D - 1 : ℕ)) : ℝ) * C') * colorA t x R2 :=
          mul_nonneg hcoef_nn hA_nonneg
        have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε_nonneg,
        ENNReal.toReal_ofReal hrhs_nonneg] at hto
      have hreal_mul :
          (((n - k : ℕ) : ℝ) / 2) * μnr.real event ≤
            (k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2 := by
        simpa [measureReal_def] using hto
      have hreal_ev_le : μnr.real event ≤
          ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
            (((n - k : ℕ) : ℝ) / 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hnum_div_le :
          ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
              (((n - k : ℕ) : ℝ) / 2) ≤ weight * colorA t x R2 := by
        have hfrac :
            ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
                (((n - k : ℕ) : ℝ) / 2) =
              2 * ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
                ((n - k : ℕ) : ℝ) := by
          field_simp [hnk_pos.ne']
        have hden_ge : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
          have htwo_k_le_n : 2 * k ≤ n := by omega
          have htwo_cast : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast htwo_k_le_n
          rw [Nat.cast_sub hk_lt_n.le]
          linarith
        have h1 :
            2 * ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
                ((n - k : ℕ) : ℝ) ≤
              2 * ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
                ((n : ℝ) / 2) := by
          refine div_le_div_of_nonneg_left ?_ (by positivity) hden_ge
          positivity
        have h2 :
            2 * ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
                ((n : ℝ) / 2) =
              4 * ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
                (n : ℝ) := by
          field_simp [hnpos.ne']
          ring
        have h3 :
            4 * ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
                (n : ℝ) ≤
              4 * (((D : ℝ) * C' * (1 + 1 / c1)) * colorA t x R2) /
                (n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hnpos.le
          nlinarith
        have h4 :
            4 * (((D : ℝ) * C' * (1 + 1 / c1)) * colorA t x R2) /
                (n : ℝ) = weight * colorA t x R2 := by
          dsimp [weight]
          ring
        calc _ = _ := hfrac
          _ ≤ _ := h1
          _ = _ := h2
          _ ≤ _ := h3
          _ = _ := h4
      have hreal_ev : μnr.real event ≤ weight * colorA t x R2 :=
        hreal_ev_le.trans hnum_div_le
      have hENN_ev : μnr event ≤ ENNReal.ofReal (weight * colorA t x R2) := by
        calc μnr event = ENNReal.ofReal (μnr.real event) := by
              rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          _ ≤ ENNReal.ofReal (weight * colorA t x R2) :=
              ENNReal.ofReal_le_ofReal hreal_ev
      have hgoodInd : goodInd R0 c1 R2 x = 1 := by
        unfold goodInd goodSet
        exact Set.indicator_of_mem (show goodColor x R0 c1 R2 from hxG) _
      have hnotQc : x ∉ Qᶜ := by simpa using hxQ
      calc μnr (Prod.mk x ⁻¹' Sset)
          = μnr event := by rw [hpre_eq]
        _ ≤ ENNReal.ofReal (weight * colorA t x R2) := hENN_ev
        _ = ENNReal.ofReal weight *
              (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) := by
              rw [hgoodInd, mul_one, ENNReal.ofReal_mul hweight_nn]
        _ = ENNReal.ofReal weight *
              (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) +
              Qᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x := by
              rw [Set.indicator_of_notMem hnotQc, add_zero]
    · have hmeasure_le_one : μnr (Prod.mk x ⁻¹' Sset) ≤ 1 := by
        calc μnr (Prod.mk x ⁻¹' Sset) ≤ μnr Set.univ :=
              measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      have hind : Qᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x = 1 :=
        Set.indicator_of_mem (show x ∈ Qᶜ from hxQ) _
      have hfirst_nn : 0 ≤ ENNReal.ofReal weight *
          (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) := bot_le
      calc μnr (Prod.mk x ⁻¹' Sset) ≤ 1 := hmeasure_le_one
        _ = 0 + 1 := (zero_add 1).symm
        _ ≤ ENNReal.ofReal weight *
              (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) + 1 :=
            add_le_add hfirst_nn le_rfl
        _ = ENNReal.ofReal weight *
              (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) +
            Qᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x := by rw [hind]
  have hprod_bound :
      (μroot.prod μnr) Sset ≤
        ENNReal.ofReal weight *
            (∫⁻ x, ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x ∂μroot) +
          μroot Qᶜ := by
    rw [Measure.prod_apply hS_meas]
    have hmeas_major : Measurable fun x : ℕ → UrnState × ℕ =>
        ENNReal.ofReal weight *
            (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) :=
      measurable_const.mul
        ((measurable_colorA_prod t R2).mul (measurable_goodInd R0 c1 R2))
    calc ∫⁻ x, μnr (Prod.mk x ⁻¹' Sset) ∂μroot
        ≤ ∫⁻ x, (ENNReal.ofReal weight *
              (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) +
            Qᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x) ∂μroot :=
            lintegral_mono_ae hpoint_cond
      _ = (∫⁻ x, ENNReal.ofReal weight *
              (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) ∂μroot) +
            ∫⁻ x, Qᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μroot :=
          lintegral_add_left hmeas_major _
      _ = ENNReal.ofReal weight *
            (∫⁻ x, ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x ∂μroot) +
          μroot Qᶜ := by
          rw [lintegral_const_mul (r := ENNReal.ofReal weight)
            (f := fun x => ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x)
            ((measurable_colorA_prod t R2).mul (measurable_goodInd R0 c1 R2))]
          congr 1
          exact lintegral_indicator_one hQ_meas.compl
  have hprod_bound' :
      (μroot.prod μnr) Sset ≤
        ENNReal.ofReal (weight * (Cmass * (R2 : ℝ))) + μroot Qᶜ := by
    calc (μroot.prod μnr) Sset
        ≤ ENNReal.ofReal weight *
            (∫⁻ x, ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x ∂μroot) +
          μroot Qᶜ := hprod_bound
      _ ≤ ENNReal.ofReal weight * ENNReal.ofReal (Cmass * (R2 : ℝ)) +
            μroot Qᶜ := add_le_add (mul_le_mul' le_rfl hgoodMass_bound) le_rfl
      _ = ENNReal.ofReal (weight * (Cmass * (R2 : ℝ))) + μroot Qᶜ := by
          rw [← ENNReal.ofReal_mul hweight_nn]
  have hreal_bound :
      ((μroot.prod μnr) Sset).toReal ≤
        weight * (Cmass * (R2 : ℝ)) + μroot.real Qᶜ := by
    have hterm_nn : 0 ≤ weight * (Cmass * (R2 : ℝ)) :=
      mul_nonneg hweight_nn (mul_nonneg hCmass_nn (Nat.cast_nonneg R2))
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩)
      hprod_bound'
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.toReal_ofReal hterm_nn] at hto
    simpa [measureReal_def] using hto
  calc μU.real F = (μU F).toReal := rfl
    _ = ((μroot.prod μnr) Sset).toReal := by rw [hμF]
    _ ≤ weight * (Cmass * (R2 : ℝ)) + μroot.real Qᶜ := hreal_bound
    _ = (4 * C' * (1 + 1 / c1) * (D : ℝ) / (n : ℝ)) *
          (Cmass * (R2 : ℝ)) +
        (urnTrajectory ρ hρ ν).real
          {x : ℕ → UrnState × ℕ | ¬ (goodColor x R0 c1 R2 ∧
            urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ))} := by
        rfl


theorem dyadic_F1a_summable
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t c1 δ : ℝ} (hαt : ρ / (1 + m) < t) (ht1m : t < 1 + m)
    (htsq : t ^ 2 < ρ) (htge1 : 1 ≤ t)
    (hc1pos : 0 < c1) (htc1 : t - 1 < c1) (hc1m : c1 < m)
    (hδ : 0 < δ) (hδlt : δ < 1 / 4) :
    Summable fun j : ℕ =>
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          simBP U (rootStopIndex U (dyadicPow (1 / 2 - 2 * δ) j))
            (dyadicPow (1 / 2 - δ / 2) j) ≠ []} := by
  have haMpos : 0 < (1 / 2 - 2 * δ : ℝ) := by linarith
  have haM_lt_aR : (1 / 2 - 2 * δ : ℝ) < 1 / 2 - 3 * δ / 2 := by linarith
  have haR_lt_aR2 : (1 / 2 - 3 * δ / 2 : ℝ) < 1 / 2 - δ := by linarith
  have haR2_lt_aD : (1 / 2 - δ : ℝ) < 1 / 2 - δ / 2 := by linarith
  exact dyadic_simBP_rootStopIndex_nonempty_summable ρ hρ ν hν0 hmean hsecond
    hmean_top hsecond_top hm hcrit hν_summ hρν hαt ht1m htsq htge1
    hc1pos htc1 hc1m haMpos haM_lt_aR haR_lt_aR2 haR2_lt_aD

lemma one_sub_pow_le_exp_neg_mul {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (M : ℕ) :
    (1 - x) ^ M ≤ Real.exp (-((M : ℝ) * x)) := by
  have hbase : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have hpow : (1 - x) ^ M ≤ (Real.exp (-x)) ^ M :=
    pow_le_pow_left₀ (by linarith) hbase M
  have hExp : (Real.exp (-x)) ^ M = Real.exp (-((M : ℝ) * x)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  linarith

lemma eventually_const_mul_nat_sq_le_exp_mul {b C : ℝ} (hb : 0 < b) (_hC : 0 ≤ C) :
    ∀ᶠ j : ℕ in atTop,
      C * (j : ℝ) ^ 2 ≤ Real.exp (b * (j : ℝ)) := by
  have hb2 : 0 < b / 2 := by positivity
  have hlittle := isLittleO_pow_exp_pos_mul_atTop (k := 2) hb2
  have hbound := hlittle.bound (show (0 : ℝ) < 1 by norm_num)
  have hev_real : ∀ᶠ x : ℝ in atTop, x ^ 2 ≤ Real.exp ((b / 2) * x) := by
    filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    have hnorm := hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x),
      abs_of_pos (Real.exp_pos _), one_mul] at hnorm
    exact hnorm
  have hev_nat : ∀ᶠ j : ℕ in atTop,
      ((j : ℝ) ^ 2) ≤ Real.exp ((b / 2) * (j : ℝ)) :=
    (tendsto_natCast_atTop_atTop.eventually hev_real)
  let N : ℕ := max (Nat.ceil (max 1 C)) 1
  filter_upwards [hev_nat, eventually_ge_atTop N] with j hj hNj
  have hNge1 : 1 ≤ j := le_trans (le_max_right _ _) hNj
  have hNgeCceil : Nat.ceil (max 1 C) ≤ j := le_trans (le_max_left _ _) hNj
  have hCceil : max 1 C ≤ (Nat.ceil (max 1 C) : ℝ) := Nat.le_ceil _
  have hNgeCceilR : (Nat.ceil (max 1 C) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hNgeCceil
  have hmax_le_j : max 1 C ≤ (j : ℝ) := le_trans hCceil hNgeCceilR
  have hC_le_j : C ≤ (j : ℝ) := le_trans (le_max_right _ _) hmax_le_j
  have h1_le_j : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hNge1
  have hj_le_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  have hC_le_sq : C ≤ (j : ℝ) ^ 2 := le_trans hC_le_j hj_le_sq
  have hsq_nn : 0 ≤ (j : ℝ) ^ 2 := sq_nonneg _
  have h_exp_sq : Real.exp (b * (j : ℝ)) =
      Real.exp ((b / 2) * (j : ℝ)) * Real.exp ((b / 2) * (j : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc C * (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 * (j : ℝ) ^ 2 := by
        nlinarith
    _ ≤ Real.exp ((b / 2) * (j : ℝ)) * Real.exp ((b / 2) * (j : ℝ)) :=
        mul_le_mul hj hj hsq_nn (Real.exp_pos _).le
    _ = Real.exp (b * (j : ℝ)) := h_exp_sq.symm

set_option maxHeartbeats 3000000 in
private theorem dyadic_F2_summable
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {δ : ℝ} (hδ : 0 < δ) (hδlt : δ < 1 / 8) :
    Summable fun j : ℕ =>
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          rootStopIndex U (dyadicPow (1 / 2 - 2 * δ) j) ≤
              rootLoopCount (simTBRW U) (2 ^ j) ∧
            treeHeight (simTBRW U (2 ^ j)) < dyadicPow (1 / 2 - 4 * δ) j} := by
  classical
  let aM : ℝ := 1 / 2 - 2 * δ
  let aH : ℝ := 1 / 2 - 4 * δ
  have haMpos : 0 < aM := by dsimp [aM]; linarith
  have haHpos : 0 < aH := by dsimp [aH]; linarith
  have haH0 : 0 ≤ aH := haHpos.le
  have haM0 : 0 ≤ aM := haMpos.le
  have hAGapPos : 0 < aM - aH := by dsimp [aM, aH]; linarith
  obtain ⟨c, hcpos, hsurv⟩ :=
    exists_critical_survReal_type_one_lower ρ hρ ν hmean hsecond
      hmean_top hsecond_top hm hcrit hν_summ hρν
  let M : ℕ → ℕ := fun j => dyadicPow aM j
  let H : ℕ → ℕ := fun j => dyadicPow aH j
  let D : ℕ → ℕ := fun j => H j + 1
  have hD_ge2 : ∀ j : ℕ, 2 ≤ D j := by
    intro j
    have hHpos : 0 < H j := dyadicPow_pos aH j
    dsimp [D]
    omega
  have hD_pos : ∀ j : ℕ, (0 : ℝ) < (D j : ℝ) := by
    intro j
    have : 0 < D j := by have := hD_ge2 j; omega
    exact_mod_cast this
  rcases eventually_atTop.mp hsurv with ⟨Nsurv, hNsurv⟩
  have hD_unbounded : ∀ᶠ j : ℕ in atTop, Nsurv ≤ D j := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aH) (C := 1) haHpos (by norm_num)
    filter_upwards [hlin, eventually_ge_atTop Nsurv] with j hj hNj
    have hreal : (j : ℝ) ≤ (H j : ℝ) := by simpa [H, dyadicPow] using hj
    have hnat : j ≤ H j := by exact_mod_cast hreal
    dsimp [D]
    omega
  have hsurv_ev : ∀ᶠ j : ℕ in atTop,
      c / ((D j : ℝ) * Real.log (D j : ℝ)) ≤ survReal ρ hρ ν (D j) 1 := by
    filter_upwards [hD_unbounded] with j hNj
    exact hNsurv (D j) hNj
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let b : ℝ := Real.log 2 * (aM - aH)
  have hbpos : 0 < b := mul_pos hlog2pos hAGapPos
  let K : ℝ := c / (4 * Real.log 2)
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hexp_growth_ev : ∀ᶠ j : ℕ in atTop,
      2 * (j : ℝ) * (1 + aH * (j : ℝ)) ≤ K * Real.exp (b * (j : ℝ)) := by
    let C0 : ℝ := 2 * (1 + aH) / K
    have hC0nn : 0 ≤ C0 := by dsimp [C0]; positivity
    have hgrowth := eventually_const_mul_nat_sq_le_exp_mul (b := b) (C := C0) hbpos hC0nn
    filter_upwards [hgrowth, eventually_ge_atTop (1 : ℕ)] with j hgj hj1
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hlin_le : 1 + aH * (j : ℝ) ≤ (1 + aH) * (j : ℝ) := by nlinarith
    have hKmult : K * (C0 * (j : ℝ) ^ 2) ≤ K * Real.exp (b * (j : ℝ)) :=
      mul_le_mul_of_nonneg_left hgj hKpos.le
    have hKC : K * C0 = 2 * (1 + aH) := by
      dsimp [C0]
      field_simp [hKpos.ne']
    have hKC' : K * (C0 * (j : ℝ) ^ 2) = 2 * (1 + aH) * (j : ℝ) ^ 2 := by
      rw [← mul_assoc, hKC]
    rw [hKC'] at hKmult
    have hleft_le : 2 * (j : ℝ) * (1 + aH * (j : ℝ)) ≤
        2 * (1 + aH) * (j : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hlin_le (by positivity : 0 ≤ 2 * (j : ℝ))
      nlinarith
    exact le_trans hleft_le hKmult
  have hexp_bound_ev : ∀ᶠ j : ℕ in atTop,
      2 * (j : ℝ) ≤ c * (M j : ℝ) / ((D j : ℝ) * Real.log (D j : ℝ)) := by
    filter_upwards [hexp_growth_ev] with j hgj
    have hM_low : (1 / 2 : ℝ) * Real.exp (Real.log 2 * aM * (j : ℝ)) ≤ (M j : ℝ) := by
      have hlow := dyadicPow_ge_exp_pred haM0 j
      have hexp_eq : Real.exp (Real.log 2 * (aM * (j : ℝ) - 1)) =
          (1 / 2 : ℝ) * Real.exp (Real.log 2 * aM * (j : ℝ)) := by
        have harg : Real.log 2 * (aM * (j : ℝ) - 1) =
            Real.log 2 * aM * (j : ℝ) + (-Real.log 2) := by ring
        rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
      dsimp [M]
      linarith
    have hH_pos_nat : 0 < H j := dyadicPow_pos aH j
    have hD_le_twoH : (D j : ℝ) ≤ 2 * (H j : ℝ) := by
      have hNat : D j ≤ 2 * H j := by
        have hHge1 : 1 ≤ H j := hH_pos_nat
        dsimp [D]
        omega
      exact_mod_cast hNat
    have hH_upper_exp : (H j : ℝ) ≤
        Real.exp (Real.log 2 * aH * (j : ℝ)) := by
      have hfloor : (Nat.floor (aH * (j : ℝ)) : ℝ) ≤ aH * (j : ℝ) :=
        Nat.floor_le (mul_nonneg haH0 (Nat.cast_nonneg j))
      have hHcast : (H j : ℝ) = (2 : ℝ) ^ Nat.floor (aH * (j : ℝ)) :=
        dyadicPow_cast aH j
      rw [hHcast, real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hfloor hlog2pos.le
      calc Real.log 2 * (Nat.floor (aH * (j : ℝ)) : ℝ)
          ≤ Real.log 2 * (aH * (j : ℝ)) := hmul
        _ = Real.log 2 * aH * (j : ℝ) := by ring
    have hH_posR : 0 < (H j : ℝ) := by exact_mod_cast hH_pos_nat
    have hlogD_pos : 0 < Real.log (D j : ℝ) := Real.log_pos (by
      have h2 : (2 : ℝ) ≤ (D j : ℝ) := by exact_mod_cast hD_ge2 j
      linarith)
    have hlogD_le : Real.log (D j : ℝ) ≤
        Real.log 2 * (1 + aH * (j : ℝ)) := by
      have hlog_mono : Real.log (D j : ℝ) ≤ Real.log (2 * (H j : ℝ)) :=
        Real.log_le_log (hD_pos j) hD_le_twoH
      have hlog_mul : Real.log (2 * (H j : ℝ)) =
          Real.log 2 + Real.log (H j : ℝ) := by
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hH_posR)]
      have hlogH_le : Real.log (H j : ℝ) ≤ Real.log 2 * aH * (j : ℝ) := by
        have := Real.log_le_log hH_posR hH_upper_exp
        rw [Real.log_exp] at this
        exact this
      have hlog2_nn : 0 ≤ Real.log 2 := hlog2pos.le
      nlinarith
    have hden_le : (D j : ℝ) * Real.log (D j : ℝ) ≤
        2 * Real.log 2 * (1 + aH * (j : ℝ)) *
          Real.exp (Real.log 2 * aH * (j : ℝ)) := by
      have hlogD_nn : 0 ≤ Real.log (D j : ℝ) := hlogD_pos.le
      have hcoef_nn : 0 ≤ 2 * Real.log 2 * (1 + aH * (j : ℝ)) := by positivity
      have hmul1 : (D j : ℝ) * Real.log (D j : ℝ) ≤
          (2 * (H j : ℝ)) * (Real.log 2 * (1 + aH * (j : ℝ))) :=
        mul_le_mul hD_le_twoH hlogD_le hlogD_nn (by positivity)
      have hcombine : (2 * (H j : ℝ)) * (Real.log 2 * (1 + aH * (j : ℝ))) =
          (2 * Real.log 2 * (1 + aH * (j : ℝ))) * (H j : ℝ) := by ring
      have hH_le := mul_le_mul_of_nonneg_left hH_upper_exp hcoef_nn
      linarith
    have hden_pos : 0 < (D j : ℝ) * Real.log (D j : ℝ) :=
      mul_pos (hD_pos j) hlogD_pos
    let EA : ℝ := Real.exp (Real.log 2 * aM * (j : ℝ))
    let EH : ℝ := Real.exp (Real.log 2 * aH * (j : ℝ))
    have hEApos : 0 < EA := Real.exp_pos _
    have hEHpos : 0 < EH := Real.exp_pos _
    have h1aH_pos : 0 < 1 + aH * (j : ℝ) := by positivity
    have hden_le' : (D j : ℝ) * Real.log (D j : ℝ) ≤
        2 * Real.log 2 * (1 + aH * (j : ℝ)) * EH := by
      simpa [EH] using hden_le
    have hnum_low : c * ((1 / 2 : ℝ) * EA) ≤ c * (M j : ℝ) := by
      have := mul_le_mul_of_nonneg_left hM_low hcpos.le
      simpa [EA] using this
    have hratio1 : c * ((1 / 2 : ℝ) * EA) /
          (2 * Real.log 2 * (1 + aH * (j : ℝ)) * EH) ≤
        c * (M j : ℝ) / ((D j : ℝ) * Real.log (D j : ℝ)) := by
      have hLpos : 0 < 2 * Real.log 2 * (1 + aH * (j : ℝ)) * EH := by positivity
      have hnum_nn : 0 ≤ c * ((1 / 2 : ℝ) * EA) := by positivity
      have hdiv_le : c * ((1 / 2 : ℝ) * EA) /
            (2 * Real.log 2 * (1 + aH * (j : ℝ)) * EH) ≤
          c * ((1 / 2 : ℝ) * EA) / ((D j : ℝ) * Real.log (D j : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nn hden_pos hden_le'
      refine hdiv_le.trans ?_
      exact div_le_div_of_nonneg_right hnum_low hden_pos.le
    have hEA_div_EH : EA / EH = Real.exp (b * (j : ℝ)) := by
      dsimp [EA, EH, b]
      rw [← Real.exp_sub]
      congr 1
      dsimp [aM, aH]
      ring
    have hratio_eq : c * ((1 / 2 : ℝ) * EA) /
          (2 * Real.log 2 * (1 + aH * (j : ℝ)) * EH) =
        K * Real.exp (b * (j : ℝ)) / (1 + aH * (j : ℝ)) := by
      have hstep : c * ((1 / 2 : ℝ) * EA) /
            (2 * Real.log 2 * (1 + aH * (j : ℝ)) * EH) =
          (c / (4 * Real.log 2)) * (EA / EH) / (1 + aH * (j : ℝ)) := by
        field_simp [h1aH_pos.ne', hlog2pos.ne', hEHpos.ne']
        ring
      rw [hstep, hEA_div_EH]
    have hratio_ge : K * Real.exp (b * (j : ℝ)) / (1 + aH * (j : ℝ)) ≤
        c * (M j : ℝ) / ((D j : ℝ) * Real.log (D j : ℝ)) := by
      rw [← hratio_eq]
      exact hratio1
    have hleft : 2 * (j : ℝ) ≤ K * Real.exp (b * (j : ℝ)) / (1 + aH * (j : ℝ)) :=
      (le_div_iff₀ h1aH_pos).mpr hgj
    exact hleft.trans hratio_ge
  have hF2_bound_ev : ∀ᶠ j : ℕ in atTop,
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (2 ^ j) ∧
            treeHeight (simTBRW U (2 ^ j)) < H j} ≤
        Real.exp (-2 * (j : ℝ)) := by
    filter_upwards [hsurv_ev, hexp_bound_ev] with j hsurvj hexpj
    have hbase := measureReal_F2_le ρ hρ ν hν0 hν_summ hρν
      (M := M j) (H := H j) (n := 2 ^ j) (dyadicPow_pos aM j)
    have hsurv_nn : 0 ≤ survReal ρ hρ ν (H j + 1) 1 := survReal_nonneg ρ hρ ν (H j + 1) 1
    have hsurv_le1 : survReal ρ hρ ν (H j + 1) 1 ≤ 1 := survReal_le_one ρ hρ ν (H j + 1) 1
    have hpow_exp := one_sub_pow_le_exp_neg_mul hsurv_nn hsurv_le1 (M j)
    have hD_eq : H j + 1 = D j := rfl
    have hexp1 : Real.exp (-((M j : ℝ) * survReal ρ hρ ν (H j + 1) 1)) ≤
        Real.exp (-(c * (M j : ℝ) / ((D j : ℝ) * Real.log (D j : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      have hmul_le : (M j : ℝ) * (c / ((D j : ℝ) * Real.log (D j : ℝ))) ≤
          (M j : ℝ) * survReal ρ hρ ν (D j) 1 :=
        mul_le_mul_of_nonneg_left hsurvj (by exact_mod_cast (dyadicPow_pos aM j).le)
      have hEq : (M j : ℝ) * (c / ((D j : ℝ) * Real.log (D j : ℝ))) =
          c * (M j : ℝ) / ((D j : ℝ) * Real.log (D j : ℝ)) := by ring
      rw [hEq] at hmul_le
      rw [← hD_eq] at hmul_le
      linarith
    have hexp2 : Real.exp (-(c * (M j : ℝ) / ((D j : ℝ) * Real.log (D j : ℝ)))) ≤
        Real.exp (-2 * (j : ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith
    calc (urnArrayMeasure ρ hρ ν).real
          {U : List ℕ → ℕ → UrnState × ℕ |
            rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (2 ^ j) ∧
              treeHeight (simTBRW U (2 ^ j)) < H j}
        ≤ (1 - survReal ρ hρ ν (H j + 1) 1) ^ (M j) := hbase
      _ ≤ Real.exp (-((M j : ℝ) * survReal ρ hρ ν (H j + 1) 1)) := hpow_exp
      _ ≤ Real.exp (-(c * (M j : ℝ) / ((D j : ℝ) * Real.log (D j : ℝ)))) := hexp1
      _ ≤ Real.exp (-2 * (j : ℝ)) := hexp2
  have hsumm := summable_of_eventually_le
    (fun j => measureReal_nonneg)
    (summable_exp_neg_mul (by norm_num : (0 : ℝ) < 2)) hF2_bound_ev
  simpa [M, H, aM, aH] using hsumm



set_option maxHeartbeats 3000000 in
theorem dyadic_F1b_summable
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (_hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t c1 δ : ℝ} (hαt : ρ / (1 + m) < t) (_ht1m : t < 1 + m)
    (htsq : t ^ 2 < ρ) (htge1 : 1 ≤ t)
    (hc1pos : 0 < c1) (htc1 : t - 1 < c1) (hc1m : c1 < m)
    (hδ : 0 < δ) (hδlt : δ < 1 / 4) :
    Summable fun j : ℕ =>
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          (2 : ℕ) ^ j < rootStopIndex U (dyadicPow (1 / 2 - 2 * δ) j) +
            2 * ∑ d ∈ Finset.range (dyadicPow (1 / 2 - δ / 2) j),
              (simBP U (rootStopIndex U (dyadicPow (1 / 2 - 2 * δ) j)) d).sum} := by
  classical
  let aM : ℝ := 1 / 2 - 2 * δ
  let aR : ℝ := 1 / 2 - 3 * δ / 2
  let aR2 : ℝ := 1 / 2 - δ
  let aD : ℝ := 1 / 2 - δ / 2
  have haMpos : 0 < aM := by dsimp [aM]; linarith
  have haM_lt_aR : aM < aR := by dsimp [aM, aR]; linarith
  have haR_lt_aR2 : aR < aR2 := by dsimp [aR, aR2]; linarith
  have hR2_lt_aD : aR2 < aD := by dsimp [aR2, aD]; linarith
  let gap : ℝ := aD - aR2
  have hgappos : 0 < gap := by dsimp [gap]; linarith
  have htsum_eq : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) = m := by
    simpa [mul_comm] using tsum_pmf_mul_natCast_eq ν hmean
  have hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal := by
    rw [htsum_eq]
    exact hm
  have hcrit' : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) := by
    rw [htsum_eq]
    exact hcrit
  have hαt' : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t := by
    rw [htsum_eq]
    exact hαt
  have hα_gt1 : 1 < ρ / (1 + m) := by
    rw [hcrit, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + m)]
    linarith
  have ht1 : 1 < t := lt_trans hα_gt1 hαt
  obtain ⟨C, hCpos, hCge1, hrow⟩ :=
    critical_tsum_mul_urnMatrixPow_le_geom (ρ := ρ) (t := t) hρ hν_summ hm_pos hcrit'
      ht1 htsq hαt'
  let qtail : ℝ := 1 + (t - 1) / ρ
  have hqtail_gt1 : 1 < qtail := by
    dsimp [qtail]
    have : 0 < (t - 1) / ρ := div_pos (by linarith) hρ
    linarith
  have hqtail_pos : 0 < qtail := lt_trans zero_lt_one hqtail_gt1
  let qcol : ℝ := (1 + m / c1) / 2
  have hmc1_gt1 : 1 < m / c1 := by
    rw [lt_div_iff₀ hc1pos]
    linarith
  have hqcol_gt1 : 1 < qcol := by dsimp [qcol]; linarith
  have hqcol_pos : 0 < qcol := lt_trans zero_lt_one hqcol_gt1
  have hqcolc1_lt_m : qcol * c1 < m := by
    dsimp [qcol]
    field_simp [hc1pos.ne']
    linarith
  obtain ⟨B, hBpos, hμB_gt⟩ :=
    exists_pmfTruncMean_gt (ν := ν) (m := m) (c := qcol * c1) hmean hmean_top hqcolc1_lt_m
  have hμdiff_pos : 0 < pmfTruncMean ν B - qcol * c1 := by linarith
  let κc : ℝ := 2 * (pmfTruncMean ν B - qcol * c1) ^ 2 / ((B : ℝ) ^ 2)
  have hBposR : 0 < (B : ℝ) := by exact_mod_cast hBpos
  have hκcpos : 0 < κc := by
    dsimp [κc]
    positivity
  have hLqtailpos : 0 < Real.log qtail := Real.log_pos hqtail_gt1
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let kexp : ℝ := Real.log 2 * gap / 8
  have hkexp_nonneg : 0 ≤ kexp := by dsimp [kexp]; positivity
  let c0 : ℝ := min 1 (Real.log 2 * gap / (8 * Real.log qtail))
  have hc0pos : 0 < c0 := by
    dsimp [c0]
    exact lt_min zero_lt_one (by positivity)
  have hc0_le1 : c0 ≤ 1 := min_le_left _ _
  have hLc0_le_k : Real.log qtail * c0 ≤ kexp := by
    have hle : c0 ≤ Real.log 2 * gap / (8 * Real.log qtail) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hLqtailpos.le
    have heq : Real.log qtail * (Real.log 2 * gap / (8 * Real.log qtail)) = kexp := by
      dsimp [kexp]
      field_simp [hLqtailpos.ne']
    linarith
  have haM0 : 0 ≤ aM := haMpos.le
  have haRpos : 0 < aR := lt_trans haMpos haM_lt_aR
  have haR0 : 0 ≤ aR := haRpos.le
  have haR2pos : 0 < aR2 := lt_trans haRpos haR_lt_aR2
  have haR2_0 : 0 ≤ aR2 := haR2pos.le
  have haDpos : 0 < aD := lt_trans haR2pos hR2_lt_aD
  have haD0 : 0 ≤ aD := haDpos.le
  let M : ℕ → ℕ := fun j => dyadicPow aM j
  let R : ℕ → ℕ := fun j => dyadicPow aR j
  let R2 : ℕ → ℕ := fun j => dyadicPow aR2 j
  let D : ℕ → ℕ := fun j => dyadicPow aD j
  let n : ℕ → ℕ := fun j => 2 ^ j
  let S : ℕ → ℕ := fun j => R j / 2
  let R0 : ℕ → ℕ := fun j => Nat.floor (c0 * (j : ℝ)) + 1
  let η : ℝ := (t - 1) / c1
  have hηlt1 : η < 1 := by
    dsimp [η]
    exact (div_lt_one hc1pos).mpr htc1
  have h1ηpos : 0 < 1 - η := by linarith
  have hRexp_ge1 : ∀ᶠ j : ℕ in atTop, 1 ≤ Nat.floor (aR * (j : ℝ)) := by
    have hlin : Tendsto (fun j : ℕ => aR * (j : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop haRpos tendsto_natCast_atTop_atTop
    filter_upwards [hlin.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    exact Nat.le_floor (by simpa using hj)
  have hS_real : ∀ᶠ j : ℕ in atTop, 2 * (S j : ℝ) = (R j : ℝ) := by
    filter_upwards [hRexp_ge1] with j hj
    let e : ℕ := Nat.floor (aR * (j : ℝ))
    have he : e = (e - 1) + 1 := by omega
    have hRpow : R j = 2 * 2 ^ (e - 1) := by
      change (2 : ℕ) ^ e = 2 * 2 ^ (e - 1)
      calc (2 : ℕ) ^ e = 2 ^ ((e - 1) + 1) := congrArg (fun k : ℕ => (2 : ℕ) ^ k) he
        _ = 2 ^ (e - 1) * 2 := pow_succ _ _
        _ = 2 * 2 ^ (e - 1) := by ring
    have hnat : 2 * S j = R j := by
      dsimp [S]
      rw [hRpow, Nat.mul_div_right _ (by norm_num : 0 < 2)]
    exact_mod_cast hnat
  have hR0_ge_c0 : ∀ j : ℕ, c0 * (j : ℝ) ≤ (R0 j : ℝ) := by
    intro j
    have hfloor : c0 * (j : ℝ) - 1 < (Nat.floor (c0 * (j : ℝ)) : ℝ) :=
      Nat.sub_one_lt_floor _
    dsimp [R0]
    push_cast
    linarith
  have hR0S_ev : ∀ᶠ j : ℕ in atTop, R0 j ≤ S j := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aR) (C := 4 * (c0 + 1))
      haRpos (by positivity)
    filter_upwards [hlin, hS_real, eventually_ge_atTop (1 : ℕ)] with j hlinj hSj hj1
    have hlinR : 4 * (c0 + 1) * (j : ℝ) ≤ (R j : ℝ) := by
      simpa [R, dyadicPow] using hlinj
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hR0le : (R0 j : ℝ) ≤ c0 * (j : ℝ) + 1 := by
      have hfloor : (Nat.floor (c0 * (j : ℝ)) : ℝ) ≤ c0 * (j : ℝ) :=
        Nat.floor_le (mul_nonneg hc0pos.le (Nat.cast_nonneg j))
      dsimp [R0]
      push_cast
      linarith
    have hbig : (R0 j : ℝ) ≤ (S j : ℝ) := by
      nlinarith [hlinR, hSj, hR0le, hj1R, hc0pos]
    exact_mod_cast hbig
  have hRlt_ev : ∀ᶠ j : ℕ in atTop, R j < R2 j := by
    have hgrow := eventually_dyadicPow_ge_mul_dyadicPow (a := aR) (b := aR2) (C := 2)
      haR0 haR_lt_aR2
    filter_upwards [hgrow] with j hj
    have hnat : 2 * R j ≤ R2 j := by
      have hR' := dyadicPow_cast aR j
      have hR2' := dyadicPow_cast aR2 j
      have hj' := hj
      dsimp [R, R2]
      exact_mod_cast hj'
    have hRpos : 0 < R j := dyadicPow_pos aR j
    omega
  have h2M_ev : ∀ᶠ j : ℕ in atTop,
      ∀ r : ℕ, S j ≤ r → r < R j → 2 * (M j : ℝ) ≤ c1 * (r : ℝ) := by
    have hgrow := eventually_dyadicPow_ge_mul_dyadicPow (a := aM) (b := aR) (C := 4 / c1)
      haM0 haM_lt_aR
    filter_upwards [hgrow, hS_real] with j hj hSj r hrS _
    have hj' : (4 / c1) * (M j : ℝ) ≤ (R j : ℝ) := by
      simpa [M, R] using hj
    have h4c : 4 * (M j : ℝ) ≤ c1 * (R j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hj' hc1pos.le
      field_simp [hc1pos.ne'] at hmul
      linarith
    have hRsc : c1 * (R j : ℝ) = 2 * (c1 * (S j : ℝ)) := by
      rw [← hSj]
      ring
    have hS_bound : 2 * (M j : ℝ) ≤ c1 * (S j : ℝ) := by
      nlinarith [h4c, hRsc]
    have hrS_R : (S j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrS
    have := mul_le_mul_of_nonneg_left hrS_R hc1pos.le
    linarith
  have hρc_ev : ∀ᶠ j : ℕ in atTop,
      ∀ r : ℕ, S j ≤ r → r < R j → ρ ≤ c1 * (r : ℝ) := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aR) (C := 4 * (ρ + 1) / c1)
      haRpos (by positivity)
    filter_upwards [hlin, hS_real, eventually_ge_atTop (1 : ℕ)] with j hlinj hSj hj1 r hrS _
    have hlinR : (4 * (ρ + 1) / c1) * (j : ℝ) ≤ (R j : ℝ) := by
      simpa [R, dyadicPow] using hlinj
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hCnn : 0 ≤ 4 * (ρ + 1) / c1 := by positivity
    have hRgeC : 4 * (ρ + 1) / c1 ≤ (R j : ℝ) := by
      calc 4 * (ρ + 1) / c1 = (4 * (ρ + 1) / c1) * 1 := (mul_one _).symm
        _ ≤ (4 * (ρ + 1) / c1) * (j : ℝ) :=
            mul_le_mul_of_nonneg_left hj1R hCnn
        _ ≤ (R j : ℝ) := hlinR
    have hRsc : (R j : ℝ) = 2 * (S j : ℝ) := hSj.symm
    have hrho_le : ρ ≤ c1 * (S j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hRgeC hc1pos.le
      have hcancel : c1 * (4 * (ρ + 1) / c1) = 4 * (ρ + 1) :=
        mul_div_cancel₀ (4 * (ρ + 1)) hc1pos.ne'
      rw [hcancel, hRsc] at hmul
      rw [show c1 * (2 * (S j : ℝ)) = 2 * (c1 * (S j : ℝ)) by ring] at hmul
      have hhalf := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      have hhalf' : 2 * (ρ + 1) ≤ c1 * (S j : ℝ) := by
        calc 2 * (ρ + 1) = (1 / 2 : ℝ) * (4 * (ρ + 1)) := by ring
          _ ≤ (1 / 2 : ℝ) * (2 * (c1 * (S j : ℝ))) := hhalf
          _ = c1 * (S j : ℝ) := by ring
      have hρle2 : ρ ≤ 2 * (ρ + 1) := by linarith only [hρ]
      exact hρle2.trans hhalf'
    have hrS_R : (S j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrS
    exact le_trans hrho_le (mul_le_mul_of_nonneg_left hrS_R hc1pos.le)
  have hRbig_ev : ∀ᶠ j : ℕ in atTop, ρ / (3 * m) ≤ (R j : ℝ) := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aR) (C := ρ / (3 * m))
      haRpos (by positivity)
    filter_upwards [hlin, eventually_ge_atTop (1 : ℕ)] with j hlinj hj1
    have hRline : (ρ / (3 * m)) * (j : ℝ) ≤ (R j : ℝ) := by
      simpa [R, dyadicPow] using hlinj
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hCnn : 0 ≤ ρ / (3 * m) := by positivity
    calc ρ / (3 * m) = (ρ / (3 * m)) * 1 := (mul_one _).symm
      _ ≤ (ρ / (3 * m)) * (j : ℝ) := mul_le_mul_of_nonneg_left hj1R hCnn
      _ ≤ (R j : ℝ) := hRline
  let Cmass : ℕ → ℝ := fun j =>
    max (2 * m / (1 - η)) (max 1 (m * qtail ^ (R0 j)))
  have hCmass_nonneg : ∀ j : ℕ, 0 ≤ Cmass j := by
    intro j
    have hA : 0 ≤ 2 * m / (1 - η) := by positivity
    have hmax : 2 * m / (1 - η) ≤ Cmass j := by
      dsimp [Cmass]
      exact le_max_left _ _
    exact le_trans hA hmax
  have hCmass_big : ∀ j : ℕ, 2 * m ≤ (1 - η) * Cmass j := by
    intro j
    have hfirst : 2 * m / (1 - η) ≤ Cmass j := by
      dsimp [Cmass]
      exact le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_left hfirst h1ηpos.le
    have hcancel : (1 - η) * (2 * m / (1 - η)) = 2 * m :=
      mul_div_cancel₀ (2 * m) h1ηpos.ne'
    rw [hcancel] at hmul
    exact hmul
  have hCmass_base : ∀ j : ℕ,
      (R0 j : ℝ) * m * qtail ^ (R0 j) ≤ Cmass j * (R0 j : ℝ) := by
    intro j
    have hinner : m * qtail ^ (R0 j) ≤ max 1 (m * qtail ^ (R0 j)) :=
      le_max_right _ _
    have hle : m * qtail ^ (R0 j) ≤ Cmass j := by
      refine le_trans hinner ?_
      dsimp [Cmass]
      exact le_max_right _ _
    have hR0nn : 0 ≤ (R0 j : ℝ) := Nat.cast_nonneg _
    have hleft : (R0 j : ℝ) * m * qtail ^ (R0 j) =
        (m * qtail ^ (R0 j)) * (R0 j : ℝ) := by ring
    rw [hleft]
    exact mul_le_mul_of_nonneg_right hle hR0nn
  have hR0_1 : ∀ j : ℕ, 1 ≤ R0 j := by
    intro j
    dsimp [R0]
    omega
  have hN0big_ev : ∀ᶠ j : ℕ in atTop,
      1 ≤ (R0 j : ℝ) * (qcol - (1 + qcol) / 2) := by
    let coef : ℝ := qcol - (1 + qcol) / 2
    have hcoef : 0 < coef := by dsimp [coef]; linarith only [hqcol_gt1]
    have hten : Tendsto (fun j : ℕ => (c0 * coef) * (j : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos hc0pos hcoef) tendsto_natCast_atTop_atTop
    filter_upwards [hten.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    have hmul : (c0 * coef) * (j : ℝ) ≤ (R0 j : ℝ) * coef := by
      have h1 := mul_le_mul_of_nonneg_right (hR0_ge_c0 j) hcoef.le
      have hleft : (c0 * coef) * (j : ℝ) = (c0 * (j : ℝ)) * coef := by ring
      rw [hleft]
      exact h1
    dsimp [coef] at hmul hj ⊢
    linarith only [hmul, hj]
  have hN0rate_ev : ∀ᶠ j : ℕ in atTop,
      1 ≤ (2 * (pmfTruncMean ν B - qcol * c1) ^ 2 / ((B : ℝ) ^ 2)) *
        (R0 j : ℝ) * ((1 + qcol) / 2 - 1) := by
    let coef2 : ℝ := (1 + qcol) / 2 - 1
    have hcoef2 : 0 < coef2 := by dsimp [coef2]; linarith
    let coeflin : ℝ := κc * c0 * coef2
    have hcoeflin : 0 < coeflin := by dsimp [coeflin]; positivity
    have hten : Tendsto (fun j : ℕ => coeflin * (j : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hcoeflin tendsto_natCast_atTop_atTop
    filter_upwards [hten.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    have h1 : κc * (c0 * (j : ℝ)) ≤ κc * (R0 j : ℝ) :=
      mul_le_mul_of_nonneg_left (hR0_ge_c0 j) hκcpos.le
    have h2 : κc * (c0 * (j : ℝ)) * coef2 ≤ κc * (R0 j : ℝ) * coef2 :=
      mul_le_mul_of_nonneg_right h1 hcoef2.le
    have hrearr : coeflin * (j : ℝ) = κc * (c0 * (j : ℝ)) * coef2 := by
      dsimp [coeflin]
      ring
    rw [hrearr] at hj
    have hgoal : 1 ≤ κc * (R0 j : ℝ) * coef2 := le_trans hj h2
    simpa [κc, coef2] using hgoal
  let g2 : ℕ → ℝ := fun j => 2 * Real.exp (-(κc * c0) * (j : ℝ))
  have hg2_summ : Summable g2 :=
    (summable_exp_neg_mul (mul_pos hκcpos hc0pos)).mul_left 2
  have hGoodC_ev : ∀ᶠ j : ℕ in atTop,
      (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
        ¬ goodColor x (R0 j) c1 (R2 j)} ≤ g2 j := by
    filter_upwards [hN0big_ev, hN0rate_ev] with j hbig hrate
    have hbound := colorC_lower_envelope_tail (ρ := ρ) hρ ν (B := B) hBpos
      (c₁ := c1) (q := qcol) hc1pos hqcol_gt1 hμB_gt (N0 := R0 j) (R2 := R2 j)
      (hR0_1 j) hbig hrate
    have hset : {x : ℕ → UrnState × ℕ | ¬ goodColor x (R0 j) c1 (R2 j)} =
        {x : ℕ → UrnState × ℕ | ∃ r : ℕ,
          R0 j ≤ r ∧ r ≤ R2 j ∧ colorC x r < c1 * (r : ℝ)} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      unfold goodColor
      push Not
      constructor
      · rintro ⟨s, h1, h2, h3⟩
        exact ⟨s, h1, h2, h3⟩
      · rintro ⟨s, h1, h2, h3⟩
        exact ⟨s, h1, h2, h3⟩
    have hbound' : (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | ∃ r : ℕ,
          R0 j ≤ r ∧ r ≤ R2 j ∧ colorC x r < c1 * (r : ℝ)} ≤
        2 * Real.exp (-(κc) * (R0 j : ℝ)) := by
      simpa [κc] using hbound
    have hgood_le : (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
        ¬ goodColor x (R0 j) c1 (R2 j)} ≤
        2 * Real.exp (-(κc) * (R0 j : ℝ)) := by
      rw [hset]
      exact hbound'
    have hge : (κc * c0) * (j : ℝ) ≤ κc * (R0 j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (hR0_ge_c0 j) hκcpos.le
      have hleft : κc * (c0 * (j : ℝ)) = (κc * c0) * (j : ℝ) := by ring
      rw [hleft] at hmul
      exact hmul
    have harg : -κc * (R0 j : ℝ) ≤ -(κc * c0) * (j : ℝ) := by
      linarith only [hge]
    have hexp_le : Real.exp (-(κc) * (R0 j : ℝ)) ≤
        Real.exp (-(κc * c0) * (j : ℝ)) := Real.exp_le_exp.mpr harg
    calc (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
          ¬ goodColor x (R0 j) c1 (R2 j)}
        ≤ 2 * Real.exp (-(κc) * (R0 j : ℝ)) := hgood_le
      _ ≤ 2 * Real.exp (-(κc * c0) * (j : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  let g3 : ℕ → ℝ := fun j => (2 : ℝ) ^ (M j) * (15 / 16 : ℝ) ^ (R j)
  have hg3_summ : Summable g3 := by
    have h := summable_two_pow_dyadicPow_mul_rpow (a := aM) (b := aR)
      (r := 15 / 16) haMpos haM_lt_aR (by norm_num) (by norm_num)
    simpa [g3, M, R] using h
  have hf3_ev : ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (M j - 1) * (7 / 8 : ℝ) ^ (R j - S j) ≤ g3 j := by
    filter_upwards [hS_real] with j hSj
    have hnatR : R j = 2 * S j := by exact_mod_cast hSj.symm
    have hRS : R j - S j = S j := by omega
    have hpowS : (7 / 8 : ℝ) ^ (S j) ≤ (15 / 16 : ℝ) ^ (R j) := by
      have hRrewrite : (15 / 16 : ℝ) ^ (R j) =
          ((15 / 16 : ℝ) ^ 2) ^ (S j) := by
        rw [hnatR, pow_mul]
      rw [hRrewrite]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) (S j)
    have hMpow : (2 : ℝ) ^ (M j - 1) ≤ (2 : ℝ) ^ (M j) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le (M j) 1)
    rw [hRS]
    exact mul_le_mul hMpow hpowS (pow_nonneg (by norm_num) _)
      (pow_nonneg (by norm_num) _)
  let g4 : ℕ → ℝ := fun j => (8 * (m₂ + m ^ 2) / m ^ 2) * ((R j : ℝ)⁻¹)
  have hg4_summ : Summable g4 := by
    have h := (summable_inv_dyadicPow haRpos).mul_left (8 * (m₂ + m ^ 2) / m ^ 2)
    simpa [g4, R] using h
  have hf4_eq : ∀ j : ℕ,
      8 * (m₂ + m ^ 2) / (m ^ 2 * (R j : ℝ)) = g4 j := by
    intro j
    have hRne : (R j : ℝ) ≠ 0 := by
      exact_mod_cast (dyadicPow_pos aR j).ne'
    have hmne : m ^ 2 ≠ 0 := by positivity
    dsimp [g4]
    field_simp [hRne, hmne]
  let g5 : ℕ → ℝ := fun j =>
    Real.exp (-(ρ / (6 * m)) *
      Real.log (((R2 j + 1 : ℕ) : ℝ) / ((R j + 1 : ℕ) : ℝ)))
  have hg5_summ : Summable g5 := by
    have hρ6m : 0 < ρ / (6 * m) := by positivity
    have h := summable_exp_neg_const_mul_log_ratio_dyadic
      (c := ρ / (6 * m)) (a := aR) (b := aR2) hρ6m haRpos haR_lt_aR2
    simpa [g5, R, R2] using h
  have hTail_ev : ∀ᶠ j : ℕ in atTop,
      (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | goodColor x (R0 j) c1 (R2 j) ∧
          ¬ urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ)} ≤
        (2 : ℝ) ^ (M j - 1) * (7 / 8 : ℝ) ^ (R j - S j) +
          8 * (m₂ + m ^ 2) / (m ^ 2 * (R j : ℝ)) +
          Real.exp (-(ρ / (6 * m)) *
            Real.log (((R2 j + 1 : ℕ) : ℝ) / ((R j + 1 : ℕ) : ℝ))) := by
    filter_upwards [hR0S_ev, hRlt_ev, h2M_ev, hρc_ev, hRbig_ev]
      with j hR0Sj hRltj h2Mj hρcj hRbigj
    exact urnZeroTime_rootStopIndex_tail_le ρ hρ ν hν_summ hρν
      hmean hsecond hmean_top hsecond_top hm
      (dyadicPow_pos aM j) hR0Sj (Nat.div_le_self (R j) 2)
      (Nat.succ_le_of_lt (dyadicPow_pos aR j)) hRltj h2Mj hρcj hRbigj
  have hQc_bound_ev : ∀ᶠ j : ℕ in atTop,
      (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
          urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} ≤
        g2 j + (g3 j + g4 j + g5 j) := by
    filter_upwards [hGoodC_ev, hTail_ev, hf3_ev] with j hgood htail hf3j
    let Good : Set (ℕ → UrnState × ℕ) := {x | goodColor x (R0 j) c1 (R2 j)}
    let Tail : Set (ℕ → UrnState × ℕ) :=
      {x | goodColor x (R0 j) c1 (R2 j) ∧
        ¬ urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ)}
    have hsub : {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
        urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} ⊆
        Goodᶜ ∪ Tail := by
      intro x hx
      by_cases hG : goodColor x (R0 j) c1 (R2 j)
      · exact Or.inr ⟨hG, fun hLe => hx ⟨hG, hLe⟩⟩
      · exact Or.inl hG
    have h1 : (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
          urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} ≤
        (urnTrajectory ρ hρ ν).real (Goodᶜ ∪ Tail) := measureReal_mono hsub
    have h2 : (urnTrajectory ρ hρ ν).real (Goodᶜ ∪ Tail) ≤
        (urnTrajectory ρ hρ ν).real Goodᶜ + (urnTrajectory ρ hρ ν).real Tail :=
      measureReal_union_le _ _
    have hgood' : (urnTrajectory ρ hρ ν).real Goodᶜ ≤ g2 j := by
      have hgoodset : Goodᶜ = {x : ℕ → UrnState × ℕ |
          ¬ goodColor x (R0 j) c1 (R2 j)} := by
        ext x
        simp [Good]
      rw [hgoodset]
      exact hgood
    have htail' : (urnTrajectory ρ hρ ν).real Tail ≤
        (2 : ℝ) ^ (M j - 1) * (7 / 8 : ℝ) ^ (R j - S j) +
          8 * (m₂ + m ^ 2) / (m ^ 2 * (R j : ℝ)) +
          Real.exp (-(ρ / (6 * m)) *
            Real.log (((R2 j + 1 : ℕ) : ℝ) / ((R j + 1 : ℕ) : ℝ))) := by
      simpa [Tail] using htail
    have htail_le : (urnTrajectory ρ hρ ν).real Tail ≤ g3 j + g4 j + g5 j := by
      have h4eq : 8 * (m₂ + m ^ 2) / (m ^ 2 * (R j : ℝ)) = g4 j := hf4_eq j
      have h5eq : Real.exp (-(ρ / (6 * m)) *
            Real.log (((R2 j + 1 : ℕ) : ℝ) / ((R j + 1 : ℕ) : ℝ))) = g5 j := rfl
      refine htail'.trans ?_
      rw [h4eq, h5eq]
      exact add_le_add (add_le_add hf3j le_rfl) le_rfl
    exact h1.trans (h2.trans (add_le_add hgood' htail_le))
  have hR2_n4_ev : ∀ᶠ j : ℕ in atTop, R2 j ≤ n j / 4 := by
    have hlefloor := eventually_floor_add_le (a := aR2) (b := 1) haR2_0 (by dsimp [aR2]; linarith) 2
    filter_upwards [hlefloor] with j hj
    have hNat : Nat.floor (aR2 * (j : ℝ)) + 2 ≤ j := by
      simpa using hj
    have h4 : 4 * R2 j ≤ n j := by
      have hpow : (2 : ℕ) ^ (Nat.floor (aR2 * (j : ℝ)) + 2) ≤ 2 ^ j :=
        Nat.pow_le_pow_right (by norm_num) hNat
      calc 4 * R2 j = (2 : ℕ) ^ (Nat.floor (aR2 * (j : ℝ)) + 2) := by
            dsimp [R2, dyadicPow]
            rw [pow_add]
            norm_num
            ring
        _ ≤ (2 : ℕ) ^ j := hpow
        _ = n j := rfl
    dsimp [n]
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
    simpa [mul_comm] using h4
  have hR0R2_ev : ∀ᶠ j : ℕ in atTop, R0 j ≤ R2 j := by
    filter_upwards [hR0S_ev, hRlt_ev] with j h1 h2
    exact le_trans h1 (le_trans (Nat.div_le_self (R j) 2) (le_of_lt h2))
  have hR0le_real : ∀ j : ℕ, (R0 j : ℝ) ≤ c0 * (j : ℝ) + 1 := by
    intro j
    have hfloor : (Nat.floor (c0 * (j : ℝ)) : ℝ) ≤ c0 * (j : ℝ) :=
      Nat.floor_le (mul_nonneg hc0pos.le (Nat.cast_nonneg j))
    dsimp [R0]
    push_cast
    linarith
  let Bmass : ℝ := max (2 * m / (1 - η)) (max 1 (m * qtail))
  have hBmass_ge_A : 2 * m / (1 - η) ≤ Bmass := le_max_left _ _
  have hBmass_ge_one : 1 ≤ Bmass :=
    le_trans (le_max_left 1 (m * qtail)) (le_max_right _ _)
  have hBmass_pos : 0 < Bmass := lt_of_lt_of_le zero_lt_one hBmass_ge_one
  have hBmass_nonneg : 0 ≤ Bmass := hBmass_pos.le
  have hCmass_bound : ∀ j : ℕ, Cmass j ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
    intro j
    have hExp_ge_one : 1 ≤ Real.exp (kexp * (j : ℝ)) := by
      have h0 : 0 ≤ kexp * (j : ℝ) := mul_nonneg hkexp_nonneg (Nat.cast_nonneg j)
      simpa [Real.exp_zero] using Real.exp_le_exp.mpr h0
    have hqpow_le : qtail ^ (R0 j) ≤ qtail * Real.exp (kexp * (j : ℝ)) := by
      calc qtail ^ (R0 j) = Real.exp (Real.log qtail * (R0 j : ℝ)) :=
            real_pow_eq_exp_log_mul hqtail_pos (R0 j)
        _ ≤ Real.exp (Real.log qtail * (c0 * (j : ℝ) + 1)) := by
            refine Real.exp_le_exp.mpr ?_
            exact mul_le_mul_of_nonneg_left (hR0le_real j) hLqtailpos.le
        _ ≤ Real.exp (Real.log qtail + kexp * (j : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hrew : Real.log qtail * (c0 * (j : ℝ) + 1) =
                (Real.log qtail * c0) * (j : ℝ) + Real.log qtail := by ring
            have hmul := mul_le_mul_of_nonneg_right hLc0_le_k (Nat.cast_nonneg j)
            linarith only [hrew, hmul]
        _ = qtail * Real.exp (kexp * (j : ℝ)) := by
            rw [Real.exp_add, Real.exp_log hqtail_pos]
    have hmulq : m * qtail ^ (R0 j) ≤ m * (qtail * Real.exp (kexp * (j : ℝ))) :=
      mul_le_mul_of_nonneg_left hqpow_le hm.le
    have hmulq' : m * (qtail * Real.exp (kexp * (j : ℝ))) =
        (m * qtail) * Real.exp (kexp * (j : ℝ)) := by ring
    have hmaxq : m * qtail ≤ Bmass := by
      have hinner : m * qtail ≤ max 1 (m * qtail) := le_max_right _ _
      have hmiddle : max 1 (m * qtail) ≤ Bmass := by
        dsimp [Bmass]
        exact le_max_right _ _
      exact le_trans hinner hmiddle
    have hqm_le : m * qtail ^ (R0 j) ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
      rw [hmulq'] at hmulq
      exact hmulq.trans (mul_le_mul_of_nonneg_right hmaxq (Real.exp_pos _).le)
    have h1_le : 1 ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ Bmass * Real.exp (kexp * (j : ℝ)) :=
            mul_le_mul hBmass_ge_one hExp_ge_one zero_le_one hBmass_nonneg
    have hA_le : 2 * m / (1 - η) ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
      calc 2 * m / (1 - η) ≤ Bmass := hBmass_ge_A
        _ = Bmass * 1 := (mul_one Bmass).symm
        _ ≤ Bmass * Real.exp (kexp * (j : ℝ)) :=
            mul_le_mul_of_nonneg_left hExp_ge_one hBmass_nonneg
    have hinner_le : max 1 (m * qtail ^ (R0 j)) ≤
        Bmass * Real.exp (kexp * (j : ℝ)) := max_le h1_le hqm_le
    dsimp [Cmass]
    exact max_le hA_le hinner_le
  let rc : ℝ := Real.log 2 * (3 * δ / 2)
  have hDR_le : ∀ j : ℕ,
      (D j : ℝ) * (R2 j : ℝ) / (n j : ℝ) ≤ Real.exp (-rc * (j : ℝ)) := by
    intro j
    let eD : ℕ := Nat.floor (aD * (j : ℝ))
    let eR : ℕ := Nat.floor (aR2 * (j : ℝ))
    have hDcast : (D j : ℝ) = Real.exp (Real.log 2 * (eD : ℝ)) := by
      have hnat : (D j : ℝ) = (2 : ℝ) ^ eD := by
        simpa [D, eD] using dyadicPow_cast aD j
      rw [hnat]
      exact real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2) eD
    have hRcast : (R2 j : ℝ) = Real.exp (Real.log 2 * (eR : ℝ)) := by
      have hnat : (R2 j : ℝ) = (2 : ℝ) ^ eR := by
        simpa [R2, eR] using dyadicPow_cast aR2 j
      rw [hnat]
      exact real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2) eR
    have hncast : (n j : ℝ) = Real.exp (Real.log 2 * (j : ℝ)) := by
      have hnat : (n j : ℝ) = (2 : ℝ) ^ j := by simp [n]
      rw [hnat]
      exact real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2) j
    have heD_le : (eD : ℝ) ≤ aD * (j : ℝ) :=
      Nat.floor_le (mul_nonneg haD0 (Nat.cast_nonneg j))
    have heR_le : (eR : ℝ) ≤ aR2 * (j : ℝ) :=
      Nat.floor_le (mul_nonneg haR2_0 (Nat.cast_nonneg j))
    calc (D j : ℝ) * (R2 j : ℝ) / (n j : ℝ)
        = (Real.exp (Real.log 2 * (eD : ℝ)) *
              Real.exp (Real.log 2 * (eR : ℝ))) /
            Real.exp (Real.log 2 * (j : ℝ)) := by
            rw [hDcast, hRcast, hncast]
      _ = Real.exp (Real.log 2 * ((eD : ℝ) + (eR : ℝ)) -
            Real.log 2 * (j : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_sub]
            congr 1
            ring
      _ ≤ Real.exp (-rc * (j : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hsum : (eD : ℝ) + (eR : ℝ) ≤ (aD + aR2) * (j : ℝ) := by
              nlinarith
            have hmul := mul_le_mul_of_nonneg_left hsum hlog2pos.le
            have hrc : rc = Real.log 2 * (1 - aD - aR2) := by
              dsimp [rc, aD, aR2]
              ring
            have hjmul : Real.log 2 * (aD + aR2) * (j : ℝ) -
                Real.log 2 * (j : ℝ) = Real.log 2 * (aD + aR2 - 1) * (j : ℝ) := by
              ring
            have hnn_j : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
            rw [hrc]
            nlinarith [hmul, hjmul, hnn_j]
  let constRate : ℝ := 4 * C * (1 + 1 / c1) * Bmass
  have hfirst_ev : ∀ j : ℕ,
      (4 * C * (1 + 1 / c1) * (D j : ℝ) / (n j : ℝ)) *
        (Cmass j * (R2 j : ℝ)) ≤
      constRate * Real.exp (-(rc - kexp) * (j : ℝ)) := by
    intro j
    have hCb := hCmass_bound j
    have hDr := hDR_le j
    have hw_nn : 0 ≤ 4 * C * (1 + 1 / c1) := by
      have hc1inv : 0 ≤ 1 / c1 := by positivity
      positivity
    have hCj_nn := hCmass_nonneg j
    have hprod_le : ((D j : ℝ) * (R2 j : ℝ) / (n j : ℝ)) * Cmass j ≤
        Real.exp (-rc * (j : ℝ)) * (Bmass * Real.exp (kexp * (j : ℝ))) :=
      mul_le_mul hDr hCb hCj_nn (Real.exp_pos _).le
    have h_exp_prod : Real.exp (-rc * (j : ℝ)) * Real.exp (kexp * (j : ℝ)) =
        Real.exp (-(rc - kexp) * (j : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (4 * C * (1 + 1 / c1) * (D j : ℝ) / (n j : ℝ)) *
          (Cmass j * (R2 j : ℝ))
        = (4 * C * (1 + 1 / c1)) *
            (((D j : ℝ) * (R2 j : ℝ) / (n j : ℝ)) * Cmass j) := by
            have hnne : (n j : ℝ) ≠ 0 := by positivity
            field_simp [hnne]
      _ ≤ (4 * C * (1 + 1 / c1)) *
            (Real.exp (-rc * (j : ℝ)) * (Bmass * Real.exp (kexp * (j : ℝ)))) :=
          mul_le_mul_of_nonneg_left hprod_le hw_nn
      _ = (4 * C * (1 + 1 / c1)) *
            (Bmass * (Real.exp (-rc * (j : ℝ)) * Real.exp (kexp * (j : ℝ)))) := by
            ring
      _ = constRate * Real.exp (-(rc - kexp) * (j : ℝ)) := by
          rw [h_exp_prod]
          dsimp [constRate]
          ring
  have hrc_kexp_eq : rc - kexp = Real.log 2 * (23 * δ / 16) := by
    dsimp [rc, kexp, gap, aD, aR2]
    ring
  have hratepos : 0 < rc - kexp := by
    rw [hrc_kexp_eq]
    exact mul_pos hlog2pos (by positivity)
  have hfirst_summ : Summable fun j : ℕ =>
      constRate * Real.exp (-(rc - kexp) * (j : ℝ)) :=
    (summable_exp_neg_mul hratepos).mul_left constRate
  have hg234 : Summable fun j : ℕ => g2 j + g3 j + g4 j + g5 j := by
    have h23 := hg2_summ.add hg3_summ
    have h234 := h23.add hg4_summ
    exact h234.add hg5_summ
  have hmajor_summ : Summable fun j : ℕ =>
      constRate * Real.exp (-(rc - kexp) * (j : ℝ)) +
        (g2 j + g3 j + g4 j + g5 j) :=
    hfirst_summ.add hg234
  have hF1b_bound_ev : ∀ᶠ j : ℕ in atTop,
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          n j < rootStopIndex U (M j) +
            2 * ∑ d ∈ Finset.range (D j),
              (simBP U (rootStopIndex U (M j)) d).sum} ≤
      constRate * Real.exp (-(rc - kexp) * (j : ℝ)) +
        (g2 j + g3 j + g4 j + g5 j) := by
    filter_upwards [hR0R2_ev, hR2_n4_ev, hQc_bound_ev] with j hR0R2j hR2n4j hQcj
    have hfixed := measureReal_F1b_le (ρ := ρ) hρ ν hν_summ hρν
      htge1 hCge1 hrow hmean hmean_top hm
      (M := M j) (R2 := R2 j) (R0 := R0 j) (D := D j) (n := n j)
      (c1 := c1) (Cmass := Cmass j)
      hR0R2j (hR0_1 j) hc1pos (by simpa [η] using hηlt1)
      (hCmass_nonneg j) (by simpa [η] using hCmass_big j)
      (by simpa [qtail] using hCmass_base j)
      (Nat.succ_le_of_lt (dyadicPow_pos aD j)) (dyadicPow_pos aR2 j) hR2n4j
    have hfirstj := hfirst_ev j
    have hbound := hfixed.trans (add_le_add hfirstj hQcj)
    simpa [M, R2, R0, D, n, S, R, add_assoc] using hbound
  have hsumm := summable_of_eventually_le
    (fun j => measureReal_nonneg) hmajor_summ hF1b_bound_ev
  simpa [M, D, n, aM, aD] using hsumm



set_option maxHeartbeats 3000000 in
private theorem dyadic_height_lower_tail_summable
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t c1 δ : ℝ} (hαt : ρ / (1 + m) < t) (ht1m : t < 1 + m)
    (htsq : t ^ 2 < ρ) (htge1 : 1 ≤ t)
    (hc1pos : 0 < c1) (htc1 : t - 1 < c1) (hc1m : c1 < m)
    (hδ : 0 < δ) (hδlt : δ < 1 / 8) :
    Summable fun j : ℕ =>
      (tbrwTrajectory ρ ν).real
        {x : ℕ → TBRWState |
          treeHeight (x (2 ^ j)) < dyadicPow (1 / 2 - 4 * δ) j} := by
  classical
  let μU := urnArrayMeasure ρ hρ ν
  let M : ℕ → ℕ := fun j => dyadicPow (1 / 2 - 2 * δ) j
  let D : ℕ → ℕ := fun j => dyadicPow (1 / 2 - δ / 2) j
  let H : ℕ → ℕ := fun j => dyadicPow (1 / 2 - 4 * δ) j
  let n : ℕ → ℕ := fun j => 2 ^ j
  let F1a : ℕ → Set (List ℕ → ℕ → UrnState × ℕ) := fun j =>
    {U | simBP U (rootStopIndex U (M j)) (D j) ≠ []}
  let F1b : ℕ → Set (List ℕ → ℕ → UrnState × ℕ) := fun j =>
    {U | n j < rootStopIndex U (M j) +
      2 * ∑ d ∈ Finset.range (D j),
        (simBP U (rootStopIndex U (M j)) d).sum}
  let F2 : ℕ → Set (List ℕ → ℕ → UrnState × ℕ) := fun j =>
    {U | rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (n j) ∧
      treeHeight (simTBRW U (n j)) < H j}
  let Bad : Set (List ℕ → ℕ → UrnState × ℕ) := {U | ¬ ValidUrnArray U}
  have hBad_real : μU.real Bad = 0 := by
    have hae := ae_validUrnArray hρ hν_summ hρν
    rw [ae_iff] at hae
    rw [measureReal_def, show μU Bad = 0 by simpa [μU, Bad] using hae]
    simp
  have hsub : ∀ j : ℕ,
      {U : List ℕ → ℕ → UrnState × ℕ |
          treeHeight (simTBRW U (n j)) < H j} ⊆
        (F1a j ∪ F1b j ∪ F2 j) ∪ Bad := by
    intro j U hU
    by_cases hvalid : ValidUrnArray U
    · by_cases hF2 : U ∈ F2 j
      · exact Or.inl (Or.inr hF2)
      · have hgt : rootLoopCount (simTBRW U) (n j) < rootStopIndex U (M j) := by
          by_contra hnot
          have hle : rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (n j) :=
            Nat.le_of_not_gt hnot
          exact hF2 ⟨hle, hU⟩
        let k := rootStopIndex U (M j)
        by_cases hF1a : U ∈ F1a j
        · exact Or.inl (Or.inl (Or.inl hF1a))
        · have hnil : simBP U k (D j) = [] := by
            by_contra hne
            exact hF1a hne
          by_cases hF1b : U ∈ F1b j
          · exact Or.inl (Or.inl (Or.inr hF1b))
          · exfalso
            have hle_sum : k + 2 * ∑ d ∈ Finset.range (D j), (simBP U k d).sum ≤ n j :=
              Nat.le_of_not_gt hF1b
            have htime := simTBRW_rootLoopTime_le_of_simBP_eq_nil hvalid k (D j) hnil
            obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htime.1
            have ht_untop : (rootLoopTime (simTBRW U) k).untopD 0 = t := by
              rw [← ht]; rfl
            have ht_le_sum : t ≤ k + 2 * ∑ d ∈ Finset.range (D j), (simBP U k d).sum := by
              rw [← ht_untop]
              exact htime.2
            have ht_le_n : t ≤ n j := le_trans ht_le_sum hle_sum
            have hτle : rootLoopTime (simTBRW U) k ≤ (n j : WithTop ℕ) := by
              rw [← ht]
              exact WithTop.coe_le_coe.mpr ht_le_n
            have hge : k ≤ rootLoopCount (simTBRW U) (n j) :=
              rootLoopCount_ge_of_rootLoopTime_le hτle
            exact absurd hgt (not_lt.mpr hge)
    · exact Or.inr hvalid
  have hEvent_meas : ∀ j : ℕ,
      MeasurableSet {x : ℕ → TBRWState |
        treeHeight (x (2 ^ j)) < dyadicPow (1 / 2 - 4 * δ) j} := by
    intro j
    have hheight : Measurable fun x : ℕ → TBRWState => treeHeight (x (2 ^ j)) :=
      (measurable_from_top (f := fun s : TBRWState => treeHeight s)).comp
        (measurable_pi_apply (2 ^ j))
    exact measurableSet_lt hheight measurable_const
  have hmap : ∀ j : ℕ,
      (tbrwTrajectory ρ ν).real {x : ℕ → TBRWState |
          treeHeight (x (2 ^ j)) < dyadicPow (1 / 2 - 4 * δ) j} =
        μU.real {U : List ℕ → ℕ → UrnState × ℕ |
          treeHeight (simTBRW U (n j)) < H j} := by
    intro j
    rw [measureReal_def, measureReal_def]
    congr 1
    rw [← simTBRW_law ρ hρ ν]
    have hpre : simTBRW ⁻¹' {x : ℕ → TBRWState |
        treeHeight (x (2 ^ j)) < dyadicPow (1 / 2 - 4 * δ) j} =
        {U : List ℕ → ℕ → UrnState × ℕ |
          treeHeight (simTBRW U (n j)) < H j} := by
      ext U
      simp [n, H]
    rw [Measure.map_apply measurable_simTBRW (by simpa [H] using hEvent_meas j)]
    rw [hpre]
  have hpoint_le : ∀ j : ℕ,
      (tbrwTrajectory ρ ν).real {x : ℕ → TBRWState |
          treeHeight (x (2 ^ j)) < dyadicPow (1 / 2 - 4 * δ) j} ≤
        μU.real (F1a j) + μU.real (F1b j) + μU.real (F2 j) := by
    intro j
    rw [hmap j]
    have h1 : μU.real {U : List ℕ → ℕ → UrnState × ℕ |
          treeHeight (simTBRW U (n j)) < H j} ≤
        μU.real ((F1a j ∪ F1b j ∪ F2 j) ∪ Bad) := measureReal_mono (hsub j)
    have h2 : μU.real ((F1a j ∪ F1b j ∪ F2 j) ∪ Bad) ≤
        μU.real (F1a j ∪ F1b j ∪ F2 j) + μU.real Bad := measureReal_union_le _ _
    have h3 : μU.real (F1a j ∪ F1b j ∪ F2 j) ≤
        μU.real (F1a j ∪ F1b j) + μU.real (F2 j) := measureReal_union_le _ _
    have h4 : μU.real (F1a j ∪ F1b j) ≤ μU.real (F1a j) + μU.real (F1b j) :=
      measureReal_union_le _ _
    have h2' : μU.real ((F1a j ∪ F1b j ∪ F2 j) ∪ Bad) ≤
        μU.real (F1a j ∪ F1b j ∪ F2 j) := by
      have htmp := h2
      rw [hBad_real, add_zero] at htmp
      exact htmp
    calc μU.real {U : List ℕ → ℕ → UrnState × ℕ |
          treeHeight (simTBRW U (n j)) < H j}
        ≤ μU.real ((F1a j ∪ F1b j ∪ F2 j) ∪ Bad) := h1
      _ ≤ μU.real (F1a j ∪ F1b j ∪ F2 j) := h2'
      _ ≤ μU.real (F1a j ∪ F1b j) + μU.real (F2 j) := h3
      _ ≤ (μU.real (F1a j) + μU.real (F1b j)) + μU.real (F2 j) :=
          add_le_add h4 le_rfl
  have hsum1 : Summable fun j : ℕ => μU.real (F1a j) :=
    dyadic_F1a_summable ρ hρ ν hν0 hmean hsecond hmean_top hsecond_top
      hm hcrit hν_summ hρν hαt ht1m htsq htge1 hc1pos htc1 hc1m
      hδ (by linarith)
  have hsum2 : Summable fun j : ℕ => μU.real (F1b j) :=
    dyadic_F1b_summable ρ hρ ν hν0 hmean hsecond hmean_top hsecond_top
      hm hcrit hν_summ hρν hαt ht1m htsq htge1 hc1pos htc1 hc1m
      hδ (by linarith)
  have hsum3 : Summable fun j : ℕ => μU.real (F2 j) :=
    dyadic_F2_summable ρ hρ ν hν0 hmean hsecond hmean_top hsecond_top
      hm hcrit hν_summ hρν hδ hδlt
  have hsum_all : Summable fun j : ℕ =>
      μU.real (F1a j) + μU.real (F1b j) + μU.real (F2 j) :=
    (hsum1.add hsum2).add hsum3
  exact summable_of_eventually_le
    (fun j => measureReal_nonneg) hsum_all (Eventually.of_forall hpoint_le)


private lemma eventually_heightLogRatio_ge_of_dyadic
    {h : ℕ → ℕ} (hmono : Monotone h)
    {a η : ℝ} (_ha : 0 < a) (hη : 0 < η)
    (hdyad : ∀ᶠ j : ℕ in atTop, dyadicPow a j ≤ h (2 ^ j)) :
    ∀ᶠ n : ℕ in atTop,
      a - η ≤ Real.log (max 1 (h n : ℝ)) / Real.log (n : ℝ) := by
  rcases eventually_atTop.mp hdyad with ⟨J0, hJ0⟩
  obtain ⟨J, hJge⟩ := exists_nat_ge (max ((a + 1) / η) (J0 : ℝ))
  let K : ℕ := max J 1
  have hKpos : 1 ≤ K := le_max_right _ _
  have hKgeJ : J ≤ K := le_max_left _ _
  have hKge_aη : (a + 1) / η ≤ (K : ℝ) := by
    have hmax : (a + 1) / η ≤ max ((a + 1) / η) (J0 : ℝ) := le_max_left _ _
    have hle : (a + 1) / η ≤ (J : ℝ) := le_trans hmax hJge
    have hJK : (J : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKgeJ
    exact le_trans hle hJK
  have hKgeJ0 : J0 ≤ K := by
    have hmax : (J0 : ℝ) ≤ max ((a + 1) / η) (J0 : ℝ) := le_max_right _ _
    have hle : (J0 : ℝ) ≤ (J : ℝ) := le_trans hmax hJge
    have hJ0J : J0 ≤ J := by exact_mod_cast hle
    exact le_trans hJ0J hKgeJ
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2nn : 0 ≤ Real.log 2 := hlog2pos.le
  filter_upwards [eventually_ge_atTop (2 ^ (K + 1))] with n hn
  have hn_ge_two : 2 ≤ n := by
    have hpow_ge : 2 ≤ 2 ^ (K + 1) := by
      have hpos : 0 < K + 1 := by omega
      have h2 : (2 : ℕ) ^ 1 ≤ 2 ^ (K + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using h2
    omega
  have hnpos : n ≠ 0 := by omega
  have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hnpos
  let j : ℕ := Nat.log2 n
  have hpow_le : 2 ^ j ≤ n := Nat.log2_self_le hnpos
  have hbound_pow : n < 2 ^ (j + 1) := ((Nat.log2_eq_iff hnpos).mp rfl).2
  have hj_ge_K : K ≤ j := (Nat.le_log2 hnpos).mpr (by
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)) hn)
  have hj_ge_J0 : J0 ≤ j := le_trans hKgeJ0 hj_ge_K
  have hj_ge_aη : (a + 1) / η ≤ (j : ℝ) := by
    have hKj : (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge_K
    exact le_trans hKge_aη hKj
  have hηj : a + 1 ≤ η * (j : ℝ) := by
    have hmul := (div_le_iff₀ hη).mp hj_ge_aη
    nlinarith
  have hineq : (a - η) * ((j : ℝ) + 1) ≤ a * (j : ℝ) - 1 := by
    nlinarith [hηj]
  have hdyadj : dyadicPow a j ≤ h (2 ^ j) := hJ0 j hj_ge_J0
  have hhn : h (2 ^ j) ≤ h n := hmono hpow_le
  have hdyad_le_hn : dyadicPow a j ≤ h n := le_trans hdyadj hhn
  have hdyad_pos_cast : (0 : ℝ) < (dyadicPow a j : ℝ) := by
    exact_mod_cast dyadicPow_pos a j
  have hcast_hn : (dyadicPow a j : ℝ) ≤ (h n : ℝ) := by exact_mod_cast hdyad_le_hn
  have hdyad_le_max : (dyadicPow a j : ℝ) ≤ max 1 (h n : ℝ) :=
    le_trans hcast_hn (le_max_right _ _)
  have hlog_dyad_le_max :
      Real.log (dyadicPow a j : ℝ) ≤ Real.log (max 1 (h n : ℝ)) :=
    Real.log_le_log hdyad_pos_cast hdyad_le_max
  have hlog_dyad_ge :
      (a * (j : ℝ) - 1) * Real.log 2 ≤ Real.log (dyadicPow a j : ℝ) := by
    have hfloor : a * (j : ℝ) - 1 ≤ (Nat.floor (a * (j : ℝ)) : ℝ) :=
      le_of_lt (Nat.sub_one_lt_floor _)
    rw [dyadicPow_cast a j, Real.log_pow]
    have hmul := mul_le_mul_of_nonneg_left hfloor hlog2nn
    simpa [mul_comm] using hmul
  have hlog_n_pos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact h1
  have hpow_ltR : (n : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    have hnat : n ≤ 2 ^ (j + 1) := le_of_lt hbound_pow
    have hcast : (n : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa using hcast
  have hlog_n_le : Real.log (n : ℝ) ≤ ((j : ℝ) + 1) * Real.log 2 := by
    have hlog_le := Real.log_le_log hnposR hpow_ltR
    rw [Real.log_pow] at hlog_le
    simpa [Nat.cast_add, Nat.cast_one] using hlog_le
  have hlog_max_nn : 0 ≤ Real.log (max 1 (h n : ℝ)) :=
    Real.log_nonneg (le_max_left 1 _)
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := hlog_n_pos.le
  have hstep_log :
      (a - η) * (((j : ℝ) + 1) * Real.log 2) ≤
        (a * (j : ℝ) - 1) * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_right hineq hlog2nn
    nlinarith [hmul]
  by_cases hnonneg : 0 ≤ a - η
  · rw [le_div_iff₀ hlog_n_pos]
    calc (a - η) * Real.log (n : ℝ)
        ≤ (a - η) * (((j : ℝ) + 1) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_n_le hnonneg
      _ ≤ (a * (j : ℝ) - 1) * Real.log 2 := hstep_log
      _ ≤ Real.log (dyadicPow a j : ℝ) := hlog_dyad_ge
      _ ≤ Real.log (max 1 (h n : ℝ)) := hlog_dyad_le_max
  · have hratio_nn : 0 ≤ Real.log (max 1 (h n : ℝ)) / Real.log (n : ℝ) :=
      div_nonneg hlog_max_nn hlog_n_nn
    linarith

set_option maxHeartbeats 3000000 in
private theorem tbrwTrajectory_ae_heightLogRatio_lower
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν),
      ∀ᶠ n : ℕ in atTop,
        1 / 2 - ε ≤ heightLogRatio (x n) n := by
  classical
  obtain ⟨t, c1, hαt, ht1m, htsq, htge1, hc1pos, htc1, hc1m⟩ :=
    exists_critical_height_parameters hm hcrit
  let δ : ℝ := min (ε / 8) (1 / 16)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by positivity) (by norm_num)
  have hδlt : δ < 1 / 8 := by
    have hle : δ ≤ 1 / 16 := min_le_right _ _
    linarith
  have h4δ_le : 4 * δ ≤ ε / 2 := by
    have hle : δ ≤ ε / 8 := min_le_left _ _
    linarith
  have htail_summ := dyadic_height_lower_tail_summable ρ hρ ν hν0 hmean hsecond
    hmean_top hsecond_top hm hcrit hν_summ hρν hαt ht1m htsq htge1
    hc1pos htc1 hc1m hδpos hδlt
  let μ := tbrwTrajectory ρ ν
  let S : ℕ → Set (ℕ → TBRWState) := fun j =>
    {x | treeHeight (x (2 ^ j)) < dyadicPow (1 / 2 - 4 * δ) j}
  have hENN_sum : (∑' j : ℕ, μ (S j)) ≠ ⊤ := by
    have hcongr : (fun j : ℕ => μ (S j)) =
        fun j => ENNReal.ofReal (μ.real (S j)) := by
      funext j
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hcongr]
    have hof : (∑' j : ℕ, ENNReal.ofReal (μ.real (S j))) =
        ENNReal.ofReal (∑' j : ℕ, μ.real (S j)) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun j => measureReal_nonneg) htail_summ).symm
    rw [hof]
    exact ENNReal.ofReal_ne_top
  have hae_not : ∀ᵐ x ∂μ, ∀ᶠ j : ℕ in atTop, x ∉ S j :=
    ae_eventually_notMem hENN_sum
  have hdyad : ∀ᵐ x ∂μ, ∀ᶠ j : ℕ in atTop,
      dyadicPow (1 / 2 - 4 * δ) j ≤ treeHeight (x (2 ^ j)) := by
    filter_upwards [hae_not] with x hx
    filter_upwards [hx] with j hj
    exact Nat.le_of_not_lt hj
  have hmono_ae := tbrwTrajectory_ae_treeHeight_mono ρ ν
  filter_upwards [hdyad, hmono_ae] with x hdyadx hmonox
  have ha_pos : 0 < 1 / 2 - 4 * δ := by
    have hδle : δ ≤ 1 / 16 := min_le_right _ _
    linarith
  have hηpos : 0 < ε / 2 := by linarith
  have hbound := eventually_heightLogRatio_ge_of_dyadic hmonox ha_pos hηpos hdyadx
  have hval : (1 / 2 - 4 * δ) - ε / 2 ≥ 1 / 2 - ε := by
    linarith
  filter_upwards [hbound] with n hn
  exact le_trans hval hn


/-- **Question 1.5, tree height (exponent form), almost-sure version.** The
almost-sure exponent of the critical tree height is `1/2`. -/
theorem question_1_5_tree_height_proved : Question_1_5_tree_height := by
  intro ν hν0 hmean_top hsecond_top ρ hρ hcrit
  classical
  let m : ℝ := (leafMean ν).toReal
  let m₂ : ℝ := (leafSecondMoment ν).toReal
  have hmean : (leafMean ν).toReal = m := rfl
  have hsecond : (leafSecondMoment ν).toReal = m₂ := rfl
  have hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal :=
    (summable_pmf_mul_natCast ν hmean_top).congr fun j => mul_comm _ _
  have htsum_eq : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) = m := by
    simpa [mul_comm] using tsum_pmf_mul_natCast_eq ν hmean
  have hm_pos : 0 < m := by
    obtain ⟨j0, hj0ne, hνj0⟩ := exists_pos_apply_of_ne_one hν0
    have hνj0R : 0 < (ν j0).toReal :=
      ENNReal.toReal_pos hνj0.ne' (PMF.apply_ne_top _ _)
    have hj0R : 0 < (j0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0ne
    have hterm : 0 < (ν j0).toReal * (j0 : ℝ) := mul_pos hνj0R hj0R
    have hsum_pos : 0 < (∑' j : ℕ, (ν j).toReal * (j : ℝ)) :=
      (summable_pmf_mul_natCast ν hmean_top).tsum_pos
        (fun j => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg j)) j0 hterm
    have hsum_eq : (∑' j : ℕ, (ν j).toReal * (j : ℝ)) = m := by
      simpa [m] using tsum_pmf_mul_natCast_eq ν hmean
    linarith
  have hcritm : ρ = 1 + 2 * m := hcrit
  have hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ := by
    rw [htsum_eq, hcritm]
    linarith
  let μ := tbrwTrajectory ρ ν
  have hupper : ∀ r : ℕ, ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      heightLogRatio (x n) n ≤ 1 / 2 + 1 / ((r : ℝ) + 1) := by
    intro r
    have hε : 0 < (1 : ℝ) / ((r : ℝ) + 1) := by positivity
    simpa [one_div] using
      tbrwTrajectory_ae_heightLogRatio_upper ρ hρ ν hν0 hmean_top hsecond_top hcrit hε
  have hlower : ∀ r : ℕ, ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      1 / 2 - 1 / ((r : ℝ) + 1) ≤ heightLogRatio (x n) n := by
    intro r
    have hε : 0 < (1 : ℝ) / ((r : ℝ) + 1) := by positivity
    simpa [one_div] using
      tbrwTrajectory_ae_heightLogRatio_lower ρ hρ ν hν0 hmean hsecond
        hmean_top hsecond_top hm_pos hcritm hν_summ hρν hε
  have hall : ∀ᵐ x ∂μ, ∀ r : ℕ,
      (∀ᶠ n : ℕ in atTop, heightLogRatio (x n) n ≤ 1 / 2 + 1 / ((r : ℝ) + 1)) ∧
      (∀ᶠ n : ℕ in atTop, 1 / 2 - 1 / ((r : ℝ) + 1) ≤ heightLogRatio (x n) n) := by
    rw [ae_all_iff]
    intro r
    exact (hupper r).and (hlower r)
  have hexists_inv_lt : ∀ {ε : ℝ}, 0 < ε → ∃ r : ℕ,
      (1 : ℝ) / ((r : ℝ) + 1) < ε := by
    intro ε hε
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
    refine ⟨r, ?_⟩
    have hlt : (1 : ℝ) < (r : ℝ) * ε := by
      have hmul := mul_lt_mul_of_pos_right hr hε
      have hcancel : (1 / ε) * ε = 1 := by field_simp [hε.ne']
      rwa [hcancel] at hmul
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) + 1)]
    nlinarith
  filter_upwards [hall] with x hx
  rw [tendsto_order]
  constructor
  · intro b hb
    have hε : 0 < 1 / 2 - b := by linarith
    obtain ⟨r, hr⟩ := hexists_inv_lt hε
    filter_upwards [(hx r).2] with n hn
    have hb_lt : b < 1 / 2 - 1 / ((r : ℝ) + 1) := by linarith
    linarith
  · intro b hb
    have hε : 0 < b - 1 / 2 := by linarith
    obtain ⟨r, hr⟩ := hexists_inv_lt hε
    filter_upwards [(hx r).1] with n hn
    have hlt : 1 / 2 + 1 / ((r : ℝ) + 1) < b := by linarith
    linarith


lemma depthLogRatio_le_heightLogRatio (s : TBRWState) {n : ℕ} (hn : 1 < n) :
    depthLogRatio s n ≤ heightLogRatio s n := by
  unfold depthLogRatio heightLogRatio
  have hlogpos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact this
  have hwd : walkerDepth s ≤ treeHeight s := walkerDepth_le_treeHeight s
  have hmax_le : max 1 (walkerDepth s : ℝ) ≤ max 1 (treeHeight s : ℝ) := by
    have hcast : (walkerDepth s : ℝ) ≤ (treeHeight s : ℝ) := by exact_mod_cast hwd
    exact max_le (le_max_left _ _) (le_trans hcast (le_max_right _ _))
  have hmax_pos : 0 < max 1 (walkerDepth s : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog_le : Real.log (max 1 (walkerDepth s : ℝ)) ≤
      Real.log (max 1 (treeHeight s : ℝ)) :=
    Real.log_le_log hmax_pos hmax_le
  exact div_le_div_of_nonneg_right hlog_le hlogpos.le


end EJP.P25_EJP1460
