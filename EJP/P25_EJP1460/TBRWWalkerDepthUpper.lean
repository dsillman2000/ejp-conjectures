module

public import EJP.P25_EJP1460.TBRWTreeHeight

public section

namespace EJP.P25_EJP1460

open EJP.Lib.Probability
open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-- **Upper half of Question 1.5 for the walker depth (in probability).** At
criticality, the probability that `depthLogRatio (x n) n ≥ 1/2 + ε` tends to zero. -/
theorem tbrwTrajectory_tendsto_measureReal_depthLogRatio_upper
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hcrit : ρ = 1 + 2 * (leafMean ν).toReal)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (tbrwTrajectory ρ ν
        {x : ℕ → TBRWState | 1 / 2 + ε ≤ depthLogRatio (x n) n}).toReal)
      atTop (𝓝 0) := by
  classical
  let μ := tbrwTrajectory ρ ν
  let S : ℕ → Set (ℕ → TBRWState) := fun n =>
    {x | 1 / 2 + ε ≤ depthLogRatio (x n) n}
  have hheight := tbrwTrajectory_ae_heightLogRatio_upper ρ hρ ν hν0
    hmean_top hsecond_top hcrit (half_pos hε)
  have h_ae_not : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, x ∉ S n := by
    filter_upwards [hheight] with x hx
    filter_upwards [hx, eventually_ge_atTop (2 : ℕ)] with n hn hn2
    intro hmem
    have hle : depthLogRatio (x n) n ≤ heightLogRatio (x n) n :=
      depthLogRatio_le_heightLogRatio (x n) (by omega)
    have hε2 : 1 / 2 + ε / 2 < 1 / 2 + ε := by linarith
    have : 1 / 2 + ε ≤ 1 / 2 + ε / 2 := le_trans hmem (le_trans hle hn)
    linarith
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := by
    intro n
    have hd : Measurable fun x : ℕ → TBRWState => depthLogRatio (x n) n :=
      (measurable_from_top (f := fun s : TBRWState => depthLogRatio s n)).comp
        (measurable_pi_apply n)
    exact measurableSet_le measurable_const hd
  have hENN_tendsto : Tendsto (fun n : ℕ => μ (S n)) atTop (𝓝 (μ ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
      (L := atTop) (μ := μ) (A := (∅ : Set (ℕ → TBRWState)))
      (As := S) MeasurableSet.empty hS_meas ?_
    filter_upwards [h_ae_not] with x hx
    filter_upwards [hx] with n hn
    constructor
    · intro hmem
      exact (hn hmem).elim
    · intro hmem
      exact hmem.elim
  have hENN_zero : Tendsto (fun n : ℕ => μ (S n)) atTop (𝓝 0) := by
    simpa using hENN_tendsto
  have hfin : ∀ n : ℕ, μ (S n) ≠ ⊤ := fun n => measure_ne_top μ (S n)
  have hreal_iff := (ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top).mpr hENN_zero
  simpa [measureReal_def, μ, S] using hreal_iff


lemma measurable_simBP_range_sum (k D : ℕ) :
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

lemma measurable_simBP_rootStopIndex_range_sum (M D : ℕ) :
    Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      ∑ d ∈ Finset.range D,
        (simBP U (rootStopIndex U M) d).sum := by
  classical
  let g : (List ℕ → ℕ → UrnState × ℕ) → ℕ := fun U =>
    ∑ d ∈ Finset.range D, (simBP U (rootStopIndex U M) d).sum
  have hg : Measurable g := by
    refine measurable_to_countable' (f := g) (fun m => ?_)
    have hset : {U : List ℕ → ℕ → UrnState × ℕ | g U = m} =
        ⋃ k : ℕ, ({U | rootStopIndex U M = k} ∩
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
      ((measurable_simBP_range_sum k D) (measurableSet_singleton m))
  exact hg

private lemma measurable_natCast_ennreal : Measurable (fun n : ℕ => (n : ℝ≥0∞)) :=
  measurable_of_countable _

set_option maxHeartbeats 1000000 in
lemma lintegral_occupation_cond_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {t C' : ℝ} (ht : 1 ≤ t) (hCge1 : 1 ≤ C')
    (hrow : ∀ (d i : ℕ),
      (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d i k) ≤
        ENNReal.ofReal (C' * t ^ i))
    (x : ℕ → UrnState × ℕ) {M R2 R0 H : ℕ} {c1 : ℝ}
    (hR0R2 : R0 ≤ R2) (hc1 : 0 < c1)
    (hxgood : UrnGood x) (hxG : goodColor x R0 c1 R2)
    (hxLe : urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ)) :
    ∫⁻ V, (((∑ d ∈ Finset.range (H + 1),
        (simBP (joinRoot x V) (urnStopIndex x M) d).sum : ℕ)) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν)
      ≤ ENNReal.ofReal ((((H + 1 : ℕ)) : ℝ) * C' * (1 + 1 / c1) *
          colorA t x R2) := by
  classical
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  let k := urnStopIndex x M
  have hCnonneg : 0 ≤ C' := le_trans zero_le_one hCge1
  have hA_nonneg : 0 ≤ colorA t x R2 := by
    unfold colorA
    exact Finset.sum_nonneg fun c _ => pow_nonneg (by linarith) _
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
  have hInt := lintegral_simBP_joinRoot_range_sum_le
    (ρ := ρ) hρ ν (t := t) (C' := C') ht hCnonneg hrow x k (H + 1) (Nat.succ_pos H)
  have hInt' : ∫⁻ V, (((∑ d ∈ Finset.range (H + 1),
        (simBP (joinRoot x V) k d).sum : ℕ)) : ℝ≥0∞) ∂μnr
      ≤ ENNReal.ofReal ((k : ℝ) + (H : ℝ) * C' *
          ((offspringList x k).map fun y => t ^ y).sum) := by
    simpa [k, Nat.add_sub_cancel] using hInt
  refine hInt'.trans (ENNReal.ofReal_le_ofReal ?_)
  let A := colorA t x R2
  have hterm : (H : ℝ) * C' * ((offspringList x k).map fun y => t ^ y).sum ≤
      (H : ℝ) * C' * A :=
    mul_le_mul_of_nonneg_left hsum_k_le
      (mul_nonneg (Nat.cast_nonneg H) hCnonneg)
  have hsum_bound : (k : ℝ) + (H : ℝ) * C' *
        ((offspringList x k).map fun y => t ^ y).sum ≤
      ((H : ℝ) * C' + 1 / c1) * A := by
    have hkA' : (k : ℝ) ≤ (1 / c1) * A := hk_le_A
    nlinarith [hterm, hkA']
  have hcoeff_le : (H : ℝ) * C' + 1 / c1 ≤
      (((H + 1 : ℕ)) : ℝ) * C' * (1 + 1 / c1) := by
    have hHp : (((H + 1 : ℕ)) : ℝ) = (H : ℝ) + 1 := by push_cast; ring
    rw [hHp]
    have hHnn : 0 ≤ (H : ℝ) := Nat.cast_nonneg H
    have h1c_nn : 0 ≤ 1 / c1 := by positivity
    have h1 : (H : ℝ) * C' ≤ ((H : ℝ) + 1) * C' := by nlinarith
    have h2 : 1 / c1 ≤ (((H : ℝ) + 1) * C') * (1 / c1) := by
      have hge : (1 : ℝ) ≤ ((H : ℝ) + 1) * C' := by nlinarith
      calc (1 / c1 : ℝ) = 1 * (1 / c1) := (one_mul _).symm
        _ ≤ (((H : ℝ) + 1) * C') * (1 / c1) :=
            mul_le_mul_of_nonneg_right hge h1c_nn
    have hring : (((H : ℝ) + 1) * C' * (1 + 1 / c1)) =
        ((H : ℝ) + 1) * C' + (((H : ℝ) + 1) * C') * (1 / c1) := by ring
    rw [hring]
    linarith
  have hcoef_mul := mul_le_mul_of_nonneg_right hcoeff_le hA_nonneg
  calc (k : ℝ) + (H : ℝ) * C' *
        ((offspringList x k).map fun y => t ^ y).sum
      ≤ ((H : ℝ) * C' + 1 / c1) * A := hsum_bound
    _ ≤ ((((H + 1 : ℕ)) : ℝ) * C' * (1 + 1 / c1)) * A := hcoef_mul


set_option maxHeartbeats 2000000 in
lemma lintegral_occupation_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t C' : ℝ} (ht : 1 ≤ t) (hCge1 : 1 ≤ C')
    (hrow : ∀ (d i : ℕ),
      (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d i k) ≤
        ENNReal.ofReal (C' * t ^ i))
    {m : ℝ} (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    (hm : 0 < m)
    {M R2 R0 H n : ℕ} {c1 Cmass : ℝ}
    (hR0R2 : R0 ≤ R2) (hR01 : 1 ≤ R0)
    (hc1 : 0 < c1) (hη : (t - 1) / c1 < 1)
    (hCmass_nn : 0 ≤ Cmass)
    (hCmass_big : 2 * m ≤ (1 - (t - 1) / c1) * Cmass)
    (hCmass_base : (R0 : ℝ) * m * (1 + (t - 1) / ρ) ^ R0 ≤ Cmass * (R0 : ℝ)) :
    ∫⁻ U, ((((Finset.range n).filter fun t =>
        walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞)
        ∂(urnArrayMeasure ρ hρ ν)
      ≤ ENNReal.ofReal
          (2 * C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) *
            (Cmass * (R2 : ℝ))) +
        ENNReal.ofReal (n : ℝ) *
          (urnTrajectory ρ hρ ν)
            {x : ℕ → UrnState × ℕ | ¬ (goodColor x R0 c1 R2 ∧
              urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ))} +
        ENNReal.ofReal (n : ℝ) *
          (urnArrayMeasure ρ hρ ν)
            {U : List ℕ → ℕ → UrnState × ℕ |
              rootStopIndex U M ≤ rootLoopCount (simTBRW U) n} := by
  classical
  let μU := urnArrayMeasure ρ hρ ν
  let μroot := urnTrajectory ρ hρ ν
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  have hprob_root : IsProbabilityMeasure μroot := by
    dsimp [μroot]; infer_instance
  have hprob_nr : IsProbabilityMeasure μnr := by
    dsimp [μnr]; infer_instance
  have hCnonneg : 0 ≤ C' := le_trans zero_le_one hCge1
  let Q : Set (ℕ → UrnState × ℕ) :=
    {x | goodColor x R0 c1 R2 ∧
      urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ)}
  have hQ_meas : MeasurableSet Q :=
    (measurableSet_goodColor R0 c1 R2).inter
      (measurableSet_urnZeroTime_urnStopIndex_le M R2)
  let rootQ : Set (List ℕ → ℕ → UrnState × ℕ) := {U | U [] ∈ Q}
  have hrootQ_meas : MeasurableSet rootQ :=
    (measurable_pi_apply ([] : List ℕ)) hQ_meas
  let E1set : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | rootStopIndex U M ≤ rootLoopCount (simTBRW U) n}
  have hE1_meas : MeasurableSet E1set :=
    measurableSet_le (measurable_rootStopIndex M)
      ((measurable_rootLoopCount n).comp measurable_simTBRW)
  let A : (List ℕ → ℕ → UrnState × ℕ) → ℝ≥0∞ := fun U =>
    (((∑ d ∈ Finset.range (H + 1),
      (simBP U (rootStopIndex U M) d).sum : ℕ)) : ℝ≥0∞)
  have hA_meas : Measurable A :=
    measurable_natCast_ennreal.comp
      (measurable_simBP_rootStopIndex_range_sum M (H + 1))
  have hrootQ_ind_meas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U :=
    measurable_const.indicator hrootQ_meas
  have hrootQc_meas : MeasurableSet rootQᶜ := hrootQ_meas.compl
  have hrootQc_ind_meas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U :=
    measurable_const.indicator hrootQc_meas
  have hE1_ind_meas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      E1set.indicator (fun _ => (1 : ℝ≥0∞)) U :=
    measurable_const.indicator hE1_meas
  let major : (List ℕ → ℕ → UrnState × ℕ) → ℝ≥0∞ := fun U =>
    (2 : ℝ≥0∞) * (A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U) +
      ENNReal.ofReal (n : ℝ) * rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U +
      ENNReal.ofReal (n : ℝ) * E1set.indicator (fun _ => (1 : ℝ≥0∞)) U
  have hmajor_meas : Measurable major := by
    dsimp [major]
    exact ((measurable_const.mul (hA_meas.mul hrootQ_ind_meas)).add
      (measurable_const.mul hrootQc_ind_meas)).add
        (measurable_const.mul hE1_ind_meas)
  have hpoint : ∀ᵐ U ∂μU,
      ((((Finset.range n).filter fun t =>
          walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) ≤ major U := by
    filter_upwards [ae_validUrnArray (ρ := ρ) hρ (ν := ν) hν_summ hρν] with U hUvalid
    have hocc_n : ((((Finset.range n).filter fun t =>
        walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (n : ℝ) := by
      have hcard : ((Finset.range n).filter fun t =>
          walkerDepth (simTBRW U t) < H).card ≤ n := by
        calc ((Finset.range n).filter fun t =>
              walkerDepth (simTBRW U t) < H).card ≤ (Finset.range n).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = n := Finset.card_range n
      have hcast : (((Finset.range n).filter fun t =>
          walkerDepth (simTBRW U t) < H).card : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by
        exact_mod_cast hcard
      simpa using hcast
    by_cases hQroot : U ∈ rootQ
    · have hQind : rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U = 1 :=
        Set.indicator_of_mem hQroot _
      have hQcind : rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U = 0 :=
        Set.indicator_of_notMem (by simpa using hQroot) _
      by_cases hE1 : U ∈ E1set
      · have hE1ind : E1set.indicator (fun _ => (1 : ℝ≥0∞)) U = 1 :=
          Set.indicator_of_mem hE1 _
        have hmajor_eq : major U = (2 : ℝ≥0∞) * A U + ENNReal.ofReal (n : ℝ) := by
          dsimp [major]
          rw [hQind, hQcind, hE1ind]
          simp
        rw [hmajor_eq]
        calc ((((Finset.range n).filter fun t =>
              walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞)
            ≤ ENNReal.ofReal (n : ℝ) := hocc_n
          _ ≤ (2 : ℝ≥0∞) * A U + ENNReal.ofReal (n : ℝ) := le_add_left le_rfl
      · have hE1ind : E1set.indicator (fun _ => (1 : ℝ≥0∞)) U = 0 :=
          Set.indicator_of_notMem hE1 _
        have hlt : rootLoopCount (simTBRW U) n < rootStopIndex U M := by
          by_contra hnot
          exact hE1 (Nat.le_of_not_gt hnot)
        have hdet := simTBRW_occupation_depth_lt_le hUvalid
          (k := rootStopIndex U M) (H := H) hlt
        have hcast : ((((Finset.range n).filter fun t =>
              walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) ≤
            (((2 * ∑ d ∈ Finset.range (H + 1),
              (simBP U (rootStopIndex U M) d).sum : ℕ)) : ℝ≥0∞) := by
          exact_mod_cast hdet
        have hrhs : (((2 * ∑ d ∈ Finset.range (H + 1),
              (simBP U (rootStopIndex U M) d).sum : ℕ)) : ℝ≥0∞) =
            (2 : ℝ≥0∞) * A U := by
          dsimp [A]
          push_cast
          ring
        have hmajor_eq : major U = (2 : ℝ≥0∞) * A U := by
          dsimp [major]
          rw [hQind, hQcind, hE1ind]
          simp
        rw [hmajor_eq]
        exact hcast.trans_eq hrhs
    · have hQind : rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U = 0 :=
        Set.indicator_of_notMem hQroot _
      have hQcind : rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U = 1 :=
        Set.indicator_of_mem (by simpa using hQroot) _
      have hmajor_ge : ENNReal.ofReal (n : ℝ) ≤ major U := by
        dsimp [major]
        rw [hQind, hQcind]
        have hbase : ENNReal.ofReal (n : ℝ) ≤
            (2 : ℝ≥0∞) * (A U * 0) + ENNReal.ofReal (n : ℝ) * 1 := by
          simp only [mul_zero, mul_one]
          exact le_add_left le_rfl
        exact le_add_right hbase
      exact le_trans hocc_n hmajor_ge
  have hint_major : ∫⁻ U, ((((Finset.range n).filter fun t =>
        walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) ∂μU
      ≤ ∫⁻ U, major U ∂μU := lintegral_mono_ae hpoint
  have hroot_map : μU.map (fun U : List ℕ → ℕ → UrnState × ℕ => U []) = μroot := by
    dsimp [μU, μroot]
    unfold urnArrayMeasure
    exact Measure.infinitePi_map_eval (fun _ : List ℕ => urnTrajectory ρ hρ ν) []
  have hrootQc_measure : μU {U : List ℕ → ℕ → UrnState × ℕ | U [] ∈ Qᶜ} = μroot Qᶜ := by
    rw [← hroot_map, Measure.map_apply (measurable_pi_apply ([] : List ℕ)) hQ_meas.compl]
    rfl
  have hA_ind_meas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U :=
    hA_meas.mul hrootQ_ind_meas
  let f1 : (List ℕ → ℕ → UrnState × ℕ) → ℝ≥0∞ := fun U =>
    (2 : ℝ≥0∞) * (A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U)
  let f2 : (List ℕ → ℕ → UrnState × ℕ) → ℝ≥0∞ := fun U =>
    ENNReal.ofReal (n : ℝ) * rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U
  let f3 : (List ℕ → ℕ → UrnState × ℕ) → ℝ≥0∞ := fun U =>
    ENNReal.ofReal (n : ℝ) * E1set.indicator (fun _ => (1 : ℝ≥0∞)) U
  have hf1_meas : Measurable f1 := measurable_const.mul (hA_meas.mul hrootQ_ind_meas)
  have hf2_meas : Measurable f2 := measurable_const.mul hrootQc_ind_meas
  have hf3_meas : Measurable f3 := measurable_const.mul hE1_ind_meas
  have hInt_major : ∫⁻ U, major U ∂μU =
      (2 : ℝ≥0∞) * ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU +
        ENNReal.ofReal (n : ℝ) * μroot Qᶜ +
        ENNReal.ofReal (n : ℝ) * μU E1set := by
    have hf1_int : ∫⁻ U, f1 U ∂μU =
        (2 : ℝ≥0∞) * ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU := by
      dsimp [f1]
      exact lintegral_const_mul (r := (2 : ℝ≥0∞))
        (f := fun U => A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U)
        hA_ind_meas
    have hf2_int : ∫⁻ U, f2 U ∂μU = ENNReal.ofReal (n : ℝ) * μroot Qᶜ := by
      dsimp [f2]
      calc ∫⁻ U, ENNReal.ofReal (n : ℝ) *
            rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU
          = ENNReal.ofReal (n : ℝ) *
              ∫⁻ U, rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU :=
              lintegral_const_mul (r := ENNReal.ofReal (n : ℝ))
                (f := fun U => rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U)
                hrootQc_ind_meas
        _ = ENNReal.ofReal (n : ℝ) * μU rootQᶜ := by
              congr 1
              exact lintegral_indicator_one hrootQc_meas
        _ = ENNReal.ofReal (n : ℝ) * μroot Qᶜ := by
              rw [show μU rootQᶜ = μroot Qᶜ from hrootQc_measure]
    have hf3_int : ∫⁻ U, f3 U ∂μU = ENNReal.ofReal (n : ℝ) * μU E1set := by
      dsimp [f3]
      calc ∫⁻ U, ENNReal.ofReal (n : ℝ) *
            E1set.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU
          = ENNReal.ofReal (n : ℝ) *
              ∫⁻ U, E1set.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU :=
              lintegral_const_mul (r := ENNReal.ofReal (n : ℝ))
                (f := fun U => E1set.indicator (fun _ => (1 : ℝ≥0∞)) U)
                hE1_ind_meas
        _ = ENNReal.ofReal (n : ℝ) * μU E1set := by
              congr 1
              exact lintegral_indicator_one hE1_meas
    have hmajor_eq : major = fun U => f1 U + f2 U + f3 U := rfl
    have h12 : ∫⁻ U, f1 U + f2 U ∂μU =
        ∫⁻ U, f1 U ∂μU + ∫⁻ U, f2 U ∂μU := by
      simpa only [Pi.add_apply] using lintegral_add_left hf1_meas f2
    have h123 : ∫⁻ U, f1 U + f2 U + f3 U ∂μU =
        ∫⁻ U, (f1 + f2) U + f3 U ∂μU := by
      exact lintegral_congr fun U => rfl
    rw [hmajor_eq]
    calc ∫⁻ U, f1 U + f2 U + f3 U ∂μU
        = ∫⁻ U, (f1 + f2) U + f3 U ∂μU := h123
      _ = ∫⁻ U, (f1 + f2) U ∂μU + ∫⁻ U, f3 U ∂μU := by
          simpa only [Pi.add_apply] using
            lintegral_add_left (hf1_meas.add hf2_meas) f3
      _ = (∫⁻ U, f1 U ∂μU + ∫⁻ U, f2 U ∂μU) + ∫⁻ U, f3 U ∂μU := by
          have h12' : ∫⁻ U, (f1 + f2) U ∂μU =
              ∫⁻ U, f1 U ∂μU + ∫⁻ U, f2 U ∂μU := by
            simpa only [Pi.add_apply] using lintegral_add_left hf1_meas f2
          rw [h12']
      _ = (2 : ℝ≥0∞) * ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU +
            ENNReal.ofReal (n : ℝ) * μroot Qᶜ +
            ENNReal.ofReal (n : ℝ) * μU E1set := by
          rw [hf1_int, hf2_int, hf3_int]
  let jp : ((ℕ → UrnState × ℕ) ×
      ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ)) →
        (List ℕ → ℕ → UrnState × ℕ) := fun p => joinRoot p.1 p.2
  have hjp_meas : Measurable jp := measurable_joinRoot
  have hjoin_prod : (μroot.prod μnr).map jp = μU := by
    have hsplit : μU.map splitRoot = μroot.prod μnr := by
      dsimp [μU, μroot, μnr]
      exact urnArrayMeasure_map_split_root (ρ := ρ) hρ ν
    calc (μroot.prod μnr).map jp
        = (μU.map splitRoot).map jp := by rw [hsplit]
      _ = μU.map (jp ∘ splitRoot) := by
          rw [Measure.map_map hjp_meas measurable_splitRoot]
      _ = μU := by
          have hcomp : jp ∘ splitRoot = id := by
            funext U
            dsimp [jp]
            exact joinRoot_splitRoot U
          rw [hcomp, Measure.map_id]
  have hprod_meas : Measurable fun p : (ℕ → UrnState × ℕ) ×
      ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) =>
      A (joinRoot p.1 p.2) * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot p.1 p.2) :=
    hA_ind_meas.comp hjp_meas
  have hI1_eq_prod :
      ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU =
        ∫⁻ p, A (joinRoot p.1 p.2) *
          rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot p.1 p.2)
          ∂(μroot.prod μnr) := by
    rw [← hjoin_prod]
    exact lintegral_map hA_ind_meas hjp_meas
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
  let weightA : ℝ := (((H + 1 : ℕ)) : ℝ) * C' * (1 + 1 / c1)
  have hweightA_nn : 0 ≤ weightA := by
    have hHnn : 0 ≤ (((H + 1 : ℕ)) : ℝ) := Nat.cast_nonneg _
    have hc1inv : 0 ≤ 1 / c1 := by positivity
    dsimp [weightA]
    positivity
  have hInner_ae : ∀ᵐ x ∂μroot,
      ∫⁻ V, A (joinRoot x V) * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot x V) ∂μnr
        ≤ ENNReal.ofReal weightA *
            (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) := by
    filter_upwards [urnTrajectory_ae_good hρ hν_summ hρν] with x hxgood
    by_cases hxQ : x ∈ Q
    · have hcomp : ∀ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
          A (joinRoot x V) * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot x V) =
            A (joinRoot x V) := by
        intro V
        have hroot : (joinRoot x V []) = x := by simp [joinRoot]
        have hmem : joinRoot x V ∈ rootQ := by
          show (joinRoot x V []) ∈ Q
          rw [hroot]
          exact hxQ
        rw [Set.indicator_of_mem hmem, mul_one]
      have hcongrA : ∀ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
          A (joinRoot x V) =
            (((∑ d ∈ Finset.range (H + 1),
              (simBP (joinRoot x V) (urnStopIndex x M) d).sum : ℕ)) : ℝ≥0∞) := by
        intro V
        dsimp [A, rootStopIndex, joinRoot]
      calc ∫⁻ V, A (joinRoot x V) *
            rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot x V) ∂μnr
          = ∫⁻ V, A (joinRoot x V) ∂μnr := by
              refine lintegral_congr fun V => hcomp V
        _ = ∫⁻ V, (((∑ d ∈ Finset.range (H + 1),
              (simBP (joinRoot x V) (urnStopIndex x M) d).sum : ℕ)) : ℝ≥0∞) ∂μnr := by
              refine lintegral_congr fun V => hcongrA V
        _ ≤ ENNReal.ofReal (weightA * colorA t x R2) :=
              lintegral_occupation_cond_le ρ hρ ν ht hCge1 hrow x hR0R2 hc1
                hxgood hxQ.1 hxQ.2
        _ = ENNReal.ofReal weightA *
              (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) := by
              have hgoodInd : goodInd R0 c1 R2 x = 1 := by
                unfold goodInd goodSet
                exact Set.indicator_of_mem (show goodColor x R0 c1 R2 from hxQ.1) _
              rw [hgoodInd, mul_one, ENNReal.ofReal_mul hweightA_nn]
    · have hcomp : ∀ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
          A (joinRoot x V) * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot x V) = 0 := by
        intro V
        have hroot : (joinRoot x V []) = x := by simp [joinRoot]
        have hnot : joinRoot x V ∉ rootQ := by
          intro hmem
          have hmem' : (joinRoot x V []) ∈ Q := hmem
          rw [hroot] at hmem'
          exact hxQ hmem'
        rw [Set.indicator_of_notMem hnot, mul_zero]
      have hzero :
          ∫⁻ V, A (joinRoot x V) *
            rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot x V) ∂μnr = 0 := by
        have hfun : (fun V => A (joinRoot x V) *
            rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot x V)) = fun _ => 0 := by
          funext V
          exact hcomp V
        rw [hfun]
        simp
      rw [hzero]
      exact bot_le
  have hI1_bound :
      ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU ≤
        ENNReal.ofReal (C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) *
          (Cmass * (R2 : ℝ))) := by
    calc ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU
        = ∫⁻ p, A (joinRoot p.1 p.2) *
            rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot p.1 p.2)
            ∂(μroot.prod μnr) := hI1_eq_prod
      _ = ∫⁻ x, ∫⁻ V, A (joinRoot x V) *
            rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot x V) ∂μnr ∂μroot :=
          lintegral_prod _ hprod_meas.aemeasurable
      _ ≤ ∫⁻ x, ENNReal.ofReal weightA *
            (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) ∂μroot :=
          lintegral_mono_ae hInner_ae
      _ = ENNReal.ofReal weightA *
            ∫⁻ x, ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x ∂μroot := by
          rw [lintegral_const_mul (r := ENNReal.ofReal weightA)
            (f := fun x => ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x)
            ((measurable_colorA_prod t R2).mul (measurable_goodInd R0 c1 R2))]
      _ ≤ ENNReal.ofReal weightA * ENNReal.ofReal (Cmass * (R2 : ℝ)) :=
          mul_le_mul' le_rfl hgoodMass_bound
      _ = ENNReal.ofReal (weightA * (Cmass * (R2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul hweightA_nn]
      _ = ENNReal.ofReal (C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) *
            (Cmass * (R2 : ℝ))) := by
          dsimp [weightA]
          congr 1
          ring
  have hfirst_bound :
      (2 : ℝ≥0∞) * ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU ≤
        ENNReal.ofReal
          (2 * C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) *
            (Cmass * (R2 : ℝ))) := by
    have hmul := mul_le_mul' (le_rfl : (2 : ℝ≥0∞) ≤ 2) hI1_bound
    calc (2 : ℝ≥0∞) * ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU
        ≤ (2 : ℝ≥0∞) * ENNReal.ofReal
            (C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) * (Cmass * (R2 : ℝ))) := hmul
      _ = ENNReal.ofReal
            (2 * C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) * (Cmass * (R2 : ℝ))) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring
  calc ∫⁻ U, ((((Finset.range n).filter fun t =>
        walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) ∂μU
      ≤ ∫⁻ U, major U ∂μU := hint_major
    _ = (2 : ℝ≥0∞) * ∫⁻ U, A U *
          rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU +
        ENNReal.ofReal (n : ℝ) * μroot Qᶜ +
        ENNReal.ofReal (n : ℝ) * μU E1set := hInt_major
    _ ≤ ENNReal.ofReal
          (2 * C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) * (Cmass * (R2 : ℝ))) +
        ENNReal.ofReal (n : ℝ) * μroot Qᶜ +
        ENNReal.ofReal (n : ℝ) * μU E1set := by
        exact add_le_add (add_le_add hfirst_bound le_rfl) le_rfl
set_option maxHeartbeats 3000000 in
theorem dyadic_upper_qual_measure_tendsto_zero
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (_hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t c1 δ : ℝ} (hαt : ρ / (1 + m) < t) (_ht1m : t < 1 + m)
    (htsq : t ^ 2 < ρ) (_htge1 : 1 ≤ t)
    (hc1pos : 0 < c1) (htc1 : t - 1 < c1) (hc1m : c1 < m)
    (hδ : 0 < δ) (hδlt : δ < 1 / 4) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧
      Real.log (1 + (t - 1) / ρ) * c0 ≤ Real.log 2 * δ / 8 ∧
      Tendsto (fun j : ℕ => (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | ¬ (goodColor x (Nat.floor (c0 * (j : ℝ)) + 1) c1
          (dyadicPow (1 / 2 + 3 * δ) j) ∧
          urnZeroTime x (urnStopIndex x (dyadicPow (1 / 2 + δ) j)) ≤
            (dyadicPow (1 / 2 + 3 * δ) j : WithTop ℕ))}) atTop (𝓝 0) := by
  classical
  let aM : ℝ := 1 / 2 + δ
  let aR : ℝ := 1 / 2 + 2 * δ
  let aR2 : ℝ := 1 / 2 + 3 * δ
  let aD : ℝ := 1 / 2 + 4 * δ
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

  have hc0_rate : Real.log qtail * c0 ≤ Real.log 2 * δ / 8 := by
    have h := hLc0_le_k
    dsimp [kexp, gap, aD, aR2] at h
    have hrhs : Real.log 2 * ((1 / 2 + 4 * δ) - (1 / 2 + 3 * δ)) / 8 =
        Real.log 2 * δ / 8 := by ring
    rw [hrhs] at h
    exact h
  refine ⟨c0, hc0pos, hc0_le1, hc0_rate, ?_⟩
  have hg_sum : Summable fun j : ℕ => g2 j + g3 j + g4 j + g5 j := by
    exact ((hg2_summ.add hg3_summ).add hg4_summ).add hg5_summ
  have hg_zero : Tendsto (fun j : ℕ => g2 j + g3 j + g4 j + g5 j) atTop (𝓝 0) :=
    hg_sum.tendsto_atTop_zero
  have hQc_zero : Tendsto (fun j : ℕ => (urnTrajectory ρ hρ ν).real
      {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
        urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun j => measureReal_nonneg) ?_ hg_zero
    filter_upwards [hQc_bound_ev] with j hj
    simpa [add_assoc] using hj
  simpa [M, R0, R2, aM, aR2] using hQc_zero


set_option maxHeartbeats 3000000 in

lemma sum_measureReal_walkerDepth_eq_lintegral
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (n H : ℕ) :
    (∑ t ∈ Finset.range n,
      (tbrwTrajectory ρ ν).real
        {x : ℕ → TBRWState | walkerDepth (x t) < H}) =
      (∫⁻ U : List ℕ → ℕ → UrnState × ℕ,
        ((((Finset.range n).filter fun t =>
          walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞)
        ∂(urnArrayMeasure ρ hρ ν)).toReal := by
  classical
  let μU := urnArrayMeasure ρ hρ ν
  let μT := tbrwTrajectory ρ ν
  have hEventT_meas : ∀ t : ℕ, MeasurableSet {x : ℕ → TBRWState |
      walkerDepth (x t) < H} := by
    intro t
    have hw : Measurable fun x : ℕ → TBRWState => walkerDepth (x t) :=
      (measurable_from_top (f := fun s : TBRWState => walkerDepth s)).comp
        (measurable_pi_apply t)
    exact measurableSet_lt hw measurable_const
  have hEventU_meas : ∀ t : ℕ, MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ |
      walkerDepth (simTBRW U t) < H} := by
    intro t
    have hw : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
        walkerDepth (simTBRW U t) :=
      (measurable_from_top (f := fun s : TBRWState => walkerDepth s)).comp
        ((measurable_pi_apply t).comp measurable_simTBRW)
    exact measurableSet_lt hw measurable_const
  have hcard_eq : ∀ U : List ℕ → ℕ → UrnState × ℕ,
      ((((Finset.range n).filter fun t =>
          walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) =
        ∑ t ∈ Finset.range n,
          ({U' : List ℕ → ℕ → UrnState × ℕ |
            walkerDepth (simTBRW U' t) < H}.indicator
              (fun _ => (1 : ℝ≥0∞)) U) := by
    intro U
    classical
    let p : ℕ → Prop := fun t => walkerDepth (simTBRW U t) < H
    calc ((((Finset.range n).filter p).card : ℕ) : ℝ≥0∞)
        = ∑ t ∈ (Finset.range n).filter p, (1 : ℝ≥0∞) := by simp
      _ = ∑ t ∈ Finset.range n, if p t then (1 : ℝ≥0∞) else 0 := by
          rw [Finset.sum_filter]
      _ = ∑ t ∈ Finset.range n,
            ({U' : List ℕ → ℕ → UrnState × ℕ |
              walkerDepth (simTBRW U' t) < H}.indicator
                (fun _ => (1 : ℝ≥0∞)) U) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hpt : p t
          · have hmem : U ∈ {U' : List ℕ → ℕ → UrnState × ℕ |
                walkerDepth (simTBRW U' t) < H} := hpt
            simp [hpt, hmem]
          · have hnot : U ∉ {U' : List ℕ → ℕ → UrnState × ℕ |
                walkerDepth (simTBRW U' t) < H} := hpt
            simp [hpt, hnot]
  have hterm_eq : ∀ t : ℕ, μU {U : List ℕ → ℕ → UrnState × ℕ |
        walkerDepth (simTBRW U t) < H} =
      ENNReal.ofReal (μT.real {x : ℕ → TBRWState | walkerDepth (x t) < H}) := by
    intro t
    have hmeas_eq : μU {U : List ℕ → ℕ → UrnState × ℕ |
        walkerDepth (simTBRW U t) < H} =
        μT {x : ℕ → TBRWState | walkerDepth (x t) < H} := by
      dsimp [μU, μT]
      rw [← simTBRW_law ρ hρ ν]
      exact (Measure.map_apply measurable_simTBRW (hEventT_meas t)).symm
    rw [hmeas_eq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hInt_eq :
      ∫⁻ U, ((((Finset.range n).filter fun t =>
          walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) ∂μU =
        ∑ t ∈ Finset.range n,
          ENNReal.ofReal (μT.real {x : ℕ → TBRWState |
            walkerDepth (x t) < H}) := by
    calc ∫⁻ U, ((((Finset.range n).filter fun t =>
            walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) ∂μU
        = ∫⁻ U, ∑ t ∈ Finset.range n,
            ({U' : List ℕ → ℕ → UrnState × ℕ |
              walkerDepth (simTBRW U' t) < H}.indicator
                (fun _ => (1 : ℝ≥0∞)) U) ∂μU := by
            refine lintegral_congr fun U => hcard_eq U
      _ = ∑ t ∈ Finset.range n,
            ∫⁻ U, ({U' : List ℕ → ℕ → UrnState × ℕ |
              walkerDepth (simTBRW U' t) < H}.indicator
                (fun _ => (1 : ℝ≥0∞)) U) ∂μU := by
            exact lintegral_finsetSum (Finset.range n) (fun t _ =>
              measurable_const.indicator (hEventU_meas t))
      _ = ∑ t ∈ Finset.range n,
            μU {U : List ℕ → ℕ → UrnState × ℕ |
              walkerDepth (simTBRW U t) < H} := by
            refine Finset.sum_congr rfl fun t _ => ?_
            exact lintegral_indicator_one (hEventU_meas t)
      _ = ∑ t ∈ Finset.range n,
            ENNReal.ofReal (μT.real {x : ℕ → TBRWState |
              walkerDepth (x t) < H}) := by
            refine Finset.sum_congr rfl fun t _ => hterm_eq t
  have hto := congrArg ENNReal.toReal hInt_eq
  rw [ENNReal.toReal_sum (fun t _ => ENNReal.ofReal_ne_top)] at hto
  have hto' : (∫⁻ U : List ℕ → ℕ → UrnState × ℕ,
        ((((Finset.range n).filter fun t =>
          walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞)
        ∂(urnArrayMeasure ρ hρ ν)).toReal =
      ∑ t ∈ Finset.range n,
        μT.real {x : ℕ → TBRWState | walkerDepth (x t) < H} := by
    rw [hto]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact ENNReal.toReal_ofReal measureReal_nonneg
  exact hto'.symm


end EJP.P25_EJP1460
