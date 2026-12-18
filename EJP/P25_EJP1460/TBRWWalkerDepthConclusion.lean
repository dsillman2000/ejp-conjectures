module

public import EJP.P25_EJP1460.TBRWWalkerDepthFinal

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

lemma measurableSet_depthLogRatio_lt (n : ℕ) (a : ℝ) :
    MeasurableSet {x : ℕ → TBRWState | depthLogRatio (x n) n < a} := by
  have hd : Measurable fun x : ℕ → TBRWState => depthLogRatio (x n) n :=
    (measurable_from_top (f := fun s : TBRWState => depthLogRatio s n)).comp
      (measurable_pi_apply n)
  exact measurableSet_lt hd measurable_const

lemma measurableSet_exists_urnPosCount_ge (M : ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ | ∃ k : ℕ, M ≤ urnPosCount x k} := by
  have hset : {x : ℕ → UrnState × ℕ | ∃ k : ℕ, M ≤ urnPosCount x k} =
      ⋃ k : ℕ, {x : ℕ → UrnState × ℕ | M ≤ urnPosCount x k} := by
    ext x; simp
  rw [hset]
  exact MeasurableSet.iUnion fun k =>
    (measurable_urnPosCount k)
      (MeasurableSet.of_discrete (s := {n : ℕ | M ≤ n}))

lemma measurableSet_urnSeenSide_all (b : Bool) (m_min R2 : ℕ) (cside : ℝ) :
    MeasurableSet {x : ℕ → UrnState × ℕ |
      ∀ m ∈ Finset.Icc m_min R2,
        cside * (m : ℝ) ≤ ((urnSeenSide b x m).card : ℝ)} := by
  classical
  have hnat : Measurable fun n : ℕ => (n : ℝ) :=
    (continuous_of_discreteTopology : Continuous fun n : ℕ => (n : ℝ)).measurable
  have hset : {x : ℕ → UrnState × ℕ |
      ∀ m ∈ Finset.Icc m_min R2,
        cside * (m : ℝ) ≤ ((urnSeenSide b x m).card : ℝ)} =
      ⋂ m ∈ Finset.Icc m_min R2,
        {x : ℕ → UrnState × ℕ |
          cside * (m : ℝ) ≤ ((urnSeenSide b x m).card : ℝ)} := by
    ext x; simp
  rw [hset]
  exact Finset.measurableSet_biInter _ fun m _ =>
    measurableSet_le measurable_const (hnat.comp (measurable_urnSeenSide_card b m))

set_option maxHeartbeats 4000000 in
theorem tbrwTrajectory_tendsto_measureReal_depthLogRatio_lower
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {ε : ℝ} (hε : 0 < ε) (hεlt : ε < 1 / 4) :
    Tendsto (fun n : ℕ =>
      (tbrwTrajectory ρ ν).real
        {x : ℕ → TBRWState | depthLogRatio (x n) n < 1 / 2 - ε})
      atTop (𝓝 0) := by
  classical
  let δ : ℝ := ε / 16
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδlt32 : δ < 1 / 32 := by dsimp [δ]; linarith
  have hδlt4 : δ < 1 / 4 := by linarith
  obtain ⟨t, c1, hαt, ht1m, htsq, htge1, hc1pos, htc1, hc1m⟩ :=
    exists_critical_height_parameters hm hcrit
  have htsum_eq : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) = m := by
    simpa [mul_comm] using tsum_pmf_mul_natCast_eq ν hmean
  have hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal := by
    rw [htsum_eq]; exact hm
  have hcrit' : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) := by
    rw [htsum_eq]; exact hcrit
  have hαt' : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t := by
    rw [htsum_eq]; exact hαt
  have hα_gt1 : 1 < ρ / (1 + m) := by
    rw [hcrit, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + m)]
    linarith
  have ht1 : 1 < t := lt_trans hα_gt1 hαt
  obtain ⟨C, hCpos, hCge1, hrowW⟩ :=
    critical_tsum_mul_urnMatrixPow_le_geom (ρ := ρ) (t := t) hρ hν_summ hm_pos hcrit'
      ht1 htsq hαt'
  obtain ⟨C0, hC0pos, hC0ge1, hrowU⟩ :=
    critical_tsum_urnMatrixPow_le_geom (ρ := ρ) (t := t) hρ hν_summ hm_pos hcrit'
      ht1 htsq hαt'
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
    have ha_ge : 0 ≤ a - a0 := by dsimp [a]; linarith [le_max_right (0 : ℝ) a0]
    nlinarith [hzero', hdiff, ha_ge, hm]
  have htρ : t < ρ := by nlinarith [ht1, htsq]
  have htpos : 0 < t := by linarith
  have hratio_pos : 0 < Real.log (ρ / t) := by
    apply Real.log_pos
    rw [lt_div_iff₀ htpos]
    linarith
  let cA : ℝ := 2 / Real.log (ρ / t)
  have hcApos : 0 < cA := by dsimp [cA]; positivity
  have hclog : 1 < cA * Real.log (ρ / t) := by
    have heq : cA * Real.log (ρ / t) = 2 := by
      dsimp [cA]; field_simp [hratio_pos.ne']
    linarith
  obtain ⟨c0R, hc0Rpos, hc0Rle1, hc0Rrate, hQc_zero⟩ :=
    dyadic_upper_qual_measure_tendsto_zero ρ hρ ν hν0 hmean hsecond hmean_top hsecond_top
      hm hcrit hν_summ hρν hαt ht1m htsq htge1 hc1pos htc1 hc1m hδ hδlt4
  let cside : ℝ := min 1 (min (c1 / 32) (Real.log (16 / 15) / (8 * Real.log 2)))
  have hcside0 : 0 < cside := by
    dsimp [cside]
    have hlogpos : 0 < Real.log (16 / 15) := Real.log_pos (by norm_num)
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hcside_le1 : cside ≤ 1 := min_le_left _ _
  have hcside_c1 : cside ≤ c1 / 32 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hcside_log : cside ≤ Real.log (16 / 15) / (8 * Real.log 2) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  let Y0 : ℕ := Nat.ceil (2 / cside)
  have hY0_base : 2 ≤ cside * (Y0 : ℝ) := by
    have hle := Nat.le_ceil (2 / cside)
    have hmul := mul_le_mul_of_nonneg_left hle hcside0.le
    have hcancel : cside * (2 / cside) = 2 := by field_simp [hcside0.ne']
    rwa [hcancel] at hmul
  have hY0 : 2 ≤ cside * ((Y0 : ℝ) + 1) := by nlinarith [hY0_base, hcside0]
  have hY0ge1 : 1 ≤ Y0 := by
    have h2 : (2 : ℝ) ≤ (Y0 : ℝ) := by
      have hle := Nat.le_ceil (2 / cside)
      have hratio : (2 : ℝ) ≤ 2 / cside := by
        rw [le_div_iff₀ hcside0]
        nlinarith [hcside_le1]
      linarith
    have h1 : (1 : ℝ) ≤ (Y0 : ℝ) := by linarith
    exact_mod_cast h1
  obtain ⟨Cint, M0, hCintpos, hM0ge1, hFourier⟩ :=
    bpTotalSum_product_charFun_integral_bound (ν := ν) hm hcrit hρ ht1m htge1 htsq
      rfl rfl hmean hsecond hmean_top hsecond_top hconst ha hC0pos.le hcApos hclog
      hrowU hfin hν_summ hρν hm_pos hcrit' ht1 hαt' hν0 Y0 hY0ge1
  let Mlow : ℕ → ℕ := fun j => dyadicPow (1 / 2 - 2 * δ) j
  let Dlow : ℕ → ℕ := fun j => dyadicPow (1 / 2 - δ / 2) j
  let Mhi : ℕ → ℕ := fun j => dyadicPow (1 / 2 + δ) (j + 1)
  let R2hi : ℕ → ℕ := fun j => dyadicPow (1 / 2 + 3 * δ) (j + 1)
  let Hseq : ℕ → ℕ := fun j => 4 * dyadicPow (1 / 2 - 16 * δ) j
  let R0 : ℕ → ℕ := fun j => Nat.floor (c0R * ((j + 1 : ℕ) : ℝ)) + 1
  let qtail : ℝ := 1 + (t - 1) / ρ
  let η : ℝ := (t - 1) / c1
  let Cmass : ℕ → ℝ := fun j =>
    max (2 * m / (1 - η)) (max 1 (m * qtail ^ (R0 j)))
  let Mcard : ℕ → ℕ := fun j => Nat.floor (cside / 2 * (Mlow j : ℝ))
  let Bseq : ℕ → ℝ := fun j =>
    Cint * (Real.log (Mcard j : ℝ)) ^ 26 / (Mcard j : ℝ) ^ 2
  let MainAlg : ℕ → ℝ := fun j =>
    1 + 2 * C * (1 + 1 / c1) * (((Hseq j + 1 : ℕ)) : ℝ) *
      (Cmass j * (R2hi j : ℝ))
  let MainBound : ℕ → ℝ := fun j => 2 * (Bseq j * MainAlg j)
  let SeenBound : ℕ → ℝ := fun j =>
    ∑ l ∈ Finset.range (R2hi j + 1),
      if Mlow j ≤ 2 * 2 ^ l then
        (2 : ℝ) ^ (Nat.ceil (2 * cside * ((2 ^ l : ℕ) : ℝ)) - 1) *
          (15 / 16 : ℝ) ^ ((2 ^ l : ℕ) - (2 ^ l : ℕ) / 2)
      else 0
  let QcBound : ℕ → ℝ := fun j =>
    (urnTrajectory ρ hρ ν).real
      {x : ℕ → UrnState × ℕ |
        ¬ depthStep3BGood (R0 j) c1 (R2hi j) (Mhi j) x}
  let FewBound : ℕ → ℝ := fun j =>
    (urnArrayMeasure ρ hρ ν).real {U : List ℕ → ℕ → UrnState × ℕ |
      simBP U (rootStopIndex U (Mlow j)) (Dlow j) ≠ []} +
    (urnArrayMeasure ρ hρ ν).real {U : List ℕ → ℕ → UrnState × ℕ |
      (2 ^ j : ℕ) < rootStopIndex U (Mlow j) +
        2 * ∑ d ∈ Finset.range (Dlow j),
          (simBP U (rootStopIndex U (Mlow j)) d).sum}
  let UpperBound : ℕ → ℝ := fun j =>
    (urnArrayMeasure ρ hρ ν).real {U : List ℕ → ℕ → UrnState × ℕ |
      rootStopIndex U (Mhi j) ≤ rootLoopCount (simTBRW U) (2 ^ (j + 1))}
  let BlockBound : ℕ → ℝ := fun j =>
    MainBound j + QcBound j + SeenBound j + SeenBound j + FewBound j + UpperBound j
  have hηlt : η < 1 := by dsimp [η]; exact (div_lt_one hc1pos).mpr htc1
  have hqtail_gt1 : 1 < qtail := by
    dsimp [qtail]
    have : 0 < (t - 1) / ρ := div_pos (by linarith) hρ
    linarith
  have hmain_tend : Tendsto (fun j : ℕ => Bseq j * MainAlg j) atTop (𝓝 0) := by
    have h := main_term_tendsto_zero (δ := δ) hδ hδlt32 (cside := cside)
      (c0R := c0R) (c1 := c1) (C := C) (Cint := Cint) (m := m) (η := η)
      (qtail := qtail) hcside0 hcside_le1 hc0Rpos hc1pos hCpos hCintpos hm
      (by linarith [hηlt]) hqtail_gt1 (by simpa [qtail] using hc0Rrate)
    simpa [Bseq, MainAlg, Cmass, R0, qtail, η, Hseq, R2hi, Mlow, Mcard] using h
  have hQc_tend : Tendsto QcBound atTop (𝓝 0) := by
    have h := hQc_zero.comp (tendsto_add_atTop_nat 1)
    simpa [QcBound, R0, R2hi, Mhi, depthStep3BGood, Function.comp_def] using h
  have hUpper_sum := dyadic_rootLoopCount_tail_summable ρ hρ ν hν0 hmean hsecond
    hmean_top hsecond_top hm hcrit hν_summ hρν hαt ht1m htsq htge1 hδ
  have hUpper_tend : Tendsto UpperBound atTop (𝓝 0) := by
    have h := hUpper_sum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
    simpa [UpperBound, Mhi, Function.comp_def] using h
  have hFew_tend : Tendsto FewBound atTop (𝓝 0) := by
    have ha := dyadic_F1a_summable ρ hρ ν hν0 hmean hsecond hmean_top
      hsecond_top hm hcrit hν_summ hρν hαt ht1m htsq htge1 hc1pos htc1 hc1m
      hδ hδlt4
    have hb := dyadic_F1b_summable ρ hρ ν hν0 hmean hsecond hmean_top
      hsecond_top hm hcrit hν_summ hρν hαt ht1m htsq htge1 hc1pos htc1 hc1m
      hδ hδlt4
    have h2 := ha.tendsto_atTop_zero.add hb.tendsto_atTop_zero
    simpa [FewBound, Mlow, Dlow] using h2
  have hSeen_tend : Tendsto SeenBound atTop (𝓝 0) := by
    have h := tendsto_sideSeen_sum_zero (a := 1 / 2 - 2 * δ)
      (b := 1 / 2 + 3 * δ) (cs := cside)
      (by linarith) (by linarith) (by linarith [hδlt32])
      hcside0 hcside_log
    simpa [SeenBound, Mlow, R2hi] using h
  have hMain_tend : Tendsto MainBound atTop (𝓝 0) := by
    have h := hmain_tend.const_mul 2
    simpa [MainBound] using h
  have hBlock_tend : Tendsto BlockBound atTop (𝓝 0) := by
    have h := ((((hMain_tend.add hQc_tend).add hSeen_tend).add
      hSeen_tend).add hFew_tend).add hUpper_tend
    simpa [BlockBound] using h
  let Cbig : ℝ := max (max (64 / c1) ((64 + 4 * ρ) / c1))
    (max (8 * M0 / cside) (max 3 (4 * (2 * c0R + 1))))
  have hCbig_pos : 0 < Cbig := by
    dsimp [Cbig]
    have h1 : (0 : ℝ) < max (64 / c1) ((64 + 4 * ρ) / c1) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 64 / c1) (le_max_left _ _)
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  have hgrowth : ∀ᶠ j : ℕ in atTop, Cbig * (j : ℝ) ≤ (Mlow j : ℝ) := by
    simpa [Mlow] using dyadicPow_growth_eventually (a := 1 / 2 - 2 * δ)
      (C := Cbig) (by linarith) hCbig_pos
  have hR2_ge_Mlow : ∀ᶠ j : ℕ in atTop, Mlow j ≤ R2hi j := by
    have h := eventually_dyadicPow_ge_mul_dyadicPow (a := 1 / 2 - 2 * δ)
      (b := 1 / 2 + 3 * δ) (C := 1) (by linarith) (by linarith)
    filter_upwards [h] with j hj
    have h1 : dyadicPow (1 / 2 - 2 * δ) j ≤ dyadicPow (1 / 2 + 3 * δ) j := by
      simpa using hj
    exact le_trans h1 (dyadicPow_succ_le (by linarith) j)
  have hbase_ev : ∀ᶠ j : ℕ in atTop,
      1 ≤ j ∧ Mlow j ≤ R2hi j ∧ 2 < Mlow j ∧
      (R0 j : ℝ) ≤ (Mlow j : ℝ) / 4 ∧
      (32 / c1 : ℝ) ≤ (Mlow j : ℝ) ∧
      (4 * ρ / c1 : ℝ) ≤ (Mlow j : ℝ) ∧
      M0 ≤ Mcard j := by
    filter_upwards [hgrowth, hR2_ge_Mlow, eventually_ge_atTop (1 : ℕ)] with j hgj hRle hj1
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hCbig_ge : Cbig ≤ (Mlow j : ℝ) := by
      have h1 : Cbig * 1 ≤ Cbig * (j : ℝ) :=
        mul_le_mul_of_nonneg_left hj1R hCbig_pos.le
      linarith
    have hCbig_le1 : 64 / c1 ≤ Cbig := by
      dsimp [Cbig]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hCbig_le2 : (64 + 4 * ρ) / c1 ≤ Cbig := by
      dsimp [Cbig]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    have hCbig_le3 : 8 * M0 / cside ≤ Cbig := by
      dsimp [Cbig]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hCbig_le4 : 3 ≤ Cbig := by
      dsimp [Cbig]
      exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    have hCbig_le5 : 4 * (2 * c0R + 1) ≤ Cbig := by
      dsimp [Cbig]
      exact le_trans (le_trans (le_max_right 3 (4 * (2 * c0R + 1)))
        (le_max_right (8 * M0 / cside) _))
        (le_max_right (max (64 / c1) ((64 + 4 * ρ) / c1)) _)
    have hR0_bound : (R0 j : ℝ) ≤ c0R * (j : ℝ) + (c0R + 1) := by
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      have hfloor : (Nat.floor (c0R * ((j : ℝ) + 1)) : ℝ) ≤
          c0R * ((j : ℝ) + 1) :=
        Nat.floor_le (mul_nonneg hc0Rpos.le (by positivity))
      have hfloor'' : (Nat.floor (c0R * ((j : ℝ) + 1)) : ℝ) ≤
          c0R * (j : ℝ) + c0R := by
        calc _ ≤ c0R * ((j : ℝ) + 1) := hfloor
          _ = c0R * (j : ℝ) + c0R := by rw [mul_add, mul_one]
      have hgoalcast : (R0 j : ℝ) =
          (Nat.floor (c0R * ((j : ℝ) + 1)) : ℝ) + 1 := by
        dsimp [R0]
        rw [hcast]
        push_cast
        rfl
      rw [hgoalcast]
      linarith [hfloor'']
    have hR0comp : (R0 j : ℝ) ≤ (2 * c0R + 1) * (j : ℝ) := by
      have hc0_le : c0R ≤ c0R * (j : ℝ) := by nlinarith [hc0Rpos, hj1R]
      nlinarith [hR0_bound, hc0_le, hj1R]
    have hR0small : (R0 j : ℝ) ≤ (Mlow j : ℝ) / 4 := by
      have hmul : 4 * (2 * c0R + 1) * (j : ℝ) ≤ Cbig * (j : ℝ) :=
        mul_le_mul_of_nonneg_right hCbig_le5 (Nat.cast_nonneg j)
      have h4R0 : 4 * (R0 j : ℝ) ≤ 4 * (2 * c0R + 1) * (j : ℝ) := by linarith
      linarith
    have hgt2 : 2 < Mlow j := by
      have h3 : (3 : ℝ) ≤ (Mlow j : ℝ) := le_trans hCbig_le4 hCbig_ge
      exact_mod_cast (by linarith : (2 : ℝ) < (Mlow j : ℝ))
    have hmin_c1 : (32 / c1 : ℝ) ≤ (Mlow j : ℝ) := by
      have h : (64 / c1 : ℝ) ≤ (Mlow j : ℝ) := le_trans hCbig_le1 hCbig_ge
      have h32 : (32 / c1 : ℝ) ≤ 64 / c1 :=
        div_le_div_of_nonneg_right (by norm_num) hc1pos.le
      linarith
    have hmin_rho : (4 * ρ / c1 : ℝ) ≤ (Mlow j : ℝ) := by
      have h : (64 + 4 * ρ) / c1 ≤ (Mlow j : ℝ) := le_trans hCbig_le2 hCbig_ge
      have hsplit : (64 + 4 * ρ) / c1 = 64 / c1 + 4 * ρ / c1 := by ring
      have h64nn : (0 : ℝ) ≤ 64 / c1 := by positivity
      linarith
    have hMcard_ge : M0 ≤ Mcard j := by
      have hlowbig : 8 * M0 / cside ≤ (Mlow j : ℝ) := le_trans hCbig_le3 hCbig_ge
      have hx_ge : 4 * (M0 : ℝ) ≤ cside / 2 * (Mlow j : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlowbig (by positivity : (0 : ℝ) ≤ cside / 2)
        have hcancel : cside / 2 * (8 * M0 / cside) = 4 * M0 := by
          field_simp [hcside0.ne']; ring
        rwa [hcancel] at hmul
      have hfloor_ge : cside / 2 * (Mlow j : ℝ) - 1 < (Nat.floor (cside / 2 * (Mlow j : ℝ)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hM0R : (1 : ℝ) ≤ M0 := by exact_mod_cast hM0ge1
      have hcast : (Nat.floor (cside / 2 * (Mlow j : ℝ)) : ℝ) = (Mcard j : ℝ) := rfl
      have : (M0 : ℝ) ≤ (Mcard j : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨hj1, hRle, hgt2, hR0small, hmin_c1, hmin_rho, hMcard_ge⟩
  let μU := urnArrayMeasure ρ hρ ν
  let μroot := urnTrajectory ρ hρ ν
  let μT := tbrwTrajectory ρ ν
  have hbase : ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, 2 ^ j ≤ n → n < 2 ^ (j + 1) →
      μT.real {x : ℕ → TBRWState | depthLogRatio (x n) n < 1 / 2 - ε} ≤
        BlockBound j := by
    filter_upwards [hbase_ev] with j hbj n hn_lo hn_hi
    rcases hbj with ⟨hj1, hMleR2, hgt2, hR0small, hmin_c1, hmin_rho, hMcard_ge⟩
    let Hj := Hseq j
    let Mlj := Mlow j
    let R2j := R2hi j
    let Mhj := Mhi j
    let R0j := R0 j
    let Extra := depthStep3BGood R0j c1 R2j Mhj
    let E : Set (List ℕ → ℕ → UrnState × ℕ) :=
      simTBRW ⁻¹' {x : ℕ → TBRWState | depthLogRatio (x n) n < 1 / 2 - ε}
    let Evalid : Set (List ℕ → ℕ → UrnState × ℕ) := {U | ¬ ValidUrnArray U}
    let Eurn : Set (List ℕ → ℕ → UrnState × ℕ) := {U | ¬ UrnGood (U [])}
    let Eunb : Set (List ℕ → ℕ → UrnState × ℕ) :=
      {U | ¬ ∃ k : ℕ, Mlj ≤ urnPosCount (U []) k}
    let Eqc : Set (List ℕ → ℕ → UrnState × ℕ) := {U | ¬ Extra (U [])}
    let Eseen : Bool → Set (List ℕ → ℕ → UrnState × ℕ) := fun b =>
      {U | goodColor (U []) R0j c1 R2j ∧
        ¬ ∀ m ∈ Finset.Icc Mlj R2j,
          cside * (m : ℝ) ≤ ((urnSeenSide b (U []) m).card : ℝ)}
    let Efew : Set (List ℕ → ℕ → UrnState × ℕ) :=
      {U | rootLoopCount (simTBRW U) n < rootStopIndex U Mlj}
    let Eupper : Set (List ℕ → ℕ → UrnState × ℕ) :=
      {U | rootStopIndex U Mhj ≤ rootLoopCount (simTBRW U) n}
    let Eside : Bool → Set (List ℕ → ℕ → UrnState × ℕ) := fun b =>
      ⋃ t ∈ Finset.range (n + 1),
        ⋃ m ∈ Finset.Icc Mlj R2j,
          depthSideEvent b n (depthStopKFun Mhj) Hj Mlj R2j cside Extra t m
    let U8 := Eside true ∪ Eside false
    let U7 := Eupper ∪ U8
    let U6 := Efew ∪ U7
    let U5 := Eseen false ∪ U6
    let U4 := Eseen true ∪ U5
    let U3 := Eqc ∪ U4
    let U2 := Eunb ∪ U3
    let U1 := Eurn ∪ U2
    let All := Evalid ∪ U1
    have hsub : E ⊆ All := by
      intro U hU
      have hlog : depthLogRatio (simTBRW U n) n < 1 / 2 - ε := by
        simpa [E] using hU
      have hn_gt1 : 1 < n := by
        have h2le : 2 ≤ 2 ^ j := by
          simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hj1
        omega
      have hwd_lt_real : (walkerDepth (simTBRW U n) : ℝ) <
          (n : ℝ) ^ (1 / 2 - ε) :=
        walkerDepth_lt_of_depthLogRatio_lt hn_gt1 hlog
      have hδeq : (1 / 2 - 16 * δ : ℝ) = 1 / 2 - ε := by dsimp [δ]; ring
      have hpow_lt : (n : ℝ) ^ (1 / 2 - ε) < (Hj : ℝ) := by
        have ha0 : 0 < (1 / 2 - ε : ℝ) := by linarith
        have ha1 : (1 / 2 - ε : ℝ) < 1 := by linarith
        have h := rpow_lt_four_dyadicPow ha0 ha1 (j := j) (n := n) hn_hi
        have hHj_eq : Hj = 4 * dyadicPow (1 / 2 - ε) j := by
          dsimp [Hj, Hseq]
          rw [hδeq]
        have hHj_cast : (Hj : ℝ) = ((4 * dyadicPow (1 / 2 - ε) j : ℕ) : ℝ) := by
          rw [hHj_eq]
        rw [hHj_cast]
        exact h
      have hwd_lt : walkerDepth (simTBRW U n) < Hj := by
        have hreal : (walkerDepth (simTBRW U n) : ℝ) < (Hj : ℝ) :=
          hwd_lt_real.trans hpow_lt
        exact_mod_cast hreal
      by_cases hValid : ValidUrnArray U
      · by_cases hUrn : UrnGood (U [])
        · by_cases hUnb : ∃ k : ℕ, Mlj ≤ urnPosCount (U []) k
          · by_cases hQc : Extra (U [])
            · by_cases hSeenT : ∀ m ∈ Finset.Icc Mlj R2j,
                  cside * (m : ℝ) ≤ ((urnSeenSide true (U []) m).card : ℝ)
              · by_cases hSeenF : ∀ m ∈ Finset.Icc Mlj R2j,
                    cside * (m : ℝ) ≤ ((urnSeenSide false (U []) m).card : ℝ)
                · by_cases hFew : rootLoopCount (simTBRW U) n < rootStopIndex U Mlj
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inl hFew))))))
                  · by_cases hUpper : rootStopIndex U Mhj ≤ rootLoopCount (simTBRW U) n
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inl hUpper)))))))
                    · have hseen : ∀ b : Bool, ∀ m ∈ Finset.Icc Mlj R2j,
                          cside * (m : ℝ) ≤ ((urnSeenSide b (U []) m).card : ℝ) := by
                        intro b
                        cases b <;> assumption
                      have hside := mem_sideEvents_of_good (U := U) hValid
                        (by omega : 0 < Mlj) hUnb hwd_lt hFew hUpper hUrn hQc hseen
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr hside)))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inl ⟨hQc.1, hSeenF⟩)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨hQc.1, hSeenT⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hQc)))
          · exact Or.inr (Or.inr (Or.inl hUnb))
        · exact Or.inr (Or.inl hUrn)
      · exact Or.inl hValid
    let Surn : Set (ℕ → UrnState × ℕ) := {x | ¬ UrnGood x}
    have hSurn_meas : MeasurableSet Surn := measurableSet_urnGood.compl
    have hEurn_eq : μU.real Eurn = μroot.real Surn := by
      have h := measureReal_root_preimage ρ hρ ν (S := Surn) hSurn_meas
      simpa [Eurn, Surn, μU, μroot] using h
    have hEurn_zero : μU.real Eurn = 0 := by
      rw [hEurn_eq]
      have hae := urnTrajectory_ae_good (ρ := ρ) hρ (ν := ν) hν_summ hρν
      rw [ae_iff] at hae
      have h0 : μroot Surn = 0 := by simpa [Surn, μroot] using hae
      rw [measureReal_def, h0]
      simp
    have hEvalid_zero : μU.real Evalid = 0 := by
      have h0 : μU Evalid = 0 := by
        have hae := ae_validUrnArray (ρ := ρ) hρ (ν := ν) hν_summ hρν
        rw [ae_iff] at hae
        simpa [Evalid, μU] using hae
      rw [measureReal_def, h0]
      simp
    let Sunb : Set (ℕ → UrnState × ℕ) :=
      {x | ¬ ∃ k : ℕ, Mlj ≤ urnPosCount x k}
    have hSunb_meas : MeasurableSet Sunb := by
      have hmeas : MeasurableSet {x : ℕ → UrnState × ℕ |
          ∃ k : ℕ, Mlj ≤ urnPosCount x k} := by
        simpa [Mlj] using measurableSet_exists_urnPosCount_ge Mlj
      have hset : ({x : ℕ → UrnState × ℕ |
          ∃ k : ℕ, Mlj ≤ urnPosCount x k} : Set _)ᶜ = Sunb := by
        ext x; simp [Sunb]
      rw [← hset]
      exact hmeas.compl
    have hEunb_eq : μU.real Eunb = μroot.real Sunb := by
      have h := measureReal_root_preimage ρ hρ ν (S := Sunb) hSunb_meas
      simpa [Eunb, Sunb, μU, μroot] using h
    have hEunb_zero : μU.real Eunb = 0 := by
      rw [hEunb_eq]
      have hae : ∀ᵐ x ∂μroot, ∃ k : ℕ, Mlj ≤ urnPosCount x k := by
        have h := urnTrajectory_ae_urnPosCount_unbounded (ρ := ρ) hρ
          (ν := ν) hν0 hν_summ hρν
        filter_upwards [h] with x hx
        exact hx Mlj
      rw [ae_iff] at hae
      have h0 : μroot Sunb = 0 := by simpa [Sunb, μroot] using hae
      rw [measureReal_def, h0]
      simp
    let Sqc : Set (ℕ → UrnState × ℕ) := {x | ¬ depthStep3BGood R0j c1 R2j Mhj x}
    have hSqc_meas : MeasurableSet Sqc :=
      (measurableSet_depthStep3BGood R0j c1 R2j Mhj).compl
    have hEqc_eq : μU.real Eqc = QcBound j := by
      have h := measureReal_root_preimage ρ hρ ν (S := Sqc) hSqc_meas
      simpa [Eqc, Sqc, Extra, QcBound, R0j, R2j, Mhj, μU, μroot] using h
    let Sseen : Bool → Set (ℕ → UrnState × ℕ) := fun b =>
      {x | goodColor x R0j c1 R2j ∧
        ¬ ∀ m ∈ Finset.Icc Mlj R2j,
          cside * (m : ℝ) ≤ ((urnSeenSide b x m).card : ℝ)}
    have hSseen_meas : ∀ b : Bool, MeasurableSet (Sseen b) := by
      intro b
      exact (measurableSet_goodColor R0j c1 R2j).inter
        (measurableSet_urnSeenSide_all b Mlj R2j cside).compl
    have hEseen_eq : ∀ b : Bool, μU.real (Eseen b) = μroot.real (Sseen b) := by
      intro b
      have h := measureReal_root_preimage ρ hρ ν (S := Sseen b) (hSseen_meas b)
      simpa [Eseen, Sseen, μU, μroot] using h
    have hEseen_bound : ∀ b : Bool, μU.real (Eseen b) ≤ SeenBound j := by
      intro b
      rw [hEseen_eq b]
      have h := sideSeen_bad_measure_le ρ hρ ν b R0j R2j Mlj hcside0 hc1pos
        hgt2 hR0small hmin_c1 hmin_rho hcside_c1
      simpa [Sseen, SeenBound, R0j, R2j, Mlj, Mlow, R2hi] using h
    have hEfew_le : μU.real Efew ≤ FewBound j := by
      let Efew2 : Set (List ℕ → ℕ → UrnState × ℕ) :=
        {U | rootLoopCount (simTBRW U) (2 ^ j) < rootStopIndex U Mlj}
      have hsub2 : Efew ⊆ Efew2 := by
        intro U hU
        dsimp [Efew, Efew2] at hU ⊢
        have hmono := rootLoopCount_mono (simTBRW U) hn_lo
        omega
      have hmon : μU.real Efew ≤ μU.real Efew2 :=
        measureReal_mono hsub2 (measure_ne_top μU _)
      have h := few_visits_bad_measure_le ρ hρ ν δ hν_summ hρν j
      calc μU.real Efew ≤ μU.real Efew2 := hmon
        _ ≤ FewBound j := by
          simpa [Efew2, FewBound, Mlj, Mlow, Dlow, μU] using h
    have hEupper_le : μU.real Eupper ≤ UpperBound j := by
      let Eupper2 : Set (List ℕ → ℕ → UrnState × ℕ) :=
        {U | rootStopIndex U Mhj ≤ rootLoopCount (simTBRW U) (2 ^ (j + 1))}
      have hsub2 : Eupper ⊆ Eupper2 := by
        intro U hU
        dsimp [Eupper, Eupper2] at hU ⊢
        have hmono := rootLoopCount_mono (simTBRW U) (Nat.le_of_lt hn_hi)
        omega
      have hmon : μU.real Eupper ≤ μU.real Eupper2 :=
        measureReal_mono hsub2 (measure_ne_top μU _)
      calc μU.real Eupper ≤ μU.real Eupper2 := hmon
        _ = UpperBound j := by
          simp only [Eupper2, UpperBound, Mhj, Mhi, μU]
    have hCmass_nn : 0 ≤ Cmass j := by
      dsimp [Cmass]
      have hA : 0 ≤ 2 * m / (1 - η) := by
        apply div_nonneg (by linarith)
        linarith
      exact le_trans hA (le_max_left _ _)
    have hCmass_big : 2 * m ≤ (1 - η) * Cmass j := by
      have hfirst : 2 * m / (1 - η) ≤ Cmass j := by
        dsimp [Cmass]; exact le_max_left _ _
      have hden : 0 ≤ 1 - η := by linarith
      have hmul := mul_le_mul_of_nonneg_left hfirst hden
      have hne : 1 - η ≠ 0 := by linarith
      have hcancel : (1 - η) * (2 * m / (1 - η)) = 2 * m := by
        field_simp [hne]
      rwa [hcancel] at hmul
    have hCmass_base : (R0j : ℝ) * m * qtail ^ R0j ≤
        Cmass j * (R0j : ℝ) := by
      have hq_le : m * qtail ^ R0j ≤ Cmass j := by
        dsimp [Cmass]
        exact le_trans (le_max_right 1 _) (le_max_right _ _)
      have hmul := mul_le_mul_of_nonneg_left hq_le (Nat.cast_nonneg R0j)
      calc (R0j : ℝ) * m * qtail ^ R0j =
            (R0j : ℝ) * (m * qtail ^ R0j) := by ring
        _ ≤ (R0j : ℝ) * Cmass j := hmul
        _ = Cmass j * (R0j : ℝ) := by ring
    have hR0R2 : R0j ≤ R2j := by
      have hMleR2R : (Mlj : ℝ) ≤ (R2j : ℝ) := by exact_mod_cast hMleR2
      have hreal : (R0j : ℝ) ≤ (R2j : ℝ) := by linarith
      exact_mod_cast hreal
    have hR01 : 1 ≤ R0j := by dsimp [R0j, R0]; omega
    have hMcard_le : (Mcard j : ℝ) ≤ cside / 2 * (Mlow j : ℝ) := by
      dsimp [Mcard]
      exact Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ cside / 2)
        (Nat.cast_nonneg (Mlow j)))
    have hMcard_pos : (0 : ℝ) < (Mcard j : ℝ) := by
      have hnat : 0 < Mcard j := by
        have : 1 ≤ Mcard j := le_trans hM0ge1 hMcard_ge
        omega
      exact_mod_cast hnat
    have hBseq_nn : 0 ≤ Bseq j := by
      dsimp [Bseq]
      have hlogpow : 0 ≤ (Real.log (Mcard j : ℝ)) ^ 26 := by
        rw [show (Real.log (Mcard j : ℝ)) ^ 26 =
          ((Real.log (Mcard j : ℝ)) ^ 13) ^ 2 by ring]
        exact sq_nonneg _
      have hden : 0 ≤ (Mcard j : ℝ) ^ 2 := pow_nonneg hMcard_pos.le 2
      exact div_nonneg (mul_nonneg hCintpos.le hlogpow) hden
    have hUniform : ∀ y : Fin (Mcard j) → ℕ, (∀ l, 1 ≤ y l) →
        (∀ l, y l ≤ Y0) →
        (1 / (2 * Real.pi)) *
          ∫ θ in (-Real.pi)..Real.pi,
            ∏ l : Fin (Mcard j),
              ‖MeasureTheory.charFun
                ((bpTrajectory ρ hρ ν (y l)).map
                  (fun Z => (bpTotalSum Z : ℝ))) θ‖ ≤ Bseq j := by
      intro y hy1 hyY
      simpa [Bseq] using hFourier (Mcard j) hMcard_ge y hy1 hyY
    have hSide_b : ∀ b : Bool, μU.real (Eside b) ≤ Bseq j * MainAlg j := by
      intro b
      have h := depth_side_union_le_concrete (ρ := ρ) hρ ν b n Hj Mlj R2j Mhj
        R0j cside c1 (Mcard j) (Breal := Bseq j) (C := C) (Cmass := Cmass j)
        hν_summ hρν hmean hmean_top hm htge1 hCge1 hrowW hR0R2 hR01 hc1pos hηlt
        hCmass_nn hCmass_big hCmass_base hcside0 hcside_le1 Y0 hY0 hMcard_le
        hBseq_nn hUniform
      simpa [Eside, Extra, MainAlg, Hj, R2j, Mlj, Mhj, R0j, μU] using h
    have hSide_sum : μU.real (Eside true) + μU.real (Eside false) ≤ MainBound j := by
      have h1 := hSide_b true
      have h2 := hSide_b false
      calc μU.real (Eside true) + μU.real (Eside false)
          ≤ Bseq j * MainAlg j + Bseq j * MainAlg j := add_le_add h1 h2
        _ = MainBound j := by dsimp [MainBound]; ring
    have h0 : μU.real All ≤ μU.real Evalid + μU.real U1 := by
      dsimp only [All]
      exact measureReal_union_le _ _
    have h1 : μU.real U1 ≤ μU.real Eurn + μU.real U2 := by
      dsimp only [U1]
      exact measureReal_union_le _ _
    have h2 : μU.real U2 ≤ μU.real Eunb + μU.real U3 := by
      dsimp only [U2]
      exact measureReal_union_le _ _
    have h3 : μU.real U3 ≤ μU.real Eqc + μU.real U4 := by
      dsimp only [U3]
      exact measureReal_union_le _ _
    have h4 : μU.real U4 ≤ μU.real (Eseen true) + μU.real U5 := by
      dsimp only [U4]
      exact measureReal_union_le _ _
    have h5 : μU.real U5 ≤ μU.real (Eseen false) + μU.real U6 := by
      dsimp only [U5]
      exact measureReal_union_le _ _
    have h6 : μU.real U6 ≤ μU.real Efew + μU.real U7 := by
      dsimp only [U6]
      exact measureReal_union_le _ _
    have h7 : μU.real U7 ≤ μU.real Eupper + μU.real U8 := by
      dsimp only [U7]
      exact measureReal_union_le _ _
    have h8 : μU.real U8 ≤ μU.real (Eside true) + μU.real (Eside false) := by
      dsimp only [U8]
      exact measureReal_union_le _ _
    have hleEAll : μU.real E ≤ μU.real All :=
      measureReal_mono hsub (measure_ne_top μU _)
    have hpre : μT.real {x : ℕ → TBRWState |
        depthLogRatio (x n) n < 1 / 2 - ε} = μU.real E := by
      have h := measureReal_tbrwTrajectory_preimage ρ hρ ν
        (S := {x : ℕ → TBRWState | depthLogRatio (x n) n < 1 / 2 - ε})
        (measurableSet_depthLogRatio_lt n (1 / 2 - ε))
      simpa [E, μT, μU] using h
    have hsum : μU.real All ≤
        MainBound j + QcBound j + SeenBound j + SeenBound j + FewBound j +
          UpperBound j := by
      linarith [h0, h1, h2, h3, h4, h5, h6, h7, h8,
        hEvalid_zero, hEurn_zero, hEunb_zero, hEqc_eq,
        hEseen_bound true, hEseen_bound false, hEfew_le, hEupper_le, hSide_sum]
    calc μT.real {x : ℕ → TBRWState | depthLogRatio (x n) n < 1 / 2 - ε}
        = μU.real E := hpre
      _ ≤ μU.real All := hleEAll
      _ ≤ MainBound j + QcBound j + SeenBound j + SeenBound j + FewBound j +
          UpperBound j := hsum
      _ = BlockBound j := by simp only [BlockBound]
  have hcomp : Tendsto (fun n : ℕ => BlockBound (Nat.log2 n)) atTop (𝓝 0) :=
    hBlock_tend.comp tendsto_nat_log2_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ hcomp
  filter_upwards [tendsto_nat_log2_atTop.eventually hbase, eventually_ge_atTop 2] with n hbn hn2
  have hnpos : n ≠ 0 := by omega
  have hpow_le : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hnpos
  have hlt_raw := ((Nat.log2_eq_iff hnpos).mp rfl).2
  have hlt : n < 2 ^ (Nat.log2 n + 1) := by
    simpa [Nat.pow_succ, mul_comm] using hlt_raw
  exact hbn n hpow_le hlt

theorem question_1_5_walker_depth_proved : Question_1_5_walker_depth := by
  intro ν hν0 hmean_top hsecond_top ρ hρ hcrit ε hε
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
    have hex : ∃ j : ℕ, j ≠ 0 ∧ 0 < ν j := by
      by_contra h
      push Not at h
      have hzero : ∀ j : ℕ, j ≠ 0 → ν j = 0 := fun j hj =>
        le_antisymm (h j hj) bot_le
      have hsum : (∑' j : ℕ, ν j) = ν 0 := by
        exact tsum_eq_single 0 (fun j hj => hzero j hj)
      rw [ν.tsum_coe] at hsum
      exact ne_of_lt hν0 hsum.symm
    obtain ⟨j0, hj0ne, hνj0⟩ := hex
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
  let δ : ℝ := min (ε / 2) (1 / 8)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by positivity) (by norm_num)
  have hδlt4 : δ < 1 / 4 := by
    have hle : δ ≤ 1 / 8 := min_le_right _ _
    linarith
  have hδle : δ ≤ ε / 2 := min_le_left _ _
  have hδltε : δ < ε := by linarith
  let μ := tbrwTrajectory ρ ν
  let L : ℕ → Set (ℕ → TBRWState) := fun n =>
    {x | depthLogRatio (x n) n < 1 / 2 - δ}
  let U : ℕ → Set (ℕ → TBRWState) := fun n =>
    {x | 1 / 2 + δ ≤ depthLogRatio (x n) n}
  have hlower : Tendsto (fun n : ℕ => μ.real (L n)) atTop (𝓝 0) := by
    have h := tbrwTrajectory_tendsto_measureReal_depthLogRatio_lower
      ρ hρ ν hν0 hmean hsecond hmean_top hsecond_top hm_pos hcritm
      hν_summ hρν hδ hδlt4
    simpa [L, μ] using h
  have hupper : Tendsto (fun n : ℕ => μ.real (U n)) atTop (𝓝 0) := by
    have h := tbrwTrajectory_tendsto_measureReal_depthLogRatio_upper
      ρ hρ ν hν0 hmean_top hsecond_top hcrit hδ
    simpa [U, μ, measureReal_def] using h
  have hsum : Tendsto (fun n : ℕ => μ.real (L n) + μ.real (U n)) atTop (𝓝 0) := by
    have h := hlower.add hupper
    simpa using h
  have hsub : ∀ n : ℕ,
      {x : ℕ → TBRWState | ε ≤ |depthLogRatio (x n) n - 1 / 2|} ⊆ L n ∪ U n := by
    intro n x hx
    have hxabs : ε ≤ |depthLogRatio (x n) n - 1 / 2| := hx
    by_cases hnonneg : 0 ≤ depthLogRatio (x n) n - 1 / 2
    · right
      have hval := hxabs
      rw [abs_of_nonneg hnonneg] at hval
      dsimp [U]
      linarith
    · left
      have hneg : depthLogRatio (x n) n - 1 / 2 < 0 := lt_of_not_ge hnonneg
      have hval := hxabs
      rw [abs_of_neg hneg] at hval
      dsimp [L]
      linarith
  have hbound : ∀ n : ℕ,
      μ.real {x : ℕ → TBRWState | ε ≤ |depthLogRatio (x n) n - 1 / 2|} ≤
        μ.real (L n) + μ.real (U n) := by
    intro n
    calc μ.real {x : ℕ → TBRWState | ε ≤ |depthLogRatio (x n) n - 1 / 2|}
        ≤ μ.real (L n ∪ U n) :=
          measureReal_mono (hsub n) (measure_ne_top μ _)
      _ ≤ μ.real (L n) + μ.real (U n) := measureReal_union_le _ _
  have hmain : Tendsto (fun n : ℕ =>
      μ.real {x : ℕ → TBRWState | ε ≤ |depthLogRatio (x n) n - 1 / 2|})
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg)
      (Eventually.of_forall hbound) ?_
    simpa using hsum
  simpa [μ, measureReal_def] using hmain

end EJP.P25_EJP1460
