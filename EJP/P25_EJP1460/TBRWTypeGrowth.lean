module

public import EJP.P25_EJP1460.TBRWSurvivalBounds

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-! ### Milestone 4A-4: type-1 truncated moment and survival lower bounds -/

/-- There is a fixed type cutoff `J0 ≥ 1` beyond which the `π_K * C * t^i` tail is
at most `1/8`. -/
lemma exists_piK_tail_bound {ρ t C : ℝ} (hρ : 0 < ρ) (ht1 : 1 ≤ t) (htρ : t < ρ)
    (hC0 : 0 ≤ C) :
    ∃ J0 : ℕ, 1 ≤ J0 ∧
      ENNReal.ofReal (C * ((t / ρ) ^ (J0 + 1) / (1 - t / ρ))) ≤
        ENNReal.ofReal (1 / 8) := by
  have ht0 : 0 ≤ t := by linarith
  have hr0 : 0 ≤ t / ρ := div_nonneg ht0 hρ.le
  have hr1 : t / ρ < 1 := (div_lt_one hρ).mpr htρ
  have hdenpos : 0 < 1 - t / ρ := sub_pos.mpr hr1
  have hlim0 : Tendsto (fun n : ℕ => (t / ρ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hlim : Tendsto (fun n : ℕ => C * ((t / ρ) ^ n / (1 - t / ρ))) atTop (𝓝 0) := by
    have h := hlim0.const_mul (C / (1 - t / ρ))
    have hEq : (fun n : ℕ => C * ((t / ρ) ^ n / (1 - t / ρ))) =
        fun n : ℕ => (C / (1 - t / ρ)) * (t / ρ) ^ n := by
      funext n
      field_simp [hdenpos.ne']
    rw [hEq]
    simpa using h
  have hev := hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let J0 := max N 1
  refine ⟨J0, le_max_right _ _, ?_⟩
  have hN' := hN J0 (le_max_left _ _)
  apply ENNReal.ofReal_le_ofReal
  have hpow_le : (t / ρ) ^ (J0 + 1) ≤ (t / ρ) ^ J0 := by
    rw [pow_succ]
    have hnonneg := pow_nonneg hr0 J0
    nlinarith [hr1, hnonneg]
  have hfac_nonneg : 0 ≤ C / (1 - t / ρ) := div_nonneg hC0 hdenpos.le
  calc C * ((t / ρ) ^ (J0 + 1) / (1 - t / ρ))
      = (C / (1 - t / ρ)) * (t / ρ) ^ (J0 + 1) := by ring
    _ ≤ (C / (1 - t / ρ)) * (t / ρ) ^ J0 :=
        mul_le_mul_of_nonneg_left hpow_le hfac_nonneg
    _ = C * ((t / ρ) ^ J0 / (1 - t / ρ)) := by ring
    _ ≤ 1 / 8 := hN'

/-- The truncated expectation matrix has zero row for type `0`. -/
private lemma urnMatrixTrunc_zero_row {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (K k : ℕ) :
    urnMatrixTrunc ρ hρ ν K 0 k = 0 := by
  unfold urnMatrixTrunc
  split_ifs with h
  · rw [urnMatrixEntry_eq_tsum hρ hν_summ hρν 0 k]
    simp
  · rfl

/-- Starting from type `0`, the truncated process has zero expected population in
every generation `d ≥ 1`. -/
private lemma bpRowMass_zero_type {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (K : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    bpRowMass ρ hρ ν K d 0 = 0 := by
  cases d with
  | zero => omega
  | succ r =>
      rw [bpRowMass_succ]
      have hzero : ∀ k : ℕ,
          urnMatrixTrunc ρ hρ ν K 0 k * bpRowMass ρ hρ ν K r k = 0 := by
        intro k
        rw [urnMatrixTrunc_zero_row hρ hν_summ hρν K k, zero_mul]
      simp_rw [hzero]
      simp

/-- The finite prefix of types `1, …, J` in the `π_K`-weighted first moment is at
least `1/8` once the tail is small. -/
private lemma piKWeightedFirstMoment_prefix_ge {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t C : ℝ} (ht : 1 ≤ t) (htρ : t < ρ) (hC0 : 0 ≤ C)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    {K d J : ℕ} (hJK : J ≤ K) (hJ1 : 1 ≤ J) (hd : 1 ≤ d)
    (hfirst : ENNReal.ofReal (1 / 4) ≤
      piKWeightedFirstMoment ρ hρ ν K d)
    (htail : ENNReal.ofReal (C * ((t / ρ) ^ (J + 1) / (1 - t / ρ))) ≤
      ENNReal.ofReal (1 / 8)) :
    ENNReal.ofReal (1 / 8) ≤
      ∑ i ∈ Finset.Icc 1 J,
        ENNReal.ofReal (piK ρ K i) * bpRowMass ρ hρ ν K d i := by
  let term : ℕ → ℝ≥0∞ := fun i =>
    ENNReal.ofReal (piK ρ K i) * bpRowMass ρ hρ ν K d i
  have hterm_nn : ∀ i : ℕ, 0 ≤ piK ρ K i := fun i => piK_nonneg hρ K i
  have hW_eq : piKWeightedFirstMoment ρ hρ ν K d =
      ∑ i ∈ Finset.range (K + 1), term i := by
    unfold piKWeightedFirstMoment
    rw [tsum_eq_sum (s := Finset.range (K + 1))]
    intro i hi
    have hgt : K < i := by
      have := Finset.mem_range.not.mp hi
      omega
    rw [piK_of_gt hgt, ENNReal.ofReal_zero, zero_mul]
  have hsplit_set : Finset.range (K + 1) =
      Finset.range (J + 1) ∪ Finset.Ico (J + 1) (K + 1) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (J + 1)) (Finset.Ico (J + 1) (K + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have h1 : i < J + 1 := Finset.mem_range.mp hi
    have h2 : J + 1 ≤ i := (Finset.mem_Ico.mp hj).1
    omega
  have hsum_split : (∑ i ∈ Finset.range (K + 1), term i) =
      (∑ i ∈ Finset.range (J + 1), term i)
        + ∑ i ∈ Finset.Ico (J + 1) (K + 1), term i := by
    rw [hsplit_set, Finset.sum_union hdisj]
  -- bound tail terms by a geometric sequence
  have hr0 : 0 ≤ t / ρ := div_nonneg (by linarith) hρ.le
  have hr1 : t / ρ < 1 := (div_lt_one hρ).mpr htρ
  have htail_fin_le : (∑ i ∈ Finset.Ico (J + 1) (K + 1), term i) ≤
      ∑' i : ℕ, if J < i then ENNReal.ofReal (C * (t / ρ) ^ i) else 0 := by
    have hpt : ∀ i ∈ Finset.Ico (J + 1) (K + 1),
        term i ≤ if J < i then ENNReal.ofReal (C * (t / ρ) ^ i) else 0 := by
      intro i hi
      have hiJ : J < i := by
        have := (Finset.mem_Ico.mp hi).1; omega
      rw [ite_eq_left hiJ]
      have hiK : i ≤ K := by
        have := (Finset.mem_Ico.mp hi).2; omega
      have hZ : 1 ≤ ∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j := one_le_piK_denom hρ K
      have hZpos : 0 < ∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j := piK_denom_pos hρ K
      have hpow_nn : 0 ≤ (ρ⁻¹ : ℝ) ^ i := pow_nonneg (inv_nonneg.mpr hρ.le) i
      have hpi_le : ENNReal.ofReal (piK ρ K i) ≤ ENNReal.ofReal ((ρ⁻¹ : ℝ) ^ i) := by
        apply ENNReal.ofReal_le_ofReal
        rw [piK_of_le hiK]
        rw [div_le_iff₀ hZpos]
        nlinarith [hpow_nn, hZ]
      have hrow_le : bpRowMass ρ hρ ν K d i ≤ ENNReal.ofReal (C * t ^ i) := by
        have h := tsum_urnMatrixPowTrunc_le_rowBound (ρ := ρ) (t := t) (C := C)
          hρ ν K hC d i
        simpa [bpRowMass] using h
      calc term i
          ≤ ENNReal.ofReal ((ρ⁻¹ : ℝ) ^ i) * ENNReal.ofReal (C * t ^ i) :=
            mul_le_mul' hpi_le hrow_le
        _ = ENNReal.ofReal (C * (t / ρ) ^ i) := by
            rw [← ENNReal.ofReal_mul hpow_nn]
            congr 1
            have hpow_div : (ρ⁻¹ : ℝ) ^ i * t ^ i = (t / ρ) ^ i := by
              rw [← mul_pow]
              congr 1
              field_simp [hρ.ne']
            calc (ρ⁻¹ : ℝ) ^ i * (C * t ^ i)
                = C * ((ρ⁻¹ : ℝ) ^ i * t ^ i) := by ring
              _ = C * (t / ρ) ^ i := by rw [hpow_div]
    calc (∑ i ∈ Finset.Ico (J + 1) (K + 1), term i)
        ≤ ∑ i ∈ Finset.Ico (J + 1) (K + 1),
            (if J < i then ENNReal.ofReal (C * (t / ρ) ^ i) else 0) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ i ∈ Finset.range (K + 1),
            (if J < i then ENNReal.ofReal (C * (t / ρ) ^ i) else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro i hi
            have := (Finset.mem_Ico.mp hi).2
            exact Finset.mem_range.mpr (by omega)
          · intro i _ _
            by_cases h : J < i <;> simp [h]
      _ ≤ ∑' i : ℕ, if J < i then ENNReal.ofReal (C * (t / ρ) ^ i) else 0 :=
          sum_le_tsum (Finset.range (K + 1))
  have htail_geom : (∑' i : ℕ, if J < i then ENNReal.ofReal (C * (t / ρ) ^ i) else 0) ≤
      ENNReal.ofReal (C * ((t / ρ) ^ (J + 1) / (1 - t / ρ))) := by
    have hfun : (fun i : ℕ => if J < i then ENNReal.ofReal (C * (t / ρ) ^ i) else 0) =
        fun i : ℕ => if i ≤ J then (0 : ℝ≥0∞) else ENNReal.ofReal (C * (t / ρ) ^ i) := by
      funext i
      by_cases h : i ≤ J
      · have hnlt : ¬ J < i := by omega
        simp [h, hnlt]
      · have hlt : J < i := Nat.lt_of_not_ge h
        simp [h, hlt]
    rw [hfun]
    exact tsum_tail_geometric_le hr0 hr1 hC0 J
  have htail_fin_le' : (∑ i ∈ Finset.Ico (J + 1) (K + 1), term i) ≤
      ENNReal.ofReal (1 / 8) :=
    htail_fin_le.trans (htail_geom.trans htail)
  have hprefix_lower : ENNReal.ofReal (1 / 8) ≤
      ∑ i ∈ Finset.range (J + 1), term i := by
    have hWle : piKWeightedFirstMoment ρ hρ ν K d ≤
        (∑ i ∈ Finset.range (J + 1), term i) + ENNReal.ofReal (1 / 8) := by
      rw [hW_eq, hsum_split]
      exact add_le_add le_rfl htail_fin_le'
    have hquarter : ENNReal.ofReal (1 / 4) =
        ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hcomb : ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) ≤
        (∑ i ∈ Finset.range (J + 1), term i) + ENNReal.ofReal (1 / 8) := by
      rw [← hquarter]
      exact hfirst.trans hWle
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hcomb
  -- remove the type `0` term
  have hterm0 : term 0 = 0 := by
    have hrow0 := bpRowMass_zero_type hρ hν_summ hρν K hd
    simp [term, hrow0]
  have hset : Finset.Icc 1 J = (Finset.range (J + 1)).erase 0 := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  have hprefix_eq : (∑ i ∈ Finset.range (J + 1), term i) =
      ∑ i ∈ Finset.Icc 1 J, term i := by
    have h0 : (0 : ℕ) ∈ Finset.range (J + 1) := Finset.mem_range.mpr (by omega)
    have hsplit0 := Finset.add_sum_erase (Finset.range (J + 1)) term h0
    rw [hterm0, zero_add] at hsplit0
    rw [hset]
    exact hsplit0.symm
  simpa [hprefix_eq, term] using hprefix_lower

/-- Explicit value of the type-`1` offspring expectation matrix row into type `i`. -/
private lemma urnMatrixEntry_one_eq {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (i : ℕ) :
    urnMatrixEntry ρ hρ ν 1 i =
      ENNReal.ofReal ((ρ / (1 + ρ) ^ (i + 1)) *
        urnDeltaNMean ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) 1) := by
  have hY : (urnYLaw ρ hρ 1 1 i).toReal = ρ / (1 + ρ) ^ (i + 1) := by
    rw [urnYLaw_apply]
    have h1p_pos : 0 < 1 + ρ := by linarith
    have hnn : 0 ≤ (Nat.choose (i + (1 - 1)) i : ℝ) *
        (ρ / (1 + ρ)) ^ (1 - 1 + 1) * (1 - ρ / (1 + ρ)) ^ i := by
      have hr_nn : 0 ≤ ρ / (1 + ρ) := div_nonneg hρ.le h1p_pos.le
      have hdiff_nn : 0 ≤ 1 - ρ / (1 + ρ) := by
        rw [sub_nonneg]
        exact div_le_one_of_le₀ (by linarith) h1p_pos.le
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_nn _))
        (pow_nonneg hdiff_nn _)
    rw [ENNReal.toReal_ofReal hnn]
    have hdiff : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by
      field_simp [h1p_pos.ne']
      ring
    simp only [Nat.sub_self, add_zero, Nat.choose_self, Nat.cast_one, one_mul, zero_add,
      pow_one, hdiff]
    rw [show (1 + ρ) ^ (i + 1) = (1 + ρ) ^ i * (1 + ρ) by rw [pow_succ]]
    field_simp [h1p_pos.ne']
    have hone : (1 / (1 + ρ)) * (1 + ρ) = 1 := by field_simp [h1p_pos.ne']
    rw [← mul_pow, hone, one_pow]
  rw [urnMatrixEntry_eq_tsum hρ hν_summ hρν 1 i]
  simp only [Finset.Icc_self, Finset.sum_singleton]
  rw [hY]

/-- For every fixed cutoff `J`, all types `1 ≤ i ≤ J` receive a uniformly positive
fraction of the `ρ^{-i}` left-eigenvector weight from a type-`1` particle. -/
private lemma exists_urnMatrixTrunc_one_ge_piK {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (J : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {K i : ℕ}, 1 ≤ J → J ≤ K → 1 ≤ i → i ≤ J →
      ENNReal.ofReal c * ENNReal.ofReal (piK ρ K i) ≤
        urnMatrixTrunc ρ hρ ν K 1 i := by
  let mean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hmean_eq : mean = ∑' j : ℕ, (j : ℝ) * (ν j).toReal := rfl
  have hratio_pos : 0 < ρ / (ρ - mean) := div_pos hρ (by linarith)
  have hdelta_pos : 0 < urnDeltaNMean ρ mean 1 := by
    unfold urnDeltaNMean
    simp only [pow_one]
    exact mul_pos hν_pos hratio_pos
  let r : ℝ := ρ / (1 + ρ)
  have hr_nn : 0 ≤ r := div_nonneg hρ.le (by positivity)
  have hr_le1 : r ≤ 1 := by
    dsimp only [r]
    rw [div_le_one (by positivity)]
    linarith
  let c : ℝ := urnDeltaNMean ρ mean 1 * r ^ (J + 1)
  have hr_pos : 0 < r := by
    dsimp only [r]
    positivity
  have hc_pos : 0 < c := mul_pos hdelta_pos (pow_pos hr_pos (J + 1))
  refine ⟨c, hc_pos, ?_⟩
  intro K i hJ1 hJK hi1 hiJ
  have hiK : i ≤ K := le_trans hiJ hJK
  have hK1 : 1 ≤ K := le_trans hJ1 hJK
  have hinv_nn : 0 ≤ (ρ⁻¹ : ℝ) ^ i := pow_nonneg (inv_nonneg.mpr hρ.le) i
  have hZ := one_le_piK_denom hρ K
  have hZpos := piK_denom_pos hρ K
  have hpi_le : piK ρ K i ≤ (ρ⁻¹ : ℝ) ^ i := by
    rw [piK_of_le hiK, div_le_iff₀ hZpos]
    have hpow_nn := hinv_nn
    nlinarith
  have hpow_le : r ^ (J + 1) ≤ r ^ (i + 1) :=
    pow_le_pow_of_le_one hr_nn hr_le1 (by omega)
  have hreal_le : c * (ρ⁻¹ : ℝ) ^ i ≤
      (ρ / (1 + ρ) ^ (i + 1)) * urnDeltaNMean ρ mean 1 := by
    calc c * (ρ⁻¹ : ℝ) ^ i
        = ((urnDeltaNMean ρ mean 1 * (ρ⁻¹ : ℝ) ^ i) * r ^ (J + 1)) := by
            dsimp only [c]; ring
      _ ≤ ((urnDeltaNMean ρ mean 1 * (ρ⁻¹ : ℝ) ^ i) * r ^ (i + 1)) := by
            refine mul_le_mul_of_nonneg_left hpow_le
              (mul_nonneg hdelta_pos.le hinv_nn)
      _ = (ρ / (1 + ρ) ^ (i + 1)) * urnDeltaNMean ρ mean 1 := by
            dsimp only [r]
            rw [div_pow]
            field_simp [show (1 + ρ) ≠ 0 by positivity, hρ.ne']
            have hcancel : (ρ⁻¹ : ℝ) ^ i * ρ ^ i = 1 := by
              rw [← mul_pow]
              field_simp [hρ.ne']
              simp
            calc (1 / ρ : ℝ) ^ i * ρ ^ (i + 1)
                = ((ρ⁻¹ : ℝ) ^ i * ρ ^ i) * ρ := by
                    rw [one_div, pow_succ]
                    ring
              _ = ρ := by rw [hcancel, one_mul]
  have hM_eq : urnMatrixEntry ρ hρ ν 1 i =
      ENNReal.ofReal ((ρ / (1 + ρ) ^ (i + 1)) * urnDeltaNMean ρ mean 1) := by
    have h := urnMatrixEntry_one_eq hρ hν_summ hρν i
    simpa [mean] using h
  have htr : urnMatrixTrunc ρ hρ ν K 1 i = urnMatrixEntry ρ hρ ν 1 i := by
    unfold urnMatrixTrunc
    rw [ite_eq_left ⟨hK1, hiK⟩]
  rw [htr, hM_eq]
  calc ENNReal.ofReal c * ENNReal.ofReal (piK ρ K i)
      ≤ ENNReal.ofReal c * ENNReal.ofReal ((ρ⁻¹ : ℝ) ^ i) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hpi_le)
    _ = ENNReal.ofReal (c * (ρ⁻¹ : ℝ) ^ i) :=
        (ENNReal.ofReal_mul hc_pos.le).symm
    _ ≤ ENNReal.ofReal ((ρ / (1 + ρ) ^ (i + 1)) * urnDeltaNMean ρ mean 1) :=
        ENNReal.ofReal_le_ofReal hreal_le

/-- Fixed cutoff form of the type-`1` one-step lower bound: if the prefix on types
`1, …, J` is at least `1/8`, then generation `d+1` from type `1` has a uniformly
positive expected population, with a constant independent of `K` and `d`. -/
private lemma bpRowMass_type_one_lower_const {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (J : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {K d : ℕ}, 1 ≤ J → J ≤ K →
      ENNReal.ofReal (1 / 8) ≤
        ∑ i ∈ Finset.Icc 1 J,
          ENNReal.ofReal (piK ρ K i) * bpRowMass ρ hρ ν K d i →
      ENNReal.ofReal c ≤ bpRowMass ρ hρ ν K (d + 1) 1 := by
  obtain ⟨c, hcpos, hMge⟩ :=
    exists_urnMatrixTrunc_one_ge_piK hρ hν_summ hρν hν_pos J
  refine ⟨c / 8, by positivity, ?_⟩
  intro K d hJ1 hJK hprefix
  let A : ℕ → ℝ≥0∞ := fun i =>
    urnMatrixTrunc ρ hρ ν K 1 i * bpRowMass ρ hρ ν K d i
  have hsum_bound : ENNReal.ofReal c *
        (∑ i ∈ Finset.Icc 1 J,
          ENNReal.ofReal (piK ρ K i) * bpRowMass ρ hρ ν K d i) ≤
      ∑ i ∈ Finset.Icc 1 J, A i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiJ : i ≤ J := (Finset.mem_Icc.mp hi).2
    have hM := hMge hJ1 hJK hi1 hiJ
    calc ENNReal.ofReal c *
          (ENNReal.ofReal (piK ρ K i) * bpRowMass ρ hρ ν K d i)
        = (ENNReal.ofReal c * ENNReal.ofReal (piK ρ K i)) *
            bpRowMass ρ hρ ν K d i := (mul_assoc _ _ _).symm
      _ ≤ urnMatrixTrunc ρ hρ ν K 1 i * bpRowMass ρ hρ ν K d i :=
          mul_le_mul' hM le_rfl
  have hbound1 : ENNReal.ofReal c * ENNReal.ofReal (1 / 8) ≤
      ∑ i ∈ Finset.Icc 1 J, A i :=
    (mul_le_mul' le_rfl hprefix).trans hsum_bound
  have hle_tsum : (∑ i ∈ Finset.Icc 1 J, A i) ≤
      bpRowMass ρ hρ ν K (d + 1) 1 := by
    rw [bpRowMass_succ]
    exact sum_le_tsum (Finset.Icc 1 J)
  have hcombined : ENNReal.ofReal c * ENNReal.ofReal (1 / 8) ≤
      bpRowMass ρ hρ ν K (d + 1) 1 := hbound1.trans hle_tsum
  have heq : ENNReal.ofReal c * ENNReal.ofReal (1 / 8) = ENNReal.ofReal (c / 8) := by
    rw [← ENNReal.ofReal_mul hcpos.le]
    congr 1
    ring
  rwa [heq] at hcombined

/-- Real first moment of the generation-`d` population for a single truncated type. -/
private lemma integral_length_bpTrajectoryTrunc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K i d : ℕ) :
    ∫ Z, ((Z d).length : ℝ) ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      (bpRowMass ρ hρ ν K d i).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun Z : ℕ → List ℕ => Nat.cast_nonneg (Z d).length)
    (measurable_bpLengthReal d).aestronglyMeasurable]
  congr 1
  have hEcongr : (fun Z : ℕ → List ℕ => ENNReal.ofReal (((Z d).length : ℕ) : ℝ)) =
      fun Z : ℕ → List ℕ => ((Z d).length : ℝ≥0∞) := by
    funext Z
    exact ENNReal.ofReal_natCast (Z d).length
  rw [hEcongr]
  exact bpTrajectoryTrunc_length ρ hρ ν K i d

/-- `∫⁻ ofReal (length²)` equals `∫⁻ length²` for the single-type truncated almost-sure
finite-norm integrand. -/
private lemma lintegral_ofReal_length_sq_bpTrajectoryTrunc (ρ : ℝ) (hρ : 0 < ρ)
    (ν : PMF ℕ) (K i d : ℕ) :
    ∫⁻ Z, ENNReal.ofReal ((((Z d).length : ℕ) : ℝ) ^ 2)
        ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      ∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2 ∂(bpTrajectoryTrunc ρ hρ ν K i) := by
  refine lintegral_congr fun Z => ?_
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg (Z d).length), ENNReal.ofReal_natCast]

/-- Integrability of the squared generation population for a single truncated type. -/
private lemma integrable_length_sq_bpTrajectoryTrunc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K i d : ℕ)
    (hfin : ∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2
      ∂(bpTrajectoryTrunc ρ hρ ν K i) < ⊤) :
    Integrable (fun Z : ℕ → List ℕ => ((Z d).length : ℝ) ^ 2)
      (bpTrajectoryTrunc ρ hρ ν K i) := by
  refine ⟨(measurable_bpLengthReal_sq d).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z : ℕ → List ℕ =>
    sq_nonneg ((Z d).length : ℝ))]
  rw [lintegral_ofReal_length_sq_bpTrajectoryTrunc]
  exact hfin

/-- Real second moment of the generation-`d` population for a single truncated type. -/
private lemma integral_length_sq_bpTrajectoryTrunc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K i d : ℕ) :
    ∫ Z, ((Z d).length : ℝ) ^ 2 ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      (∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρ ν K i)).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun Z : ℕ → List ℕ => sq_nonneg ((Z d).length : ℝ))
    (measurable_bpLengthReal_sq d).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun Z => ?_
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg (Z d).length), ENNReal.ofReal_natCast]

/-- The `π_K` weight of type `1` is bounded below uniformly in `K ≥ 1`. -/
private lemma piK_one_lower {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) {K : ℕ} (hK : 1 ≤ K) :
    (1 - ρ⁻¹) * ρ⁻¹ ≤ piK ρ K 1 := by
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hZpos : 0 < ∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j := piK_denom_pos hρ K
  have hgeo : Summable fun j : ℕ => (ρ⁻¹ : ℝ) ^ j :=
    summable_geometric_of_lt_one hr0 hr1
  have hZle : (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j) ≤
      ∑' j : ℕ, (ρ⁻¹ : ℝ) ^ j :=
    hgeo.sum_le_tsum (Finset.range (K + 1)) (fun j _ => pow_nonneg hr0 j)
  rw [tsum_geometric_of_lt_one hr0 hr1] at hZle
  have hinv : 1 - ρ⁻¹ ≤ (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j)⁻¹ := by
    have ha_pos : 0 < (1 - ρ⁻¹)⁻¹ := inv_pos.mpr (sub_pos.mpr hr1)
    have h := (one_div_le_one_div ha_pos hZpos).mpr hZle
    simpa [one_div, inv_inv] using h
  rw [piK_of_le hK]
  have hnum : (ρ⁻¹ : ℝ) ^ 1 = ρ⁻¹ := pow_one _
  rw [hnum]
  calc (1 - ρ⁻¹) * ρ⁻¹ = ρ⁻¹ * (1 - ρ⁻¹) := by ring
    _ ≤ ρ⁻¹ * (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr hρ.le)
    _ = ρ⁻¹ / (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j) := by
        rw [div_eq_mul_inv]

/-- Convert a weighted truncated second-moment upper bound into a single type-`1`
bound. -/
private lemma type_one_lintegral_length_sq_le_of_weighted {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : 1 < ρ) (ν : PMF ℕ) {K d : ℕ} (hK : 1 ≤ K)
    {B : ℝ} (hB : 0 ≤ B)
    (hW : piKWeightedSecondMoment ρ hρ ν K d ≤ ENNReal.ofReal B) :
    ∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2 ∂(bpTrajectoryTrunc ρ hρ ν K 1) ≤
      ENNReal.ofReal (B / ((1 - ρ⁻¹) * ρ⁻¹)) := by
  let L2 : ℝ≥0∞ := ∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2
    ∂(bpTrajectoryTrunc ρ hρ ν K 1)
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hcpi_pos : 0 < (1 - ρ⁻¹) * ρ⁻¹ := mul_pos (sub_pos.mpr hr1) (inv_pos.mpr hρ)
  have hcpi_ne0 : ENNReal.ofReal ((1 - ρ⁻¹) * ρ⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hcpi_pos).ne'
  have hpi_ge := piK_one_lower hρ hρ1 hK
  have hterm_le : ENNReal.ofReal ((1 - ρ⁻¹) * ρ⁻¹) * L2 ≤
      piKWeightedSecondMoment ρ hρ ν K d := by
    have h1 : ENNReal.ofReal ((1 - ρ⁻¹) * ρ⁻¹) * L2 ≤
        ENNReal.ofReal (piK ρ K 1) * L2 :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hpi_ge) le_rfl
    have h2 : ENNReal.ofReal (piK ρ K 1) * L2 ≤
        piKWeightedSecondMoment ρ hρ ν K d := by
      unfold piKWeightedSecondMoment
      exact le_tsum (fun i : ℕ => ENNReal.ofReal (piK ρ K i) *
        ∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2
          ∂(bpTrajectoryTrunc ρ hρ ν K i)) 1
    exact h1.trans h2
  have hprod_fin : ENNReal.ofReal ((1 - ρ⁻¹) * ρ⁻¹) * L2 ≤ ENNReal.ofReal B :=
    hterm_le.trans hW
  have hfinite : L2 ≠ ⊤ := by
    intro htop
    have hprod_top : ENNReal.ofReal ((1 - ρ⁻¹) * ρ⁻¹) * L2 = ⊤ := by
      rw [htop]
      exact ENNReal.mul_top hcpi_ne0
    rw [hprod_top] at hprod_fin
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hprod_fin)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_fin
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcpi_pos.le,
    ENNReal.toReal_ofReal hB] at hto
  change L2 ≤ ENNReal.ofReal (B / ((1 - ρ⁻¹) * ρ⁻¹))
  rw [← ENNReal.ofReal_toReal hfinite]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hcpi_pos]
  linarith

/-- **Type-1 truncated first moment.** Along the `4A-3` truncation horizon `K = ⌈c log d⌉`,
there is a fixed `c₁ > 0` such that for all large `d`, the expected truncated generation at
depth `d + 1`, started from one particle of type `1`, is at least `c₁`. -/
theorem eventually_type_one_bpRowMass_ge {ρ t C c : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (ht : 1 ≤ t) (htρ : t < ρ) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal c₁ ≤
        bpRowMass ρ hρ ν (⌈c * Real.log d⌉₊) (d + 1) 1 := by
  obtain ⟨J0, hJ1, htail⟩ := exists_piK_tail_bound (ρ := ρ) (t := t) (C := C) hρ ht htρ hC0
  obtain ⟨c₁, hc₁pos, hlower⟩ :=
    bpRowMass_type_one_lower_const (ρ := ρ) hρ hν_summ hm_pos hρν J0
  refine ⟨c₁, hc₁pos, ?_⟩
  have hfirst := piKWeightedFirstMoment_ge_quarter (ρ := ρ) (t := t) (C := C) (c := c)
    hρ ν ht htρ hC0 hc hclog hC hfin hν_summ hρν hm_pos hcrit
  have hKt := tendsto_ceil_const_mul_log_atTop hc
  have hJK : ∀ᶠ d : ℕ in atTop, J0 ≤ ⌈c * Real.log d⌉₊ :=
    hKt.eventually (eventually_ge_atTop J0)
  filter_upwards [hfirst, hJK, eventually_ge_atTop (1 : ℕ)] with d hfirst_d hJK_d hd1
  have hprefix := piKWeightedFirstMoment_prefix_ge (ρ := ρ) hρ hν_summ hρν
    ht htρ hC0 hC hJK_d hJ1 hd1 hfirst_d htail
  exact hlower hJ1 hJK_d hprefix

/-- **Type-1 truncated second moment.** Dividing the `π_K`-weighted second-moment bound
by the uniform lower bound on `π_K(1)` gives an `O(d log d)` bound for the generation-`(d+1)`
truncated population started from type `1`. -/
theorem eventually_type_one_second_moment_le {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ d : ℕ in atTop,
      (∫⁻ Z, ((Z (d + 1)).length : ℝ≥0∞) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log d⌉₊) 1)
        ≤ ENNReal.ofReal (C₁ * (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ))))) ∧
      (∫ Z, ((Z (d + 1)).length : ℝ) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log d⌉₊) 1)
        ≤ C₁ * (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ)))) := by
  have hρ1 : 1 < ρ := by rw [hρ]; linarith
  let Dcoef : ℝ := C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2)
  let Ecoef : ℝ := C ^ 2 / (1 - t ^ 2 / ρ)
  let Kc : ℝ := 1 + Ecoef + Dcoef * (c + 2)
  have hD0 : 0 ≤ Dcoef := by
    dsimp only [Dcoef]
    have hmax : 0 ≤ max 1 (κ ^ 2) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hE0 : 0 ≤ Ecoef := by
    dsimp only [Ecoef]
    have hratio : t ^ 2 / ρ < 1 := (div_lt_one hρpos).mpr ht2
    exact div_nonneg (sq_nonneg C) (by linarith)
  have hc2 : 0 ≤ c + 2 := by linarith
  have hKc_nonneg : 0 ≤ Kc := by
    dsimp only [Kc]
    have hprod : 0 ≤ Dcoef * (c + 2) := mul_nonneg hD0 hc2
    linarith
  have hcpi_pos : 0 < (1 - ρ⁻¹) * ρ⁻¹ := by
    have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρpos.le
    have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
    exact mul_pos (sub_pos.mpr hr1) (inv_pos.mpr hρpos)
  let C₁ : ℝ := 3 * Kc / ((1 - ρ⁻¹) * ρ⁻¹)
  refine ⟨C₁, ?_, ?_⟩
  · dsimp only [C₁]
    have hnum : 0 < 3 * Kc := by
      have h1 : 0 ≤ Kc := hKc_nonneg
      nlinarith
    exact div_pos hnum hcpi_pos
  have hlog1 : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop 1)
  have hK1ev : ∀ᶠ d : ℕ in atTop, 1 ≤ ⌈c * Real.log d⌉₊ :=
    (tendsto_ceil_const_mul_log_atTop hc).eventually (eventually_ge_atTop 1)
  filter_upwards [hlog1, eventually_ge_atTop (1 : ℕ), hK1ev] with d hlogd hd1 hK1
  set K : ℕ := ⌈c * Real.log d⌉₊ with hKdef
  have hlogd0 : 0 ≤ Real.log (d : ℝ) := by linarith
  have hKle_d : ((K + 1 : ℕ) : ℝ) ≤ (c + 2) * Real.log (d : ℝ) := by
    have hceil : ((K : ℕ) : ℝ) < c * Real.log d + 1 := by
      rw [hKdef]
      exact Nat.ceil_lt_add_one (mul_nonneg hc.le hlogd0)
    have hcs : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rw [hcs]
    have hc0 : 0 ≤ c := hc.le
    have hdiff : (c + 2) * Real.log d - (c * Real.log d + 1 + 1)
        = 2 * (Real.log d - 1) := by ring
    have hnn : 0 ≤ 2 * (Real.log d - 1) := by
      have : 0 ≤ Real.log d - 1 := by linarith
      positivity
    linarith
  have hlog_le : Real.log (d : ℝ) ≤ Real.log (((d + 1 : ℕ) : ℝ)) := by
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hle : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
    exact Real.log_le_log hdpos hle
  have hlogD1 : 1 ≤ Real.log (((d + 1 : ℕ) : ℝ)) := le_trans hlogd hlog_le
  have hKleD : ((K + 1 : ℕ) : ℝ) ≤ (c + 2) * Real.log (((d + 1 : ℕ) : ℝ)) :=
    hKle_d.trans (mul_le_mul_of_nonneg_left hlog_le hc2)
  have hmon := piKWeightedSecondMoment_le_dlogd (ρ := ρ) (t := t) (C := C) ν K
    hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0
    hC hν_summ hρν hm_pos hcrit (d + 1)
  have hEnv := second_envelope_bound (d := d + 1) (by omega) hlogD1 hD0 hE0 hc.le
    (K := K) (hKc := rfl) hKleD
  have hWle : piKWeightedSecondMoment ρ hρpos ν K (d + 1) ≤
      ENNReal.ofReal (3 * (Kc * (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ))))) :=
    hmon.trans hEnv
  have hX_nonneg : 0 ≤ 3 * (Kc * (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ)))) := by
    have hDnonneg : 0 ≤ ((d + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hlogD_nonneg : 0 ≤ Real.log (((d + 1 : ℕ) : ℝ)) := by linarith
    positivity
  have hL2le := type_one_lintegral_length_sq_le_of_weighted hρpos hρ1 ν
    (K := K) (d := d + 1) hK1 hX_nonneg hWle
  have hL2_target : ∫⁻ Z, ((Z (d + 1)).length : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν K 1) ≤
      ENNReal.ofReal (C₁ * (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ)))) := by
    have heq : (3 * (Kc * (((d + 1 : ℕ) : ℝ) *
        Real.log (((d + 1 : ℕ) : ℝ))))) / ((1 - ρ⁻¹) * ρ⁻¹)
        = C₁ * (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ))) := by
      dsimp only [C₁]
      ring
    rwa [heq] at hL2le
  refine ⟨hL2_target, ?_⟩
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL2le
  have hBdiv_nonneg : 0 ≤ (3 * (Kc * (((d + 1 : ℕ) : ℝ) *
      Real.log (((d + 1 : ℕ) : ℝ))))) / ((1 - ρ⁻¹) * ρ⁻¹) :=
    div_nonneg hX_nonneg hcpi_pos.le
  rw [ENNReal.toReal_ofReal hBdiv_nonneg] at hto
  show ∫ Z, ((Z (d + 1)).length : ℝ) ^ 2
      ∂(bpTrajectoryTrunc ρ hρpos ν K 1) ≤ C₁ *
        (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ)))
  calc ∫ Z, ((Z (d + 1)).length : ℝ) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν K 1)
      = (∫⁻ Z, ((Z (d + 1)).length : ℝ≥0∞) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν K 1)).toReal :=
        integral_length_sq_bpTrajectoryTrunc ρ hρpos ν K 1 (d + 1)
    _ ≤ (3 * (Kc * (((d + 1 : ℕ) : ℝ) *
          Real.log (((d + 1 : ℕ) : ℝ))))) / ((1 - ρ⁻¹) * ρ⁻¹) := hto
    _ = C₁ * (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ))) := by
        dsimp only [C₁]
        ring

/-- Truncated survival probability as a real-measure event. -/
private lemma survTruncE_eq_measureReal {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (K d i : ℕ) :
    (survTruncE ρ hρ ν K d [i]).toReal =
      (bpTrajectoryTrunc ρ hρ ν K i).real {Z : ℕ → List ℕ | Z d ≠ []} := by
  rw [measureReal_def]
  have hset : {Z : ℕ → List ℕ | Z d ≠ []} =
      {Z : ℕ → List ℕ | (Z d).length ≠ 0} := by
    ext Z
    simp [List.length_eq_zero_iff]
  have hE : survTruncE ρ hρ ν K d [i] =
      bpTrajectoryTrunc ρ hρ ν K i {Z : ℕ → List ℕ | Z d ≠ []} := by
    unfold survTruncE bpTrajectoryTrunc
    rw [hset, measure_set_length_ne_zero_eq_lint]
  rw [hE]

/-- **Type-1 survival lower bound.** Combining the type-1 first-moment lower bound with
the `O(d log d)` second-moment bound and Cauchy–Schwarz gives
`survReal D 1 ≥ c / (D log D)` eventually for a fixed `c > 0`. -/
theorem eventually_survReal_type_one_ge {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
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
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ D : ℕ in atTop,
      c' / ((D : ℝ) * Real.log (D : ℝ)) ≤ survReal ρ hρpos ν D 1 := by
  have hρ1 : 1 < ρ := by rw [hρ]; linarith
  have htρ : t < ρ := by rw [hρ]; linarith
  obtain ⟨c1, hc1pos, hA⟩ := eventually_type_one_bpRowMass_ge (ρ := ρ) (t := t)
    (C := C) (c := c) hρpos ν ht htρ hC0 hc hclog hC hfin hν_summ hρν hm_pos hcrit
  obtain ⟨C1, hC1pos, hB⟩ := eventually_type_one_second_moment_le ν hm hρ hρpos ht1 ht ht2
    hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0 hc hC hν_summ hρν hm_pos hcrit
  refine ⟨c1 ^ 2 / C1, by positivity, ?_⟩
  have hlog1 : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop 1)
  have hQ : ∀ᶠ d : ℕ in atTop,
      (c1 ^ 2 / C1) /
          ((((d + 1 : ℕ) : ℝ)) * Real.log (((d + 1 : ℕ) : ℝ)))
        ≤ survReal ρ hρpos ν (d + 1) 1 := by
    filter_upwards [hA, hB, hlog1, eventually_ge_atTop (1 : ℕ)] with d hA_d hB_d hlogd hd1
    set K : ℕ := ⌈c * Real.log d⌉₊ with hKdef
    set Xval : ℝ := (((d + 1 : ℕ) : ℝ)) * Real.log (((d + 1 : ℕ) : ℝ)) with hXval
    let μtr : Measure (ℕ → List ℕ) := bpTrajectoryTrunc ρ hρpos ν K 1
    have : IsProbabilityMeasure μtr := by
      constructor
      dsimp only [μtr]
      unfold bpTrajectoryTrunc
      exact measure_univ
    have hlog_le : Real.log (d : ℝ) ≤ Real.log (((d + 1 : ℕ) : ℝ)) := by
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hle : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
      exact Real.log_le_log hdpos hle
    have hlogD1 : 1 ≤ Real.log (((d + 1 : ℕ) : ℝ)) := le_trans hlogd hlog_le
    have hXpos : 0 < Xval := by
      dsimp only [Xval]
      have hDpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      positivity
    have hBpos : 0 < C1 * Xval := mul_pos hC1pos hXpos
    -- lower bound on the single-type first moment
    have hrow_fin : bpRowMass ρ hρpos ν K (d + 1) 1 ≠ ⊤ := by
      have hrow := tsum_urnMatrixPowTrunc_le_rowBound (ρ := ρ) (t := t) (C := C)
        hρpos ν K hC (d + 1) 1
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa [bpRowMass] using hrow)
    have hInt_ge : c1 ≤ ∫ Z, ((Z (d + 1)).length : ℝ) ∂μtr := by
      have hto := ENNReal.toReal_mono hrow_fin hA_d
      rw [ENNReal.toReal_ofReal hc1pos.le] at hto
      rw [show (∫ Z, ((Z (d + 1)).length : ℝ) ∂μtr) =
          (bpRowMass ρ hρpos ν K (d + 1) 1).toReal by
        dsimp only [μtr]
        exact integral_length_bpTrajectoryTrunc ρ hρpos ν K 1 (d + 1)]
      exact hto
    -- integrability and Cauchy-Schwarz (Paley-Zygmund)
    have hL2_bound : ∫⁻ Z, ((Z (d + 1)).length : ℝ≥0∞) ^ 2 ∂μtr ≤
        ENNReal.ofReal (C1 * Xval) := by
      have h := hB_d.1
      simpa [K, Xval, μtr] using h
    have hIntSq_bound : ∫ Z, ((Z (d + 1)).length : ℝ) ^ 2 ∂μtr ≤ C1 * Xval := by
      have h := hB_d.2
      simpa [K, Xval, μtr] using h
    have hL2_fin : ∫⁻ Z, ((Z (d + 1)).length : ℝ≥0∞) ^ 2 ∂μtr < ⊤ :=
      lt_of_le_of_lt hL2_bound ENNReal.ofReal_lt_top
    have hint_sq : Integrable (fun Z : ℕ → List ℕ => ((Z (d + 1)).length : ℝ) ^ 2) μtr := by
      simpa [μtr] using integrable_length_sq_bpTrajectoryTrunc ρ hρpos ν K 1 (d + 1) hL2_fin
    have hPZ := sq_integral_le_meas_mul_sq_integral (μ := μtr)
      (X := fun Z : ℕ → List ℕ => ((Z (d + 1)).length : ℝ))
      (measurable_bpLengthReal (d + 1)) (fun Z => Nat.cast_nonneg _) hint_sq
    let P : ℝ := μtr.real {Z : ℕ → List ℕ | 0 < ((Z (d + 1)).length : ℝ)}
    have hPZ' : (∫ Z, ((Z (d + 1)).length : ℝ) ∂μtr) ^ 2 ≤
        P * ∫ Z, ((Z (d + 1)).length : ℝ) ^ 2 ∂μtr := by
      simpa [P] using hPZ
    have hP_nonneg : 0 ≤ P := measureReal_nonneg
    have hc1sq : c1 ^ 2 ≤ (∫ Z, ((Z (d + 1)).length : ℝ) ∂μtr) ^ 2 := by
      have h := mul_self_le_mul_self hc1pos.le hInt_ge
      simpa [sq] using h
    have hc1sq_PB : c1 ^ 2 ≤ P * (C1 * Xval) := by
      calc c1 ^ 2
          ≤ (∫ Z, ((Z (d + 1)).length : ℝ) ∂μtr) ^ 2 := hc1sq
        _ ≤ P * ∫ Z, ((Z (d + 1)).length : ℝ) ^ 2 ∂μtr := hPZ'
        _ ≤ P * (C1 * Xval) := mul_le_mul_of_nonneg_left hIntSq_bound hP_nonneg
    have hP_ge : c1 ^ 2 / (C1 * Xval) ≤ P := by
      rw [div_le_iff₀ hBpos]
      exact hc1sq_PB
    -- compare truncated survival to full survival
    have hP_eq : P = (survTruncE ρ hρpos ν K (d + 1) [1]).toReal := by
      have hset : {Z : ℕ → List ℕ | 0 < ((Z (d + 1)).length : ℝ)} =
          {Z : ℕ → List ℕ | Z (d + 1) ≠ []} := by
        ext Z
        constructor
        · intro h hzero
          simp only [Set.mem_ofPred_eq] at h
          rw [hzero] at h
          norm_num at h
        · intro hne
          have hlenne : (Z (d + 1)).length ≠ 0 := by
            simpa [List.length_eq_zero_iff] using hne
          exact_mod_cast Nat.pos_of_ne_zero hlenne
      dsimp only [P, μtr]
      rw [hset, ← survTruncE_eq_measureReal hρpos ν K (d + 1) 1]
    have hP_le_surv : P ≤ survReal ρ hρpos ν (d + 1) 1 := by
      rw [hP_eq]
      have hdomE := (surv_trunc_dom_full ρ hρpos ν K (d + 1)).2 [1] [1]
        (List.Sublist.refl [1])
      have hto := ENNReal.toReal_mono
        (survFullE_ne_top ρ hρpos ν (d + 1) [1]) hdomE
      simpa [survReal] using hto
    have hfrac_eq : c1 ^ 2 / (C1 * Xval) = (c1 ^ 2 / C1) / Xval := by
      field_simp [hC1pos.ne', hXpos.ne']
    rw [← hfrac_eq]
    exact hP_ge.trans hP_le_surv
  -- shift `d` to `D = d + 1`
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hQ
  refine ⟨N + 1, fun D hD => ?_⟩
  have hdN : N ≤ D - 1 := by omega
  have h := hN (D - 1) hdN
  have hDeq : D - 1 + 1 = D := by omega
  simpa [hDeq] using h

/-! ### Milestone 4A-5: type-1 truncated volume bounds -/

/-- Total truncated generation volume `∑_{d < D} |Z_d|` of a branching trajectory. -/
@[expose] noncomputable def bpVolume (D : ℕ) (Z : ℕ → List ℕ) : ℕ :=
  ∑ d ∈ Finset.range D, (Z d).length

lemma measurable_bpVolumeReal (D : ℕ) :
    Measurable fun Z : ℕ → List ℕ => ((bpVolume D Z : ℕ) : ℝ) := by
  have hEq : (fun Z : ℕ → List ℕ => ((bpVolume D Z : ℕ) : ℝ)) =
      fun Z => ∑ d ∈ Finset.range D, ((Z d).length : ℝ) := by
    funext Z
    simp [bpVolume, Nat.cast_sum]
  rw [hEq]
  exact Finset.measurable_sum _ fun d _ =>
    (Measurable.of_discrete (f := fun L : List ℕ => ((L.length : ℕ) : ℝ))).comp
      (measurable_pi_apply d)

lemma measurable_bpVolumeSqReal (D : ℕ) :
    Measurable fun Z : ℕ → List ℕ => ((bpVolume D Z : ℕ) : ℝ) ^ 2 :=
  (measurable_bpVolumeReal D).pow_const 2

/-- Truncated expectation matrix rows are monotone in the truncation level. -/
private lemma urnMatrixTrunc_mono_level {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {K1 K2 : ℕ} (hK : K1 ≤ K2) {i k : ℕ} (hi : i ≤ K1) (hk : k ≤ K1) :
    urnMatrixTrunc ρ hρ ν K1 i k ≤ urnMatrixTrunc ρ hρ ν K2 i k := by
  unfold urnMatrixTrunc
  rw [ite_eq_left ⟨hi, hk⟩]
  rw [ite_eq_left ⟨le_trans hi hK, le_trans hk hK⟩]

/-- Truncated row masses are monotone in the truncation level. -/
private lemma bpRowMass_mono_trunc {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {K1 K2 : ℕ} (hK : K1 ≤ K2) :
    ∀ (d i : ℕ), i ≤ K1 →
      bpRowMass ρ hρ ν K1 d i ≤ bpRowMass ρ hρ ν K2 d i := by
  intro d
  induction d with
  | zero =>
    intro i _
    have h0 : ∀ (K j : ℕ), bpRowMass ρ hρ ν K 0 j = 1 := by
      intro K j
      unfold bpRowMass
      simp only [urnMatrixPowTrunc_zero]
      rw [tsum_eq_single j]
      · simp
      · intro k hk
        simp [show ¬ j = k from fun h => hk h.symm]
    rw [h0, h0]
  | succ r ih =>
    intro i hi
    rw [bpRowMass_succ, bpRowMass_succ]
    refine tsum_le_tsum fun k => ?_
    by_cases hk : k ≤ K1
    · have hM := urnMatrixTrunc_mono_level hρ ν hK hi hk
      have hrow := ih k hk
      exact mul_le_mul' hM hrow
    · have hzeroM : urnMatrixTrunc ρ hρ ν K1 i k = 0 := by
        unfold urnMatrixTrunc
        rw [ite_eq_right (fun h => hk h.2)]
      rw [hzeroM, zero_mul]
      exact zero_le

/-- Type-`1` second-moment lintegral bound at a fixed truncation level `K`. -/
private lemma type_one_lintegral_length_sq_le_fixedK {m m₂ t ρ κ k1 a C : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    {K d : ℕ} (hK : 1 ≤ K) :
    ∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2 ∂(bpTrajectoryTrunc ρ hρpos ν K 1) ≤
      ENNReal.ofReal
        ((1 + (d : ℝ) * (C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2)) *
            ((K + 1 : ℕ) : ℝ) + C ^ 2 / (1 - t ^ 2 / ρ)) /
          ((1 - ρ⁻¹) * ρ⁻¹)) := by
  have hρ1 : 1 < ρ := by rw [hρ]; linarith
  let Dcoef : ℝ := C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2)
  let Ecoef : ℝ := C ^ 2 / (1 - t ^ 2 / ρ)
  let B : ℝ := 1 + (d : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ) + Ecoef
  have hD0 : 0 ≤ Dcoef := by
    dsimp only [Dcoef]
    have hmax : 0 ≤ max 1 (κ ^ 2) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hE0 : 0 ≤ Ecoef := by
    dsimp only [Ecoef]
    have hratio : t ^ 2 / ρ < 1 := (div_lt_one hρpos).mpr ht2
    exact div_nonneg (sq_nonneg C) (by linarith)
  have hB_nonneg : 0 ≤ B := by
    dsimp only [B]
    have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have hK0 : 0 ≤ ((K + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hprod : 0 ≤ (d : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ) :=
      mul_nonneg (mul_nonneg hd0 hD0) hK0
    linarith
  have hmon := piKWeightedSecondMoment_le_dlogd (ρ := ρ) (t := t) (C := C) ν K
    hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0
    hC hν_summ hρν hm_pos hcrit d
  have hRHS_eq : (1 : ℝ≥0∞) + ((d : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal Dcoef * ((K + 1 : ℕ) : ℝ≥0∞)) + ENNReal.ofReal Ecoef =
      ENNReal.ofReal B := by
    have hKcast : ((K + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((K + 1 : ℕ) : ℝ) :=
      (ENNReal.ofReal_natCast (K + 1)).symm
    have hdcast : ((d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) :=
      (ENNReal.ofReal_natCast d).symm
    rw [hKcast, hdcast, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    have h12 : ENNReal.ofReal (1 : ℝ) +
          ENNReal.ofReal ((d : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ))) =
        ENNReal.ofReal (1 + (d : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ))) := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity)]
    rw [h12]
    have hpos : 0 ≤ 1 + (d : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ)) := by positivity
    rw [← ENNReal.ofReal_add hpos hE0]
    congr 1
    dsimp only [B]
    ring
  have hWle : piKWeightedSecondMoment ρ hρpos ν K d ≤ ENNReal.ofReal B := by
    rw [← hRHS_eq]
    exact hmon
  have h := type_one_lintegral_length_sq_le_of_weighted hρpos hρ1 ν (K := K) (d := d)
    hK hB_nonneg hWle
  simpa [B, Dcoef, Ecoef] using h

/-- **Type-1 truncated volume second moment.** For `K = ⌈c log D⌉`,
`∫ (V_D^{(K)})² ≤ C D³ log D` eventually, with a uniform constant. -/
theorem eventually_type_one_bpVolume_sq_le {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ Cvol : ℝ, 0 < Cvol ∧ ∀ᶠ D : ℕ in atTop,
      (∫⁻ Z, (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)
        ≤ ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ)))) ∧
      (∫ Z, (((bpVolume D Z : ℕ) : ℝ)) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)
        ≤ Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
  have hρ1 : 1 < ρ := by rw [hρ]; linarith
  let Dcoef : ℝ := C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2)
  let Ecoef : ℝ := C ^ 2 / (1 - t ^ 2 / ρ)
  let Kc : ℝ := 1 + Ecoef + Dcoef * (c + 2)
  have hD0 : 0 ≤ Dcoef := by
    dsimp only [Dcoef]
    have hmax : 0 ≤ max 1 (κ ^ 2) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hE0 : 0 ≤ Ecoef := by
    dsimp only [Ecoef]
    have hratio : t ^ 2 / ρ < 1 := (div_lt_one hρpos).mpr ht2
    exact div_nonneg (sq_nonneg C) (by linarith)
  have hc2 : 0 ≤ c + 2 := by linarith
  have hKc_nonneg : 0 ≤ Kc := by
    dsimp only [Kc]
    have hprod : 0 ≤ Dcoef * (c + 2) := mul_nonneg hD0 hc2
    linarith
  have hcpi_pos : 0 < (1 - ρ⁻¹) * ρ⁻¹ := by
    have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
    exact mul_pos (sub_pos.mpr hr1) (inv_pos.mpr hρpos)
  have hKc_pos : 0 < Kc := by
    dsimp only [Kc]
    have hprod : 0 ≤ Dcoef * (c + 2) := mul_nonneg hD0 hc2
    linarith
  let Cvol : ℝ := Kc / ((1 - ρ⁻¹) * ρ⁻¹)
  refine ⟨Cvol, ?_, ?_⟩
  · dsimp only [Cvol]
    exact div_pos hKc_pos hcpi_pos
  have hlog1 : ∀ᶠ D : ℕ in atTop, 1 ≤ Real.log (D : ℝ) :=
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop 1)
  have hK1ev : ∀ᶠ D : ℕ in atTop, 1 ≤ ⌈c * Real.log D⌉₊ :=
    (tendsto_ceil_const_mul_log_atTop hc).eventually (eventually_ge_atTop 1)
  filter_upwards [hlog1, eventually_ge_atTop (1 : ℕ), hK1ev] with D hlogD hD1 hK1
  set K : ℕ := ⌈c * Real.log D⌉₊ with hKdef
  have hlogD0 : 0 ≤ Real.log (D : ℝ) := by linarith
  have hKle : ((K + 1 : ℕ) : ℝ) ≤ (c + 2) * Real.log (D : ℝ) := by
    have hceil : ((K : ℕ) : ℝ) < c * Real.log D + 1 := by
      rw [hKdef]
      exact Nat.ceil_lt_add_one (mul_nonneg hc.le hlogD0)
    have hcs : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rw [hcs]
    have hdiff : (c + 2) * Real.log D - (c * Real.log D + 1 + 1)
        = 2 * (Real.log D - 1) := by ring
    have hnn : 0 ≤ 2 * (Real.log D - 1) := by
      have : 0 ≤ Real.log D - 1 := by linarith
      positivity
    linarith
  have hterm_bound : ∀ r ∈ Finset.range D,
      ∫⁻ Z, ((Z r).length : ℝ≥0∞) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν K 1)
        ≤ ENNReal.ofReal (Cvol * ((D : ℝ) * Real.log (D : ℝ))) := by
    intro r hr
    have hrD : r ≤ D := Nat.le_of_lt (Finset.mem_range.mp hr)
    have hrD' : (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast hrD
    have hr_nonneg : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hKpos : 0 ≤ ((K + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hstep := type_one_lintegral_length_sq_le_fixedK ν hm hρ hρpos ht1 ht ht2
      hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0 hC hν_summ hρν hm_pos hcrit
      (K := K) (d := r) hK1
    refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
    have hnum_le : 1 + (r : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ) + Ecoef ≤
        Kc * ((D : ℝ) * Real.log (D : ℝ)) := by
      have h1 : (1 : ℝ) ≤ 1 * ((D : ℝ) * Real.log (D : ℝ)) := by
        have hDnonneg : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
        have hprod : 1 ≤ (D : ℝ) * Real.log (D : ℝ) := by
          have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
          nlinarith
        simpa using hprod
      have h2 : Ecoef ≤ Ecoef * ((D : ℝ) * Real.log (D : ℝ)) := by
        have hprod : 1 ≤ (D : ℝ) * Real.log (D : ℝ) := by
          have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
          nlinarith
        nlinarith [hE0]
      have h3 : (r : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ) ≤
          Dcoef * (c + 2) * ((D : ℝ) * Real.log (D : ℝ)) := by
        have hKr : (r : ℝ) * ((K + 1 : ℕ) : ℝ) ≤
            (D : ℝ) * ((c + 2) * Real.log (D : ℝ)) := by
          exact mul_le_mul hrD' hKle hKpos (Nat.cast_nonneg D)
        calc (r : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ)
            = Dcoef * ((r : ℝ) * ((K + 1 : ℕ) : ℝ)) := by ring
          _ ≤ Dcoef * ((D : ℝ) * ((c + 2) * Real.log (D : ℝ))) :=
              mul_le_mul_of_nonneg_left hKr hD0
          _ = Dcoef * (c + 2) * ((D : ℝ) * Real.log (D : ℝ)) := by ring
      have hsum := add_le_add (add_le_add h1 h3) h2
      dsimp only [Kc]
      calc 1 + (r : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ) + Ecoef
          ≤ 1 * ((D : ℝ) * Real.log (D : ℝ)) +
              Dcoef * (c + 2) * ((D : ℝ) * Real.log (D : ℝ)) +
              Ecoef * ((D : ℝ) * Real.log (D : ℝ)) := hsum
        _ = (1 + Ecoef + Dcoef * (c + 2)) * ((D : ℝ) * Real.log (D : ℝ)) := by ring
    have hdiv_le : (1 + (r : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ) + Ecoef) /
        ((1 - ρ⁻¹) * ρ⁻¹) ≤ Cvol * ((D : ℝ) * Real.log (D : ℝ)) := by
      rw [div_le_iff₀ hcpi_pos]
      calc 1 + (r : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ) + Ecoef
          ≤ Kc * ((D : ℝ) * Real.log (D : ℝ)) := hnum_le
        _ = Cvol * ((D : ℝ) * Real.log (D : ℝ)) * ((1 - ρ⁻¹) * ρ⁻¹) := by
            dsimp only [Cvol]
            field_simp [hcpi_pos.ne']
        _ = (Cvol * ((D : ℝ) * Real.log (D : ℝ))) * ((1 - ρ⁻¹) * ρ⁻¹) := by ring
    simpa [Dcoef, Ecoef] using hdiv_le
  -- pointwise Chebyshev/Cauchy–Schwarz for the volume
  have hpoint : ∀ Z : ℕ → List ℕ,
      (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 ≤
        (D : ℝ≥0∞) * ∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞) ^ 2 := by
    intro Z
    have hreal : ((((bpVolume D Z : ℕ) : ℝ)) ^ 2) ≤
        (D : ℝ) * ∑ r ∈ Finset.range D, (((Z r).length : ℝ) ^ 2) := by
      have hsum_eq : (((bpVolume D Z : ℕ) : ℝ)) =
          ∑ r ∈ Finset.range D, (((Z r).length : ℝ)) := by
        simp [bpVolume, Nat.cast_sum]
      rw [hsum_eq]
      have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.range D)
        (f := fun r : ℕ => ((Z r).length : ℝ))
      simpa using hsq
    calc (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        = ENNReal.ofReal ((((bpVolume D Z : ℕ) : ℝ)) ^ 2) := by
            rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal
            ((D : ℝ) * ∑ r ∈ Finset.range D, (((Z r).length : ℝ) ^ 2)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = (D : ℝ≥0∞) * ∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞) ^ 2 := by
          have hsum_of : ENNReal.ofReal
                (∑ r ∈ Finset.range D, (((Z r).length : ℝ) ^ 2)) =
              ∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞) ^ 2 := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => sq_nonneg _)]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          have hDcast : (D : ℝ≥0∞) = ENNReal.ofReal (D : ℝ) := by simp
          rw [hDcast, ← hsum_of, ← ENNReal.ofReal_mul (Nat.cast_nonneg D)]
  have hmeasL2 : ∀ r ∈ Finset.range D,
      Measurable fun Z : ℕ → List ℕ => ((Z r).length : ℝ≥0∞) ^ 2 := by
    intro r _
    exact ((Measurable.of_discrete
      (f := fun L : List ℕ => (L.length : ℝ≥0∞))).comp (measurable_pi_apply r)).pow_const 2
  have hint_vol : ∫⁻ Z, (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
      ∂(bpTrajectoryTrunc ρ hρpos ν K 1) ≤
      ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
    let μ := bpTrajectoryTrunc ρ hρpos ν K 1
    have hmono := lintegral_mono (μ := μ) (fun Z => hpoint Z)
    have hsum_int : ∫⁻ Z, (∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞) ^ 2) ∂μ =
        ∑ r ∈ Finset.range D, ∫⁻ Z, ((Z r).length : ℝ≥0∞) ^ 2 ∂μ :=
      lintegral_finsetSum (Finset.range D) hmeasL2
    have hsum_meas : Measurable fun Z : ℕ → List ℕ =>
        ∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞) ^ 2 :=
      Finset.measurable_sum _ hmeasL2
    calc ∫⁻ Z, (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 ∂μ
        ≤ ∫⁻ Z, (D : ℝ≥0∞) *
            (∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞) ^ 2) ∂μ := hmono
      _ = (D : ℝ≥0∞) *
            ∫⁻ Z, (∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞) ^ 2) ∂μ :=
          lintegral_const_mul _ hsum_meas
      _ = (D : ℝ≥0∞) *
            ∑ r ∈ Finset.range D, ∫⁻ Z, ((Z r).length : ℝ≥0∞) ^ 2 ∂μ := by
          rw [hsum_int]
      _ ≤ (D : ℝ≥0∞) *
            ∑ _r ∈ Finset.range D,
              ENNReal.ofReal (Cvol * ((D : ℝ) * Real.log (D : ℝ))) := by
          refine mul_le_mul' le_rfl (Finset.sum_le_sum ?_)
          intro r hr
          have := hterm_bound r hr
          simpa [μ] using this
      _ = ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hcastD : (D : ℝ≥0∞) = ENNReal.ofReal (D : ℝ) := by simp
          have hDnn : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
          calc (D : ℝ≥0∞) * ((D : ℝ≥0∞) *
                ENNReal.ofReal (Cvol * ((D : ℝ) * Real.log (D : ℝ))))
              = (ENNReal.ofReal (D : ℝ) * ENNReal.ofReal (D : ℝ)) *
                  ENNReal.ofReal (Cvol * ((D : ℝ) * Real.log (D : ℝ))) := by
                  rw [hcastD]
                  exact (mul_assoc _ _ _).symm
            _ = ENNReal.ofReal ((D : ℝ) * (D : ℝ)) *
                  ENNReal.ofReal (Cvol * ((D : ℝ) * Real.log (D : ℝ))) := by
                  rw [← ENNReal.ofReal_mul hDnn]
            _ = ENNReal.ofReal (((D : ℝ) * (D : ℝ)) *
                  (Cvol * ((D : ℝ) * Real.log (D : ℝ)))) := by
                  rw [← ENNReal.ofReal_mul (mul_nonneg hDnn hDnn)]
            _ = ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
                  congr 1
                  ring
  have hInt_real_eq : ∫ Z, (((bpVolume D Z : ℕ)) : ℝ) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν K 1) =
      (∫⁻ Z, (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν K 1)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun Z : ℕ → List ℕ => sq_nonneg (((bpVolume D Z : ℕ)) : ℝ))
      (measurable_bpVolumeSqReal D).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun Z => ?_
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine ⟨by simpa [K] using hint_vol, ?_⟩
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hint_vol
  rw [ENNReal.toReal_ofReal (by
    have hCvol_nn : 0 ≤ Cvol := div_nonneg hKc_nonneg hcpi_pos.le
    have hDnn : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
    have hlog_nn : 0 ≤ Real.log (D : ℝ) := hlogD0
    have hD3 : 0 ≤ (D : ℝ) ^ 3 := pow_nonneg hDnn 3
    positivity)] at hto
  rw [hInt_real_eq]
  simpa [K] using hto

/-- Integrability of the generation-`d` population for a single truncated type. -/
private lemma integrable_length_bpTrajectoryTrunc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K i d : ℕ) (hfin : bpRowMass ρ hρ ν K d i ≠ ⊤) :
    Integrable (fun Z : ℕ → List ℕ => ((Z d).length : ℝ))
      (bpTrajectoryTrunc ρ hρ ν K i) := by
  refine ⟨(measurable_bpLengthReal d).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z : ℕ → List ℕ =>
    Nat.cast_nonneg (Z d).length)]
  have hcongr : (fun Z : ℕ → List ℕ => ENNReal.ofReal (((Z d).length : ℕ) : ℝ)) =
      fun Z : ℕ → List ℕ => ((Z d).length : ℝ≥0∞) := by
    funext Z
    exact ENNReal.ofReal_natCast (Z d).length
  rw [hcongr, bpTrajectoryTrunc_length]
  simpa [bpRowMass] using lt_top_iff_ne_top.mpr hfin

/-- **Type-1 truncated volume first moment.** For `K = ⌈c log D⌉`, eventually
`E_1[V_D^{(K)}] ≥ c' D` for a uniform `c' > 0`. -/
theorem eventually_type_one_bpVolume_first_moment_ge {ρ t C c : ℝ} (hρpos : 0 < ρ)
    (ν : PMF ℕ) (ht : 1 ≤ t) (htρ : t < ρ) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρpos ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ D : ℕ in atTop,
      c' * (D : ℝ) ≤
        ∫ Z, (((bpVolume D Z : ℕ) : ℝ))
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) := by
  obtain ⟨c1, hc1pos, hA⟩ := eventually_type_one_bpRowMass_ge (ρ := ρ) (t := t)
    (C := C) (c := c) hρpos ν ht htρ hC0 hc hclog hC hfin hν_summ hρν hm_pos hcrit
  have hA' := Filter.eventually_atTop.mp hA
  obtain ⟨N, hN⟩ := hA'
  have hK1ev : ∀ᶠ d : ℕ in atTop, 1 ≤ ⌈c * Real.log d⌉₊ :=
    (tendsto_ceil_const_mul_log_atTop hc).eventually (eventually_ge_atTop 1)
  obtain ⟨NK, hNK⟩ := Filter.eventually_atTop.mp hK1ev
  let L : ℕ := max (max N NK) 1
  have hL_ge_N : N ≤ L := le_trans (le_max_left N NK) (le_max_left _ _)
  have hL_ge_NK : NK ≤ L := le_trans (le_max_right N NK) (le_max_left _ _)
  have hL1 : 1 ≤ L := le_max_right _ _
  refine ⟨c1 / 2, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 * (L + 2) + 2, fun D hD => ?_⟩
  set K : ℕ := ⌈c * Real.log D⌉₊ with hKdef
  have hK_mem : 1 ≤ K := by
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hlogD_nonneg : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
    have hneg : 0 < c * Real.log (D : ℝ) := by
      rcases lt_or_eq_of_le hlogD_nonneg with hlt | heq
      · positivity
      · exfalso
        -- D > 1 since D > 2*(L+2)+2 ≥ 4, so log D > 0
        have hDgt1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 1 < D)
        have := Real.log_pos hDgt1
        linarith
    exact Nat.ceil_pos.mpr hneg
  -- integral of volume = sum of generation means
  have hInt_eq : ∫ Z, (((bpVolume D Z : ℕ) : ℝ))
        ∂(bpTrajectoryTrunc ρ hρpos ν K 1) =
      ∑ r ∈ Finset.range D,
        (bpRowMass ρ hρpos ν K r 1).toReal := by
    have hfun_eq : (fun Z : ℕ → List ℕ => (((bpVolume D Z : ℕ) : ℝ))) =
        fun Z => ∑ r ∈ Finset.range D, ((Z r).length : ℝ) := by
      funext Z
      simp [bpVolume, Nat.cast_sum]
    rw [hfun_eq]
    rw [MeasureTheory.integral_finsetSum (Finset.range D)]
    · refine Finset.sum_congr rfl fun r _ => ?_
      exact integral_length_bpTrajectoryTrunc ρ hρpos ν K 1 r
    · intro r _
      have hrow := tsum_urnMatrixPowTrunc_le_rowBound (ρ := ρ) (t := t) (C := C)
        hρpos ν K hC r 1
      have hfinr : bpRowMass ρ hρpos ν K r 1 ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa [bpRowMass] using hrow)
      exact integrable_length_bpTrajectoryTrunc ρ hρpos ν K 1 r hfinr
  rw [hInt_eq]
  -- lower bound on the sum over generations r = m + 1 for m in [L, D-2]
  have hsum_lower : ∑ r ∈ Finset.Icc (L + 1) (D - 1),
        (bpRowMass ρ hρpos ν K r 1).toReal ≥
      ((D - 1 - (L + 1) + 1 : ℕ) : ℝ) * c1 := by
    have hterm : ∀ r ∈ Finset.Icc (L + 1) (D - 1),
        c1 ≤ (bpRowMass ρ hρpos ν K r 1).toReal := by
      intro r hr
      obtain ⟨hrlo, hrhi⟩ := Finset.mem_Icc.mp hr
      have hm_lo : L ≤ r - 1 := by omega
      have hm_hi : r - 1 ≤ D - 2 := by omega
      let m : ℕ := r - 1
      have hmN : N ≤ m := le_trans hL_ge_N hm_lo
      have hmNK : NK ≤ m := le_trans hL_ge_NK hm_lo
      have hm1 : 1 ≤ m := le_trans hL1 hm_lo
      have hA_m := hN m hmN
      have hK_m1 : 1 ≤ ⌈c * Real.log m⌉₊ := hNK m hmNK
      have hm_le_D : m ≤ D := by omega
      have hlogm_le : Real.log (m : ℝ) ≤ Real.log (D : ℝ) := by
        have hpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hle : (m : ℝ) ≤ (D : ℝ) := by exact_mod_cast hm_le_D
        exact Real.log_le_log hpos hle
      have hKmK : ⌈c * Real.log m⌉₊ ≤ K := by
        rw [hKdef]
        exact Nat.ceil_mono (mul_le_mul_of_nonneg_left hlogm_le hc.le)
      have hm_trunc := bpRowMass_mono_trunc hρpos ν hKmK (m + 1) 1 hK_m1
      have hrm : m + 1 = r := by omega
      rw [← hrm]
      have hrow_le : ENNReal.ofReal c1 ≤ bpRowMass ρ hρpos ν K (m + 1) 1 :=
        hA_m.trans hm_trunc
      have hrow := tsum_urnMatrixPowTrunc_le_rowBound (ρ := ρ) (t := t) (C := C)
        hρpos ν K hC (m + 1) 1
      have hfinr : bpRowMass ρ hρpos ν K (m + 1) 1 ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa [bpRowMass] using hrow)
      have hto := ENNReal.toReal_mono hfinr hrow_le
      simpa [ENNReal.toReal_ofReal hc1pos.le] using hto
    calc ∑ r ∈ Finset.Icc (L + 1) (D - 1),
          (bpRowMass ρ hρpos ν K r 1).toReal
        = ∑ _r ∈ Finset.Icc (L + 1) (D - 1), c1 +
            ∑ r ∈ Finset.Icc (L + 1) (D - 1),
              ((bpRowMass ρ hρpos ν K r 1).toReal - c1) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            ring
      _ ≥ ∑ _r ∈ Finset.Icc (L + 1) (D - 1), c1 := by
            have hnn : 0 ≤ ∑ r ∈ Finset.Icc (L + 1) (D - 1),
                ((bpRowMass ρ hρpos ν K r 1).toReal - c1) :=
              Finset.sum_nonneg fun r hr => sub_nonneg.mpr (hterm r hr)
            linarith
      _ = ((D - 1 - (L + 1) + 1 : ℕ) : ℝ) * c1 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.Icc (L + 1) (D - 1)).card =
                D - 1 - (L + 1) + 1 := by
              rw [Nat.card_Icc]
              omega
            rw [hcard]
  have hsum_le_range : ∑ r ∈ Finset.Icc (L + 1) (D - 1),
        (bpRowMass ρ hρpos ν K r 1).toReal ≤
      ∑ r ∈ Finset.range D, (bpRowMass ρ hρpos ν K r 1).toReal := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro r hr
      have := (Finset.mem_Icc.mp hr).2
      exact Finset.mem_range.mpr (by omega)
    · intro r _ _
      exact ENNReal.toReal_nonneg
  have hcard_ge : ((D - 1 - (L + 1) + 1 : ℕ) : ℝ) ≥ (D : ℝ) / 2 := by
    have hnat : D ≤ 2 * (D - 1 - (L + 1) + 1) := by omega
    have hreal : (D : ℝ) ≤ 2 * ((D - 1 - (L + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hmul_ge : (D : ℝ) / 2 * c1 ≤
      ∑ r ∈ Finset.range D, (bpRowMass ρ hρpos ν K r 1).toReal := by
    calc (D : ℝ) / 2 * c1
        ≤ ((D - 1 - (L + 1) + 1 : ℕ) : ℝ) * c1 :=
          mul_le_mul_of_nonneg_right hcard_ge hc1pos.le
      _ ≤ ∑ r ∈ Finset.Icc (L + 1) (D - 1),
            (bpRowMass ρ hρpos ν K r 1).toReal := hsum_lower
      _ ≤ ∑ r ∈ Finset.range D, (bpRowMass ρ hρpos ν K r 1).toReal := hsum_le_range
  calc (c1 / 2) * (D : ℝ) = (D : ℝ) / 2 * c1 := by ring
    _ ≤ ∑ r ∈ Finset.range D, (bpRowMass ρ hρpos ν K r 1).toReal := hmul_ge

/-! ### Milestone 4C-1: finite-product Chebyshev bound -/

/-- **I.i.d. Chebyshev lower-tail bound.** For `M` independent copies of the type-`1`
truncated process, if the single-copy truncated volume has mean at least `c D` and second
moment at most `C D³ log D`, then the sum is at least `c M D / 2` except with probability
at most `4 C D log D / (c² M)`. -/
private lemma chebyshev_iid_bpVolume {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {K D M : ℕ} (hM : 0 < M) (hD : 0 < D) {c C : ℝ} (hc : 0 < c)
    (hmean : c * (D : ℝ) ≤
      ∫ Z, (((bpVolume D Z : ℕ) : ℝ))
        ∂(bpTrajectoryTrunc ρ hρ ν K 1))
    (hmem : MemLp (fun Z : ℕ → List ℕ => (((bpVolume D Z : ℕ) : ℝ))) 2
      (bpTrajectoryTrunc ρ hρ ν K 1))
    (hsq : (∫ Z, ((((bpVolume D Z : ℕ) : ℝ)) ^ 2)
        ∂(bpTrajectoryTrunc ρ hρ ν K 1)) ≤ C * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) :
    (Measure.pi (fun _ : Fin M => bpTrajectoryTrunc ρ hρ ν K 1)).real
      {ω : Fin M → (ℕ → List ℕ) |
        (∑ j : Fin M, (((bpVolume D (ω j) : ℕ) : ℝ))) ≤
          (c * (M : ℝ) * (D : ℝ)) / 2}
      ≤ 4 * C * (D : ℝ) * Real.log (D : ℝ) / (c ^ 2 * (M : ℝ)) := by
  let μ1 : Measure (ℕ → List ℕ) := bpTrajectoryTrunc ρ hρ ν K 1
  let Ω := Fin M → (ℕ → List ℕ)
  let μM : Measure Ω := Measure.pi (fun _ : Fin M => μ1)
  let V : (ℕ → List ℕ) → ℝ := fun Z => (((bpVolume D Z : ℕ) : ℝ))
  let X : Ω → ℝ := fun ω => ∑ j : Fin M, V (ω j)
  have hμ1_prob : IsProbabilityMeasure μ1 := by
    constructor
    dsimp only [μ1]
    unfold bpTrajectoryTrunc
    exact measure_univ
  have : IsProbabilityMeasure μ1 := hμ1_prob
  have hVint : Integrable V μ1 := hmem.integrable (by norm_num)
  have hcoord_int : ∀ j : Fin M, Integrable (fun ω : Ω => V (ω j)) μM := by
    intro j
    exact MeasureTheory.integrable_comp_eval (μ := fun _ : Fin M => μ1) (i := j) hVint
  have hmean_pi : (∫ ω, X ω ∂μM) = (M : ℝ) * (∫ Z, V Z ∂μ1) := by
    change ∫ ω : Ω, (∑ j : Fin M, V (ω j)) ∂μM = (M : ℝ) * ∫ Z, V Z ∂μ1
    rw [show (fun ω : Ω => ∑ j : Fin M, V (ω j)) =
        fun ω => ∑ j ∈ (Finset.univ : Finset (Fin M)), V (ω j) by
      funext ω; simp]
    rw [MeasureTheory.integral_finsetSum (Finset.univ)]
    · have hsingle : ∀ j : Fin M,
          (∫ ω : Ω, V (ω j) ∂μM) = ∫ Z, V Z ∂μ1 := fun j =>
        MeasureTheory.integral_comp_eval (μ := fun _ : Fin M => μ1) (i := j)
          (measurable_bpVolumeReal D).aestronglyMeasurable
      simp_rw [hsingle]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · exact fun j _ => hcoord_int j
  have hXint_ge : (M : ℝ) * (c * (D : ℝ)) ≤ ∫ ω, X ω ∂μM := by
    rw [hmean_pi]
    exact mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg M)
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hMP_eval : ∀ j : Fin M,
      MeasurePreserving (fun ω : Ω => ω j) μM μ1 := fun j =>
    measurePreserving_eval (fun _ : Fin M => μ1) j
  have hMemLp_coord : ∀ j : Fin M, MemLp (fun ω : Ω => V (ω j)) 2 μM := fun j =>
    hmem.comp_measurePreserving (hMP_eval j)
  have hVar_sum : ProbabilityTheory.variance X μM =
      (M : ℝ) * ProbabilityTheory.variance V μ1 := by
    have h := ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin M => μ1)
      (X := fun _ => V) (fun _ => hmem)
    have heq : X = (∑ i : Fin M, fun ω : Ω => V (ω i)) := by
      funext ω
      simp [X, Finset.sum_apply]
    rw [heq]
    dsimp only [μM]
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hVar_single_le : ProbabilityTheory.variance V μ1 ≤
      ∫ Z, (V Z) ^ 2 ∂μ1 :=
    ProbabilityTheory.variance_le_expectation_sq (μ := μ1) (X := V)
      (measurable_bpVolumeReal D).aestronglyMeasurable
  have hVar_le : ProbabilityTheory.variance X μM ≤
      (M : ℝ) * (C * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
    calc ProbabilityTheory.variance X μM
        = (M : ℝ) * ProbabilityTheory.variance V μ1 := hVar_sum
      _ ≤ (M : ℝ) * (∫ Z, (V Z) ^ 2 ∂μ1) :=
          mul_le_mul_of_nonneg_left hVar_single_le (Nat.cast_nonneg M)
      _ ≤ (M : ℝ) * (C * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) :=
          mul_le_mul_of_nonneg_left (by simpa [V, μ1] using hsq) (Nat.cast_nonneg M)
  have memLp_sum_finset : ∀ s : Finset (Fin M),
      MemLp (fun ω : Ω => ∑ j ∈ s, V (ω j)) 2 μM := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
    | insert a s ha ih =>
        have heq : (fun ω : Ω => ∑ j ∈ insert a s, V (ω j)) =
            fun ω => V (ω a) + ∑ j ∈ s, V (ω j) := by
          funext ω
          rw [Finset.sum_insert ha]
        rw [heq]
        exact (hMemLp_coord a).add ih
  have hXmem : MemLp X 2 μM := by
    have h := memLp_sum_finset Finset.univ
    simpa [X, Finset.sum_apply] using h
  let t : ℝ := c * (M : ℝ) * (D : ℝ) / 2
  have htpos : 0 < t := by
    dsimp only [t]
    positivity
  have hsub : {ω : Ω | X ω ≤ t} ⊆
      {ω : Ω | t ≤ |X ω - ∫ ω, X ω ∂μM|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hω' : X ω ≤ c * (M : ℝ) * (D : ℝ) / 2 := by simpa [t] using hω
    have hmean_ge : c * (M : ℝ) * (D : ℝ) ≤ ∫ ω, X ω ∂μM := by
      have := hXint_ge
      have hEq : (M : ℝ) * (c * (D : ℝ)) = c * (M : ℝ) * (D : ℝ) := by ring
      linarith
    have hle : t ≤ (∫ ω, X ω ∂μM) - X ω := by
      have ht_eq : t = c * (M : ℝ) * (D : ℝ) / 2 := rfl
      linarith
    have hnonneg : 0 ≤ (∫ ω, X ω ∂μM) - X ω := le_trans htpos.le hle
    have hsub_eq : X ω - ∫ ω, X ω ∂μM = -((∫ ω, X ω ∂μM) - X ω) := by ring
    rw [hsub_eq, abs_neg, abs_of_nonneg hnonneg]
    exact hle
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (μ := μM) hXmem (c := t) htpos
  have hreal_le : μM.real {ω : Ω | X ω ≤ t} ≤
      ProbabilityTheory.variance X μM / t ^ 2 := by
    calc μM.real {ω : Ω | X ω ≤ t}
        ≤ μM.real {ω : Ω | t ≤ |X ω - ∫ ω, X ω ∂μM|} := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ = (μM {ω : Ω | t ≤ |X ω - ∫ ω, X ω ∂μM|}).toReal := rfl
      _ ≤ (ENNReal.ofReal (ProbabilityTheory.variance X μM / t ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = ProbabilityTheory.variance X μM / t ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg X μM)
            (sq_nonneg t))
  refine hreal_le.trans ?_
  have hdiv : ProbabilityTheory.variance X μM / t ^ 2 ≤
      ((M : ℝ) * (C * ((D : ℝ) ^ 3 * Real.log (D : ℝ)))) / t ^ 2 :=
    div_le_div_of_nonneg_right hVar_le (sq_nonneg t)
  refine hdiv.trans_eq ?_
  dsimp only [t]
  field_simp [hc.ne', hMposR.ne', hDposR.ne']
  ring

/-- Finite second moment of `bpVolume` from a finite `ℝ≥0∞` lintegral of its square. -/
private lemma memLp_bpVolume_two_of_lintegral_lt {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {K D : ℕ}
    (hfin : ∫⁻ Z, (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρ ν K 1) < ⊤) :
    MemLp (fun Z : ℕ → List ℕ => (((bpVolume D Z : ℕ) : ℝ))) 2
      (bpTrajectoryTrunc ρ hρ ν K 1) := by
  rw [memLp_two_iff_integrable_sq (measurable_bpVolumeReal D).aestronglyMeasurable]
  refine ⟨(measurable_bpVolumeSqReal D).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z : ℕ → List ℕ =>
    sq_nonneg (((bpVolume D Z : ℕ) : ℝ)))]
  have hcongr : (fun Z : ℕ → List ℕ => ENNReal.ofReal
        ((((bpVolume D Z : ℕ) : ℝ)) ^ 2)) =
      fun Z : ℕ → List ℕ => (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 := by
    funext Z
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hcongr]
  exact hfin

/-- **Instantiated i.i.d. Chebyshev bound** for the type-1 truncated branching process
at truncation `K = ⌈c log D⌉`, uniform in `M ≥ 1`. -/
theorem eventually_chebyshev_iid_bpVolume {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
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
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ᶠ D : ℕ in atTop, ∀ {M : ℕ}, 0 < M →
      (Measure.pi
          (fun _ : Fin M =>
            bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)).real
        {ω : Fin M → (ℕ → List ℕ) |
          (∑ j : Fin M, (((bpVolume D (ω j) : ℕ) : ℝ))) ≤
            (c₀ * (M : ℝ) * (D : ℝ)) / 2}
        ≤ 4 * C₀ * (D : ℝ) * Real.log (D : ℝ) / (c₀ ^ 2 * (M : ℝ)) := by
  have htρ : t < ρ := by rw [hρ]; linarith
  obtain ⟨c₀, hc₀pos, hMeanEv⟩ := eventually_type_one_bpVolume_first_moment_ge
    (ρ := ρ) (t := t) (C := C) (c := c) hρpos ν ht htρ hC0 hc hclog hC hfin hν_summ
    hρν hm_pos hcrit
  obtain ⟨C₀, hC₀pos, hSqEv⟩ := eventually_type_one_bpVolume_sq_le ν hm hρ hρpos ht1 ht ht2
    hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0 hc hC hν_summ hρν hm_pos hcrit
  refine ⟨c₀, C₀, hc₀pos, hC₀pos, ?_⟩
  filter_upwards [hMeanEv, hSqEv, eventually_ge_atTop (1 : ℕ)] with D hMeanD hSqD hD1
  intro M hM
  have hDpos : 0 < D := by omega
  have hsq : (∫ Z, ((((bpVolume D Z : ℕ) : ℝ)) ^ 2)
      ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)) ≤
      C₀ * ((D : ℝ) ^ 3 * Real.log (D : ℝ)) := hSqD.2
  have hL2_fin : ∫⁻ Z, (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) < ⊤ :=
    lt_of_le_of_lt hSqD.1 ENNReal.ofReal_lt_top
  have hmem := memLp_bpVolume_two_of_lintegral_lt hρpos ν hL2_fin
  exact chebyshev_iid_bpVolume hρpos ν hM hDpos hc₀pos hMeanD hmem hsq

/-! ### Milestone 4B-2: total-local-time bounds and root-loop-time tail -/

/-- Expected truncated total local time of the branching process up to generation `D`. -/
theorem lintegral_bpTrajectory_range_sum_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (k D : ℕ) :
    ∫⁻ Z, (∑ d ∈ Finset.range D, ((Z d).sum : ℝ≥0∞))
        ∂(bpTrajectory ρ hρ ν k) ≤
      ENNReal.ofReal
        ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := by
  have hm : ∀ d ∈ Finset.range D,
      Measurable fun Z : ℕ → List ℕ => ((Z d).sum : ℝ≥0∞) := by
    intro d _
    exact (Measurable.of_discrete (f := fun L : List ℕ => (L.sum : ℝ≥0∞))).comp
      (measurable_pi_apply d)
  rw [MeasureTheory.lintegral_finsetSum (Finset.range D) hm]
  set C : ℝ := ρ ^ (k + 1) / (ρ - 1) ^ 2 with hC
  calc (∑ d ∈ Finset.range D,
        ∫⁻ Z, ((Z d).sum : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν k))
      ≤ ∑ _d ∈ Finset.range D, ENNReal.ofReal C := by
        exact Finset.sum_le_sum fun d _ =>
          critical_bp_expected_localTime_le hρ hν_summ hν_pos hcrit d k
    _ = ENNReal.ofReal ((D : ℝ) * C) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg D)]


/-- Finite-horizon total-local-time tail for the branching process, via Markov and the
critical generation-local-time bound. -/
theorem bpTrajectory_range_sum_gt_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    {k n D : ℕ} (hkn : k < n) :
    (bpTrajectory ρ hρ ν k).real
        {Z : ℕ → List ℕ | n < k + 2 * ∑ d ∈ Finset.range D, (Z d).sum}
      ≤ (2 / ((n - k : ℕ) : ℝ)) *
          ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := by
  let μ := bpTrajectory ρ hρ ν k
  let S : (ℕ → List ℕ) → ℕ := fun Z => ∑ d ∈ Finset.range D, (Z d).sum
  let ε : ℝ≥0∞ := ENNReal.ofReal (((n - k : ℕ) : ℝ) / 2)
  have hmS' : Measurable fun Z : ℕ → List ℕ => (S Z : ℝ≥0∞) := by
    have hEq : (fun Z : ℕ → List ℕ => (S Z : ℝ≥0∞)) =
        fun Z => ∑ d ∈ Finset.range D, ((Z d).sum : ℝ≥0∞) := by
      funext Z
      simp [S, Nat.cast_sum]
    rw [hEq]
    exact Finset.measurable_sum _ fun d _ =>
      (Measurable.of_discrete (f := fun L : List ℕ => (L.sum : ℝ≥0∞))).comp
        (measurable_pi_apply d)
  have hε_nonneg : 0 ≤ ((n - k : ℕ) : ℝ) / 2 := by positivity
  have hε_ne_zero : ε ≠ 0 := by
    have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hkn
    unfold ε
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hε_ne_top : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {Z : ℕ → List ℕ | n < k + 2 * S Z} ⊆
      {Z : ℕ → List ℕ | ε ≤ (S Z : ℝ≥0∞)} := by
    intro Z hZ
    have hlt : n - k < 2 * S Z := by
      have hZ' : k + (n - k) < k + 2 * S Z := by
        rwa [Nat.add_sub_of_le hkn.le]
      omega
    have hlt_real : ((n - k : ℕ) : ℝ) / 2 < (S Z : ℝ) := by
      have hcast : ((n - k : ℕ) : ℝ) < 2 * (S Z : ℝ) := by exact_mod_cast hlt
      linarith
    exact (ENNReal.ofReal_le_ofReal hlt_real.le).trans_eq (ENNReal.ofReal_natCast (S Z))
  have hint : ∫⁻ Z, ((S Z : ℝ≥0∞)) ∂μ ≤
      ENNReal.ofReal ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := by
    have hEq : (fun Z : ℕ → List ℕ => (S Z : ℝ≥0∞)) =
        fun Z => ∑ d ∈ Finset.range D, ((Z d).sum : ℝ≥0∞) := by
      funext Z
      simp [S, Nat.cast_sum]
    change ∫⁻ Z, (S Z : ℝ≥0∞) ∂μ ≤ _
    calc ∫⁻ Z, (S Z : ℝ≥0∞) ∂μ
        = ∫⁻ Z, (∑ d ∈ Finset.range D, ((Z d).sum : ℝ≥0∞)) ∂μ := by rw [hEq]
      _ ≤ ENNReal.ofReal ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) :=
          lintegral_bpTrajectory_range_sum_le hρ hν_summ hν_pos hcrit k D
  have hmark : ε * μ {Z : ℕ → List ℕ | ε ≤ (S Z : ℝ≥0∞)} ≤
      ENNReal.ofReal ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) :=
    (mul_meas_ge_le_lintegral hmS' ε).trans hint
  have hmul : ε * μ {Z : ℕ → List ℕ | n < k + 2 * S Z} ≤
      ENNReal.ofReal ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := by
    calc ε * μ {Z : ℕ → List ℕ | n < k + 2 * S Z}
        ≤ ε * μ {Z : ℕ → List ℕ | ε ≤ (S Z : ℝ≥0∞)} :=
          mul_le_mul' le_rfl (measure_mono hsub)
      _ ≤ ENNReal.ofReal ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := hmark
  have hμE_fin : μ {Z : ℕ → List ℕ | n < k + 2 * S Z} ≠ ⊤ := by
    have hprob : μ Set.univ = 1 := by
      change (bpTrajectory ρ hρ ν k) Set.univ = 1
      unfold bpTrajectory
      exact measure_univ
    have hle : μ {Z : ℕ → List ℕ | n < k + 2 * S Z} ≤ 1 := by
      have hle0 : μ {Z : ℕ → List ℕ | n < k + 2 * S Z} ≤ μ Set.univ :=
        measure_mono (Set.subset_univ _ :
          {Z : ℕ → List ℕ | n < k + 2 * S Z} ⊆ (Set.univ : Set (ℕ → List ℕ)))
      simpa [hprob] using hle0
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hC_nonneg : 0 ≤ ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := by
    have hρ1 : 1 < ρ := by rw [hcrit]; linarith
    have hden : 0 < (ρ - 1) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε_nonneg,
    ENNReal.toReal_ofReal hC_nonneg] at hto
  have hnkpos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hkn
  rw [measureReal_def]
  calc (μ {Z : ℕ → List ℕ | n < k + 2 * S Z}).toReal
      ≤ ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) / (((n - k : ℕ) : ℝ) / 2) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
    _ = (2 / ((n - k : ℕ) : ℝ)) *
          ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := by
        field_simp [hnkpos.ne']


/-- If the `k`-th root-loop crossing time is at most `n`, then at least `k` root loops
occurred by time `n`. -/
lemma rootLoopCount_ge_of_rootLoopTime_le {x : ℕ → TBRWState} {k n : ℕ}
    (h : rootLoopTime x k ≤ (n : WithTop ℕ)) : k ≤ rootLoopCount x n := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h)
  have hle : t ≤ n := WithTop.coe_le_coe.mp (by rwa [← ht] at h)
  have hcount := rootLoopCount_rootLoopTime ht.symm
  rw [← hcount]
  exact rootLoopCount_mono x hle

/-- Survival probability as a real-measure event for the branching trajectory. -/
lemma survReal_eq_measureReal {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) :
    survReal ρ hρ ν d i =
      (bpTrajectory ρ hρ ν i).real {Z : ℕ → List ℕ | Z d ≠ []} := by
  rw [measureReal_def, survReal]
  have hset : {Z : ℕ → List ℕ | Z d ≠ []} =
      {Z : ℕ → List ℕ | (Z d).length ≠ 0} := by
    ext Z
    simp [List.length_eq_zero_iff]
  have hE : survFullE ρ hρ ν d [i] =
      bpTrajectory ρ hρ ν i {Z : ℕ → List ℕ | Z d ≠ []} := by
    unfold survFullE bpTrajectory
    rw [hset, measure_set_length_ne_zero_eq_lint]
  rw [hE]

/-- **Root-loop-time tail.** At criticality, for `k < n`, the probability that fewer
than `k` root loops have occurred by time `n` is bounded by the depth-`D` branching
survival probability plus the Markov bound on the truncated total local time. -/
theorem tbrwTrajectory_rootLoopCount_lt_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    {k n D : ℕ} (hkn : k < n) :
    (tbrwTrajectory ρ ν {x : ℕ → TBRWState | rootLoopCount x n < k}).toReal
      ≤ survReal ρ hρ ν D k +
        (2 / ((n - k : ℕ) : ℝ)) *
          ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := by
  have hmean_lt : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ := by
    rw [hcrit]; linarith
  let μ := urnArrayMeasure ρ hρ ν
  let μbp := bpTrajectory ρ hρ ν k
  let S : (List ℕ → ℕ → UrnState × ℕ) → ℕ :=
    fun U => ∑ d ∈ Finset.range D, (simBP U k d).sum
  let B1 : Set (List ℕ → ℕ → UrnState × ℕ) := {U | simBP U k D ≠ []}
  let B2 : Set (List ℕ → ℕ → UrnState × ℕ) := {U | n < k + 2 * S U}
  let A : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | rootLoopCount (simTBRW U) n < k}
  let Bad : Set (List ℕ → ℕ → UrnState × ℕ) := {U | ¬ ValidUrnArray U}
  have hsub : A ⊆ (B1 ∪ B2) ∪ Bad := by
    intro U hU
    by_cases hvalid : ValidUrnArray U
    · by_cases hB1 : U ∈ B1
      · exact Or.inl (Or.inl hB1)
      · have hDempty : simBP U k D = [] := by
          by_contra hne
          exact hB1 hne
        have htime := simTBRW_rootLoopTime_le_of_simBP_eq_nil hvalid k D hDempty
        by_cases hB2 : U ∈ B2
        · exact Or.inl (Or.inr hB2)
        · have hB2' : k + 2 * S U ≤ n := not_lt.mp hB2
          obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htime.1
          have ht_untop : (rootLoopTime (simTBRW U) k).untopD 0 = t := by
            rw [← ht]; rfl
          have ht_le : t ≤ k + 2 * S U := by
            rw [← ht_untop]; exact htime.2
          have hτle : rootLoopTime (simTBRW U) k ≤ (n : WithTop ℕ) := by
            rw [← ht]
            exact WithTop.coe_le_coe.mpr (le_trans ht_le hB2')
          have hge : k ≤ rootLoopCount (simTBRW U) n :=
            rootLoopCount_ge_of_rootLoopTime_le hτle
          exact absurd hU (not_lt.mpr hge)
    · exact Or.inr hvalid
  have hnull : μ Bad = 0 := by
    have hae := ae_validUrnArray hρ hν_summ hmean_lt
    rwa [ae_iff] at hae
  have hA_le : μ A ≤ μ B1 + μ B2 := by
    calc μ A ≤ μ ((B1 ∪ B2) ∪ Bad) := measure_mono hsub
      _ ≤ μ (B1 ∪ B2) + μ Bad := measure_union_le _ _
      _ = μ (B1 ∪ B2) := by rw [hnull, add_zero]
      _ ≤ μ B1 + μ B2 := measure_union_le _ _
  -- measurability of the two branching trajectory events
  have hmeasS1 : MeasurableSet {Z : ℕ → List ℕ | Z D ≠ []} := by
    have hset : {Z : ℕ → List ℕ | Z D ≠ []} =
        {Z : ℕ → List ℕ | (Z D).length ≠ 0} := by
      ext Z; simp [List.length_eq_zero_iff]
    rw [hset]
    exact measurableSet_bpLength_ne_zero D
  have hmeasG : Measurable fun Z : ℕ → List ℕ => ∑ d ∈ Finset.range D, (Z d).sum := by
    have hEq : (fun Z : ℕ → List ℕ => ∑ d ∈ Finset.range D, (Z d).sum) =
        fun Z => (Finset.range D).sum (fun d => (Z d).sum) := rfl
    rw [hEq]
    exact Finset.measurable_sum _ fun d _ =>
      (Measurable.of_discrete (f := fun L : List ℕ => L.sum)).comp
        (measurable_pi_apply d)
  have hmeasSet2 : MeasurableSet {m : ℕ | n < k + 2 * m} := by
    exact MeasurableSet.of_discrete
  have hmeasS2 : MeasurableSet
      {Z : ℕ → List ℕ | n < k + 2 * ∑ d ∈ Finset.range D, (Z d).sum} := by
    change MeasurableSet ((fun Z : ℕ → List ℕ =>
      ∑ d ∈ Finset.range D, (Z d).sum) ⁻¹' {m : ℕ | n < k + 2 * m})
    exact hmeasG hmeasSet2
  have hmap1 : μ B1 = μbp {Z : ℕ → List ℕ | Z D ≠ []} := by
    change (urnArrayMeasure ρ hρ ν) ((fun U => simBP U k) ⁻¹'
      {Z : ℕ → List ℕ | Z D ≠ []}) = _
    rw [← Measure.map_apply (measurable_simBP k) hmeasS1, simBP_law]
  have hmap2 : μ B2 = μbp
      {Z : ℕ → List ℕ | n < k + 2 * ∑ d ∈ Finset.range D, (Z d).sum} := by
    change (urnArrayMeasure ρ hρ ν) ((fun U => simBP U k) ⁻¹'
      {Z : ℕ → List ℕ | n < k + 2 * ∑ d ∈ Finset.range D, (Z d).sum}) = _
    rw [← Measure.map_apply (measurable_simBP k) hmeasS2, simBP_law]
  have hreal1 : (μ B1).toReal = survReal ρ hρ ν D k := by
    rw [hmap1]
    change (bpTrajectory ρ hρ ν k {Z : ℕ → List ℕ | Z D ≠ []}).toReal = _
    rw [← measureReal_def, ← survReal_eq_measureReal hρ ν D k]
  have hreal2 : (μ B2).toReal = μbp.real
      {Z : ℕ → List ℕ | n < k + 2 * ∑ d ∈ Finset.range D, (Z d).sum} := by
    rw [hmap2]
    rfl
  -- trajectory pushforward
  let S3 : Set (ℕ → TBRWState) := {x | rootLoopCount x n < k}
  have hmeasS3 : MeasurableSet S3 := by
    exact (measurable_rootLoopCount n)
      (MeasurableSet.of_discrete (s := {m : ℕ | m < k}))
  have htraj : tbrwTrajectory ρ ν S3 = μ A := by
    rw [← simTBRW_law ρ hρ ν]
    exact Measure.map_apply measurable_simTBRW hmeasS3
  have hsum_fin : μ B1 + μ B2 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have hto := ENNReal.toReal_mono hsum_fin hA_le
  calc (tbrwTrajectory ρ ν S3).toReal
      = (μ A).toReal := by rw [htraj]
    _ ≤ (μ B1 + μ B2).toReal := hto
    _ = (μ B1).toReal + (μ B2).toReal := by
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    _ = survReal ρ hρ ν D k + μbp.real
          {Z : ℕ → List ℕ | n < k + 2 * ∑ d ∈ Finset.range D, (Z d).sum} := by
        rw [hreal1, hreal2]
    _ ≤ survReal ρ hρ ν D k +
          (2 / ((n - k : ℕ) : ℝ)) *
            ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) :=
        add_le_add le_rfl
          (bpTrajectory_range_sum_gt_le (D := D) hρ hν_summ hν_pos hcrit hkn)

/-- A.s. unbounded positive-draw children in the root urn. -/
lemma exists_pos_apply_of_ne_one {ν : PMF ℕ} (hν0 : ν 0 < 1) :
    ∃ j : ℕ, j ≠ 0 ∧ 0 < ν j := by
  classical
  by_contra h
  push Not at h
  have hzero : ∀ j : ℕ, j ≠ 0 → ν j = 0 := fun j hj =>
    le_antisymm (h j hj) bot_le
  have hsum : (∑' j : ℕ, ν j) = ν 0 := by
    exact tsum_eq_single 0 (fun j hj => hzero j hj)
  rw [ν.tsum_coe] at hsum
  exact ne_of_lt hν0 hsum.symm

private def AvoidR (S : Type*) (R : S → S → Prop) (T : ℕ) (x : ℕ → S) : Prop :=
  ∀ t < T, ¬ R (x t) (x (t + 1))

private lemma measurableSet_avoidR {S : Type*} [MeasurableSpace S]
    (R : S → S → Prop)
    (hR : MeasurableSet {p : S × S | R p.1 p.2}) (T : ℕ) :
    MeasurableSet {x : ℕ → S | AvoidR S R T x} := by
  have hset : {x : ℕ → S | AvoidR S R T x} =
      ⋂ t : Fin T, (fun x : ℕ → S => (x t.val, x (t.val + 1))) ⁻¹'
        {p : S × S | ¬ R p.1 p.2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, AvoidR]
    constructor
    · intro h t
      exact h t.val t.isLt
    · intro h t ht
      exact h ⟨t, ht⟩
  rw [hset]
  refine MeasurableSet.iInter fun t => ?_
  exact (measurable_pi_apply t.val).prodMk (measurable_pi_apply (t.val + 1)) hR.compl

private lemma trajFrom_avoid_le_pow {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (Good : UrnState × ℕ → Prop) (R : UrnState × ℕ → UrnState × ℕ → Prop)
    [DecidableRel R]
    (hR : MeasurableSet {p : (UrnState × ℕ) × (UrnState × ℕ) | R p.1 p.2})
    (δ : ℝ≥0∞) (hδtop : δ ≠ ⊤)
    (hGood_support : ∀ s s', urnStepPMF ρ hρ ν s.1 s' ≠ 0 → Good s → Good s')
    (hOne : ∀ s, Good s →
      δ ≤ (∑' s', urnStepPMF ρ hρ ν s.1 s' * (if R s s' then (1 : ℝ≥0∞) else 0))) :
    ∀ (T : ℕ) (s₀ : UrnState × ℕ), Good s₀ →
      (trajFrom (fun p : UrnState × ℕ => urnStepPMF ρ hρ ν p.1) s₀)
          {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R T x} ≤ (1 - δ) ^ T := by
  classical
  intro T
  induction T with
  | zero =>
      intro s₀ _hgood
      have hset : {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R 0 x} = Set.univ := by
        ext x; simp [AvoidR]
      rw [hset, measure_univ, pow_zero]
  | succ T ih =>
      intro s₀ hgood
      let step : UrnState × ℕ → PMF (UrnState × ℕ) :=
        fun p => urnStepPMF ρ hρ ν p.1
      have hmeas : MeasurableSet
          {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x} :=
        measurableSet_avoidR R hR (T + 1)
      have hmeasT : MeasurableSet
          {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R T x} :=
        measurableSet_avoidR R hR T
      have h1 : (trajFrom step s₀)
            {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x} =
          ∫⁻ x, ({x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x}.indicator
            (fun _ => (1 : ℝ≥0∞))) x ∂(trajFrom step s₀) :=
        (lintegral_indicator_one hmeas).symm
      rw [h1]
      rw [lintegral_trajFrom step s₀ (Measurable.indicator measurable_const hmeas)]
      have hterm : ∀ s₁ : UrnState × ℕ,
          step s₀ s₁ *
            (∫⁻ y, ({x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x}.indicator
              (fun _ => (1 : ℝ≥0∞))) (mcCons s₀ y) ∂(trajFrom step s₁)) ≤
          step s₀ s₁ * (if ¬ R s₀ s₁ then (1 - δ) ^ T else 0) := by
        intro s₁
        by_cases hsp : step s₀ s₁ = 0
        · simp only [hsp, zero_mul, le_refl]
        · have hgood₁ : Good s₁ := hGood_support s₀ s₁ hsp hgood
          have hae := trajFrom_ae_zero step s₁
          by_cases hRss : R s₀ s₁
          · have hzero : ∀ᵐ y ∂(trajFrom step s₁),
                ({x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x}.indicator
                  (fun _ => (1 : ℝ≥0∞))) (mcCons s₀ y) = 0 := by
              filter_upwards [hae] with y hy
              have hnot : mcCons s₀ y ∉
                  {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x} := by
                intro hA
                have h0 := hA 0 (Nat.zero_lt_succ T)
                apply h0
                rw [show mcCons s₀ y 0 = s₀ from rfl,
                  show mcCons s₀ y 1 = y 0 from rfl, hy]
                exact hRss
              rw [Set.indicator_of_notMem hnot]
            have hint0 : (∫⁻ y, ({x : ℕ → UrnState × ℕ |
                  AvoidR (UrnState × ℕ) R (T + 1) x}.indicator
                  (fun _ => (1 : ℝ≥0∞))) (mcCons s₀ y) ∂(trajFrom step s₁)) = 0 := by
              rw [lintegral_congr_ae hzero, lintegral_zero]
            have hrhs0 : (if ¬ R s₀ s₁ then (1 - δ) ^ T else 0) = 0 := by
              simp [hRss]
            rw [hint0, hrhs0]
          · have hEq : (∫⁻ y, ({x : ℕ → UrnState × ℕ |
                  AvoidR (UrnState × ℕ) R (T + 1) x}.indicator
                  (fun _ => (1 : ℝ≥0∞))) (mcCons s₀ y) ∂(trajFrom step s₁)) =
                  (trajFrom step s₁)
                    {y : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R T y} := by
              rw [← lintegral_indicator_one hmeasT]
              refine lintegral_congr_ae ?_
              filter_upwards [hae] with y hy
              have heq : AvoidR (UrnState × ℕ) R (T + 1) (mcCons s₀ y) ↔
                    AvoidR (UrnState × ℕ) R T y := by
                constructor
                · intro hA t ht
                  have ht' : t + 1 < T + 1 := by omega
                  have hh := hA (t + 1) ht'
                  simpa [mcCons] using hh
                · intro hT t ht
                  cases t with
                  | zero =>
                      change ¬ R s₀ (y 0)
                      rw [show y 0 = s₁ from hy]
                      exact hRss
                  | succ t =>
                      have htT : t < T := by omega
                      have hh := hT t htT
                      simpa [mcCons] using hh
              by_cases hTry : AvoidR (UrnState × ℕ) R T y
              · have hmem1 : mcCons s₀ y ∈
                    {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x} :=
                  heq.mpr hTry
                have hmem2 : y ∈ {y : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R T y} :=
                  hTry
                rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
                simp
              · have hnotmem1 : mcCons s₀ y ∉
                    {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x} :=
                  fun h => hTry (heq.mp h)
                have hnotmem2 : y ∉ {y : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R T y} :=
                  hTry
                rw [Set.indicator_of_notMem hnotmem1, Set.indicator_of_notMem hnotmem2]
            have hrhs : (if ¬ R s₀ s₁ then (1 - δ) ^ T else 0) = (1 - δ) ^ T := by
              simp [hRss]
            rw [hEq, hrhs]
            exact mul_le_mul_right (ih s₁ hgood₁) (step s₀ s₁)
      have hsum_le : (∑' s₁ : UrnState × ℕ,
            step s₀ s₁ *
              (∫⁻ y, ({x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x}.indicator
                (fun _ => (1 : ℝ≥0∞))) (mcCons s₀ y) ∂(trajFrom step s₁))) ≤
          ∑' s₁ : UrnState × ℕ,
            step s₀ s₁ * (if ¬ R s₀ s₁ then (1 - δ) ^ T else 0) :=
        tsum_le_tsum hterm
      refine hsum_le.trans ?_
      have hstep : ∀ s₁ : UrnState × ℕ,
          step s₀ s₁ * (if ¬ R s₀ s₁ then (1 - δ) ^ T else 0) =
            (step s₀ s₁ * (if ¬ R s₀ s₁ then (1 : ℝ≥0∞) else 0)) * ((1 - δ) ^ T) := by
        intro s₁
        by_cases hRss : R s₀ s₁
        · simp only [hRss, not_true_eq_false, ↓reduceIte, mul_zero, zero_mul]
        · simp only [hRss, not_false_eq_true, ↓reduceIte, mul_one]
      rw [tsum_congr hstep, ENNReal.tsum_mul_right]
      have hA := hOne s₀ hgood
      have hsplit : (1 : ℝ≥0∞) =
          (∑' s₁ : UrnState × ℕ,
            step s₀ s₁ * (if R s₀ s₁ then (1 : ℝ≥0∞) else 0)) +
          (∑' s₁ : UrnState × ℕ,
            step s₀ s₁ * (if ¬ R s₀ s₁ then (1 : ℝ≥0∞) else 0)) := by
        rw [← tsum_add]
        have hstep_all : (∑' s₁ : UrnState × ℕ, step s₀ s₁) = 1 :=
          (step s₀).tsum_coe
        rw [← hstep_all]
        refine tsum_congr fun s₁ => ?_
        by_cases h : R s₀ s₁ <;> simp [h]
      have hB_le : (∑' s₁ : UrnState × ℕ,
            step s₀ s₁ * (if ¬ R s₀ s₁ then (1 : ℝ≥0∞) else 0)) ≤ 1 - δ := by
        refine ENNReal.le_sub_of_add_le_right hδtop ?_
        calc (∑' s₁ : UrnState × ℕ,
              step s₀ s₁ * (if ¬ R s₀ s₁ then (1 : ℝ≥0∞) else 0)) + δ
            = δ + (∑' s₁ : UrnState × ℕ,
              step s₀ s₁ * (if ¬ R s₀ s₁ then (1 : ℝ≥0∞) else 0)) := add_comm _ _
          _ ≤ (∑' s₁ : UrnState × ℕ,
              step s₀ s₁ * (if R s₀ s₁ then (1 : ℝ≥0∞) else 0)) +
              (∑' s₁ : UrnState × ℕ,
                step s₀ s₁ * (if ¬ R s₀ s₁ then (1 : ℝ≥0∞) else 0)) :=
              add_le_add_left hA _
          _ = 1 := hsplit.symm
      calc (∑' s₁ : UrnState × ℕ,
            step s₀ s₁ * (if ¬ R s₀ s₁ then (1 : ℝ≥0∞) else 0)) * (1 - δ) ^ T
          ≤ (1 - δ) * (1 - δ) ^ T := mul_le_mul_left hB_le _
        _ = (1 - δ) ^ (T + 1) := by rw [pow_succ']

private def GrowthR (s s' : UrnState × ℕ) : Prop :=
  s.1.colors < s'.1.colors

private instance : DecidableRel GrowthR := fun s s' =>
  inferInstanceAs (Decidable (s.1.colors < s'.1.colors))

private lemma measurableSet_growthR :
    MeasurableSet {p : (UrnState × ℕ) × (UrnState × ℕ) | GrowthR p.1 p.2} := by
  have h1 : Measurable fun p : (UrnState × ℕ) × (UrnState × ℕ) => p.1.1.colors :=
    (measurable_from_top (f := fun u : UrnState => u.colors)).comp
      (measurable_fst.comp measurable_fst)
  have h2 : Measurable fun p : (UrnState × ℕ) × (UrnState × ℕ) => p.2.1.colors :=
    (measurable_from_top (f := fun u : UrnState => u.colors)).comp
      (measurable_fst.comp measurable_snd)
  exact measurableSet_lt h1 h2

private lemma urnStepPMF_growth_ge {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {j₀ : ℕ} (hj₀ : j₀ ≠ 0) (u : UrnState) :
    ν j₀ ≤ (∑' s₁ : UrnState × ℕ, urnStepPMF ρ hρ ν u s₁ *
      (if GrowthR (u, 0) s₁ then (1 : ℝ≥0∞) else 0)) := by
  classical
  rw [tsum_urnStepPMF_mul]
  let F : ℕ → ℝ≥0∞ := fun j =>
    ∑ c : Fin (addColors j u).colors,
      urnDraw ρ hρ (addColors j u) c *
        (if GrowthR (u, 0) (addColors j u, c.val) then (1 : ℝ≥0∞) else 0)
  let G : ℕ → ℝ≥0∞ := fun j => ν j * F j
  have htermG : G j₀ = ν j₀ := by
    have hcond_c : ∀ c : Fin (addColors j₀ u).colors,
        GrowthR (u, 0) (addColors j₀ u, c.val) := by
      intro c
      unfold GrowthR
      simp only [addColors_colors]
      omega
    have hsum : (∑ c : Fin (addColors j₀ u).colors,
        urnDraw ρ hρ (addColors j₀ u) c) = 1 := by
      have h' := (urnDraw ρ hρ (addColors j₀ u)).tsum_coe
      rwa [tsum_fintype] at h'
    have hF : F j₀ = 1 := by
      unfold F
      have hsum' : (∑ c : Fin (addColors j₀ u).colors,
          urnDraw ρ hρ (addColors j₀ u) c *
            (if GrowthR (u, 0) (addColors j₀ u, c.val) then (1 : ℝ≥0∞) else 0))
          = ∑ c : Fin (addColors j₀ u).colors,
              urnDraw ρ hρ (addColors j₀ u) c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond_c c)), mul_one]
      rw [hsum', hsum]
    have hG : G j₀ = ν j₀ * F j₀ := rfl
    rw [hG, hF, mul_one]
  refine le_trans (le_of_eq htermG.symm) ?_
  exact le_tsum G j₀

private lemma trajFrom_growth_avoid_le_pow {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {j₀ : ℕ} (hj₀ : j₀ ≠ 0) :
    ∀ (T : ℕ) (s₀ : UrnState × ℕ),
      (trajFrom (fun p : UrnState × ℕ => urnStepPMF ρ hρ ν p.1) s₀)
          {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) GrowthR T x} ≤
        (1 - ν j₀) ^ T := by
  classical
  have hOne : ∀ s : UrnState × ℕ, True →
      ν j₀ ≤ (∑' s', urnStepPMF ρ hρ ν s.1 s' *
        (if GrowthR s s' then (1 : ℝ≥0∞) else 0)) := by
    intro s _
    exact urnStepPMF_growth_ge hρ ν hj₀ s.1
  intro T s₀
  exact trajFrom_avoid_le_pow hρ ν (fun _ => True) GrowthR measurableSet_growthR
    (ν j₀) (PMF.apply_ne_top _ _) (fun _ _ _ _ => trivial) hOne T s₀ trivial

private lemma trajFrom_noGrowth_block_le {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {j₀ : ℕ} (hj₀ : j₀ ≠ 0) (N L : ℕ) :
    (urnTrajectory ρ hρ ν)
        {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) GrowthR L (mcDrop N x)} ≤
      (1 - ν j₀) ^ L := by
  classical
  let s₀ : UrnState × ℕ := (initialUrn, 0)
  let step : UrnState × ℕ → PMF (UrnState × ℕ) :=
    fun p => urnStepPMF ρ hρ ν p.1
  let A : Set (ℕ → UrnState × ℕ) :=
    {y : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) GrowthR L y}
  have hA : MeasurableSet A := measurableSet_avoidR GrowthR measurableSet_growthR L
  let g : (ℕ → UrnState × ℕ) → ℝ≥0∞ := A.indicator 1
  have hg : Measurable g := Measurable.indicator measurable_const hA
  have htraj : urnTrajectory ρ hρ ν = trajFrom step s₀ := urnTrajectory_eq_trajFrom' hρ ν
  have hleft : (urnTrajectory ρ hρ ν)
        {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) GrowthR L (mcDrop N x)} =
      ∫⁻ x, g (mcDrop N x) ∂(trajFrom step s₀) := by
    rw [htraj]
    have hpre : MeasurableSet {x : ℕ → UrnState × ℕ |
        AvoidR (UrnState × ℕ) GrowthR L (mcDrop N x)} :=
      hA.preimage (measurable_mcDrop N)
    have h1 : (trajFrom step s₀) {x : ℕ → UrnState × ℕ |
        AvoidR (UrnState × ℕ) GrowthR L (mcDrop N x)} =
        ∫⁻ x, ({x : ℕ → UrnState × ℕ |
          AvoidR (UrnState × ℕ) GrowthR L (mcDrop N x)}.indicator
          (fun _ => (1 : ℝ≥0∞))) x ∂(trajFrom step s₀) :=
      (lintegral_indicator_one hpre).symm
    rw [h1]
    refine lintegral_congr fun x => ?_
    change (if AvoidR (UrnState × ℕ) GrowthR L (mcDrop N x) then
      (1 : ℝ≥0∞) else 0) = g (mcDrop N x)
    by_cases h : AvoidR (UrnState × ℕ) GrowthR L (mcDrop N x)
    · simp [g, A, Set.indicator_of_mem, h]
    · simp [g, A, Set.indicator_of_notMem, h]
  rw [hleft]
  have hshift := lintegral_trajFrom_shift_det step N s₀
    (h := fun _ => (1 : ℝ≥0∞)) measurable_const (g := g) hg
  have hshift' : (∫⁻ x, g (mcDrop N x) ∂(trajFrom step s₀)) =
      ∫⁻ x, (∫⁻ y, g y ∂(trajFrom step (x N))) ∂(trajFrom step s₀) := by
    simpa only [one_mul] using hshift
  rw [hshift']
  have hinner : ∀ x : ℕ → UrnState × ℕ,
      (∫⁻ y, g y ∂(trajFrom step (x N))) ≤ (1 - ν j₀) ^ L := by
    intro x
    have hgint : (∫⁻ y, g y ∂(trajFrom step (x N))) =
        (trajFrom step (x N)) A := by
      simpa [g] using lintegral_indicator_one hA
    rw [hgint]
    exact trajFrom_growth_avoid_le_pow hρ ν hj₀ L (x N)
  calc (∫⁻ x, (∫⁻ y, g y ∂(trajFrom step (x N))) ∂(trajFrom step s₀))
      ≤ ∫⁻ _x : ℕ → UrnState × ℕ, ((1 - ν j₀) ^ L) ∂(trajFrom step s₀) :=
        lintegral_mono hinner
    _ = (1 - ν j₀) ^ L := by
        rw [lintegral_const, measure_univ, mul_one]

private theorem urnTrajectory_ae_colors_tendsto_unbounded {ρ : ℝ} (hρ : 0 < ρ)
    {ν : PMF ℕ} (hν0 : ν 0 < 1) :
    ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors := by
  classical
  obtain ⟨j₀, hj₀_ne, hνj₀⟩ := exists_pos_apply_of_ne_one hν0
  have hstep := urnTrajectory_ae_step ρ hρ ν
  have hmono : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ m : ℕ,
      (x m).1.colors ≤ (x (m + 1)).1.colors := by
    filter_upwards [hstep] with x hx m
    exact (hx m).1
  have hlt : ((1 : ℝ≥0∞) - ν j₀) < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top (by norm_num) hνj₀.ne'
  have hlim : Tendsto (fun L : ℕ => ((1 : ℝ≥0∞) - ν j₀) ^ L) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
  have htail_zero : ∀ N : ℕ,
      (urnTrajectory ρ hρ ν) {x : ℕ → UrnState × ℕ |
        ∀ m ≥ N, ¬ GrowthR (x m) (x (m + 1))} = 0 := by
    intro N
    have hle : ∀ L : ℕ,
        (urnTrajectory ρ hρ ν) {x : ℕ → UrnState × ℕ |
          ∀ m ≥ N, ¬ GrowthR (x m) (x (m + 1))} ≤ (1 - ν j₀) ^ L := by
      intro L
      refine le_trans (measure_mono ?_) (trajFrom_noGrowth_block_le hρ ν hj₀_ne N L)
      intro x hx t ht
      have ht' : N + t ≥ N := by omega
      have hh := hx (N + t) ht'
      change ¬ GrowthR (x (t + N)) (x (t + 1 + N))
      have e1 : t + N = N + t := Nat.add_comm _ _
      have e2 : t + 1 + N = N + t + 1 := by omega
      rw [e1, e2]
      exact hh
    have hμ0 : (urnTrajectory ρ hρ ν) {x : ℕ → UrnState × ℕ |
        ∀ m ≥ N, ¬ GrowthR (x m) (x (m + 1))} ≤ 0 :=
      ge_of_tendsto hlim (Eventually.of_forall hle)
    exact le_antisymm hμ0 bot_le
  have hinf : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ N : ℕ, ∃ m ≥ N,
      GrowthR (x m) (x (m + 1)) := by
    have hbad : (urnTrajectory ρ hρ ν)
        (⋃ N : ℕ, {x : ℕ → UrnState × ℕ |
          ∀ m ≥ N, ¬ GrowthR (x m) (x (m + 1))}) = 0 :=
      measure_iUnion_null_iff.mpr (fun N => htail_zero N)
    have hae : ∀ᵐ x ∂(urnTrajectory ρ hρ ν),
        x ∉ ⋃ N : ℕ, {x : ℕ → UrnState × ℕ |
          ∀ m ≥ N, ¬ GrowthR (x m) (x (m + 1))} := by
      rw [ae_iff]
      have hset : {a : ℕ → UrnState × ℕ | ¬ a ∉ ⋃ N : ℕ,
          {x : ℕ → UrnState × ℕ | ∀ m ≥ N, ¬ GrowthR (x m) (x (m + 1))}} =
          ⋃ N : ℕ, {x : ℕ → UrnState × ℕ |
            ∀ m ≥ N, ¬ GrowthR (x m) (x (m + 1))} := by
        ext a; simp
      rw [hset]
      exact hbad
    filter_upwards [hae] with x hx N
    by_contra hno
    push Not at hno
    exact hx (Set.mem_iUnion.mpr ⟨N, fun m hm => hno m hm⟩)
  filter_upwards [hmono, hinf] with x hxmono hxinf C
  have hmon : Monotone fun n => (x n).1.colors := monotone_nat_of_le_succ hxmono
  have hex : ∀ C : ℕ, ∃ n : ℕ, C ≤ (x n).1.colors := by
    intro C
    induction C with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ C ih =>
        obtain ⟨n, hCn⟩ := ih
        obtain ⟨m, hmn, hmgrowth⟩ := hxinf n
        have hlt : (x m).1.colors < (x (m + 1)).1.colors := hmgrowth
        have hle : (x n).1.colors ≤ (x m).1.colors := hmon hmn
        exact ⟨m + 1, by omega⟩
  obtain ⟨n, hn⟩ := hex C
  exact ⟨n, fun m hm => le_trans hn (hmon hm)⟩

private lemma stepPMF_draw_outside_card_ge {ρ : ℝ} (hρ : 0 < ρ)
    (S : Finset ℕ) {M : ℕ} (hS : S.card < M) {u : UrnState}
    (hcol : 2 * M + Nat.ceil ρ < u.colors) (j : ℕ) :
    (1 / 4 : ℝ≥0∞) ≤
      ∑ c : Fin (addColors j u).colors,
        urnDraw ρ hρ (addColors j u) c *
          (if c.val ≠ 0 ∧ c.val ∉ S then (1 : ℝ≥0∞) else 0) := by
  classical
  let u' := addColors j u
  let C := u'.colors
  have hC : 2 * M + Nat.ceil ρ < C := by
    have hu' : u.colors ≤ C := by
      dsimp [C, u']
      omega
    omega
  let Q : Finset (Fin C) := Finset.univ.filter fun c => c.val ≠ 0 ∧ c.val ∉ S
  have hQ_ge : C - M ≤ Q.card := by
    let Bad : Finset (Fin C) :=
      Finset.univ.filter fun c => ¬ (c.val ≠ 0 ∧ c.val ∉ S)
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin C)))
      (p := fun c : Fin C => c.val ≠ 0 ∧ c.val ∉ S)
    have hsum' : Q.card + Bad.card = C := by
      dsimp [Q, Bad, C]
      simpa using hsum
    let B1 : Finset (Fin C) := Finset.univ.filter fun c => c.val = 0
    let B2 : Finset (Fin C) := Finset.univ.filter fun c => c.val ∈ S
    have hBad_sub : Bad ⊆ B1 ∪ B2 := by
      intro c hc
      simp only [Bad, B1, B2, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union] at hc ⊢
      by_cases h0 : c.val = 0
      · left; exact h0
      · right
        by_contra hmem
        exact hc ⟨h0, hmem⟩
    have hB1_card : B1.card ≤ 1 := by
      have h0 : 1 ≤ C := u'.one_le
      let c0 : Fin C := ⟨0, by omega⟩
      have hB1_eq : B1 = {c0} := by
        ext c
        simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro hc
          exact Fin.ext hc
        · intro hc
          rw [hc]
      rw [hB1_eq, Finset.card_singleton]
    have hB2_card : B2.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun c : Fin C => c.val) ?_ ?_
      · intro c hc
        have hc' : c.val ∈ S := by
          simpa [B2] using hc
        exact hc'
      · intro c _ c' _ h
        exact Fin.ext h
    have hBad_card : Bad.card ≤ M := by
      calc Bad.card ≤ (B1 ∪ B2).card := Finset.card_le_card hBad_sub
        _ ≤ B1.card + B2.card := Finset.card_union_le B1 B2
        _ ≤ 1 + S.card := Nat.add_le_add hB1_card hB2_card
        _ ≤ M := by omega
    omega
  let T : ℕ := Nat.ceil ρ + (C - 1)
  have hT_le : T ≤ 4 * (C - M) := by
    dsimp [T]
    omega
  have hQ_pos : 1 ≤ Q.card := by
    have hCM : 0 < C - M := by omega
    omega
  have htotal_nat : urnTotal ρ u' ≤ (T : ℝ≥0∞) := by
    have hρceil : ENNReal.ofReal ρ ≤ (Nat.ceil ρ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.le_ceil ρ)
    dsimp only [urnTotal, u', C, T]
    rw [Nat.cast_add]
    exact add_le_add hρceil le_rfl
  have htotal_le : urnTotal ρ u' ≤ 4 * (Q.card : ℝ≥0∞) := by
    refine htotal_nat.trans ?_
    have hQge : C - M ≤ Q.card := hQ_ge
    calc (T : ℝ≥0∞) ≤ ((4 * (C - M) : ℕ) : ℝ≥0∞) := by exact_mod_cast hT_le
      _ = 4 * ((C - M : ℕ) : ℝ≥0∞) := by push_cast; norm_num
      _ ≤ 4 * (Q.card : ℝ≥0∞) := by
          gcongr
  have hsum_eq :
      (∑ c : Fin (addColors j u).colors,
        urnDraw ρ hρ (addColors j u) c *
          (if c.val ≠ 0 ∧ c.val ∉ S then (1 : ℝ≥0∞) else 0)) =
        (Q.card : ℝ≥0∞) / urnTotal ρ u' := by
    have hsum_eq' :
        (∑ c : Fin (addColors j u).colors,
          urnDraw ρ hρ (addColors j u) c *
            (if c.val ≠ 0 ∧ c.val ∉ S then (1 : ℝ≥0∞) else 0)) =
          ∑ c ∈ Q, urnDraw ρ hρ (addColors j u) c := by
      have hterm : ∀ c : Fin (addColors j u).colors,
          urnDraw ρ hρ (addColors j u) c *
              (if c.val ≠ 0 ∧ c.val ∉ S then (1 : ℝ≥0∞) else 0) =
            if c.val ≠ 0 ∧ c.val ∉ S then urnDraw ρ hρ (addColors j u) c else 0 := by
        intro c
        by_cases hc : c.val ≠ 0 ∧ c.val ∉ S <;> simp [hc]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
    rw [hsum_eq']
    have hconst : ∀ c ∈ Q, urnDraw ρ hρ (addColors j u) c =
        1 / urnTotal ρ u' := by
      intro c hc
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact urnDraw_nonroot ρ hρ u' c hc.1
    rw [Finset.sum_congr rfl hconst]
    simp [Finset.sum_const, nsmul_eq_mul, ENNReal.div_eq_inv_mul]
    rw [mul_comm]
  rw [hsum_eq]
  have htot_pos : 0 < urnTotal ρ u' := by
    dsimp [u']
    unfold urnTotal
    positivity
  have htot_ne_top : urnTotal ρ u' ≠ ⊤ := by
    dsimp [u']
    unfold urnTotal
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.natCast_ne_top _⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl htot_pos.ne') (Or.inl htot_ne_top)]
  have hquarter : (1 / 4 : ℝ≥0∞) * 4 = 1 := by
    rw [ENNReal.div_eq_inv_mul, mul_one, mul_comm]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc (1 / 4 : ℝ≥0∞) * urnTotal ρ u'
      ≤ (1 / 4 : ℝ≥0∞) * (4 * (Q.card : ℝ≥0∞)) := by gcongr
    _ = (1 / 4 * 4 : ℝ≥0∞) * (Q.card : ℝ≥0∞) := by rw [mul_assoc]
    _ = (Q.card : ℝ≥0∞) := by rw [hquarter, one_mul]

private lemma urnStepPMF_draw_outside_ge_quarter {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (S : Finset ℕ) {M : ℕ} (hS : S.card < M) {u : UrnState}
    (hcol : 2 * M + Nat.ceil ρ < u.colors) :
    (1 / 4 : ℝ≥0∞) ≤
      ∑' s₁ : UrnState × ℕ, urnStepPMF ρ hρ ν u s₁ *
        (if s₁.2 ≠ 0 ∧ s₁.2 ∉ S then (1 : ℝ≥0∞) else 0) := by
  classical
  rw [tsum_urnStepPMF_mul]
  have hpoint : ∀ j : ℕ,
      (1 / 4 : ℝ≥0∞) ≤
        ∑ c : Fin (addColors j u).colors,
          urnDraw ρ hρ (addColors j u) c *
            (if (addColors j u, c.val).2 ≠ 0 ∧ (addColors j u, c.val).2 ∉ S
              then (1 : ℝ≥0∞) else 0) := by
    intro j
    exact stepPMF_draw_outside_card_ge hρ S hS hcol j
  calc (1 / 4 : ℝ≥0∞) = (∑' j : ℕ, ν j) * (1 / 4) := by
        rw [ν.tsum_coe, one_mul]
    _ = ∑' j : ℕ, ν j * (1 / 4) := by rw [ENNReal.tsum_mul_right]
    _ ≤ ∑' j : ℕ, ν j *
          (∑ c : Fin (addColors j u).colors,
            urnDraw ρ hρ (addColors j u) c *
              (if (addColors j u, c.val).2 ≠ 0 ∧ (addColors j u, c.val).2 ∉ S
                then (1 : ℝ≥0∞) else 0)) := by
        refine tsum_le_tsum fun j => ?_
        exact mul_le_mul_right (hpoint j) (ν j)

private lemma measurableSet_outS_pair (S : Finset ℕ) :
    MeasurableSet {p : (UrnState × ℕ) × (UrnState × ℕ) |
      p.2.2 ≠ 0 ∧ p.2.2 ∉ S} := by
  have hSmeas : MeasurableSet {n : ℕ | n ≠ 0 ∧ n ∉ S} :=
    MeasurableSet.of_discrete
  have hf : Measurable fun p : (UrnState × ℕ) × (UrnState × ℕ) => p.2.2 :=
    measurable_snd.comp measurable_snd
  exact hf hSmeas

private lemma trajFrom_draw_outside_le {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (S : Finset ℕ) {M : ℕ} (hS : S.card < M) :
    ∀ (T : ℕ) (s₀ : UrnState × ℕ),
      2 * M + Nat.ceil ρ < s₀.1.colors →
      (trajFrom (fun p : UrnState × ℕ => urnStepPMF ρ hρ ν p.1) s₀)
          {x : ℕ → UrnState × ℕ |
            AvoidR (UrnState × ℕ) (fun _ s' : UrnState × ℕ =>
              s'.2 ≠ 0 ∧ s'.2 ∉ S) T x} ≤ (3 / 4) ^ T := by
  classical
  have hOne : ∀ s : UrnState × ℕ, 2 * M + Nat.ceil ρ < s.1.colors →
      1 / 4 ≤ (∑' s', urnStepPMF ρ hρ ν s.1 s' *
        (if (fun _ s' : UrnState × ℕ => s'.2 ≠ 0 ∧ s'.2 ∉ S) s s'
          then (1 : ℝ≥0∞) else 0)) := by
    intro s hcol
    exact urnStepPMF_draw_outside_ge_quarter hρ ν S hS hcol
  have hmain := trajFrom_avoid_le_pow hρ ν
    (fun s => 2 * M + Nat.ceil ρ < s.1.colors)
    (fun _ s' : UrnState × ℕ => s'.2 ≠ 0 ∧ s'.2 ∉ S) (measurableSet_outS_pair S) (1 / 4) (by norm_num)
    (by
      intro s s' hsp hgood
      have hle := urnStepPMF_support_colors hρ ν s.1 hsp
      omega)
    hOne
  have hsum_quarter : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
    calc (3 / 4 : ℝ≥0∞) + 1 / 4
        = (4 : ℝ≥0∞)⁻¹ * 3 + (4 : ℝ≥0∞)⁻¹ * 1 := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      _ = (4 : ℝ≥0∞)⁻¹ * 4 := by
            rw [← mul_add]
            norm_num
      _ = 1 := by
            rw [mul_comm]
            exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hsub : (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 :=
    ENNReal.sub_eq_of_eq_add (by norm_num : (1 / 4 : ℝ≥0∞) ≠ ⊤) hsum_quarter.symm
  intro T s₀ hcol
  have hres := hmain T s₀ hcol
  rw [hsub] at hres
  exact hres

private lemma trajFrom_block_draw_outside_le {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (S : Finset ℕ) {M : ℕ} (hS : S.card < M) (N L : ℕ) :
    (urnTrajectory ρ hρ ν)
      {x : ℕ → UrnState × ℕ |
        2 * M + Nat.ceil ρ < (x N).1.colors ∧
        AvoidR (UrnState × ℕ)
          (fun _ s' : UrnState × ℕ => s'.2 ≠ 0 ∧ s'.2 ∉ S) L (mcDrop N x)} ≤
      (3 / 4) ^ L := by
  classical
  let R : UrnState × ℕ → UrnState × ℕ → Prop :=
    fun _ s' => s'.2 ≠ 0 ∧ s'.2 ∉ S
  let s₀ : UrnState × ℕ := (initialUrn, 0)
  let step : UrnState × ℕ → PMF (UrnState × ℕ) :=
    fun p => urnStepPMF ρ hρ ν p.1
  let A0 : Set (ℕ → UrnState × ℕ) :=
    {y | AvoidR (UrnState × ℕ) R L y}
  have hRmeas : MeasurableSet {p : (UrnState × ℕ) × (UrnState × ℕ) | R p.1 p.2} :=
    measurableSet_outS_pair S
  have hA0 : MeasurableSet A0 := measurableSet_avoidR R hRmeas L
  let g : (ℕ → UrnState × ℕ) → ℝ≥0∞ := A0.indicator 1
  have hg : Measurable g := Measurable.indicator measurable_const hA0
  let idx : Finset.Iic N := ⟨N, Finset.mem_Iic.mpr le_rfl⟩
  let Fset : Set (Π _ : Finset.Iic N, UrnState × ℕ) :=
    {f | 2 * M + Nat.ceil ρ < (f idx).1.colors}
  have hFmeas : MeasurableSet Fset := by
    have hcol : Measurable fun f : (Π _ : Finset.Iic N, UrnState × ℕ) =>
        (f idx).1.colors :=
      (measurable_from_top (f := fun u : UrnState => u.colors)).comp
        (measurable_fst.comp (measurable_pi_apply idx))
    exact hcol (MeasurableSet.of_discrete (s := {n : ℕ | 2 * M + Nat.ceil ρ < n}))
  let hfun : (Π _ : Finset.Iic N, UrnState × ℕ) → ℝ≥0∞ := Fset.indicator 1
  have hhfun : Measurable hfun := Measurable.indicator measurable_const hFmeas
  let E : Set (ℕ → UrnState × ℕ) :=
    {x | 2 * M + Nat.ceil ρ < (x N).1.colors ∧ AvoidR (UrnState × ℕ) R L (mcDrop N x)}
  have hcolN : Measurable fun x : ℕ → UrnState × ℕ => (x N).1.colors :=
    (measurable_from_top (f := fun u : UrnState => u.colors)).comp
      (measurable_fst.comp (measurable_pi_apply N))
  have hE : MeasurableSet E := by
    have h1 : MeasurableSet {x : ℕ → UrnState × ℕ |
        2 * M + Nat.ceil ρ < (x N).1.colors} :=
      hcolN (MeasurableSet.of_discrete (s := {n : ℕ | 2 * M + Nat.ceil ρ < n}))
    have h2 : MeasurableSet {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R L (mcDrop N x)} :=
      hA0.preimage (measurable_mcDrop N)
    exact h1.inter h2
  have hmemF : ∀ x : ℕ → UrnState × ℕ,
      Preorder.frestrictLe N x ∈ Fset ↔ 2 * M + Nat.ceil ρ < (x N).1.colors := by
    intro x
    simp [Fset, idx]
  have htraj : urnTrajectory ρ hρ ν = trajFrom step s₀ := urnTrajectory_eq_trajFrom' hρ ν
  rw [htraj]
  have hleft : (trajFrom step s₀) E =
      ∫⁻ x, hfun (Preorder.frestrictLe N x) * g (mcDrop N x) ∂(trajFrom step s₀) := by
    rw [← lintegral_indicator_one hE]
    refine lintegral_congr fun x => ?_
    by_cases hx1 : 2 * M + Nat.ceil ρ < (x N).1.colors
    · by_cases hx2 : AvoidR (UrnState × ℕ) R L (mcDrop N x)
      · have hxE : x ∈ E := ⟨hx1, hx2⟩
        have hf : Preorder.frestrictLe N x ∈ Fset := (hmemF x).mpr hx1
        have hm : mcDrop N x ∈ A0 := hx2
        rw [Set.indicator_of_mem hxE]
        simp only [hfun, g, Set.indicator_of_mem hf, Set.indicator_of_mem hm,
          Pi.one_apply, mul_one]
      · have hxE : x ∉ E := fun h => hx2 h.2
        have hf : Preorder.frestrictLe N x ∈ Fset := (hmemF x).mpr hx1
        have hm : mcDrop N x ∉ A0 := hx2
        rw [Set.indicator_of_notMem hxE]
        simp only [hfun, g, Set.indicator_of_mem hf, Set.indicator_of_notMem hm,
          Pi.one_apply, mul_zero]
    · have hxE : x ∉ E := fun h => hx1 h.1
      have hf : Preorder.frestrictLe N x ∉ Fset := fun h => hx1 ((hmemF x).mp h)
      rw [Set.indicator_of_notMem hxE]
      simp only [hfun, Set.indicator_of_notMem hf, zero_mul]
  rw [hleft]
  have hshift := lintegral_trajFrom_shift_det step N s₀
    (h := hfun) hhfun (g := g) hg
  rw [hshift]
  have hgint : ∀ s : UrnState × ℕ,
      (∫⁻ y, g y ∂(trajFrom step s)) = (trajFrom step s) A0 := by
    intro s
    simpa [g] using lintegral_indicator_one hA0
  have hpoint : ∀ x : ℕ → UrnState × ℕ,
      hfun (Preorder.frestrictLe N x) * (∫⁻ y, g y ∂(trajFrom step (x N))) ≤
        (3 / 4) ^ L := by
    intro x
    by_cases hx1 : 2 * M + Nat.ceil ρ < (x N).1.colors
    · have hf : Preorder.frestrictLe N x ∈ Fset := (hmemF x).mpr hx1
      have hfun_one : hfun (Preorder.frestrictLe N x) = 1 := by
        simp only [hfun, Set.indicator_of_mem hf, Pi.one_apply]
      rw [hfun_one, one_mul, hgint]
      exact trajFrom_draw_outside_le hρ ν S hS L (x N) hx1
    · have hf : Preorder.frestrictLe N x ∉ Fset := fun h => hx1 ((hmemF x).mp h)
      have hfun_zero : hfun (Preorder.frestrictLe N x) = 0 := by
        simp only [hfun, Set.indicator_of_notMem hf]
      rw [hfun_zero, zero_mul]
      exact bot_le
  calc (∫⁻ x, hfun (Preorder.frestrictLe N x) *
          (∫⁻ y, g y ∂(trajFrom step (x N))) ∂(trajFrom step s₀))
      ≤ ∫⁻ _x : ℕ → UrnState × ℕ, ((3 / 4) ^ L) ∂(trajFrom step s₀) :=
        lintegral_mono hpoint
    _ = (3 / 4) ^ L := by rw [lintegral_const, measure_univ, mul_one]

private lemma urnTrajectory_ae_draw_outside_finset {ρ : ℝ} (hρ : 0 < ρ)
    {ν : PMF ℕ} (hν0 : ν 0 < 1) (S : Finset ℕ) :
    ∀ᵐ x ∂(urnTrajectory ρ hρ ν),
      ∃ t : ℕ, (x (t + 1)).2 ≠ 0 ∧ (x (t + 1)).2 ∉ S := by
  classical
  let M : ℕ := S.card + 1
  have hS : S.card < M := by dsimp [M]; omega
  let B : ℕ := 2 * M + Nat.ceil ρ
  let R : UrnState × ℕ → UrnState × ℕ → Prop :=
    fun _ s' => s'.2 ≠ 0 ∧ s'.2 ∉ S
  have hsub : (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 := by
    have hsum_quarter : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
      calc (3 / 4 : ℝ≥0∞) + 1 / 4
          = (4 : ℝ≥0∞)⁻¹ * 3 + (4 : ℝ≥0∞)⁻¹ * 1 := by
              rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        _ = (4 : ℝ≥0∞)⁻¹ * 4 := by
              rw [← mul_add]
              norm_num
        _ = 1 := by
              rw [mul_comm]
              exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    exact ENNReal.sub_eq_of_eq_add (by norm_num : (1 / 4 : ℝ≥0∞) ≠ ⊤) hsum_quarter.symm
  have hlt34 : (3 / 4 : ℝ≥0∞) < 1 := by
    rw [← hsub]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top (by norm_num) (by norm_num)
  have hlim : Tendsto (fun L : ℕ => ((3 / 4 : ℝ≥0∞)) ^ L) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt34
  have hForever : ∀ N : ℕ,
      (urnTrajectory ρ hρ ν) {x : ℕ → UrnState × ℕ |
        B < (x N).1.colors ∧ ∀ t : ℕ, ¬ R (x (N + t)) (x (N + t + 1))} = 0 := by
    intro N
    have hle : ∀ L : ℕ,
        (urnTrajectory ρ hρ ν) {x : ℕ → UrnState × ℕ |
          B < (x N).1.colors ∧ ∀ t : ℕ, ¬ R (x (N + t)) (x (N + t + 1))} ≤
          (3 / 4) ^ L := by
      intro L
      refine le_trans (measure_mono ?_)
        (trajFrom_block_draw_outside_le (ρ := ρ) hρ ν S hS N L)
      intro x hx
      refine ⟨hx.1, fun t ht => ?_⟩
      change ¬ R (x (t + N)) (x (t + 1 + N))
      have e1 : t + N = N + t := Nat.add_comm _ _
      have e2 : t + 1 + N = N + t + 1 := by omega
      rw [e1, e2]
      exact hx.2 t
    have hμ0 : (urnTrajectory ρ hρ ν) {x : ℕ → UrnState × ℕ |
        B < (x N).1.colors ∧ ∀ t : ℕ, ¬ R (x (N + t)) (x (N + t + 1))} ≤ 0 :=
      ge_of_tendsto hlim (Eventually.of_forall hle)
    exact le_antisymm hμ0 bot_le
  have hcolors := urnTrajectory_ae_colors_tendsto_unbounded hρ hν0
  have hnotcol : (urnTrajectory ρ hρ ν)
      {x : ℕ → UrnState × ℕ |
        ¬ ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors} = 0 :=
    ae_iff.mp hcolors
  let Bad : Set (ℕ → UrnState × ℕ) :=
    {x | ∀ t : ℕ, ¬ R (x t) (x (t + 1))}
  have hBad_zero : (urnTrajectory ρ hρ ν) Bad = 0 := by
    have hsubBad : Bad ⊆
        (Bad ∩ {x : ℕ → UrnState × ℕ |
          ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors}) ∪
        {x : ℕ → UrnState × ℕ |
          ¬ ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors} := by
      intro x hx
      by_cases hp : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors
      · left; exact ⟨hx, hp⟩
      · right; exact hp
    have hBad_col : (Bad ∩ {x : ℕ → UrnState × ℕ |
        ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors}) ⊆
        ⋃ N : ℕ, {x : ℕ → UrnState × ℕ |
          B < (x N).1.colors ∧ ∀ t : ℕ, ¬ R (x (N + t)) (x (N + t + 1))} := by
      intro x hx
      obtain ⟨hb, hc⟩ := hx
      obtain ⟨N, hN⟩ := hc (B + 1)
      refine Set.mem_iUnion.mpr ⟨N, ?_⟩
      have hBN : B < (x N).1.colors := by
        have := hN N le_rfl
        omega
      refine ⟨hBN, fun t => ?_⟩
      exact hb (N + t)
    have hUnion0 : (urnTrajectory ρ hρ ν)
        (⋃ N : ℕ, {x : ℕ → UrnState × ℕ |
          B < (x N).1.colors ∧ ∀ t : ℕ, ¬ R (x (N + t)) (x (N + t + 1))}) = 0 :=
      measure_iUnion_null hForever
    have hBad_le0 : (urnTrajectory ρ hρ ν) Bad ≤ 0 :=
      calc (urnTrajectory ρ hρ ν) Bad
          ≤ (urnTrajectory ρ hρ ν) ((Bad ∩ {x : ℕ → UrnState × ℕ |
              ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors}) ∪
            {x : ℕ → UrnState × ℕ |
              ¬ ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors}) :=
            measure_mono hsubBad
        _ ≤ (urnTrajectory ρ hρ ν) (Bad ∩ {x : ℕ → UrnState × ℕ |
              ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors}) +
            (urnTrajectory ρ hρ ν) {x : ℕ → UrnState × ℕ |
              ¬ ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors} :=
            measure_union_le _ _
        _ ≤ (urnTrajectory ρ hρ ν) (⋃ N : ℕ, {x : ℕ → UrnState × ℕ |
              B < (x N).1.colors ∧ ∀ t : ℕ, ¬ R (x (N + t)) (x (N + t + 1))}) + 0 :=
            add_le_add (measure_mono hBad_col) (le_of_eq hnotcol)
        _ = 0 := by rw [hUnion0, zero_add]
    exact le_antisymm hBad_le0 bot_le
  rw [ae_iff]
  have hset : {x : ℕ → UrnState × ℕ |
      ¬ ∃ t : ℕ, (x (t + 1)).2 ≠ 0 ∧ (x (t + 1)).2 ∉ S} = Bad := by
    ext x
    simp only [Bad, Set.mem_ofPred_eq, not_exists, R]
  rw [hset]
  exact hBad_zero

@[expose] def urnSeenNonzero (x : ℕ → UrnState × ℕ) (t : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 t).image fun m => (x m).2).filter fun i => i ≠ 0

lemma mem_urnSeenNonzero {x : ℕ → UrnState × ℕ} {t i : ℕ} :
    i ∈ urnSeenNonzero x t ↔
      i ≠ 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ t ∧ (x m).2 = i := by
  classical
  unfold urnSeenNonzero
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨m, hm, hdraw⟩, hne⟩
    rw [Finset.mem_Icc] at hm
    exact ⟨hne, m, hm.1, hm.2, hdraw⟩
  · rintro ⟨hne, m, hm1, hmt, hdraw⟩
    exact ⟨⟨m, Finset.mem_Icc.mpr ⟨hm1, hmt⟩, hdraw⟩, hne⟩

lemma urnSeenNonzero_mono (x : ℕ → UrnState × ℕ) {t t' : ℕ} (ht : t ≤ t') :
    urnSeenNonzero x t ⊆ urnSeenNonzero x t' := by
  intro i hi
  rw [mem_urnSeenNonzero] at hi ⊢
  obtain ⟨hne, m, hm1, hmt, hdraw⟩ := hi
  exact ⟨hne, m, hm1, le_trans hmt ht, hdraw⟩

lemma mem_urnSeenNonzero_of_draw {x : ℕ → UrnState × ℕ} {m t i : ℕ}
    (hm1 : 1 ≤ m) (hmt : m ≤ t) (hdraw : (x m).2 = i) (hne : i ≠ 0) :
    i ∈ urnSeenNonzero x t := by
  rw [mem_urnSeenNonzero]
  exact ⟨hne, m, hm1, hmt, hdraw⟩

lemma urnPosCount_eq_card_posIdx (x : ℕ → UrnState × ℕ) (k : ℕ) :
    urnPosCount x k =
      ((Finset.range (urnColorsAtZeroTime x k)).filter
        fun m => 1 ≤ urnDrawCountAtZeroTime x k (m + 1)).card := by
  classical
  let N := urnColorsAtZeroTime x k
  let f : ℕ → ℕ := fun m => urnDrawCountAtZeroTime x k (m + 1)
  have hlist : offspringList x k = (List.range N).map f := rfl
  unfold urnPosCount
  rw [hlist, List.filter_map, List.length_map]
  change ((List.range N).filter fun m => 1 ≤ f m).length =
    ((Finset.range N).filter fun m => 1 ≤ f m).card
  have hnodup : ((List.range N).filter fun m => 1 ≤ f m).Nodup :=
    List.nodup_range.filter _
  have hto : ((List.range N).filter fun m => 1 ≤ f m).toFinset =
      (Finset.range N).filter fun m => 1 ≤ f m := by
    ext m
    simp [Finset.mem_filter]
  rw [← List.toFinset_card_of_nodup hnodup, hto]

lemma card_seen_le_urnPosCount_of_good {x : ℕ → UrnState × ℕ}
    (hstep : ∀ m : ℕ, (x m).1.colors ≤ (x (m + 1)).1.colors ∧
      (x (m + 1)).2 < (x (m + 1)).1.colors)
    (hzero : ∀ k : ℕ, 1 ≤ k → urnZeroTime x k ≠ ⊤)
    {t M : ℕ} (hM : M ≤ (urnSeenNonzero x t).card) :
    M ≤ urnPosCount x (urnZeroCount x t + 1) := by
  classical
  let k : ℕ := urnZeroCount x t + 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hzt : urnZeroTime x k ≠ ⊤ := hzero k hk1
  let τ : ℕ := (urnZeroTime x k).untopD 0
  have hτcount : urnZeroCount x τ = k :=
    urnZeroCount_untopD_urnZeroTime x hzt
  have htτ : t < τ := by
    by_contra hle
    have hle' : τ ≤ t := le_of_not_gt hle
    have hcnt := urnZeroCount_mono x hle'
    rw [hτcount] at hcnt
    dsimp [k] at hcnt
    omega
  have hmono : Monotone fun n => (x n).1.colors :=
    monotone_nat_of_le_succ fun m => (hstep m).1
  let PosIdx : Finset ℕ :=
    (Finset.range (urnColorsAtZeroTime x k)).filter
      fun m => 1 ≤ urnDrawCountAtZeroTime x k (m + 1)
  have hpos_eq : urnPosCount x k = PosIdx.card :=
    urnPosCount_eq_card_posIdx x k
  have hcolors_def : urnColorsAtZeroTime x k = (x τ).1.colors - 1 := rfl
  have hmaps : Set.MapsTo (fun i : ℕ => i - 1) (urnSeenNonzero x t) PosIdx := by
    intro i hi
    change i ∈ urnSeenNonzero x t at hi
    rw [mem_urnSeenNonzero] at hi
    obtain ⟨hine, m, hm1, hmt, hdraw⟩ := hi
    have hmτ : m ≤ τ := le_of_lt (lt_of_le_of_lt hmt htτ)
    have hdrawlt : (x m).2 < (x m).1.colors := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simpa using (hstep m').2
    have hcol_t : (x m).1.colors ≤ (x t).1.colors := hmono hmt
    have hcol_τ : (x t).1.colors ≤ (x τ).1.colors := hmono htτ.le
    have hi_lt : i < (x τ).1.colors := by
      rw [← hdraw]
      exact lt_of_lt_of_le hdrawlt (le_trans hcol_t hcol_τ)
    have hτ1 : 1 ≤ (x τ).1.colors := (x τ).1.one_le
    have hi_pos : 1 ≤ i := by omega
    have hltN : i - 1 < urnColorsAtZeroTime x k := by
      rw [hcolors_def]
      omega
    have hi_sub : (i - 1) + 1 = i := by omega
    have hcnt_t : 1 ≤ urnColorCount x t i := by
      have hpos : 0 < urnColorCount x t i := by
        unfold urnColorCount
        rw [Finset.card_pos]
        refine ⟨m, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hm1, hmt⟩, hdraw⟩
      omega
    have hcnt_mono : urnColorCount x t i ≤ urnColorCount x τ i :=
      urnColorCount_mono x i htτ.le
    have hdraw_cnt : 1 ≤ urnDrawCountAtZeroTime x k (i - 1 + 1) := by
      rw [hi_sub]
      change 1 ≤ urnColorCount x ((urnZeroTime x k).untopD 0) i
      exact le_trans hcnt_t hcnt_mono
    change i - 1 ∈ PosIdx
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hltN, hdraw_cnt⟩
  have hinj : Set.InjOn (fun i : ℕ => i - 1) (urnSeenNonzero x t) := by
    intro i hi j hj hij
    change i ∈ urnSeenNonzero x t at hi
    change j ∈ urnSeenNonzero x t at hj
    rw [mem_urnSeenNonzero] at hi hj
    have hi_ne : i ≠ 0 := hi.1
    have hj_ne : j ≠ 0 := hj.1
    change i - 1 = j - 1 at hij
    omega
  have hcard_le : (urnSeenNonzero x t).card ≤ PosIdx.card :=
    Finset.card_le_card_of_injOn (fun i : ℕ => i - 1) hmaps hinj
  calc M ≤ (urnSeenNonzero x t).card := hM
    _ ≤ PosIdx.card := hcard_le
    _ = urnPosCount x k := hpos_eq.symm

private lemma exists_stable_urnSeenNonzero_of_card_lt {x : ℕ → UrnState × ℕ} {M : ℕ}
    (h : ∀ t : ℕ, (urnSeenNonzero x t).card < M) :
    ∃ t0 : ℕ, ∀ t ≥ t0, urnSeenNonzero x t = urnSeenNonzero x t0 := by
  classical
  have hMpos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (h 0)
  have h0card : (urnSeenNonzero x 0).card = 0 := by
    unfold urnSeenNonzero
    simp
  let R : Finset ℕ := (Finset.range M).filter fun c =>
    ∃ t : ℕ, (urnSeenNonzero x t).card = c
  have hR0 : 0 ∈ R := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_range.mpr hMpos, ⟨0, h0card⟩⟩
  let c0 : ℕ := R.max' ⟨0, hR0⟩
  have hc0mem : c0 ∈ R := Finset.max'_mem R ⟨0, hR0⟩
  obtain ⟨t0, ht0⟩ := (Finset.mem_filter.mp hc0mem).2
  refine ⟨t0, fun t ht => ?_⟩
  have hcard_t_le : (urnSeenNonzero x t).card ≤ c0 := by
    have hmem : (urnSeenNonzero x t).card ∈ R := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (h t), ⟨t, rfl⟩⟩
    exact Finset.le_max' R ((urnSeenNonzero x t).card) hmem
  rw [← ht0] at hcard_t_le
  have hmono := urnSeenNonzero_mono x ht
  exact (Finset.eq_of_subset_of_card_le hmono hcard_t_le).symm

private lemma urnTrajectory_ae_seen_unbounded {ρ : ℝ} (hρ : 0 < ρ)
    {ν : PMF ℕ} (hν0 : ν 0 < 1) :
    ∀ᵐ x ∂(urnTrajectory ρ hρ ν),
      ∀ M : ℕ, ∃ t : ℕ, M ≤ (urnSeenNonzero x t).card := by
  classical
  have hper : ∀ M : ℕ, ∀ᵐ x ∂(urnTrajectory ρ hρ ν),
      ∃ t : ℕ, M ≤ (urnSeenNonzero x t).card := by
    intro M
    let Bad : Set (ℕ → UrnState × ℕ) :=
      {x | ∀ t : ℕ, (urnSeenNonzero x t).card < M}
    have hBad_zero : (urnTrajectory ρ hρ ν) Bad = 0 := by
      have hcover : Bad ⊆
          ⋃ S : {S : Finset ℕ // S.card < M},
            {x : ℕ → UrnState × ℕ | ¬ ∃ t : ℕ,
              (x (t + 1)).2 ≠ 0 ∧ (x (t + 1)).2 ∉ S.val} := by
        intro x hx
        obtain ⟨t0, ht0⟩ := exists_stable_urnSeenNonzero_of_card_lt hx
        let S : Finset ℕ := urnSeenNonzero x t0
        have hScard : S.card < M := hx t0
        refine Set.mem_iUnion.mpr ⟨⟨S, hScard⟩, ?_⟩
        intro hout
        obtain ⟨t, htne, htnotS⟩ := hout
        have hmem : (x (t + 1)).2 ∈ urnSeenNonzero x (max (t + 1) t0) :=
          mem_urnSeenNonzero_of_draw (x := x) (m := t + 1) (t := max (t + 1) t0)
            (by omega) (le_max_left _ _) rfl htne
        rw [ht0 _ (le_max_right _ _)] at hmem
        exact htnotS hmem
      have hBad_le0 : (urnTrajectory ρ hρ ν) Bad ≤ 0 :=
        calc (urnTrajectory ρ hρ ν) Bad
            ≤ (urnTrajectory ρ hρ ν) (⋃ S : {S : Finset ℕ // S.card < M},
                {x : ℕ → UrnState × ℕ | ¬ ∃ t : ℕ,
                  (x (t + 1)).2 ≠ 0 ∧ (x (t + 1)).2 ∉ S.val}) :=
              measure_mono hcover
          _ = 0 := by
              refine measure_iUnion_null (fun S => ?_)
              have hS := urnTrajectory_ae_draw_outside_finset hρ hν0 S.val
              exact ae_iff.mp hS
      exact le_antisymm hBad_le0 bot_le
    have hnotBad : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), x ∉ Bad := by
      rw [ae_iff]
      simpa using hBad_zero
    filter_upwards [hnotBad] with x hx
    by_contra hno
    have hlt : ∀ t : ℕ, (urnSeenNonzero x t).card < M := by
      intro t
      by_contra hge
      exact hno ⟨t, le_of_not_gt hge⟩
    exact hx hlt
  exact ae_all_iff.mpr hper

private theorem urnTrajectory_ae_urnPosCount_unbounded_aux {ρ : ℝ} (hρ : 0 < ρ)
    {ν : PMF ℕ} (hν0 : ν 0 < 1)
    (hstep_all : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ m : ℕ,
      (x m).1.colors ≤ (x (m + 1)).1.colors ∧
        (x (m + 1)).2 < (x (m + 1)).1.colors)
    (hzero_all : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ k : ℕ, 1 ≤ k →
      urnZeroTime x k ≠ ⊤) :
    ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ M : ℕ, ∃ k : ℕ, M ≤ urnPosCount x k := by
  classical
  filter_upwards [urnTrajectory_ae_seen_unbounded hρ hν0, hstep_all, hzero_all]
    with x hxseen hxstep hxzero M
  obtain ⟨t, ht⟩ := hxseen M
  exact ⟨urnZeroCount x t + 1,
    card_seen_le_urnPosCount_of_good hxstep hxzero ht⟩


/-- Under `ν 0 < 1` and the subcritical urn growth assumptions, the number of
positive-draw children `urnPosCount x k` is unbounded along the urn trajectory a.s.;
hence the root stopping index `rootStopIndex U M` exists a.s. for every `M`. -/
theorem urnTrajectory_ae_urnPosCount_unbounded {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν0 : ν 0 < 1)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ M : ℕ, ∃ k : ℕ, M ≤ urnPosCount x k := by
  classical
  have hstep_all : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ m : ℕ,
      (x m).1.colors ≤ (x (m + 1)).1.colors ∧
        (x (m + 1)).2 < (x (m + 1)).1.colors :=
    urnTrajectory_ae_step ρ hρ ν
  have hzero_all : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ k : ℕ, 1 ≤ k →
      urnZeroTime x k ≠ ⊤ := by
    have hper : ∀ k : ℕ, ∀ᵐ x ∂(urnTrajectory ρ hρ ν), 1 ≤ k →
        urnZeroTime x k ≠ ⊤ := by
      intro k
      by_cases hk : 1 ≤ k
      · filter_upwards
          [urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν k initialUrn 0]
          with x hx _
        exact hx
      · exact Filter.Eventually.of_forall fun _ h => absurd h hk
    exact ae_all_iff.mpr hper
  exact urnTrajectory_ae_urnPosCount_unbounded_aux hρ hν0 hstep_all hzero_all


/-- Along an independent urn array, the root urn has unbounded positive-draw children
almost surely, so `rootStopIndex U M` exists for every `M` almost surely. -/
theorem urnArrayMeasure_ae_rootPosCount_unbounded {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν0 : ν 0 < 1)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∀ᵐ U ∂(urnArrayMeasure ρ hρ ν), ∀ M : ℕ, ∃ k : ℕ, M ≤ rootPosCount U k := by
  have hmap : (urnArrayMeasure ρ hρ ν).map (fun U : List ℕ → ℕ → UrnState × ℕ => U []) =
      urnTrajectory ρ hρ ν := by
    unfold urnArrayMeasure
    exact Measure.infinitePi_map_eval (fun _ : List ℕ => urnTrajectory ρ hρ ν) []
  have hroot := urnTrajectory_ae_urnPosCount_unbounded hρ hν0 hν_summ hρν
  rw [← hmap] at hroot
  exact ae_of_ae_map (measurable_pi_apply ([] : List ℕ)).aemeasurable hroot

lemma tsum_eq_zero_add_nat (f : ℕ → ℝ≥0∞) :
    f 0 + ∑' k : ℕ, f (k + 1) = ∑' k : ℕ, f k := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n => ?_
    rw [add_comm, ← Finset.sum_range_succ' f n]
    exact le_iSup (fun m => ∑ i ∈ Finset.range m, f i) (n + 1)
  · refine iSup_le fun n => ?_
    cases n with
    | zero => simp
    | succ n =>
        rw [Finset.sum_range_succ', add_comm]
        exact le_iSup (fun m => f 0 + ∑ i ∈ Finset.range m, f (i + 1)) n

private lemma urnYLaw_zero_toReal_le {ρ : ℝ} (hρ : 0 < ρ) (i ℓ : ℕ) :
    (urnYLaw ρ hρ i ℓ 0).toReal ≤ (1 + ρ) * (urnYLaw ρ hρ i ℓ 1).toReal := by
  have h1p : 0 < 1 + ρ := by linarith
  have hp0 : 0 ≤ ρ / (1 + ρ) := div_nonneg hρ.le h1p.le
  have hp1 : ρ / (1 + ρ) ≤ 1 := div_le_one_of_le₀ (by linarith) h1p.le
  have h1p_div : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by
    field_simp [h1p.ne']
    ring
  have hnonneg0 : 0 ≤ (Nat.choose (0 + (i - ℓ)) 0 : ℝ) *
      (ρ / (1 + ρ)) ^ (i - ℓ + 1) * (1 - ρ / (1 + ρ)) ^ 0 := by
    positivity
  have hnonneg1 : 0 ≤ (Nat.choose (1 + (i - ℓ)) 1 : ℝ) *
      (ρ / (1 + ρ)) ^ (i - ℓ + 1) * (1 - ρ / (1 + ρ)) ^ 1 := by
    positivity
  rw [urnYLaw_apply, urnYLaw_apply,
    ENNReal.toReal_ofReal hnonneg0, ENNReal.toReal_ofReal hnonneg1]
  have hchoose : (Nat.choose (1 + (i - ℓ)) 1 : ℝ) = ((i - ℓ + 1 : ℕ) : ℝ) := by
    rw [Nat.choose_one_right]
    push_cast
    ring
  have hr1 : (1 : ℝ) ≤ ((i - ℓ + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (i - ℓ)))
  have hp_pow_nonneg : 0 ≤ (ρ / (1 + ρ)) ^ (i - ℓ + 1) := pow_nonneg hp0 _
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one, hchoose]
  rw [h1p_div, pow_one]
  have hmul : (1 + ρ) * (((i - ℓ + 1 : ℕ) : ℝ) *
      (ρ / (1 + ρ)) ^ (i - ℓ + 1) * (1 / (1 + ρ))) =
      ((i - ℓ + 1 : ℕ) : ℝ) * (ρ / (1 + ρ)) ^ (i - ℓ + 1) := by
    field_simp [h1p.ne']
  rw [hmul]
  nlinarith

private lemma urnDeltaNMean_nonneg {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (ℓ : ℕ) :
    0 ≤ urnDeltaNMean ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) ℓ := by
  unfold urnDeltaNMean
  have hmean0 : 0 ≤ ∑' j : ℕ, (j : ℝ) * (ν j).toReal :=
    tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg j) ENNReal.toReal_nonneg
  have hratio : 0 ≤ ρ / (ρ - ∑' j : ℕ, (j : ℝ) * (ν j).toReal) :=
    div_nonneg hρ.le (by linarith)
  exact mul_nonneg hmean0 (pow_nonneg hratio ℓ)

private lemma urnMatrixEntry_zero_le_one {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (i : ℕ) :
    urnMatrixEntry ρ hρ ν i 0 ≤
      ENNReal.ofReal (1 + ρ) * urnMatrixEntry ρ hρ ν i 1 := by
  let mean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hterm : ∀ ℓ ∈ Finset.Icc 1 i,
      (urnYLaw ρ hρ i ℓ 0).toReal * urnDeltaNMean ρ mean ℓ ≤
        (1 + ρ) * ((urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ) := by
    intro ℓ hℓ
    have hℓi : ℓ ≤ i := (Finset.mem_Icc.mp hℓ).2
    have hy := urnYLaw_zero_toReal_le hρ i ℓ
    have hd := urnDeltaNMean_nonneg (ρ := ρ) hρ (ν := ν) hρν ℓ
    calc (urnYLaw ρ hρ i ℓ 0).toReal * urnDeltaNMean ρ mean ℓ
        ≤ ((1 + ρ) * (urnYLaw ρ hρ i ℓ 1).toReal) * urnDeltaNMean ρ mean ℓ :=
          mul_le_mul_of_nonneg_right hy hd
      _ = (1 + ρ) * ((urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ) := by ring
  have hsum : (∑ ℓ ∈ Finset.Icc 1 i,
        (urnYLaw ρ hρ i ℓ 0).toReal * urnDeltaNMean ρ mean ℓ) ≤
      (1 + ρ) * ∑ ℓ ∈ Finset.Icc 1 i,
        (urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ := by
    calc (∑ ℓ ∈ Finset.Icc 1 i,
          (urnYLaw ρ hρ i ℓ 0).toReal * urnDeltaNMean ρ mean ℓ)
        ≤ ∑ ℓ ∈ Finset.Icc 1 i,
            (1 + ρ) * ((urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ) :=
          Finset.sum_le_sum hterm
      _ = (1 + ρ) * ∑ ℓ ∈ Finset.Icc 1 i,
            (urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ := by
          rw [Finset.mul_sum]
  have h1 : urnMatrixEntry ρ hρ ν i 0 =
      ENNReal.ofReal (∑ ℓ ∈ Finset.Icc 1 i,
        (urnYLaw ρ hρ i ℓ 0).toReal * urnDeltaNMean ρ mean ℓ) :=
    urnMatrixEntry_eq_tsum hρ hν_summ hρν i 0
  have h2 : urnMatrixEntry ρ hρ ν i 1 =
      ENNReal.ofReal (∑ ℓ ∈ Finset.Icc 1 i,
        (urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ) :=
    urnMatrixEntry_eq_tsum hρ hν_summ hρν i 1
  rw [h1, h2]
  calc ENNReal.ofReal (∑ ℓ ∈ Finset.Icc 1 i,
        (urnYLaw ρ hρ i ℓ 0).toReal * urnDeltaNMean ρ mean ℓ)
      ≤ ENNReal.ofReal ((1 + ρ) * ∑ ℓ ∈ Finset.Icc 1 i,
          (urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ) :=
        ENNReal.ofReal_le_ofReal hsum
    _ = ENNReal.ofReal (1 + ρ) * ENNReal.ofReal
          (∑ ℓ ∈ Finset.Icc 1 i,
            (urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ) := by
        rw [ENNReal.ofReal_mul (by linarith)]

private lemma urnMatrixTrunc_zero_le_one {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {K : ℕ} (hK : 1 ≤ K) (i : ℕ) :
    urnMatrixTrunc ρ hρ ν K i 0 ≤
      ENNReal.ofReal (1 + ρ) * urnMatrixTrunc ρ hρ ν K i 1 := by
  unfold urnMatrixTrunc
  by_cases hi : i ≤ K
  · rw [ite_eq_left ⟨hi, by omega⟩, ite_eq_left ⟨hi, hK⟩]
    exact urnMatrixEntry_zero_le_one hρ hν_summ hρν i
  · rw [ite_eq_right (by simp [hi]), ite_eq_right (by simp [hi])]
    simp

private lemma urnMatrixPowTrunc_col0_le_col1 {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {K : ℕ} (hK : 1 ≤ K) (d : ℕ) :
    urnMatrixPowTrunc ρ hρ ν K d 1 0 ≤
      ENNReal.ofReal (1 + ρ) * urnMatrixPowTrunc ρ hρ ν K d 1 1 := by
  cases d with
  | zero => simp
  | succ d =>
      rw [urnMatrixPowTrunc_succ, urnMatrixPowTrunc_succ]
      have hstep : ∀ j : ℕ,
          urnMatrixPowTrunc ρ hρ ν K d 1 j * urnMatrixTrunc ρ hρ ν K j 0 ≤
            urnMatrixPowTrunc ρ hρ ν K d 1 j *
              (ENNReal.ofReal (1 + ρ) * urnMatrixTrunc ρ hρ ν K j 1) := by
        intro j
        exact mul_le_mul' le_rfl (urnMatrixTrunc_zero_le_one hρ hν_summ hρν hK j)
      calc (∑' j : ℕ, urnMatrixPowTrunc ρ hρ ν K d 1 j * urnMatrixTrunc ρ hρ ν K j 0)
          ≤ ∑' j : ℕ, urnMatrixPowTrunc ρ hρ ν K d 1 j *
              (ENNReal.ofReal (1 + ρ) * urnMatrixTrunc ρ hρ ν K j 1) :=
            tsum_le_tsum hstep
        _ = ENNReal.ofReal (1 + ρ) *
              ∑' j : ℕ, urnMatrixPowTrunc ρ hρ ν K d 1 j * urnMatrixTrunc ρ hρ ν K j 1 := by
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun j => ?_
            ring

@[expose] noncomputable def bpPosRowMass (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K r i : ℕ) :
    ℝ≥0∞ :=
  ∑' k : ℕ, urnMatrixPowTrunc ρ hρ ν K r i (k + 1)

lemma bpRowMass_le_posRowMass {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {K : ℕ} (hK : 1 ≤ K) (r : ℕ) :
    bpRowMass ρ hρ ν K r 1 ≤
      ENNReal.ofReal (2 + ρ) * bpPosRowMass ρ hρ ν K r 1 := by
  let f : ℕ → ℝ≥0∞ := fun k => urnMatrixPowTrunc ρ hρ ν K r 1 k
  have hsplit : f 0 + ∑' k : ℕ, f (k + 1) = ∑' k : ℕ, f k := tsum_eq_zero_add_nat f
  have hpos_eq : bpPosRowMass ρ hρ ν K r 1 = ∑' k : ℕ, f (k + 1) := rfl
  have hf0_le : f 0 ≤ ENNReal.ofReal (1 + ρ) * bpPosRowMass ρ hρ ν K r 1 := by
    have hf1_le : f 1 ≤ bpPosRowMass ρ hρ ν K r 1 := by
      rw [hpos_eq]
      exact le_tsum (fun k => f (k + 1)) 0
    calc f 0 ≤ ENNReal.ofReal (1 + ρ) * f 1 := by
          simpa [f] using urnMatrixPowTrunc_col0_le_col1 hρ hν_summ hρν hK r
      _ ≤ ENNReal.ofReal (1 + ρ) * bpPosRowMass ρ hρ ν K r 1 :=
          mul_le_mul' le_rfl hf1_le
  have hsum_le : ∑' k : ℕ, f (k + 1) ≤ bpPosRowMass ρ hρ ν K r 1 := le_rfl
  have hcadd : ENNReal.ofReal (2 + ρ) =
      ENNReal.ofReal (1 + ρ) + 1 := by
    rw [show (2 + ρ : ℝ) = (1 + ρ) + 1 by ring,
      ENNReal.ofReal_add (by linarith) (by norm_num), ENNReal.ofReal_one]
  calc ∑' k : ℕ, f k
      = f 0 + ∑' k : ℕ, f (k + 1) := hsplit.symm
    _ ≤ ENNReal.ofReal (1 + ρ) * bpPosRowMass ρ hρ ν K r 1 +
          bpPosRowMass ρ hρ ν K r 1 := add_le_add hf0_le hsum_le
    _ = (ENNReal.ofReal (1 + ρ) + 1) * bpPosRowMass ρ hρ ν K r 1 := by
        rw [add_mul, one_mul]
    _ = ENNReal.ofReal (2 + ρ) * bpPosRowMass ρ hρ ν K r 1 := by rw [hcadd]



private lemma list_map_sum_eq_tsum_count_aux (L : List ℕ) (f : ℕ → ℝ≥0∞) :
    (L.map f).sum = ∑' k : ℕ, (L.count k : ℝ≥0∞) * f k := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hterm : ∀ k : ℕ,
          (((a :: rest).count k : ℕ) : ℝ≥0∞) * f k =
            (if k = a then f a else 0) + (rest.count k : ℝ≥0∞) * f k := by
        intro k
        rw [List.count_cons, Nat.cast_add, right_distrib, add_comm]
        congr 1
        by_cases hk : k = a
        · subst hk
          simp
        · have hb : (a == k) = false := by
            rw [beq_eq_false_iff_ne]
            exact fun h => hk h.symm
          simp [hk, hb]
      have hsingle : (∑' k : ℕ, (if k = a then f a else 0)) = f a := by
        rw [tsum_eq_single a]
        · simp
        · intro k hk
          simp [hk]
      simp_rw [hterm]
      rw [tsum_add, hsingle]

private lemma list_length_eq_tsum_count_aux (L : List ℕ) :
    (((L.length : ℕ) : ℝ≥0∞)) = ∑' k : ℕ, (L.count k : ℝ≥0∞) := by
  have h := list_map_sum_eq_tsum_count_aux L (fun _ => (1 : ℝ≥0∞))
  simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] using h

private lemma count_filter_pos (L : List ℕ) (m : ℕ) :
    (L.filter fun y => 1 ≤ y).count (m + 1) = L.count (m + 1) := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
      rw [List.filter_cons]
      by_cases ha : 1 ≤ a
      · rw [ite_eq_left (decide_eq_true ha), List.count_cons, List.count_cons, ih]
      · rw [ite_eq_right (by simp [ha]), List.count_cons, ih]
        have hne : a ≠ m + 1 := by omega
        simp [hne]

private lemma count_filter_pos_zero (L : List ℕ) :
    (L.filter fun y => 1 ≤ y).count 0 = 0 := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
      rw [List.filter_cons]
      by_cases ha : 1 ≤ a
      · rw [ite_eq_left (decide_eq_true ha), List.count_cons, ih]
        have hne : a ≠ 0 := by omega
        simp [hne]
      · rw [ite_eq_right (by simp [ha])]
        exact ih

lemma list_pos_length_eq_tsum_count (L : List ℕ) :
    (((L.filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞) =
      ∑' k : ℕ, (L.count (k + 1) : ℝ≥0∞) := by
  let Lp := L.filter fun y => 1 ≤ y
  have hlen := list_length_eq_tsum_count_aux Lp
  have hsplit : (∑' k : ℕ, (Lp.count k : ℝ≥0∞)) =
      ((Lp.count 0 : ℕ) : ℝ≥0∞) + ∑' k : ℕ, (Lp.count (k + 1) : ℝ≥0∞) :=
    (tsum_eq_zero_add_nat (fun k => (Lp.count k : ℝ≥0∞))).symm
  rw [hsplit, count_filter_pos_zero] at hlen
  simp only [Nat.cast_zero, zero_add] at hlen
  change (((Lp.length : ℕ) : ℝ≥0∞)) = ∑' k : ℕ, (L.count (k + 1) : ℝ≥0∞)
  rw [hlen]
  refine tsum_congr fun k => ?_
  exact_mod_cast congrArg (fun n : ℕ => (n : ℝ≥0∞)) (count_filter_pos L k)

/-- Positive-type generation volume of a branching trajectory: only particles with
type `≥ 1` are counted (type-`0` children are leaves with no local time). -/
@[expose] noncomputable def bpPosVolume (D : ℕ) (Z : ℕ → List ℕ) : ℕ :=
  ∑ d ∈ Finset.range D, ((Z d).filter fun y => 1 ≤ y).length

lemma measurable_bpPosVolumeReal (D : ℕ) :
    Measurable fun Z : ℕ → List ℕ => ((bpPosVolume D Z : ℕ) : ℝ) := by
  have hEq : (fun Z : ℕ → List ℕ => ((bpPosVolume D Z : ℕ) : ℝ)) =
      fun Z => ∑ d ∈ Finset.range D,
        (((Z d).filter fun y => 1 ≤ y).length : ℝ) := by
    funext Z
    simp [bpPosVolume, Nat.cast_sum]
  rw [hEq]
  exact Finset.measurable_sum _ fun d _ =>
    (Measurable.of_discrete (f := fun L : List ℕ =>
      (((L.filter fun y => 1 ≤ y).length : ℕ) : ℝ))).comp
      (measurable_pi_apply d)

lemma measurable_bpPosVolumeSqReal (D : ℕ) :
    Measurable fun Z : ℕ → List ℕ => ((bpPosVolume D Z : ℕ) : ℝ) ^ 2 :=
  (measurable_bpPosVolumeReal D).pow_const 2

lemma bpPosVolume_le_bpVolume (D : ℕ) (Z : ℕ → List ℕ) :
    bpPosVolume D Z ≤ bpVolume D Z := by
  unfold bpPosVolume bpVolume
  refine Finset.sum_le_sum fun d _ => ?_
  exact List.length_filter_le _ _

private lemma bpPosRowMass_le_bpRowMass (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K r : ℕ) :
    bpPosRowMass ρ hρ ν K r 1 ≤ bpRowMass ρ hρ ν K r 1 := by
  let f : ℕ → ℝ≥0∞ := fun k => urnMatrixPowTrunc ρ hρ ν K r 1 k
  have hsplit : f 0 + ∑' k : ℕ, f (k + 1) = ∑' k : ℕ, f k := tsum_eq_zero_add_nat f
  have hpos : bpPosRowMass ρ hρ ν K r 1 = ∑' k : ℕ, f (k + 1) := rfl
  have hrow : bpRowMass ρ hρ ν K r 1 = ∑' k : ℕ, f k := rfl
  rw [hpos, hrow, ← hsplit]
  exact le_add_self

lemma lintegral_pos_length_gen (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K i d : ℕ) :
    ∫⁻ Z, (((Z d).filter fun y => 1 ≤ y).length : ℝ≥0∞)
        ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      ∑' k : ℕ, urnMatrixPowTrunc ρ hρ ν K d i (k + 1) := by
  have hcongr : ∫⁻ Z, (((Z d).filter fun y => 1 ≤ y).length : ℝ≥0∞)
        ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      ∫⁻ Z, (∑' k : ℕ, ((Z d).count (k + 1) : ℝ≥0∞))
        ∂(bpTrajectoryTrunc ρ hρ ν K i) :=
    lintegral_congr fun Z => list_pos_length_eq_tsum_count (Z d)
  rw [hcongr, lintegral_tsum]
  · exact tsum_congr fun k => bpTrajectoryTrunc_count_expectation ρ hρ ν K d i (k + 1)
  · intro k
    exact (((Measurable.of_discrete (f := fun L : List ℕ => (L.count (k + 1) : ℝ≥0∞))).comp
      (measurable_pi_apply d))).aemeasurable

lemma lintegral_bpPosVolume_eq_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K D : ℕ) :
    ∫⁻ Z, ((bpPosVolume D Z : ℕ) : ℝ≥0∞) ∂(bpTrajectoryTrunc ρ hρ ν K 1) =
      ∑ r ∈ Finset.range D, bpPosRowMass ρ hρ ν K r 1 := by
  have hcongr : ∫⁻ Z, ((bpPosVolume D Z : ℕ) : ℝ≥0∞)
        ∂(bpTrajectoryTrunc ρ hρ ν K 1) =
      ∫⁻ Z, (∑ r ∈ Finset.range D,
        (((Z r).filter fun y => 1 ≤ y).length : ℝ≥0∞))
        ∂(bpTrajectoryTrunc ρ hρ ν K 1) := by
    refine lintegral_congr fun Z => ?_
    simp [bpPosVolume, Nat.cast_sum]
  rw [hcongr, lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun r _ => ?_
    exact lintegral_pos_length_gen ρ hρ ν K 1 r
  · intro r _
    have hm : Measurable fun Z : ℕ → List ℕ =>
        (((Z r).filter fun y => 1 ≤ y).length : ℝ≥0∞) :=
      (Measurable.of_discrete (f := fun L : List ℕ =>
        (((L.filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞))).comp (measurable_pi_apply r)
    exact hm

private lemma lintegral_bpVolume_eq_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K D : ℕ) :
    ∫⁻ Z, ((bpVolume D Z : ℕ) : ℝ≥0∞) ∂(bpTrajectoryTrunc ρ hρ ν K 1) =
      ∑ r ∈ Finset.range D, bpRowMass ρ hρ ν K r 1 := by
  have hcongr : ∫⁻ Z, ((bpVolume D Z : ℕ) : ℝ≥0∞)
        ∂(bpTrajectoryTrunc ρ hρ ν K 1) =
      ∫⁻ Z, (∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞))
        ∂(bpTrajectoryTrunc ρ hρ ν K 1) := by
    refine lintegral_congr fun Z => ?_
    simp [bpVolume, Nat.cast_sum]
  rw [hcongr, lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun r _ => ?_
    exact bpTrajectoryTrunc_length ρ hρ ν K 1 r
  · intro r _
    exact ((Measurable.of_discrete (f := fun L : List ℕ => (L.length : ℝ≥0∞))).comp
      (measurable_pi_apply r))

lemma integral_bpPosVolume_eq_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K D : ℕ) (hrowfin : ∀ r : ℕ, bpRowMass ρ hρ ν K r 1 ≠ ⊤) :
    ∫ Z, ((bpPosVolume D Z : ℕ) : ℝ) ∂(bpTrajectoryTrunc ρ hρ ν K 1) =
      ∑ r ∈ Finset.range D, (bpPosRowMass ρ hρ ν K r 1).toReal := by
  have hnn : ∀ Z : ℕ → List ℕ, 0 ≤ ((bpPosVolume D Z : ℕ) : ℝ) :=
    fun Z => Nat.cast_nonneg _
  have hmeas : AEStronglyMeasurable (fun Z : ℕ → List ℕ => ((bpPosVolume D Z : ℕ) : ℝ))
      (bpTrajectoryTrunc ρ hρ ν K 1) := (measurable_bpPosVolumeReal D).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas]
  have hof : (fun Z : ℕ → List ℕ => ENNReal.ofReal ((bpPosVolume D Z : ℕ) : ℝ)) =
      fun Z : ℕ → List ℕ => ((bpPosVolume D Z : ℕ) : ℝ≥0∞) := by
    funext Z
    exact ENNReal.ofReal_natCast (bpPosVolume D Z)
  rw [hof, lintegral_bpPosVolume_eq_sum]
  have hfin : ∀ r ∈ Finset.range D, bpPosRowMass ρ hρ ν K r 1 ≠ ⊤ := by
    intro r _
    exact ne_top_of_le_ne_top (hrowfin r)
      (bpPosRowMass_le_bpRowMass ρ hρ ν K r)
  exact ENNReal.toReal_sum hfin

private lemma integral_bpVolume_eq_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K D : ℕ) (hrowfin : ∀ r : ℕ, bpRowMass ρ hρ ν K r 1 ≠ ⊤) :
    ∫ Z, ((bpVolume D Z : ℕ) : ℝ) ∂(bpTrajectoryTrunc ρ hρ ν K 1) =
      ∑ r ∈ Finset.range D, (bpRowMass ρ hρ ν K r 1).toReal := by
  have hnn : ∀ Z : ℕ → List ℕ, 0 ≤ ((bpVolume D Z : ℕ) : ℝ) :=
    fun Z => Nat.cast_nonneg _
  have hmeas : AEStronglyMeasurable (fun Z : ℕ → List ℕ => ((bpVolume D Z : ℕ) : ℝ))
      (bpTrajectoryTrunc ρ hρ ν K 1) := (measurable_bpVolumeReal D).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas]
  have hof : (fun Z : ℕ → List ℕ => ENNReal.ofReal ((bpVolume D Z : ℕ) : ℝ)) =
      fun Z : ℕ → List ℕ => ((bpVolume D Z : ℕ) : ℝ≥0∞) := by
    funext Z
    exact ENNReal.ofReal_natCast (bpVolume D Z)
  rw [hof, lintegral_bpVolume_eq_sum]
  have hfin : ∀ r ∈ Finset.range D, bpRowMass ρ hρ ν K r 1 ≠ ⊤ := by
    intro r _
    exact hrowfin r
  exact ENNReal.toReal_sum hfin

/-- **Type-1 positive-volume first moment.** For `K = ⌈c log D⌉`, eventually
`E_1[bpPosVolume D] ≥ c' D`, with the same uniform constant scale as `bpVolume`. -/
theorem eventually_type_one_bpPosVolume_first_moment_ge {ρ t C c : ℝ} (hρpos : 0 < ρ)
    (ν : PMF ℕ) (ht : 1 ≤ t) (htρ : t < ρ) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρpos ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ D : ℕ in atTop,
      c' * (D : ℝ) ≤
        ∫ Z, (((bpPosVolume D Z : ℕ) : ℝ))
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) := by
  obtain ⟨c0, hc0pos, hVol⟩ := eventually_type_one_bpVolume_first_moment_ge
    (ρ := ρ) (t := t) (C := C) (c := c) hρpos ν ht htρ hC0 hc hclog hC hfin
    hν_summ hρν hm_pos hcrit
  refine ⟨c0 / (2 + ρ), by positivity, ?_⟩
  have hK1 : ∀ᶠ D : ℕ in atTop, 1 ≤ ⌈c * Real.log D⌉₊ :=
    (tendsto_ceil_const_mul_log_atTop hc).eventually (eventually_ge_atTop 1)
  filter_upwards [hVol, hK1] with D hD hK
  set K : ℕ := ⌈c * Real.log D⌉₊ with hKdef
  have hrowfin : ∀ r : ℕ, bpRowMass ρ hρpos ν K r 1 ≠ ⊤ := by
    intro r
    have h := tsum_urnMatrixPowTrunc_le_rowBound (ρ := ρ) (t := t) (C := C)
      hρpos ν K hC r 1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa [bpRowMass] using h)
  have hposfin : ∀ r : ℕ, bpPosRowMass ρ hρpos ν K r 1 ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top (hrowfin r) (bpPosRowMass_le_bpRowMass ρ hρpos ν K r)
  have hIvol := integral_bpVolume_eq_sum ρ hρpos ν K D hrowfin
  have hIpos := integral_bpPosVolume_eq_sum ρ hρpos ν K D hrowfin
  have hrow_le : ∀ r ∈ Finset.range D,
      (bpRowMass ρ hρpos ν K r 1).toReal ≤
        (2 + ρ) * (bpPosRowMass ρ hρpos ν K r 1).toReal := by
    intro r _
    have hle := bpRowMass_le_posRowMass hρpos hν_summ hρν hK r
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hposfin r)) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 + ρ)] at hto
    exact hto
  have hsum_le : ∑ r ∈ Finset.range D, (bpRowMass ρ hρpos ν K r 1).toReal ≤
      (2 + ρ) * ∑ r ∈ Finset.range D, (bpPosRowMass ρ hρpos ν K r 1).toReal := by
    calc ∑ r ∈ Finset.range D, (bpRowMass ρ hρpos ν K r 1).toReal
        ≤ ∑ r ∈ Finset.range D, (2 + ρ) * (bpPosRowMass ρ hρpos ν K r 1).toReal :=
          Finset.sum_le_sum hrow_le
      _ = (2 + ρ) * ∑ r ∈ Finset.range D, (bpPosRowMass ρ hρpos ν K r 1).toReal := by
          rw [Finset.mul_sum]
  have hvol_le : ∫ Z, ((bpVolume D Z : ℕ) : ℝ) ∂(bpTrajectoryTrunc ρ hρpos ν K 1) ≤
      (2 + ρ) * ∫ Z, ((bpPosVolume D Z : ℕ) : ℝ)
        ∂(bpTrajectoryTrunc ρ hρpos ν K 1) := by
    rw [hIvol, hIpos]
    exact hsum_le
  have hpos_target : (c0 / (2 + ρ)) * (D : ℝ) ≤
      ∫ Z, ((bpPosVolume D Z : ℕ) : ℝ) ∂(bpTrajectoryTrunc ρ hρpos ν K 1) := by
    have hD0 : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
    have h1 : (c0 / (2 + ρ)) * (D : ℝ) * (2 + ρ) ≤
        (∫ Z, ((bpPosVolume D Z : ℕ) : ℝ) ∂(bpTrajectoryTrunc ρ hρpos ν K 1)) * (2 + ρ) := by
      calc (c0 / (2 + ρ)) * (D : ℝ) * (2 + ρ)
          = c0 * (D : ℝ) := by field_simp [show (2 + ρ) ≠ 0 by positivity]
        _ ≤ ∫ Z, ((bpVolume D Z : ℕ) : ℝ) ∂(bpTrajectoryTrunc ρ hρpos ν K 1) := hD
        _ ≤ (∫ Z, ((bpPosVolume D Z : ℕ) : ℝ)
              ∂(bpTrajectoryTrunc ρ hρpos ν K 1)) * (2 + ρ) := by
            rw [mul_comm]
            exact hvol_le
    exact le_of_mul_le_mul_right h1 (by linarith : (0 : ℝ) < 2 + ρ)
  simpa [K] using hpos_target


/-- **Type-1 positive-volume second moment.** Same `C D³ log D` bound as `bpVolume`,
since `bpPosVolume ≤ bpVolume`. -/
theorem eventually_type_one_bpPosVolume_sq_le {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ Cvol : ℝ, 0 < Cvol ∧ ∀ᶠ D : ℕ in atTop,
      (∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)
        ≤ ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ)))) ∧
      (∫ Z, (((bpPosVolume D Z : ℕ) : ℝ)) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)
        ≤ Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
  obtain ⟨Cvol, hCvol, hEv⟩ := eventually_type_one_bpVolume_sq_le ν hm hρ hρpos ht1 ht ht2
    hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0 hc hC hν_summ hρν hm_pos hcrit
  refine ⟨Cvol, hCvol, ?_⟩
  filter_upwards [hEv, eventually_ge_atTop (3 : ℕ)] with D hD hD3
  have hpt : ∀ Z : ℕ → List ℕ,
      (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 ≤ (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 := by
    intro Z
    have hle : (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ≤ (((bpVolume D Z : ℕ)) : ℝ≥0∞) := by
      exact_mod_cast bpPosVolume_le_bpVolume D Z
    exact pow_le_pow_left' hle 2
  have hlint : ∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) ≤
      ∫⁻ Z, (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) :=
    lintegral_mono hpt
  have h1 : ∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) ≤
      ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) :=
    hlint.trans hD.1
  have hInt_eq : ∫ Z, (((bpPosVolume D Z : ℕ) : ℝ)) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) =
      (∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun Z : ℕ → List ℕ => sq_nonneg (((bpPosVolume D Z : ℕ)) : ℝ))
      (measurable_bpPosVolumeSqReal D).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun Z => ?_
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine ⟨h1, ?_⟩
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by
    have hCvol_nn : 0 ≤ Cvol := hCvol.le
    have hDnn : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
    have hlog_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
    positivity)] at hto
  rw [← hInt_eq] at hto
  exact hto

private lemma chebyshev_iid_bpPosVolume {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {K D M : ℕ} (hM : 0 < M) (hD : 0 < D) {c C : ℝ} (hc : 0 < c)
    (hmean : c * (D : ℝ) ≤
      ∫ Z, (((bpPosVolume D Z : ℕ) : ℝ))
        ∂(bpTrajectoryTrunc ρ hρ ν K 1))
    (hmem : MemLp (fun Z : ℕ → List ℕ => (((bpPosVolume D Z : ℕ) : ℝ))) 2
      (bpTrajectoryTrunc ρ hρ ν K 1))
    (hsq : (∫ Z, ((((bpPosVolume D Z : ℕ) : ℝ)) ^ 2)
        ∂(bpTrajectoryTrunc ρ hρ ν K 1)) ≤ C * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) :
    (Measure.pi (fun _ : Fin M => bpTrajectoryTrunc ρ hρ ν K 1)).real
      {ω : Fin M → (ℕ → List ℕ) |
        (∑ j : Fin M, (((bpPosVolume D (ω j) : ℕ) : ℝ))) ≤
          (c * (M : ℝ) * (D : ℝ)) / 2}
      ≤ 4 * C * (D : ℝ) * Real.log (D : ℝ) / (c ^ 2 * (M : ℝ)) := by
  let μ1 : Measure (ℕ → List ℕ) := bpTrajectoryTrunc ρ hρ ν K 1
  let Ω := Fin M → (ℕ → List ℕ)
  let μM : Measure Ω := Measure.pi (fun _ : Fin M => μ1)
  let V : (ℕ → List ℕ) → ℝ := fun Z => (((bpPosVolume D Z : ℕ) : ℝ))
  let X : Ω → ℝ := fun ω => ∑ j : Fin M, V (ω j)
  have hμ1_prob : IsProbabilityMeasure μ1 := by
    constructor
    dsimp only [μ1]
    unfold bpTrajectoryTrunc
    exact measure_univ
  have : IsProbabilityMeasure μ1 := hμ1_prob
  have hVint : Integrable V μ1 := hmem.integrable (by norm_num)
  have hcoord_int : ∀ j : Fin M, Integrable (fun ω : Ω => V (ω j)) μM := by
    intro j
    exact MeasureTheory.integrable_comp_eval (μ := fun _ : Fin M => μ1) (i := j) hVint
  have hmean_pi : (∫ ω, X ω ∂μM) = (M : ℝ) * (∫ Z, V Z ∂μ1) := by
    change ∫ ω : Ω, (∑ j : Fin M, V (ω j)) ∂μM = (M : ℝ) * ∫ Z, V Z ∂μ1
    rw [show (fun ω : Ω => ∑ j : Fin M, V (ω j)) =
        fun ω => ∑ j ∈ (Finset.univ : Finset (Fin M)), V (ω j) by
      funext ω; simp]
    rw [MeasureTheory.integral_finsetSum (Finset.univ)]
    · have hsingle : ∀ j : Fin M,
          (∫ ω : Ω, V (ω j) ∂μM) = ∫ Z, V Z ∂μ1 := fun j =>
        MeasureTheory.integral_comp_eval (μ := fun _ : Fin M => μ1) (i := j)
          (measurable_bpPosVolumeReal D).aestronglyMeasurable
      simp_rw [hsingle]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · exact fun j _ => hcoord_int j
  have hXint_ge : (M : ℝ) * (c * (D : ℝ)) ≤ ∫ ω, X ω ∂μM := by
    rw [hmean_pi]
    exact mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg M)
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hMP_eval : ∀ j : Fin M,
      MeasurePreserving (fun ω : Ω => ω j) μM μ1 := fun j =>
    measurePreserving_eval (fun _ : Fin M => μ1) j
  have hMemLp_coord : ∀ j : Fin M, MemLp (fun ω : Ω => V (ω j)) 2 μM := fun j =>
    hmem.comp_measurePreserving (hMP_eval j)
  have hVar_sum : ProbabilityTheory.variance X μM =
      (M : ℝ) * ProbabilityTheory.variance V μ1 := by
    have h := ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin M => μ1)
      (X := fun _ => V) (fun _ => hmem)
    have heq : X = (∑ i : Fin M, fun ω : Ω => V (ω i)) := by
      funext ω
      simp [X, Finset.sum_apply]
    rw [heq]
    dsimp only [μM]
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hVar_single_le : ProbabilityTheory.variance V μ1 ≤
      ∫ Z, (V Z) ^ 2 ∂μ1 :=
    ProbabilityTheory.variance_le_expectation_sq (μ := μ1) (X := V)
      (measurable_bpPosVolumeReal D).aestronglyMeasurable
  have hVar_le : ProbabilityTheory.variance X μM ≤
      (M : ℝ) * (C * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
    calc ProbabilityTheory.variance X μM
        = (M : ℝ) * ProbabilityTheory.variance V μ1 := hVar_sum
      _ ≤ (M : ℝ) * (∫ Z, (V Z) ^ 2 ∂μ1) :=
          mul_le_mul_of_nonneg_left hVar_single_le (Nat.cast_nonneg M)
      _ ≤ (M : ℝ) * (C * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) :=
          mul_le_mul_of_nonneg_left (by simpa [V, μ1] using hsq) (Nat.cast_nonneg M)
  have memLp_sum_finset : ∀ s : Finset (Fin M),
      MemLp (fun ω : Ω => ∑ j ∈ s, V (ω j)) 2 μM := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
    | insert a s ha ih =>
        have heq : (fun ω : Ω => ∑ j ∈ insert a s, V (ω j)) =
            fun ω => V (ω a) + ∑ j ∈ s, V (ω j) := by
          funext ω
          rw [Finset.sum_insert ha]
        rw [heq]
        exact (hMemLp_coord a).add ih
  have hXmem : MemLp X 2 μM := by
    have h := memLp_sum_finset Finset.univ
    simpa [X, Finset.sum_apply] using h
  let t : ℝ := c * (M : ℝ) * (D : ℝ) / 2
  have htpos : 0 < t := by
    dsimp only [t]
    positivity
  have hsub : {ω : Ω | X ω ≤ t} ⊆
      {ω : Ω | t ≤ |X ω - ∫ ω, X ω ∂μM|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hω' : X ω ≤ c * (M : ℝ) * (D : ℝ) / 2 := by simpa [t] using hω
    have hmean_ge : c * (M : ℝ) * (D : ℝ) ≤ ∫ ω, X ω ∂μM := by
      have := hXint_ge
      have hEq : (M : ℝ) * (c * (D : ℝ)) = c * (M : ℝ) * (D : ℝ) := by ring
      linarith
    have hle : t ≤ (∫ ω, X ω ∂μM) - X ω := by
      have ht_eq : t = c * (M : ℝ) * (D : ℝ) / 2 := rfl
      linarith
    have hnonneg : 0 ≤ (∫ ω, X ω ∂μM) - X ω := le_trans htpos.le hle
    have hsub_eq : X ω - ∫ ω, X ω ∂μM = -((∫ ω, X ω ∂μM) - X ω) := by ring
    rw [hsub_eq, abs_neg, abs_of_nonneg hnonneg]
    exact hle
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (μ := μM) hXmem (c := t) htpos
  have hreal_le : μM.real {ω : Ω | X ω ≤ t} ≤
      ProbabilityTheory.variance X μM / t ^ 2 := by
    calc μM.real {ω : Ω | X ω ≤ t}
        ≤ μM.real {ω : Ω | t ≤ |X ω - ∫ ω, X ω ∂μM|} := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ = (μM {ω : Ω | t ≤ |X ω - ∫ ω, X ω ∂μM|}).toReal := rfl
      _ ≤ (ENNReal.ofReal (ProbabilityTheory.variance X μM / t ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = ProbabilityTheory.variance X μM / t ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg X μM)
            (sq_nonneg t))
  refine hreal_le.trans ?_
  have hdiv : ProbabilityTheory.variance X μM / t ^ 2 ≤
      ((M : ℝ) * (C * ((D : ℝ) ^ 3 * Real.log (D : ℝ)))) / t ^ 2 :=
    div_le_div_of_nonneg_right hVar_le (sq_nonneg t)
  refine hdiv.trans_eq ?_
  dsimp only [t]
  field_simp [hc.ne', hMposR.ne', hDposR.ne']
  ring

/-- Finite second moment of `bpPosVolume` from a finite `ℝ≥0∞` lintegral of its square. -/
private lemma memLp_bpPosVolume_two_of_lintegral_lt {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {K D : ℕ}
    (hfin : ∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρ ν K 1) < ⊤) :
    MemLp (fun Z : ℕ → List ℕ => (((bpPosVolume D Z : ℕ) : ℝ))) 2
      (bpTrajectoryTrunc ρ hρ ν K 1) := by
  rw [memLp_two_iff_integrable_sq (measurable_bpPosVolumeReal D).aestronglyMeasurable]
  refine ⟨(measurable_bpPosVolumeSqReal D).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z : ℕ → List ℕ =>
    sq_nonneg (((bpPosVolume D Z : ℕ) : ℝ)))]
  have hcongr : (fun Z : ℕ → List ℕ => ENNReal.ofReal
        ((((bpPosVolume D Z : ℕ) : ℝ)) ^ 2)) =
      fun Z : ℕ → List ℕ => (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 := by
    funext Z
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hcongr]
  exact hfin

/-- **Instantiated i.i.d. Chebyshev bound** for the type-1 truncated branching process
at truncation `K = ⌈c log D⌉`, uniform in `M ≥ 1`. -/
theorem eventually_chebyshev_iid_bpPosVolume {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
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
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ᶠ D : ℕ in atTop, ∀ {M : ℕ}, 0 < M →
      (Measure.pi
          (fun _ : Fin M =>
            bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)).real
        {ω : Fin M → (ℕ → List ℕ) |
          (∑ j : Fin M, (((bpPosVolume D (ω j) : ℕ) : ℝ))) ≤
            (c₀ * (M : ℝ) * (D : ℝ)) / 2}
        ≤ 4 * C₀ * (D : ℝ) * Real.log (D : ℝ) / (c₀ ^ 2 * (M : ℝ)) := by
  have htρ : t < ρ := by rw [hρ]; linarith
  obtain ⟨c₀, hc₀pos, hMeanEv⟩ := eventually_type_one_bpPosVolume_first_moment_ge
    (ρ := ρ) (t := t) (C := C) (c := c) hρpos ν ht htρ hC0 hc hclog hC hfin hν_summ
    hρν hm_pos hcrit
  obtain ⟨C₀, hC₀pos, hSqEv⟩ := eventually_type_one_bpPosVolume_sq_le ν hm hρ hρpos ht1 ht ht2
    hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0 hc hC hν_summ hρν hm_pos hcrit
  refine ⟨c₀, C₀, hc₀pos, hC₀pos, ?_⟩
  filter_upwards [hMeanEv, hSqEv, eventually_ge_atTop (1 : ℕ)] with D hMeanD hSqD hD1
  intro M hM
  have hDpos : 0 < D := by omega
  have hsq : (∫ Z, ((((bpPosVolume D Z : ℕ) : ℝ)) ^ 2)
      ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)) ≤
      C₀ * ((D : ℝ) ^ 3 * Real.log (D : ℝ)) := hSqD.2
  have hL2_fin : ∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) < ⊤ :=
    lt_of_le_of_lt hSqD.1 ENNReal.ofReal_lt_top
  have hmem := memLp_bpPosVolume_two_of_lintegral_lt hρpos ν hL2_fin
  exact chebyshev_iid_bpPosVolume hρpos ν hM hDpos hc₀pos hMeanD hmem hsq

/-! ### Milestone 4B-2: total-local-time bounds and root-loop-time tail -/



/-! ### Step 3A: root-stop-index conditional Chebyshev bound -/

/-- Index list of positive entries of a list of offspring types. -/
@[expose] noncomputable def positiveChildIdxListFromOffspring (l : List ℕ) : List ℕ :=
  ((List.range l.length).filter fun m => 1 ≤ l.getD m 0).map fun m => m + 1

/-- Positive-draw child indices of the root urn at its `k`-th zero time. -/
@[expose] noncomputable def activeChildList (x : ℕ → UrnState × ℕ) (k : ℕ) : List ℕ :=
  positiveChildIdxListFromOffspring (offspringList x k)

/-- `j`-th active child index (fallback `0` if out of range). -/
@[expose] noncomputable def activeChildAt (x : ℕ → UrnState × ℕ) (k j : ℕ) : ℕ :=
  (activeChildList x k).getD j 0

private lemma map_range_getD_eq (l : List ℕ) :
    (List.range l.length).map (fun m => l.getD m 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem_of_lt hi2

lemma length_activeChildList (x : ℕ → UrnState × ℕ) (k : ℕ) :
    (activeChildList x k).length = urnPosCount x k := by
  unfold activeChildList positiveChildIdxListFromOffspring urnPosCount
  rw [List.length_map]
  let l := offspringList x k
  change ((List.range l.length).filter fun m => 1 ≤ l.getD m 0).length =
    (l.filter fun y => 1 ≤ y).length
  rw [← List.length_map (f := fun m => l.getD m 0)]
  have hf := List.filter_map (p := fun y : ℕ => decide (1 ≤ y))
    (f := fun m => l.getD m 0) (l := List.range l.length)
  rw [map_range_getD_eq l] at hf
  rw [show List.map (fun m => l.getD m 0)
      (List.filter (fun m => decide (1 ≤ l.getD m 0)) (List.range l.length)) =
      List.filter (fun y => decide (1 ≤ y)) l from by
    simpa [Function.comp_def] using hf.symm]

private lemma mem_activeChildList_iff {x : ℕ → UrnState × ℕ} {k c : ℕ} :
    c ∈ activeChildList x k ↔
      1 ≤ c ∧ c ≤ urnColorsAtZeroTime x k ∧
        1 ≤ urnDrawCountAtZeroTime x k c := by
  unfold activeChildList positiveChildIdxListFromOffspring
  rw [List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [List.mem_filter] at hm
    rcases hm with ⟨hmrange, hmpos⟩
    have hmpos : 1 ≤ (offspringList x k).getD m 0 := of_decide_eq_true hmpos
    have hmN : m < (offspringList x k).length := List.mem_range.mp hmrange
    have hN : (offspringList x k).length = urnColorsAtZeroTime x k := by
      simp [offspringList]
    rw [List.getD_eq_getElem_of_lt hmN] at hmpos
    have hget : (offspringList x k)[m] = urnDrawCountAtZeroTime x k (m + 1) := by
      simp only [offspringList, List.getElem_map, List.getElem_range]
    rw [hget] at hmpos
    refine ⟨by omega, ?_, ?_⟩
    · rw [← hN]; omega
    · simpa using hmpos
  · rintro ⟨hc1, hcle, hdraw⟩
    have hN : (offspringList x k).length = urnColorsAtZeroTime x k := by
      simp [offspringList]
    let m := c - 1
    refine ⟨m, ?_, by omega⟩
    rw [List.mem_filter]
    constructor
    · rw [List.mem_range, hN]; omega
    · have hmN : m < (offspringList x k).length := by rw [hN]; omega
      rw [List.getD_eq_getElem_of_lt hmN]
      have hget : (offspringList x k)[m] = urnDrawCountAtZeroTime x k (m + 1) := by
        simp only [offspringList, List.getElem_map, List.getElem_range]
      rw [hget]
      have hm1 : m + 1 = c := by dsimp [m]; omega
      rw [hm1]
      exact decide_eq_true hdraw

lemma activeChildAt_props {x : ℕ → UrnState × ℕ} {k M : ℕ}
    (hlen : M ≤ (activeChildList x k).length) (j : Fin M) :
    1 ≤ activeChildAt x k j.val ∧
      activeChildAt x k j.val ≤ urnColorsAtZeroTime x k ∧
        1 ≤ urnDrawCountAtZeroTime x k (activeChildAt x k j.val) := by
  have hjlt : j.val < (activeChildList x k).length := lt_of_lt_of_le j.isLt hlen
  have hmem : activeChildAt x k j.val ∈ activeChildList x k := by
    unfold activeChildAt
    rw [List.getD_eq_getElem_of_lt hjlt]
    exact List.getElem_mem hjlt
  exact mem_activeChildList_iff.mp hmem

private lemma activeChildList_nodup (x : ℕ → UrnState × ℕ) (k : ℕ) :
    (activeChildList x k).Nodup := by
  unfold activeChildList positiveChildIdxListFromOffspring
  have hfilt : ((List.range (offspringList x k).length).filter fun m =>
      1 ≤ (offspringList x k).getD m 0).Nodup :=
    List.nodup_range.sublist List.filter_sublist
  exact hfilt.map (fun a b hab => by omega)

lemma activeChildAt_injective {x : ℕ → UrnState × ℕ} {k M : ℕ}
    (hlen : M ≤ (activeChildList x k).length) :
    Function.Injective (fun j : Fin M => activeChildAt x k j.val) := by
  intro j₁ j₂ h
  have hlen1 : j₁.val < (activeChildList x k).length := lt_of_lt_of_le j₁.isLt hlen
  have hlen2 : j₂.val < (activeChildList x k).length := lt_of_lt_of_le j₂.isLt hlen
  have heq : (activeChildList x k)[j₁.val] = (activeChildList x k)[j₂.val] := by
    have h1 : activeChildAt x k j₁.val = (activeChildList x k)[j₁.val] := by
      unfold activeChildAt; exact List.getD_eq_getElem_of_lt hlen1
    have h2 : activeChildAt x k j₂.val = (activeChildList x k)[j₂.val] := by
      unfold activeChildAt; exact List.getD_eq_getElem_of_lt hlen2
    rw [← h1, ← h2]; exact h
  have hnd := activeChildList_nodup x k
  exact Fin.ext (hnd.getElem_inj_iff.mp heq)


@[expose] noncomputable def joinRoot (x : ℕ → UrnState × ℕ)
    (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :
    List ℕ → ℕ → UrnState × ℕ :=
  fun w => if h : w = [] then x else V ⟨w, h⟩

@[expose] noncomputable def splitRoot (U : List ℕ → ℕ → UrnState × ℕ) :
    (ℕ → UrnState × ℕ) × ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :=
  (U [], fun w => U w.1)

lemma measurable_joinRoot :
    Measurable fun p : (ℕ → UrnState × ℕ) ×
        ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) =>
      joinRoot p.1 p.2 := by
  refine Measurable.of_eval fun w => ?_
  by_cases hw : w = []
  · subst hw
    have hfun : (fun p : (ℕ → UrnState × ℕ) ×
        ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) => joinRoot p.1 p.2 []) =
        fun p => p.1 := by
      funext p; simp [joinRoot]
    rw [hfun]
    exact measurable_fst
  · have hfun : (fun p : (ℕ → UrnState × ℕ) ×
        ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) => joinRoot p.1 p.2 w) =
        fun p => p.2 ⟨w, hw⟩ := by
      funext p; simp [joinRoot, hw]
    rw [hfun]
    exact (measurable_pi_apply (⟨w, hw⟩ : {w : List ℕ // w ≠ []})).comp measurable_snd

lemma measurable_splitRoot : Measurable splitRoot :=
  (measurable_pi_apply ([] : List ℕ)).prodMk
    (Measurable.of_eval fun w => measurable_pi_apply w.1)

lemma splitRoot_joinRoot (x : ℕ → UrnState × ℕ)
    (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :
    splitRoot (joinRoot x V) = (x, V) := by
  refine Prod.ext ?_ ?_
  · simp [splitRoot, joinRoot]
  · funext w
    simp [splitRoot, joinRoot, w.2]

lemma joinRoot_splitRoot (U : List ℕ → ℕ → UrnState × ℕ) :
    joinRoot (splitRoot U).1 (splitRoot U).2 = U := by
  funext w
  by_cases hw : w = []
  · subst hw; simp [joinRoot, splitRoot]
  · simp [joinRoot, splitRoot, hw]

lemma validUrnArray_of_forall_urnGood {U : List ℕ → ℕ → UrnState × ℕ}
    (h : ∀ w, UrnGood (U w)) : ValidUrnArray U := by
  intro w
  obtain ⟨h0, hstep, hzero⟩ := h w
  refine ⟨h0, hstep, fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [urnZeroTime_zero]
    exact WithTop.coe_ne_top
  · exact hzero k hk

lemma ae_nonroot_urnGood {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∀ᵐ V ∂(Measure.infinitePi
        fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν),
      ∀ w : {w : List ℕ // w ≠ []}, UrnGood (V w) := by
  rw [ae_all_iff]
  intro w
  have hgood := urnTrajectory_ae_good hρ hν_summ hρν
  have hmap := Measure.infinitePi_map_eval
    (fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν) w
  rw [← hmap] at hgood
  exact ae_of_ae_map (measurable_pi_apply w).aemeasurable hgood

private lemma urnPosCount_zero_of_init {x : ℕ → UrnState × ℕ}
    (hx0 : x 0 = (initialUrn, 0)) : urnPosCount x 0 = 0 := by
  unfold urnPosCount
  have hlist : offspringList x 0 = [] := by
    unfold offspringList
    rw [urnColorsAtZeroTime_zero_of_init hx0]
    simp
  rw [hlist]
  simp

lemma urnStopIndex_pos_of_pos {x : ℕ → UrnState × ℕ} {M : ℕ}
    (hM : 0 < M) (hx0 : x 0 = (initialUrn, 0))
    (h : ∃ k : ℕ, M ≤ urnPosCount x k) :
    1 ≤ urnStopIndex x M := by
  by_contra hlt
  have h0 : urnStopIndex x M = 0 := by omega
  have hspec := urnStopIndex_spec h
  rw [h0, urnPosCount_zero_of_init hx0] at hspec
  omega

private lemma measurable_nonroot_simBPTrunc (K c : ℕ) :
    Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      simBPTrunc (nonrootShift c V) K 1 := by
  have hshift : Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      nonrootShift c V :=
    Measurable.of_eval fun w =>
      measurable_pi_apply (⟨c :: w, by simp⟩ : {w : List ℕ // w ≠ []})
  exact (measurable_simBPTrunc K 1).comp hshift


instance bpTrajectoryTrunc_isProbabilityMeasure (ρ : ℝ) (hρ : 0 < ρ)
    (ν : PMF ℕ) (K i : ℕ) :
    IsProbabilityMeasure (bpTrajectoryTrunc ρ hρ ν K i) := by
  constructor
  unfold bpTrajectoryTrunc
  exact measure_univ

private theorem rootLoopCount_ge_rootStopIndex_le_of_cheb {ρ : ℝ} (hρpos : 0 < ρ)
    {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hν0 : ν 0 < 1)
    {c0 C0 : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0)
    {D K M n : ℕ} (hD1 : 1 ≤ D) (hM : 0 < M)
    (hn : (n : ℝ) < c0 * (M : ℝ) * (D : ℝ) / 2)
    (hcheb : (Measure.pi
        (fun _ : Fin M => bpTrajectoryTrunc ρ hρpos ν K 1)).real
        {ω : Fin M → (ℕ → List ℕ) |
          (∑ j : Fin M, (((bpPosVolume D (ω j) : ℕ) : ℝ))) ≤
            (c0 * (M : ℝ) * (D : ℝ)) / 2}
        ≤ 4 * C0 * (D : ℝ) * Real.log (D : ℝ) / (c0 ^ 2 * (M : ℝ))) :
    (urnArrayMeasure ρ hρpos ν).real
      {U : List ℕ → ℕ → UrnState × ℕ |
        rootStopIndex U M ≤ rootLoopCount (simTBRW U) n}
      ≤ 4 * C0 * (D : ℝ) * Real.log (D : ℝ) / (c0 ^ 2 * (M : ℝ)) := by
  classical
  let μroot := urnTrajectory ρ hρpos ν
  let μnr := Measure.infinitePi
    fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρpos ν
  let μ := urnArrayMeasure ρ hρpos ν
  let E : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | rootStopIndex U M ≤ rootLoopCount (simTBRW U) n}
  let B : ℝ := 4 * C0 * (D : ℝ) * Real.log (D : ℝ) / (c0 ^ 2 * (M : ℝ))
  let W : Set (Fin M → (ℕ → List ℕ)) :=
    {ω : Fin M → (ℕ → List ℕ) |
      (∑ j : Fin M, (((bpPosVolume D (ω j) : ℕ) : ℝ))) ≤
        (c0 * (M : ℝ) * (D : ℝ)) / 2}
  let S : Set ((ℕ → UrnState × ℕ) ×
      ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ)) :=
    (fun p => joinRoot p.1 p.2) ⁻¹' E
  have hmeasCount : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      rootLoopCount (simTBRW U) n :=
    (measurable_rootLoopCount n).comp measurable_simTBRW
  have hmeasStop : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      rootStopIndex U M := measurable_rootStopIndex M
  have hmeasE : MeasurableSet E := measurableSet_le hmeasStop hmeasCount
  have hS_meas : MeasurableSet S := measurable_joinRoot hmeasE
  have hpre_split : splitRoot ⁻¹' S = E := by
    ext U
    simp only [Set.mem_preimage, S]
    rw [joinRoot_splitRoot U]
  have hμE : μ E = (μroot.prod μnr) S := by
    calc μ E = μ (splitRoot ⁻¹' S) := by rw [hpre_split]
      _ = (μ.map splitRoot) S := (Measure.map_apply measurable_splitRoot hS_meas).symm
      _ = (μroot.prod μnr) S := by
        have hsplit := urnArrayMeasure_map_split_root (ρ := ρ) hρpos ν
        have hmap : μ.map splitRoot = μroot.prod μnr := by
          change (urnArrayMeasure ρ hρpos ν).map
            (fun U : List ℕ → ℕ → UrnState × ℕ =>
              (U [], fun w : {w : List ℕ // w ≠ []} => U w.1)) =
            (urnTrajectory ρ hρpos ν).prod
              (Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
                urnTrajectory ρ hρpos ν)
          exact hsplit
        rw [hmap]
  have hroot_good : ∀ᵐ x ∂μroot, UrnGood x :=
    urnTrajectory_ae_good hρpos hν_summ hρν
  have hroot_unb : ∀ᵐ x ∂μroot, ∀ M : ℕ, ∃ k : ℕ, M ≤ urnPosCount x k :=
    urnTrajectory_ae_urnPosCount_unbounded hρpos hν0 hν_summ hρν
  have hnr_good : ∀ᵐ V ∂μnr,
      ∀ w : {w : List ℕ // w ≠ []}, UrnGood (V w) :=
    ae_nonroot_urnGood hρpos hν_summ hρν
  have hbad_null : μnr {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
      ¬ ∀ w, UrnGood (V w)} = 0 := by
    rw [ae_iff] at hnr_good
    exact hnr_good
  have hW_meas : MeasurableSet W := by
    have hX : Measurable fun ω : Fin M → (ℕ → List ℕ) =>
        ∑ j : Fin M, (((bpPosVolume D (ω j) : ℕ) : ℝ)) :=
      Finset.measurable_sum _ fun j _ =>
        (measurable_bpPosVolumeReal D).comp (measurable_pi_apply j)
    exact measurableSet_le hX measurable_const
  have hsec : ∀ᵐ x ∂μroot,
      μnr (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal B := by
    filter_upwards [hroot_good, hroot_unb] with x hxgood hxunb
    let k := urnStopIndex x M
    have hkexists : ∃ k : ℕ, M ≤ urnPosCount x k := hxunb M
    have hk_spec : M ≤ urnPosCount x k := urnStopIndex_spec hkexists
    have hk_pos : 1 ≤ k := urnStopIndex_pos_of_pos hM hxgood.1 hkexists
    have hlen : M ≤ (activeChildList x k).length := by
      rw [length_activeChildList]
      exact hk_spec
    let c : Fin M → ℕ := fun j => activeChildAt x k j.val
    have hc_inj : Function.Injective c := activeChildAt_injective hlen
    have hc_one : ∀ j : Fin M, 1 ≤ c j := fun j =>
      (activeChildAt_props hlen j).1
    have hc_le : ∀ j : Fin M, c j ≤ urnColorsAtZeroTime x k := fun j =>
      (activeChildAt_props hlen j).2.1
    have hc_pos : ∀ j : Fin M,
        1 ≤ urnDrawCountAtZeroTime x k (c j) := fun j =>
      (activeChildAt_props hlen j).2.2
    let G : ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) →
        (Fin M → (ℕ → List ℕ)) :=
      fun V j => simBPTrunc (nonrootShift (c j) V) K 1
    have hG_meas : Measurable G :=
      Measurable.of_eval fun j => measurable_nonroot_simBPTrunc K (c j)
    have hsub : Prod.mk x ⁻¹' S ⊆
        {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
          ¬ ∀ w, UrnGood (V w)} ∪ G ⁻¹' W := by
      intro V hV
      by_cases hVbad : V ∈ {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
          ¬ ∀ w, UrnGood (V w)}
      · exact Or.inl hVbad
      · right
        have hVgood : ∀ w : {w : List ℕ // w ≠ []}, UrnGood (V w) := by
          by_contra hnot
          exact hVbad hnot
        let U := joinRoot x V
        have hUvalid : ValidUrnArray U := by
          refine validUrnArray_of_forall_urnGood fun w => ?_
          by_cases hw : w = []
          · subst hw
            simpa [U, joinRoot] using hxgood
          · simpa [U, joinRoot, hw] using hVgood ⟨w, hw⟩
        have hV_event : rootStopIndex U M ≤ rootLoopCount (simTBRW U) n := by
          have hV' : joinRoot x V ∈ E := by simpa [S] using hV
          simpa [E, U] using hV'
        have hkroot : rootStopIndex U M = k := by
          simp [rootStopIndex, k, U, joinRoot]
        have hpath := sum_filter_pos_simBPTrunc_le (U := U) (k := k) (n := n)
          (D := D) (K := K) (M := M) hUvalid hk_pos
          (by simpa [hkroot] using hV_event) c hc_inj hc_one hc_pos hc_le
        have hshift_eq : ∀ j : Fin M,
            shiftUrnArray [c j] U = nonrootShift (c j) V := by
          intro j
          funext w
          simp [shiftUrnArray, nonrootShift, U, joinRoot]
        have hpath' : ∑ j : Fin M, ∑ d ∈ Finset.range D,
            ((simBPTrunc (nonrootShift (c j) V) K 1 d).filter
              fun y => 1 ≤ y).length ≤ n := by
          simpa [hshift_eq] using hpath
        have hsumNat : (∑ j : Fin M,
            bpPosVolume D (simBPTrunc (nonrootShift (c j) V) K 1)) ≤ n := by
          simpa [bpPosVolume] using hpath'
        have hsumReal : (∑ j : Fin M,
            ((bpPosVolume D (simBPTrunc (nonrootShift (c j) V) K 1) : ℕ) : ℝ)) ≤
            (n : ℝ) := by
          exact_mod_cast hsumNat
        have hlow : (∑ j : Fin M,
            (((bpPosVolume D (G V j) : ℕ) : ℝ))) ≤
            (c0 * (M : ℝ) * (D : ℝ)) / 2 := by
          change (∑ j : Fin M,
            ((bpPosVolume D (simBPTrunc (nonrootShift (c j) V) K 1) : ℕ) : ℝ)) ≤
              (c0 * (M : ℝ) * (D : ℝ)) / 2
          exact le_of_lt (hsumReal.trans_lt hn)
        change G V ∈ W
        exact hlow
    have hlow_meas : μnr (G ⁻¹' W) =
        Measure.pi (fun _ : Fin M => bpTrajectoryTrunc ρ hρpos ν K 1) W := by
      rw [← Measure.map_apply hG_meas hW_meas,
        nonroot_shift_bpTrunc_law ρ hρpos ν c hc_inj K]
    have hcheb_enn : Measure.pi
        (fun _ : Fin M => bpTrajectoryTrunc ρ hρpos ν K 1) W ≤
        ENNReal.ofReal B := by
      have hne : Measure.pi
          (fun _ : Fin M => bpTrajectoryTrunc ρ hρpos ν K 1) W ≠ ⊤ :=
        measure_ne_top _ _
      calc Measure.pi (fun _ : Fin M => bpTrajectoryTrunc ρ hρpos ν K 1) W
          = ENNReal.ofReal ((Measure.pi
              (fun _ : Fin M => bpTrajectoryTrunc ρ hρpos ν K 1) W).toReal) :=
            (ENNReal.ofReal_toReal hne).symm
        _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (by
            simpa [measureReal_def, W, B] using hcheb)
    calc μnr (Prod.mk x ⁻¹' S)
        ≤ μnr ({V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
            ¬ ∀ w, UrnGood (V w)} ∪ G ⁻¹' W) := measure_mono hsub
      _ ≤ μnr {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
            ¬ ∀ w, UrnGood (V w)} + μnr (G ⁻¹' W) := measure_union_le _ _
      _ = Measure.pi (fun _ : Fin M => bpTrajectoryTrunc ρ hρpos ν K 1) W := by
          rw [hbad_null, zero_add, hlow_meas]
      _ ≤ ENNReal.ofReal B := hcheb_enn
  have hInt_le : ∫⁻ x, μnr (Prod.mk x ⁻¹' S) ∂μroot ≤
      ∫⁻ x, ENNReal.ofReal B ∂μroot := lintegral_mono_ae hsec
  have hint_const : ∫⁻ x, ENNReal.ofReal B ∂μroot = ENNReal.ofReal B := by
    rw [lintegral_const, measure_univ, mul_one]
  have hμE_le : μ E ≤ ENNReal.ofReal B := by
    calc μ E = (μroot.prod μnr) S := hμE
      _ = ∫⁻ x, μnr (Prod.mk x ⁻¹' S) ∂μroot := Measure.prod_apply hS_meas
      _ ≤ ∫⁻ x, ENNReal.ofReal B ∂μroot := hInt_le
      _ = ENNReal.ofReal B := hint_const
  have hB_nonneg : 0 ≤ B := by
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
    dsimp only [B]
    positivity
  rw [measureReal_def]
  calc (μ E).toReal ≤ (ENNReal.ofReal B).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hμE_le
    _ = B := ENNReal.toReal_ofReal hB_nonneg


/-- **Step 3A: root-stop-index conditional Chebyshev bound.** In the critical regime
`ρ = 1 + 2 νMean`, for the type-1 truncation `K = ⌈c log D⌉` and `M ≥ 1`, the
probability that the simulated walk performs at least `rootStopIndex U M` root loops by
time `n` is bounded by the same i.i.d. Chebyshev estimate as in
`eventually_chebyshev_iid_bpPosVolume` whenever `n < c₀ M D / 2`. -/
theorem eventually_rootLoopCount_ge_rootStopIndex_le {m m₂ t ρ κ k1 a C c : ℝ}
    (ν : PMF ℕ) (hν0 : ν 0 < 1)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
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
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ᶠ D : ℕ in atTop, ∀ {M n : ℕ}, 0 < M →
      (n : ℝ) < c₀ * (M : ℝ) * (D : ℝ) / 2 →
      (urnArrayMeasure ρ hρpos ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          rootStopIndex U M ≤ rootLoopCount (simTBRW U) n}
        ≤ 4 * C₀ * (D : ℝ) * Real.log (D : ℝ) / (c₀ ^ 2 * (M : ℝ)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hCheb⟩ := eventually_chebyshev_iid_bpPosVolume ν
    hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond hmean_top hsecond_top hconst
    ha hC0 hc hclog hC hfin hν_summ hρν hm_pos hcrit
  refine ⟨c₀, C₀, hc₀, hC₀, ?_⟩
  filter_upwards [hCheb, eventually_ge_atTop (1 : ℕ)] with D hD hD1
  intro M n hM hn
  have hchebD := hD (M := M) hM
  exact rootLoopCount_ge_rootStopIndex_le_of_cheb hρpos hν_summ hρν hν0 hc₀ hC₀
    hD1 hM hn hchebD



end EJP.P25_EJP1460
