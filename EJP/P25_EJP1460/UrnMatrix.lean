module

public import EJP.P25_EJP1460.UrnProcess
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

public section

namespace EJP.P25_EJP1460

open MeasureTheory
open scoped ENNReal

/-!
# The urn expectation matrix

The expectation matrix `M` of the branching process `Z` (Section 3 of
Blanc-Renaudie–Cazaux–Conchon-Kerjan–Lions–Singh, EJP 31 (2026), article 23):
`M_{i,k}` is the expected number of children of type `k` of a particle of type `i`,
equivalently `E[∑_{ℓ=1}^{N_i} 1{Y_i^ℓ = k}]` (definitions (2.5)–(2.6), p. 10).

The left eigenvector `f(k) = ρ^{-k}` and the identity
`f M = (ν̄ / (ρ - ν̄ - 1)) f` (Corollary 3.5, p. 17) are the next targets.
-/

/-- `M_{i,k}`: expected number of type-`k` children of a type-`i` particle. -/
@[expose] noncomputable def urnMatrixEntry (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i k : ℕ) :
    ℝ≥0∞ :=
  ∫⁻ x, (∑ ℓ ∈ Finset.Icc 1 (urnColorsAtZeroTime x i),
      if urnDrawCountAtZeroTime x i ℓ = k then 1 else 0) ∂(urnTrajectory ρ hρ ν)


/-- Pointwise real form of the expectation matrix: `M_{i,k}` is the finite negative-binomial
mixture `∑_{ℓ=1}^i P(Y_i^ℓ = k) * E[N_ℓ - N_{ℓ-1}]`. -/
theorem urnMatrixEntry_eq_tsum {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (i k : ℕ) :
    urnMatrixEntry ρ hρ ν i k =
      ENNReal.ofReal (∑ ℓ ∈ Finset.Icc 1 i, (urnYLaw ρ hρ i ℓ k).toReal *
        urnDeltaNMean ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) ℓ) := by
  unfold urnMatrixEntry
  exact urn_localTime_lintegral_eq hρ hν_summ hρν i k

/-- At criticality `ρ = 1 + 2m` there is a geometric base `t` with `1 < t` and `t^2 < ρ`,
and the urn ratio `ρ/(ρ-m) = ρ/(1+m)` lies below `√ρ`. -/
lemma critical_geom_base {ρ m : ℝ} (hm : 0 < m) (hcrit : ρ = 1 + 2 * m) :
    ∃ t : ℝ, 1 < t ∧ t ^ 2 < ρ ∧ ρ / (1 + m) < t := by
  have hρ1 : 1 < ρ := by rw [hcrit]; linarith
  have hs : 1 < Real.sqrt ρ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hρ1
  have hα : ρ / (1 + m) < Real.sqrt ρ := by
    have hαpos : 0 < ρ / (1 + m) := by positivity
    have hsq : (Real.sqrt ρ) ^ 2 = ρ := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ ρ)
    have hlt : (ρ / (1 + m)) ^ 2 < ρ := by
      rw [hcrit]
      field_simp [show 1 + m ≠ 0 by linarith]
      nlinarith [sq_nonneg m]
    nlinarith [Real.sqrt_nonneg ρ]
  refine ⟨(ρ / (1 + m) + Real.sqrt ρ) / 2, ?_, ?_, by linarith⟩
  · have hα1 : 1 < ρ / (1 + m) := by
      rw [hcrit]
      field_simp [show 1 + m ≠ 0 by linarith]
      linarith
    linarith
  · have hαpos : 0 < ρ / (1 + m) := by positivity
    have hsq : (Real.sqrt ρ) ^ 2 = ρ := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ ρ)
    nlinarith [Real.sqrt_nonneg ρ, hαpos]

/-- One-step geometric bound at criticality: for `t` between `ρ/(1+m)` and `√ρ`, the
negative-binomial row generating function is eventually at most `t^i`. -/
lemma critical_one_step_bound {ρ m t : ℝ} (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (ht1 : 1 < t) (ht2 : t ^ 2 < ρ) (hαt : ρ / (1 + m) < t) :
    ∃ K0 : ℕ, ∀ i : ℕ, K0 < i →
      m * (∑ ℓ ∈ Finset.Icc 1 i,
        (ρ / (1 + m)) ^ ℓ * (ρ / (1 + ρ - t)) ^ (i - ℓ + 1)) ≤ t ^ i := by
  have hρ : 0 < ρ := by rw [hcrit]; linarith
  have htρ : t < ρ := by nlinarith
  let α : ℝ := ρ / (1 + m)
  let β : ℝ := ρ / (1 + ρ - t)
  let M : ℝ := max α β
  have hα0 : 0 < α := div_pos hρ (by linarith)
  have hβden : 0 < 1 + ρ - t := by linarith
  have hβ0 : 0 < β := div_pos hρ hβden
  have hM0 : 0 < M := lt_of_lt_of_le hα0 (le_max_left _ _)
  have hβt : β < t := by
    rw [div_lt_iff₀ hβden]
    nlinarith [ht1, htρ, ht2]
  have hαt' : α < t := hαt
  have hMt : M < t := max_lt hαt' hβt
  have hq0 : 0 ≤ M / t := div_nonneg hM0.le (by linarith : (0 : ℝ) ≤ t)
  have hq1 : M / t < 1 := (div_lt_one (by linarith)).mpr hMt
  have hlim : Filter.Tendsto (fun i : ℕ => (i : ℝ) * (M / t) ^ i) Filter.atTop (nhds 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0 hq1
  have hε : 0 < 1 / (m * M) := by positivity
  rcases Metric.tendsto_atTop.1 hlim (1 / (m * M)) hε with ⟨K0, hK0⟩
  refine ⟨K0, fun i hi => ?_⟩
  have hsmall := hK0 i (le_of_lt hi)
  have hsmall' : (i : ℝ) * (M / t) ^ i ≤ 1 / (m * M) := by
    have hnonneg : 0 ≤ (i : ℝ) * (M / t) ^ i :=
      mul_nonneg (Nat.cast_nonneg i) (pow_nonneg hq0 i)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hsmall
    linarith
  have hterm : ∀ ℓ ∈ Finset.Icc 1 i, α ^ ℓ * β ^ (i - ℓ + 1) ≤ M ^ (i + 1) := by
    intro ℓ hℓ
    have hℓi : ℓ ≤ i := (Finset.mem_Icc.mp hℓ).2
    have h1 : α ^ ℓ ≤ M ^ ℓ := pow_le_pow_left₀ hα0.le (le_max_left _ _) _
    have h2 : β ^ (i - ℓ + 1) ≤ M ^ (i - ℓ + 1) :=
      pow_le_pow_left₀ hβ0.le (le_max_right _ _) _
    calc α ^ ℓ * β ^ (i - ℓ + 1) ≤ M ^ ℓ * M ^ (i - ℓ + 1) :=
          mul_le_mul h1 h2 (pow_nonneg hβ0.le _) (pow_nonneg hM0.le _)
      _ = M ^ (ℓ + (i - ℓ + 1)) := (pow_add _ _ _).symm
      _ = M ^ (i + 1) := by congr 1; omega
  have hS : (∑ ℓ ∈ Finset.Icc 1 i, α ^ ℓ * β ^ (i - ℓ + 1)) ≤
      (i : ℝ) * M ^ (i + 1) := by
    calc (∑ ℓ ∈ Finset.Icc 1 i, α ^ ℓ * β ^ (i - ℓ + 1))
        ≤ ∑ _ℓ ∈ Finset.Icc 1 i, M ^ (i + 1) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 i).card : ℝ) * M ^ (i + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (i : ℝ) * M ^ (i + 1) := by
          rw [Nat.card_Icc]
          norm_num
  have hmain : m * (∑ ℓ ∈ Finset.Icc 1 i,
        (ρ / (1 + m)) ^ ℓ * (ρ / (1 + ρ - t)) ^ (i - ℓ + 1)) ≤ t ^ i := by
    calc m * (∑ ℓ ∈ Finset.Icc 1 i,
          (ρ / (1 + m)) ^ ℓ * (ρ / (1 + ρ - t)) ^ (i - ℓ + 1))
        = m * (∑ ℓ ∈ Finset.Icc 1 i, α ^ ℓ * β ^ (i - ℓ + 1)) := by rfl
      _ ≤ m * ((i : ℝ) * M ^ (i + 1)) := by gcongr
      _ = (m * M) * ((i : ℝ) * (M / t) ^ i) * t ^ i := by
          field_simp [ht1.ne', hM0.ne']
          rw [div_pow]
          field_simp [ht1.ne']
          ring
      _ ≤ 1 * t ^ i := by
          have hmM : 0 ≤ m * M := mul_nonneg hm.le hM0.le
          have hmul : (m * M) * ((i : ℝ) * (M / t) ^ i) ≤ (m * M) * (1 / (m * M)) :=
            mul_le_mul_of_nonneg_left hsmall' hmM
          have hone : (m * M) * (1 / (m * M)) = 1 := by field_simp [hm.ne', hM0.ne']
          have hle : (m * M) * ((i : ℝ) * (M / t) ^ i) ≤ 1 := by
            rw [hone] at hmul
            exact hmul
          exact mul_le_mul_of_nonneg_right hle (pow_nonneg (by linarith : (0 : ℝ) ≤ t) i)
      _ = t ^ i := one_mul _
  simpa only [α, β] using hmain

/-- Generating function of a row of the expectation matrix. For `0 ≤ t` with
`t / (1 + ρ) < 1`,
`∑_k M_{i,k} t^k = ∑_{ℓ=1}^i E[N_ℓ - N_{ℓ-1}] * (ρ / (1 + ρ - t))^(i - ℓ + 1)`. -/
theorem tsum_urnMatrixEntry_mul_pow {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t / (1 + ρ) < 1) (i : ℕ) :
    ∑' k : ℕ, urnMatrixEntry ρ hρ ν i k * ENNReal.ofReal (t ^ k) =
      ENNReal.ofReal (∑ ℓ ∈ Finset.Icc 1 i,
        urnDeltaNMean ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) ℓ *
          (ρ / (1 + ρ - t)) ^ (i - ℓ + 1)) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  let A : ℕ → ℝ := fun k => ∑ ℓ ∈ Finset.Icc 1 i,
    (urnYLaw ρ hρ i ℓ k).toReal * urnDeltaNMean ρ νMean ℓ
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j =>
    mul_nonneg (Nat.cast_nonneg j) ENNReal.toReal_nonneg
  have hΔ_nonneg : ∀ ℓ, 0 ≤ urnDeltaNMean ρ νMean ℓ := fun ℓ => by
    dsimp [urnDeltaNMean]
    exact mul_nonneg hν0 (pow_nonneg (div_nonneg hρ.le (by linarith)) _)
  have hA_nonneg : ∀ k, 0 ≤ A k := fun k =>
    Finset.sum_nonneg fun ℓ _ => mul_nonneg ENNReal.toReal_nonneg (hΔ_nonneg ℓ)
  have hterm : ∀ k : ℕ, urnMatrixEntry ρ hρ ν i k * ENNReal.ofReal (t ^ k) =
      ENNReal.ofReal (t ^ k * A k) := by
    intro k
    rw [urnMatrixEntry_eq_tsum hρ hν_summ hρν i k]
    dsimp only [A, νMean]
    rw [(ENNReal.ofReal_mul (hA_nonneg k)).symm]
    congr 1
    ring
  have hsum_ell : ∀ ℓ : ℕ, Summable fun k : ℕ =>
      t ^ k * ((urnYLaw ρ hρ i ℓ k).toReal * urnDeltaNMean ρ νMean ℓ) := by
    intro ℓ
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      (summable_urnYLaw_pgf hρ ht0 ht1 i ℓ).mul_right (urnDeltaNMean ρ νMean ℓ)
  have hsum : Summable fun k : ℕ => t ^ k * A k := by
    have h : (fun k : ℕ => t ^ k * A k) = fun k =>
        ∑ ℓ ∈ Finset.Icc 1 i,
          t ^ k * ((urnYLaw ρ hρ i ℓ k).toReal * urnDeltaNMean ρ νMean ℓ) := by
      funext k
      dsimp only [A]
      rw [Finset.mul_sum]
    rw [h]
    exact summable_sum (s := Finset.Icc 1 i)
      (f := fun ℓ k => t ^ k * ((urnYLaw ρ hρ i ℓ k).toReal * urnDeltaNMean ρ νMean ℓ))
      (fun ℓ _ => hsum_ell ℓ)
  have hswap : ∀ s : Finset ℕ, (∀ ℓ ∈ s, Summable fun k : ℕ =>
        (urnDeltaNMean ρ νMean ℓ) * (t ^ k * (urnYLaw ρ hρ i ℓ k).toReal)) →
      ∑' k : ℕ, ∑ ℓ ∈ s,
          (urnDeltaNMean ρ νMean ℓ) * (t ^ k * (urnYLaw ρ hρ i ℓ k).toReal) =
        ∑ ℓ ∈ s, ∑' k : ℕ,
          (urnDeltaNMean ρ νMean ℓ) * (t ^ k * (urnYLaw ρ hρ i ℓ k).toReal) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      simp only [Finset.sum_insert ha]
      rw [Summable.tsum_add (hs a (Finset.mem_insert_self a s))
        (summable_sum (s := s)
          (f := fun ℓ k => urnDeltaNMean ρ νMean ℓ * (t ^ k * (urnYLaw ρ hρ i ℓ k).toReal))
          (fun ℓ hℓ => hs ℓ (Finset.mem_insert_of_mem hℓ)))]
      congr 1
      exact ih (fun ℓ hℓ => hs ℓ (Finset.mem_insert_of_mem hℓ))
  have htsum : ∑' k : ℕ, t ^ k * A k =
      ∑ ℓ ∈ Finset.Icc 1 i, urnDeltaNMean ρ νMean ℓ *
        (ρ / (1 + ρ - t)) ^ (i - ℓ + 1) := by
    have h : (fun k : ℕ => t ^ k * A k) = fun k =>
        ∑ ℓ ∈ Finset.Icc 1 i,
          (urnDeltaNMean ρ νMean ℓ) * (t ^ k * (urnYLaw ρ hρ i ℓ k).toReal) := by
      funext k
      dsimp only [A]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      ring
    rw [h, hswap (Finset.Icc 1 i) (fun ℓ _ =>
      (summable_urnYLaw_pgf hρ ht0 ht1 i ℓ).mul_left _)]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [tsum_mul_left, urnYLaw_pgf hρ ht0 ht1 i ℓ]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (pow_nonneg ht0 k) (hA_nonneg k)) hsum]
  rw [htsum]

/-- One-step geometric bound in the row-generating-function form. -/
lemma critical_row_geom {ρ t : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (ht1 : 1 < t) (ht2 : t ^ 2 < ρ)
    {K0 : ℕ} (hK0 : ∀ i : ℕ, K0 < i →
      (∑' j : ℕ, (j : ℝ) * (ν j).toReal) * (∑ ℓ ∈ Finset.Icc 1 i,
        (ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal))) ^ ℓ *
          (ρ / (1 + ρ - t)) ^ (i - ℓ + 1)) ≤ t ^ i)
    {i : ℕ} (hi : K0 < i) :
    (∑' k : ℕ, urnMatrixEntry ρ hρ ν i k * ENNReal.ofReal (t ^ k)) ≤
      ENNReal.ofReal (t ^ i) := by
  have ht0 : 0 ≤ t := by linarith
  have hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ := by
    rw [hcrit]
    linarith
  have htρ : t < ρ := by nlinarith
  have htdiv : t / (1 + ρ) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  rw [tsum_urnMatrixEntry_mul_pow hρ hν_summ hρν ht0 htdiv i]
  refine ENNReal.ofReal_le_ofReal ?_
  have hden : ρ - (∑' j : ℕ, (j : ℝ) * (ν j).toReal) = 1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal) := by
    rw [hcrit]
    ring
  have h := hK0 i hi
  rw [Finset.mul_sum] at h
  simpa [urnDeltaNMean, hden, mul_assoc] using h

/-- The Proposition 3.4 closed form at `s = 1/ρ` reduces to the Corollary 3.5 factor. -/
theorem closedForm_at_inv_rho {ρ νMean : ℝ} (hρ : 0 < ρ) (hρν : νMean + 1 < ρ) (k : ℕ) :
    νMean * ρ ^ 2 * (1 / ρ) /
        ((ρ - νMean - ρ * (1 / ρ)) * (ρ + 1 - ρ * (1 / ρ))) *
        (1 / (ρ + 1 - ρ * (1 / ρ))) ^ k =
      νMean / (ρ - νMean - 1) * ρ⁻¹ ^ k := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hden : ρ - νMean - 1 ≠ 0 := by linarith
  have hρk : ρ ^ k ≠ 0 := pow_ne_zero k hρ0
  field_simp [hρ0, hden, hρk]
  ring

/-- **Corollary 3.5 (summability)**: For `νMean + 1 < ρ`, the left-eigenvector series
`∑' i, ρ⁻¹ ^ i * M_{i,k}` is summable. -/
theorem urnMatrixEntry_toReal_summable {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) + 1 < ρ) (k : ℕ) :
    Summable fun i : ℕ => ρ⁻¹ ^ i * (urnMatrixEntry ρ hρ ν i k).toReal := by
  have hs0 : 0 < 1 / ρ := div_pos one_pos hρ
  have hs1 : 1 / ρ < (ρ - ∑' j : ℕ, (j : ℝ) * (ν j).toReal) / ρ :=
    div_lt_div_of_pos_right (by linarith) hρ
  simpa only [one_div, urnMatrixEntry] using
    urn_genFun_summable hρ hν_summ (by linarith) hs0 hs1 k

/-- **Corollary 3.5**: `f(k) = ρ⁻¹ ^ k` is a left eigenvector of `M` with eigenvalue
`νMean / (ρ - νMean - 1)` when `νMean + 1 < ρ`. -/
theorem urnMatrix_left_eigenvector {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) + 1 < ρ) (k : ℕ) :
    (∑' i : ℕ, ρ⁻¹ ^ i * (urnMatrixEntry ρ hρ ν i k).toReal) =
      (∑' j : ℕ, (j : ℝ) * (ν j).toReal) /
        (ρ - (∑' j : ℕ, (j : ℝ) * (ν j).toReal) - 1) * ρ⁻¹ ^ k := by
  have hs0 : 0 < 1 / ρ := div_pos one_pos hρ
  have hs1 : 1 / ρ < (ρ - ∑' j : ℕ, (j : ℝ) * (ν j).toReal) / ρ :=
    div_lt_div_of_pos_right (by linarith) hρ
  have hgf := urn_genFun_eq hρ hν_summ (by linarith) hs0 hs1 k
  simpa only [one_div, urnMatrixEntry] using hgf.trans (closedForm_at_inv_rho hρ hρν k)

/-! ### Iterated expectation matrix `M^n` and spectral bounds -/

/-- `n`-th power `M^n_{i,k}` of the urn expectation matrix in `ℝ≥0∞`. -/
@[expose] noncomputable def urnMatrixPow (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    ℕ → ℕ → ℕ → ℝ≥0∞
  | 0, i, k => if i = k then 1 else 0
  | n + 1, i, k => ∑' j : ℕ, urnMatrixPow ρ hρ ν n i j * urnMatrixEntry ρ hρ ν j k

@[simp] theorem urnMatrixPow_zero (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i k : ℕ) :
    urnMatrixPow ρ hρ ν 0 i k = if i = k then 1 else 0 := rfl

@[simp] theorem urnMatrixPow_succ (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (n i k : ℕ) :
    urnMatrixPow ρ hρ ν (n + 1) i k =
      ∑' j : ℕ, urnMatrixPow ρ hρ ν n i j * urnMatrixEntry ρ hρ ν j k := rfl

theorem urnMatrixPow_left_step (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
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

theorem urnMatrixEntry_ne_top {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (i k : ℕ) :
    urnMatrixEntry ρ hρ ν i k ≠ ⊤ := by
  unfold urnMatrixEntry
  rw [urn_localTime_lintegral_eq hρ hν_summ hρν i k]
  exact ENNReal.ofReal_ne_top

/-- Corollary 3.5 lifted to `ℝ≥0∞`:
`∑' i, ENNReal.ofReal (ρ⁻¹ ^ i) * M_{i,k} = ENNReal.ofReal (λ(ρ) * ρ⁻¹ ^ k)`. -/
theorem urnMatrix_left_eigenvector_ennreal {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) + 1 < ρ) (k : ℕ) :
    ∑' i : ℕ, ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i k =
      ENNReal.ofReal ((∑' j : ℕ, (j : ℝ) * (ν j).toReal) /
        (ρ - (∑' j : ℕ, (j : ℝ) * (ν j).toReal) - 1) * ρ⁻¹ ^ k) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hnonneg : ∀ i : ℕ, 0 ≤ ρ⁻¹ ^ i * (urnMatrixEntry ρ hρ ν i k).toReal := fun i =>
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) _) ENNReal.toReal_nonneg
  have hterm : ∀ i : ℕ,
      ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i k =
        ENNReal.ofReal (ρ⁻¹ ^ i * (urnMatrixEntry ρ hρ ν i k).toReal) := by
    intro i
    have hfin := urnMatrixEntry_ne_top hρ hν_summ (by linarith) i k
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hρ.le) _),
      ENNReal.ofReal_toReal hfin]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg (urnMatrixEntry_toReal_summable hρ hν_summ hρν k),
    urnMatrix_left_eigenvector hρ hν_summ hρν k]

/-- Spectral left-eigenvector identity for `M^n` in `ℝ≥0∞`:
`∑' i, ENNReal.ofReal (ρ⁻¹ ^ i) * M^n_{i,k} = ENNReal.ofReal (λ(ρ)^n * ρ⁻¹ ^ k)`. -/
theorem urnMatrixPow_left_eigenvector {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) + 1 < ρ) (n k : ℕ) :
    ∑' i : ℕ, ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixPow ρ hρ ν n i k =
      ENNReal.ofReal (((∑' j : ℕ, (j : ℝ) * (ν j).toReal) /
        (ρ - (∑' j : ℕ, (j : ℝ) * (ν j).toReal) - 1)) ^ n * ρ⁻¹ ^ k) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  let lam : ℝ := νMean / (ρ - νMean - 1)
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hlam0 : 0 ≤ lam := div_nonneg hν0 (by linarith)
  induction n generalizing k with
  | zero =>
    simp only [urnMatrixPow_zero, pow_zero, one_mul]
    rw [tsum_eq_single k]
    · simp
    · intro i hi
      simp [hi]
  | succ n ih =>
    simp only [urnMatrixPow_succ]
    have h1 : ∀ i : ℕ,
        ENNReal.ofReal (ρ⁻¹ ^ i) *
          (∑' j : ℕ, urnMatrixPow ρ hρ ν n i j * urnMatrixEntry ρ hρ ν j k) =
        ∑' j : ℕ, (ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixPow ρ hρ ν n i j) *
          urnMatrixEntry ρ hρ ν j k := by
      intro i
      rw [← ENNReal.tsum_mul_left]
      congr 1
      ext j
      ring
    simp_rw [h1]
    rw [tsum_comm]
    have h2 : ∀ j : ℕ,
        (∑' i : ℕ, (ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixPow ρ hρ ν n i j) *
          urnMatrixEntry ρ hρ ν j k) =
        ENNReal.ofReal (lam ^ n) * (ENNReal.ofReal (ρ⁻¹ ^ j) * urnMatrixEntry ρ hρ ν j k) := by
      intro j
      rw [ENNReal.tsum_mul_right, ih j,
        ENNReal.ofReal_mul (pow_nonneg hlam0 n), mul_assoc]
    simp_rw [h2, ENNReal.tsum_mul_left,
      urnMatrix_left_eigenvector_ennreal hρ hν_summ hρν k,
      ← ENNReal.ofReal_mul (pow_nonneg hlam0 n)]
    congr 1
    rw [pow_succ']
    ring

/-- Pointwise bound on `M^n_{i,k}`:
`M^n_{i,k} ≤ ENNReal.ofReal (λ(ρ)^n * ρ ^ i * ρ⁻¹ ^ k)`. -/
theorem urnMatrixPow_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) + 1 < ρ) (n i k : ℕ) :
    urnMatrixPow ρ hρ ν n i k ≤
      ENNReal.ofReal (((∑' j : ℕ, (j : ℝ) * (ν j).toReal) /
        (ρ - (∑' j : ℕ, (j : ℝ) * (ν j).toReal) - 1)) ^ n * ρ ^ i * ρ⁻¹ ^ k) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  let lam : ℝ := νMean / (ρ - νMean - 1)
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hlam0 : 0 ≤ lam := div_nonneg hν0 (by linarith)
  have hle : ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixPow ρ hρ ν n i k ≤
      ENNReal.ofReal (lam ^ n * ρ⁻¹ ^ k) := by
    calc ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixPow ρ hρ ν n i k
        ≤ ∑' i' : ℕ, ENNReal.ofReal (ρ⁻¹ ^ i') * urnMatrixPow ρ hρ ν n i' k :=
          le_tsum (fun i' => ENNReal.ofReal (ρ⁻¹ ^ i') * urnMatrixPow ρ hρ ν n i' k) i
      _ = ENNReal.ofReal (lam ^ n * ρ⁻¹ ^ k) :=
          urnMatrixPow_left_eigenvector hρ hν_summ hρν n k
  have hmul : ENNReal.ofReal (ρ ^ i) * (ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixPow ρ hρ ν n i k) ≤
      ENNReal.ofReal (ρ ^ i) * ENNReal.ofReal (lam ^ n * ρ⁻¹ ^ k) := by
    gcongr
  have hcancel : ENNReal.ofReal (ρ ^ i) * ENNReal.ofReal (ρ⁻¹ ^ i) = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hρ.le i), ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow,
      ENNReal.ofReal_one]
  calc urnMatrixPow ρ hρ ν n i k
      = (ENNReal.ofReal (ρ ^ i) * ENNReal.ofReal (ρ⁻¹ ^ i)) * urnMatrixPow ρ hρ ν n i k := by
        rw [hcancel, one_mul]
    _ = ENNReal.ofReal (ρ ^ i) * (ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixPow ρ hρ ν n i k) := by
        ring
    _ ≤ ENNReal.ofReal (ρ ^ i) * ENNReal.ofReal (lam ^ n * ρ⁻¹ ^ k) := hmul
    _ = ENNReal.ofReal (lam ^ n * ρ ^ i * ρ⁻¹ ^ k) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hρ.le i)]
        congr 1
        ring

private lemma tsum_ofReal_inv_pow {ρ : ℝ} (hρ1 : 1 < ρ) :
    (∑' k : ℕ, ENNReal.ofReal (ρ⁻¹ ^ k)) = ENNReal.ofReal (ρ / (ρ - 1)) := by
  have hρ0 : 0 < ρ := by linarith
  have hinv0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ0.le
  have hinv1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hnonneg : ∀ k : ℕ, 0 ≤ ρ⁻¹ ^ k := fun k => pow_nonneg hinv0 k
  have hsumm : Summable fun k : ℕ => ρ⁻¹ ^ k := summable_geometric_of_lt_one hinv0 hinv1
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm, tsum_geometric_of_lt_one hinv0 hinv1]
  congr 1
  field_simp [hρ0.ne', (show ρ - 1 ≠ 0 by linarith)]

private lemma tsum_ite_lt_eq (f : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑' k : ℕ, if m < k then f k else 0) = ∑' j : ℕ, f (m + 1 + j) := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun j => m + 1 + j.1) ?_ ?_ ?_
  · intro a b hab
    dsimp only at hab
    exact Subtype.ext (by omega)
  · intro k hk
    rw [Function.mem_support] at hk
    have hmk : m < k := by
      by_contra h
      exact hk (ite_eq_right_iff.mpr fun h' => absurd h' h)
    refine ⟨⟨k - (m + 1), ?_⟩, ?_⟩
    · rw [Function.mem_support]
      intro h0
      apply hk
      rw [ite_eq_left_iff.mpr fun h => absurd hmk h]
      convert h0 using 2
      omega
    · dsimp only
      omega
  · intro j
    have hlt : m < m + 1 + j.1 := by omega
    exact ite_eq_left_iff.mpr fun h => absurd hlt h

private lemma tsum_coe_mul_ofReal_inv_pow {ρ : ℝ} (hρ1 : 1 < ρ) :
    (∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (ρ⁻¹ ^ k)) =
      ENNReal.ofReal (ρ / (ρ - 1) ^ 2) := by
  have hρ0 : 0 < ρ := by linarith
  have hcoe : ∀ k : ℕ, (k : ℝ≥0∞) = ∑' m : ℕ, if m < k then (1 : ℝ≥0∞) else 0 := by
    intro k
    have hfin : (∑' m : ℕ, if m < k then (1 : ℝ≥0∞) else 0) =
        ∑ m ∈ Finset.range k, (1 : ℝ≥0∞) := by
      rw [tsum_eq_sum]
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        simp [hm]
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ite_eq_right_iff.mpr fun h => absurd h hm
    rw [hfin, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have h1 : ∀ k : ℕ,
      (k : ℝ≥0∞) * ENNReal.ofReal (ρ⁻¹ ^ k) =
        ∑' m : ℕ, if m < k then ENNReal.ofReal (ρ⁻¹ ^ k) else 0 := by
    intro k
    rw [hcoe k, ← ENNReal.tsum_mul_right]
    congr 1
    ext m
    split_ifs <;> simp
  simp_rw [h1]
  rw [tsum_comm]
  have hinner : ∀ m : ℕ,
      (∑' k : ℕ, if m < k then ENNReal.ofReal (ρ⁻¹ ^ k) else 0) =
        ENNReal.ofReal (ρ⁻¹ ^ (m + 1)) * ENNReal.ofReal (ρ / (ρ - 1)) := by
    intro m
    rw [tsum_ite_lt_eq (fun k => ENNReal.ofReal (ρ⁻¹ ^ k)) m]
    have hpow : ∀ j : ℕ,
        ENNReal.ofReal (ρ⁻¹ ^ (m + 1 + j)) =
          ENNReal.ofReal (ρ⁻¹ ^ (m + 1)) * ENNReal.ofReal (ρ⁻¹ ^ j) := by
      intro j
      rw [pow_add, ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hρ0.le) _)]
    simp_rw [hpow, ENNReal.tsum_mul_left, tsum_ofReal_inv_pow hρ1]
  simp_rw [hinner, ENNReal.tsum_mul_right]
  have hpow_m : ∀ m : ℕ,
      ENNReal.ofReal (ρ⁻¹ ^ (m + 1)) =
        ENNReal.ofReal ρ⁻¹ * ENNReal.ofReal (ρ⁻¹ ^ m) := by
    intro m
    rw [pow_succ', ENNReal.ofReal_mul (inv_nonneg.mpr hρ0.le)]
  simp_rw [hpow_m, ENNReal.tsum_mul_left, tsum_ofReal_inv_pow hρ1]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hρ0.le),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hρ0.le)
      (div_nonneg hρ0.le (by linarith)))]
  congr 1
  field_simp [hρ0.ne', (show ρ - 1 ≠ 0 by linarith)]

/-- Generation-`n` total progeny bound:
`∑' k, M^n_{i,k} ≤ ENNReal.ofReal (λ(ρ)^n * ρ ^ (i + 1) / (ρ - 1))`. -/
theorem tsum_urnMatrixPow_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) + 1 < ρ) (n i : ℕ) :
    (∑' k : ℕ, urnMatrixPow ρ hρ ν n i k) ≤
      ENNReal.ofReal (((∑' j : ℕ, (j : ℝ) * (ν j).toReal) /
        (ρ - (∑' j : ℕ, (j : ℝ) * (ν j).toReal) - 1)) ^ n * ρ ^ (i + 1) / (ρ - 1)) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  let lam : ℝ := νMean / (ρ - νMean - 1)
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hρ1 : 1 < ρ := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg hν0 (by linarith)
  have hterm : ∀ k : ℕ,
      urnMatrixPow ρ hρ ν n i k ≤
        ENNReal.ofReal (lam ^ n * ρ ^ i) * ENNReal.ofReal (ρ⁻¹ ^ k) := by
    intro k
    refine (urnMatrixPow_le hρ hν_summ hρν n i k).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hlam0 n) (pow_nonneg hρ.le i))]
  calc ∑' k : ℕ, urnMatrixPow ρ hρ ν n i k
      ≤ ∑' k : ℕ, ENNReal.ofReal (lam ^ n * ρ ^ i) * ENNReal.ofReal (ρ⁻¹ ^ k) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (lam ^ n * ρ ^ i) * ∑' k : ℕ, ENNReal.ofReal (ρ⁻¹ ^ k) :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (lam ^ n * ρ ^ i) * ENNReal.ofReal (ρ / (ρ - 1)) := by
        rw [tsum_ofReal_inv_pow hρ1]
    _ = ENNReal.ofReal (lam ^ n * ρ ^ (i + 1) / (ρ - 1)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hlam0 n) (pow_nonneg hρ.le i))]
        congr 1
        rw [pow_succ]
        ring

/-- Generation-`n` local-time bound:
`∑' k, k * M^n_{i,k} ≤ ENNReal.ofReal (λ(ρ)^n * ρ ^ (i + 1) / (ρ - 1)^2)`. -/
theorem tsum_mul_urnMatrixPow_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) + 1 < ρ) (n i : ℕ) :
    (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν n i k) ≤
      ENNReal.ofReal (((∑' j : ℕ, (j : ℝ) * (ν j).toReal) /
        (ρ - (∑' j : ℕ, (j : ℝ) * (ν j).toReal) - 1)) ^ n * ρ ^ (i + 1) / (ρ - 1) ^ 2) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  let lam : ℝ := νMean / (ρ - νMean - 1)
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hρ1 : 1 < ρ := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg hν0 (by linarith)
  have hterm : ∀ k : ℕ,
      (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν n i k ≤
        ENNReal.ofReal (lam ^ n * ρ ^ i) * ((k : ℝ≥0∞) * ENNReal.ofReal (ρ⁻¹ ^ k)) := by
    intro k
    calc (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν n i k
        ≤ (k : ℝ≥0∞) * ENNReal.ofReal (lam ^ n * ρ ^ i * ρ⁻¹ ^ k) := by
          gcongr
          exact urnMatrixPow_le hρ hν_summ hρν n i k
      _ = ENNReal.ofReal (lam ^ n * ρ ^ i) * ((k : ℝ≥0∞) * ENNReal.ofReal (ρ⁻¹ ^ k)) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hlam0 n) (pow_nonneg hρ.le i))]
          ring
  calc ∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν n i k
      ≤ ∑' k : ℕ, ENNReal.ofReal (lam ^ n * ρ ^ i) * ((k : ℝ≥0∞) * ENNReal.ofReal (ρ⁻¹ ^ k)) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (lam ^ n * ρ ^ i) *
          ∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (ρ⁻¹ ^ k) :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (lam ^ n * ρ ^ i) * ENNReal.ofReal (ρ / (ρ - 1) ^ 2) := by
        rw [tsum_coe_mul_ofReal_inv_pow hρ1]
    _ = ENNReal.ofReal (lam ^ n * ρ ^ (i + 1) / (ρ - 1) ^ 2) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hlam0 n) (pow_nonneg hρ.le i))]
        congr 1
        rw [pow_succ]
        ring

/-- Subcritical specialization (`1 + 2 * νMean < ρ`, so `λ(ρ) < 1`):
total expected progeny summed over all generations `n` is finite. -/
theorem subcritical_tsum_urnMatrixPow_lt_top {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hsub : 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (i : ℕ) :
    (∑' n : ℕ, ∑' k : ℕ, urnMatrixPow ρ hρ ν n i k) < ⊤ := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  let lam : ℝ := νMean / (ρ - νMean - 1)
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hρν : νMean + 1 < ρ := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg hν0 (by linarith)
  have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hC0 : 0 ≤ ρ ^ (i + 1) / (ρ - 1) := div_nonneg (pow_nonneg hρ.le _) (by linarith)
  have hbound : ∀ n : ℕ,
      (∑' k : ℕ, urnMatrixPow ρ hρ ν n i k) ≤
        ENNReal.ofReal (lam ^ n) * ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) := by
    intro n
    refine (tsum_urnMatrixPow_le hρ hν_summ hρν n i).trans_eq ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hlam0 n)]
    congr 1
    ring
  have hsum_lam : (∑' n : ℕ, ENNReal.ofReal (lam ^ n)) = ENNReal.ofReal (1 / (1 - lam)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hlam0 n)
        (summable_geometric_of_lt_one hlam0 hlam1),
      tsum_geometric_of_lt_one hlam0 hlam1, one_div]
  calc (∑' n : ℕ, ∑' k : ℕ, urnMatrixPow ρ hρ ν n i k)
      ≤ ∑' n : ℕ, ENNReal.ofReal (lam ^ n) * ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) :=
        tsum_le_tsum hbound
    _ = (∑' n : ℕ, ENNReal.ofReal (lam ^ n)) * ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (1 / (1 - lam)) * ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) := by
        rw [hsum_lam]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Subcritical specialization (`1 + 2 * νMean < ρ`, so `λ(ρ) < 1`):
total expected local time summed over all generations `n` is finite. -/
theorem subcritical_tsum_mul_urnMatrixPow_lt_top {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hsub : 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (i : ℕ) :
    (∑' n : ℕ, ∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν n i k) < ⊤ := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  let lam : ℝ := νMean / (ρ - νMean - 1)
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hρν : νMean + 1 < ρ := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg hν0 (by linarith)
  have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hbound : ∀ n : ℕ,
      (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν n i k) ≤
        ENNReal.ofReal (lam ^ n) * ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1) ^ 2) := by
    intro n
    refine (tsum_mul_urnMatrixPow_le hρ hν_summ hρν n i).trans_eq ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hlam0 n)]
    congr 1
    ring
  have hsum_lam : (∑' n : ℕ, ENNReal.ofReal (lam ^ n)) = ENNReal.ofReal (1 / (1 - lam)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hlam0 n)
        (summable_geometric_of_lt_one hlam0 hlam1),
      tsum_geometric_of_lt_one hlam0 hlam1, one_div]
  calc (∑' n : ℕ, ∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν n i k)
      ≤ ∑' n : ℕ, ENNReal.ofReal (lam ^ n) * ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1) ^ 2) :=
        tsum_le_tsum hbound
    _ = (∑' n : ℕ, ENNReal.ofReal (lam ^ n)) * ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1) ^ 2) :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (1 / (1 - lam)) * ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1) ^ 2) := by
        rw [hsum_lam]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Critical specialization (`ρ = 1 + 2 * νMean`, `0 < νMean`, so `λ(ρ) = 1`):
uniform-in-`n` bound on generation-`n` expected progeny. -/
theorem critical_tsum_urnMatrixPow_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) (n i : ℕ) :
    (∑' k : ℕ, urnMatrixPow ρ hρ ν n i k) ≤ ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hρν : νMean + 1 < ρ := by linarith
  have hlam : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) /
      (ρ - (∑' j : ℕ, (j : ℝ) * (ν j).toReal) - 1) = 1 := by
    have hden : ρ - νMean - 1 = νMean := by linarith
    dsimp only [νMean] at hden
    rw [hden, div_self hν_pos.ne']
  simpa [hlam] using tsum_urnMatrixPow_le hρ hν_summ hρν n i

/-- Critical specialization (`ρ = 1 + 2 * νMean`, `0 < νMean`, so `λ(ρ) = 1`):
uniform-in-`n` bound on generation-`n` expected local time. -/
theorem critical_tsum_urnMatrixPow_le_geom {ρ t : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (ht1 : 1 < t) (ht2 : t ^ 2 < ρ)
    (hαt : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t) :
    ∃ C : ℝ, 0 < C ∧ 1 ≤ C ∧ ∀ (d i : ℕ),
      (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤ ENNReal.ofReal (C * t ^ i) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hρ1 : 1 < ρ := by rw [hcrit]; linarith
  have hden : 0 < ρ - 1 := by linarith
  obtain ⟨K0, hK0⟩ := critical_one_step_bound (ρ := ρ) (m := νMean) hν_pos hcrit ht1 ht2 hαt
  let C : ℝ := ρ ^ (K0 + 1) / (ρ - 1)
  have hC1 : 1 ≤ C := by
    have hpow : ρ ≤ ρ ^ (K0 + 1) := by
      calc ρ = ρ ^ 1 := (pow_one ρ).symm
        _ ≤ ρ ^ (K0 + 1) := pow_le_pow_right₀ hρ1.le (by omega)
    rw [show C = ρ ^ (K0 + 1) / (ρ - 1) from rfl, le_div_iff₀ hden]
    nlinarith
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨C, hCpos, hC1, ?_⟩
  intro d
  induction d with
  | zero =>
    intro i
    rw [show (∑' k : ℕ, urnMatrixPow ρ hρ ν 0 i k) = 1 by
      rw [tsum_eq_single i]
      · simp
      · intro k hk
        simp [show ¬ i = k from fun h => hk h.symm]]
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have htpow : 1 ≤ t ^ i := one_le_pow₀ (le_of_lt ht1)
    nlinarith
  | succ d ih =>
    intro i
    by_cases hi : i ≤ K0
    · calc (∑' k : ℕ, urnMatrixPow ρ hρ ν (d + 1) i k)
          ≤ ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) :=
            critical_tsum_urnMatrixPow_le hρ hν_summ hν_pos hcrit (d + 1) i
        _ ≤ ENNReal.ofReal C := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [show C = ρ ^ (K0 + 1) / (ρ - 1) from rfl, div_le_div_iff_of_pos_right hden]
            exact pow_le_pow_right₀ hρ1.le (by omega)
        _ ≤ ENNReal.ofReal (C * t ^ i) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have htpow : 1 ≤ t ^ i := one_le_pow₀ (le_of_lt ht1)
            nlinarith
    · simp only [not_le] at hi
      simp_rw [urnMatrixPow_left_step ρ hρ ν d i]
      rw [tsum_comm]
      calc (∑' j : ℕ, ∑' k : ℕ,
            urnMatrixEntry ρ hρ ν i j * urnMatrixPow ρ hρ ν d j k)
          = ∑' j : ℕ,
              urnMatrixEntry ρ hρ ν i j * (∑' k : ℕ, urnMatrixPow ρ hρ ν d j k) := by
            refine tsum_congr fun j => ?_
            rw [ENNReal.tsum_mul_left]
        _ ≤ ∑' j : ℕ, urnMatrixEntry ρ hρ ν i j * ENNReal.ofReal (C * t ^ j) := by
            gcongr with j
            exact ih j
        _ = ENNReal.ofReal C *
              (∑' j : ℕ, urnMatrixEntry ρ hρ ν i j * ENNReal.ofReal (t ^ j)) := by
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun j => ?_
            rw [ENNReal.ofReal_mul hCpos.le]
            ring
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal (t ^ i) := by
            gcongr
            exact critical_row_geom hρ hν_summ hcrit ht1 ht2 hK0 hi
        _ = ENNReal.ofReal (C * t ^ i) := by
            rw [← ENNReal.ofReal_mul hCpos.le]

theorem critical_tsum_mul_urnMatrixPow_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) (n i : ℕ) :
    (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν n i k) ≤
      ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1) ^ 2) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hρν : νMean + 1 < ρ := by linarith
  have hlam : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) /
      (ρ - (∑' j : ℕ, (j : ℝ) * (ν j).toReal) - 1) = 1 := by
    have hden : ρ - νMean - 1 = νMean := by linarith
    dsimp only [νMean] at hden
    rw [hden, div_self hν_pos.ne']
  simpa [hlam] using tsum_mul_urnMatrixPow_le hρ hν_summ hρν n i

/-- Critical weighted row generating function bound: for `t ∈ (α, √ρ)`,
`∑' k, k * M^d_{i,k} ≤ ENNReal.ofReal (C * t^i)` uniformly in `d`. -/
theorem critical_tsum_mul_urnMatrixPow_le_geom {ρ t : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (ht1 : 1 < t) (ht2 : t ^ 2 < ρ)
    (hαt : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t) :
    ∃ C : ℝ, 0 < C ∧ 1 ≤ C ∧ ∀ (d i : ℕ),
      (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d i k) ≤
        ENNReal.ofReal (C * t ^ i) := by
  let m : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hmpos : 0 < m := hν_pos
  have hρ1 : 1 < ρ := by rw [hcrit]; linarith
  have hρν : m + 1 < ρ := by dsimp [m]; rw [hcrit]; linarith
  have hden : 0 < ρ - 1 := by linarith
  obtain ⟨K0, hK0⟩ := critical_one_step_bound (ρ := ρ) (m := m) hmpos hcrit ht1 ht2 hαt
  let Bfix : ℝ := ρ ^ (K0 + 1) / (ρ - 1) ^ 2
  have hBfix_nn : 0 ≤ Bfix := by
    dsimp [Bfix]
    positivity
  let Blin : ℝ := 1 / (t - 1)
  have htminus : 0 < t - 1 := by linarith
  have hBlin_pos : 0 < Blin := by dsimp [Blin]; positivity
  let C : ℝ := max Bfix (max 1 Blin)
  have hC1 : 1 ≤ C := by
    dsimp [C]
    exact le_trans (le_max_left 1 Blin) (le_max_right _ _)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨C, hCpos, hC1, ?_⟩
  intro d
  induction d with
  | zero =>
      intro i
      rw [show (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν 0 i k) =
          (i : ℝ≥0∞) by
        rw [tsum_eq_single i]
        · simp
        · intro k hk
          simp [show ¬ i = k from fun h => hk h.symm]]
      have hi_le : (i : ℝ) ≤ Blin * t ^ i := by
        have hbern := one_add_mul_le_pow (R := ℝ) (a := t - 1) (by linarith : (-2 : ℝ) ≤ t - 1) i
        have ht_eq : 1 + (t - 1) = t := by ring
        rw [ht_eq] at hbern
        have hineq : (i : ℝ) * (t - 1) ≤ t ^ i := by linarith
        dsimp [Blin]
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ htminus]
        exact hineq
      have hC_ge_B : Blin ≤ C := by
        dsimp [C]
        exact le_trans (le_max_right 1 Blin) (le_max_right _ _)
      have hpow1 : 1 ≤ t ^ i := one_le_pow₀ ht1.le
      have hiC : (i : ℝ) ≤ C * t ^ i := by
        calc (i : ℝ) ≤ Blin * t ^ i := hi_le
          _ ≤ C * t ^ i := mul_le_mul_of_nonneg_right hC_ge_B (pow_nonneg (by linarith) i)
      rw [← ENNReal.ofReal_natCast i]
      exact ENNReal.ofReal_le_ofReal hiC
  | succ d ih =>
      intro i
      by_cases hi : i ≤ K0
      · calc (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν (d + 1) i k)
            ≤ ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1) ^ 2) :=
              critical_tsum_mul_urnMatrixPow_le hρ hν_summ hν_pos hcrit (d + 1) i
          _ ≤ ENNReal.ofReal Bfix := by
              refine ENNReal.ofReal_le_ofReal ?_
              dsimp [Bfix]
              have hpow : ρ ^ (i + 1) ≤ ρ ^ (K0 + 1) :=
                pow_le_pow_right₀ hρ1.le (by omega)
              have hden_sq : 0 ≤ (ρ - 1) ^ 2 := sq_nonneg _
              exact div_le_div_of_nonneg_right hpow hden_sq
          _ ≤ ENNReal.ofReal (C * t ^ i) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hBfix_le : Bfix ≤ C := by
                dsimp [C]
                exact le_max_left _ _
              have hpow1 : 1 ≤ t ^ i := one_le_pow₀ ht1.le
              calc Bfix ≤ C := hBfix_le
                _ = C * 1 := (mul_one C).symm
                _ ≤ C * t ^ i := mul_le_mul_of_nonneg_left hpow1 hCpos.le
      · simp only [not_le] at hi
        simp_rw [urnMatrixPow_left_step ρ hρ ν d i]
        calc (∑' k : ℕ, (k : ℝ≥0∞) *
              ∑' j : ℕ, urnMatrixEntry ρ hρ ν i j * urnMatrixPow ρ hρ ν d j k)
            = ∑' k : ℕ, ∑' j : ℕ,
                (k : ℝ≥0∞) * (urnMatrixEntry ρ hρ ν i j * urnMatrixPow ρ hρ ν d j k) := by
              refine tsum_congr fun k => ?_
              rw [ENNReal.tsum_mul_left]
          _ = ∑' j : ℕ, ∑' k : ℕ,
                (k : ℝ≥0∞) * (urnMatrixEntry ρ hρ ν i j * urnMatrixPow ρ hρ ν d j k) :=
              tsum_comm
          _ = ∑' j : ℕ, urnMatrixEntry ρ hρ ν i j *
                (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d j k) := by
              refine tsum_congr fun j => ?_
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun k => ?_
              ring
          _ ≤ ∑' j : ℕ, urnMatrixEntry ρ hρ ν i j * ENNReal.ofReal (C * t ^ j) := by
              refine tsum_le_tsum fun j => ?_
              exact mul_le_mul' le_rfl (ih j)
          _ = ENNReal.ofReal C *
                (∑' j : ℕ, urnMatrixEntry ρ hρ ν i j * ENNReal.ofReal (t ^ j)) := by
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun j => ?_
              rw [ENNReal.ofReal_mul hCpos.le]
              ring
          _ ≤ ENNReal.ofReal C * ENNReal.ofReal (t ^ i) := by
              gcongr
              exact critical_row_geom hρ hν_summ hcrit ht1 ht2 hK0 hi
          _ = ENNReal.ofReal (C * t ^ i) := by
              rw [← ENNReal.ofReal_mul hCpos.le]

end EJP.P25_EJP1460
