module

public import EJP.P25_EJP1460.TBRWSurvivalUpper

public section

namespace EJP.P25_EJP1460

open EJP.Lib.Probability
open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-!
# Volume-window lower bounds for Step 5C (Question 1.5)

This module develops the finite-volume ingredients of the Step 5C anti-concentration
argument for `Question_1_5_walker_depth`.

Main results:
- `measureReal_window_ge_of_moments_surv`: the abstract three-range bound turning
  first- and second-moment estimates plus a survival bound into a lower bound for
  `P(X ∈ [L, U])`;
- `urnMatrixEntry_mono_type`, `urnMatrixTrunc_mono_type`,
  `urnMatrixPowTrunc_mono_type`, `bpPosRowMassFull_mono_type`,
  `bpPosRowMass_mono_type`: monotonicity of the urn expectation matrices and positive
  row masses in the starting type;
- `bpPosRowMass_mono_level`: monotonicity of truncated positive row masses in the
  truncation cutoff;
- `eventually_posRowMassFull_ge_all_type` and
  `eventually_all_type_bpPosVolume_first_moment_ge`: uniform lower bounds on the full
  positive row masses and positive volume first moments for all types `y ≥ 1`;
- `piK_ge_geometric`, `lintegral_length_sq_bpTrajectoryTrunc_le_of_piK`, and
  `eventually_bpPosVolume_sq_le_uniform_type`: uniform-in-type second-moment bounds
  for truncated positive volume on `1 ≤ y ≤ Y₀`;
- `bpPosHalfVolume`, `eventually_bpPosHalfVolume_first_moment_ge_uniform`, and
  `eventually_bpPosHalfVolume_window_ge_uniform`: for fixed `Y₀`, the second-half positive
  volume has a positive first-moment lower bound and a window lower bound
  `≥ c₄/(D log D)` uniformly over `1 ≤ y ≤ Y₀`.
-/

/-- **Three-range window lower bound.** Let `X ≥ 0` be an integrable real random variable
on a probability space with `a ≤ E[X]`, `E[X²] ≤ b`, and `P(X > 0) ≤ s`. Then for
`L * s ≤ a / 4` and `4 * b ≤ a * U` (with `0 < L ≤ U`), the middle window has
probability at least `a / (2 * U)`.

The proof splits `E[X]` into the contributions of `{X < L}`, `{L ≤ X ≤ U}` and `{X > U}`:
the lower tail contributes at most `L * P(X > 0) ≤ a/4`, while the upper tail contributes
at most `E[X²]/U ≤ a/4`. -/
lemma measureReal_window_ge_of_moments_surv
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (hnonneg : ∀ ω, 0 ≤ X ω)
    (hint : Integrable X μ) (hint2 : Integrable (fun ω => X ω ^ 2) μ)
    {a b s L U : ℝ}
    (hmean : a ≤ ∫ ω, X ω ∂μ)
    (hsq : ∫ ω, X ω ^ 2 ∂μ ≤ b)
    (hsurv : μ.real {ω | 0 < X ω} ≤ s)
    (hL : 0 < L) (hLU : L ≤ U)
    (hLs : L * s ≤ a / 4)
    (hU : 0 < U) (hbU : 4 * b ≤ a * U) :
    a / (2 * U) ≤ μ.real {ω | L ≤ X ω ∧ X ω ≤ U} := by
  classical
  let S0 : Set Ω := {ω | 0 < X ω}
  let A : Set Ω := {ω | X ω < L}
  let B : Set Ω := {ω | L ≤ X ω ∧ X ω ≤ U}
  let C : Set Ω := {ω | U < X ω}
  have hS0m : MeasurableSet S0 := hX measurableSet_Ioi
  have hAm : MeasurableSet A := hX measurableSet_Iio
  have hBm : MeasurableSet B :=
    (hX measurableSet_Ici).inter (hX measurableSet_Iic)
  have hCm : MeasurableSet C := hX measurableSet_Ioi
  -- low-tail bound
  have hlow_point : ∀ ω, A.indicator X ω ≤ L * S0.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hA : ω ∈ A
    · rw [Set.indicator_of_mem hA]
      have hXL : X ω < L := hA
      by_cases h0 : ω ∈ S0
      · rw [Set.indicator_of_mem h0]
        simp only [mul_one]
        exact hXL.le
      · have hneg : ¬ (0 < X ω) := by simpa [S0] using h0
        have hx0 : X ω = 0 := le_antisymm (le_of_not_gt hneg) (hnonneg ω)
        rw [Set.indicator_of_notMem h0]
        simp [hx0]
    · rw [Set.indicator_of_notMem hA]
      have hnn : 0 ≤ X ω := hnonneg ω
      by_cases h0 : ω ∈ S0
      · rw [Set.indicator_of_mem h0]
        simp only [mul_one]
        positivity
      · rw [Set.indicator_of_notMem h0]
        simp
  have hAint : Integrable (A.indicator X) μ := hint.indicator hAm
  have hS0int : Integrable (S0.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hS0m
  have hlow : ∫ ω, A.indicator X ω ∂μ ≤ a / 4 := by
    have hmono := integral_mono_ae hAint ((hS0int.const_mul L)) (ae_of_all _ hlow_point)
    have hswap : ∫ ω, L * S0.indicator (fun _ => (1 : ℝ)) ω ∂μ =
        L * μ.real S0 := by
      rw [integral_const_mul]
      congr 1
      exact integral_indicator_one hS0m
    rw [hswap] at hmono
    calc ∫ ω, A.indicator X ω ∂μ
        ≤ L * μ.real S0 := hmono
      _ ≤ L * s := mul_le_mul_of_nonneg_left hsurv hL.le
      _ ≤ a / 4 := hLs
  -- high-tail bound
  have hhigh_point : ∀ ω, C.indicator X ω ≤
      (1 / U) * C.indicator (fun ω => X ω ^ 2) ω := by
    intro ω
    by_cases hC : ω ∈ C
    · rw [Set.indicator_of_mem hC, Set.indicator_of_mem hC]
      have hXU : U < X ω := hC
      have hX0 : 0 < X ω := lt_trans hU hXU
      have hle : X ω ≤ (1 / U) * (X ω ^ 2) := by
        rw [show (1 / U) * (X ω ^ 2) = X ω ^ 2 / U by ring]
        rw [le_div_iff₀ hU]
        nlinarith [hXU]
      simpa [mul_assoc] using hle
    · rw [Set.indicator_of_notMem hC, Set.indicator_of_notMem hC]
      simp
  have hCint : Integrable (C.indicator X) μ := hint.indicator hCm
  have hC2int : Integrable (C.indicator (fun ω => X ω ^ 2)) μ := hint2.indicator hCm
  have hhigh : ∫ ω, C.indicator X ω ∂μ ≤ b / U := by
    have hmono := integral_mono_ae hCint ((hC2int.const_mul (1 / U)))
      (ae_of_all _ hhigh_point)
    have hC2full : C.indicator (fun ω => X ω ^ 2) ≤ fun ω => X ω ^ 2 := by
      intro ω
      by_cases hC : ω ∈ C
      · rw [Set.indicator_of_mem hC]
      · rw [Set.indicator_of_notMem hC]
        exact sq_nonneg _
    have hC2intfull : Integrable (fun ω => X ω ^ 2) μ := hint2
    have hC2ineq : ∫ ω, C.indicator (fun ω => X ω ^ 2) ω ∂μ ≤ b :=
      (integral_mono_ae hC2int hC2intfull (ae_of_all _ hC2full)).trans hsq
    have hmul := mul_le_mul_of_nonneg_left hC2ineq (by positivity : (0 : ℝ) ≤ 1 / U)
    have hconst : ∫ ω, (1 / U) * C.indicator (fun ω => X ω ^ 2) ω ∂μ =
        (1 / U) * ∫ ω, C.indicator (fun ω => X ω ^ 2) ω ∂μ :=
      integral_const_mul _ _
    calc ∫ ω, C.indicator X ω ∂μ
        ≤ ∫ ω, (1 / U) * C.indicator (fun ω => X ω ^ 2) ω ∂μ := hmono
      _ = (1 / U) * ∫ ω, C.indicator (fun ω => X ω ^ 2) ω ∂μ := hconst
      _ ≤ (1 / U) * b := hmul
      _ = b / U := by ring
  -- partition `Ω = B ∪ (A ∪ C)` and `A` disjoint from `C`
  have hdisj : Disjoint A C := by
    rw [Set.disjoint_left]
    intro ω hA hC
    have h1 : X ω < L := hA
    have h2 : U < X ω := hC
    linarith
  have hcompl : Bᶜ = A ∪ C := by
    ext ω
    simp only [B, A, C, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_and_or,
      not_le]
  have hsum_comp : ∫ ω in B, X ω ∂μ + ∫ ω in Bᶜ, X ω ∂μ = ∫ ω, X ω ∂μ :=
    integral_add_compl hBm hint
  have hcompl_int : ∫ ω in Bᶜ, X ω ∂μ =
      ∫ ω in A, X ω ∂μ + ∫ ω in C, X ω ∂μ := by
    rw [hcompl]
    exact setIntegral_union hdisj hCm hint.integrableOn hint.integrableOn
  have hAeq : ∫ ω in A, X ω ∂μ = ∫ ω, A.indicator X ω ∂μ :=
    (integral_indicator hAm).symm
  have hCeq : ∫ ω in C, X ω ∂μ = ∫ ω, C.indicator X ω ∂μ :=
    (integral_indicator hCm).symm
  have hBeq : ∫ ω in B, X ω ∂μ = ∫ ω, B.indicator X ω ∂μ :=
    (integral_indicator hBm).symm
  have hhigh_le : b / U ≤ a / 4 := by
    rw [div_le_iff₀ hU]
    linarith
  have hBge : a / 2 ≤ ∫ ω in B, X ω ∂μ := by
    have hsum : ∫ ω in A, X ω ∂μ + ∫ ω in C, X ω ∂μ ≤ a / 2 := by
      rw [hAeq, hCeq]
      linarith
    rw [hcompl_int] at hsum_comp
    linarith
  have hBupper : ∫ ω in B, X ω ∂μ ≤ U * μ.real B := by
    have hconst : ∫ ω in B, (U : ℝ) ∂μ = μ.real B * U := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hmono := setIntegral_mono_on (μ := μ) (s := B)
      (f := X) (g := fun _ => U) hint.integrableOn (integrableOn_const (by simp))
      hBm (fun ω hω => hω.2)
    calc ∫ ω in B, X ω ∂μ ≤ ∫ ω in B, (U : ℝ) ∂μ := hmono
      _ = μ.real B * U := hconst
      _ = U * μ.real B := by ring
  have hmul : a / 2 ≤ U * μ.real B := hBge.trans hBupper
  have hfinal : a / (2 * U) ≤ μ.real B := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * U)]
    calc a ≤ 2 * (U * μ.real B) := by linarith [hmul]
      _ = μ.real B * (2 * U) := by ring
  simpa [B] using hfinal


/-- Reindex `∑_{ℓ=1}^i f (i - ℓ)` as `∑_{r<i} f r`. -/
private lemma sum_Icc_sub_eq_sum_range (i : ℕ) (f : ℕ → ℝ) :
    (∑ ℓ ∈ Finset.Icc 1 i, f (i - ℓ)) = ∑ r ∈ Finset.range i, f r := by
  refine Finset.sum_bij (fun ℓ _ => i - ℓ) ?_ ?_ ?_ ?_
  · intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    rw [Finset.mem_range]
    omega
  · intro a ha b hb h
    rw [Finset.mem_Icc] at ha hb
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨i - r, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · omega
  · intro ℓ _
    rfl

/-- Closed-form real expression for the urn expectation matrix entry. -/
private lemma urnMatrixEntry_eq_closed {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (i k : ℕ) :
    urnMatrixEntry ρ hρ ν i k =
      ENNReal.ofReal
        (let m : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
         let p : ℝ := ρ / (1 + ρ)
         let q : ℝ := 1 / (1 + ρ)
         let a : ℝ := ρ / (ρ - m)
         let s : ℝ := (ρ - m) / (1 + ρ)
         m * q ^ k * p * a ^ i *
           ∑ r ∈ Finset.range i, (Nat.choose (k + r) k : ℝ) * s ^ r) := by
  let m : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  let p : ℝ := ρ / (1 + ρ)
  let q : ℝ := 1 / (1 + ρ)
  let a : ℝ := ρ / (ρ - m)
  let s : ℝ := (ρ - m) / (1 + ρ)
  have hm0 : 0 ≤ m := tsum_nonneg fun j =>
    mul_nonneg (Nat.cast_nonneg j) ENNReal.toReal_nonneg
  have hm_lt : m < ρ := hρν
  have h1ρ : 0 < 1 + ρ := by linarith
  have hp_pos : 0 < p := div_pos hρ h1ρ
  have hq_pos : 0 < q := by
    dsimp only [q]
    positivity
  have ha_pos : 0 < a := div_pos hρ (by linarith)
  have hden_pos : 0 < ρ - m := by linarith
  have hs_eq : s = p / a := by
    dsimp only [s, p, a]
    field_simp [hden_pos.ne', hρ.ne', h1ρ.ne']
  have hpa : p = a * s := by
    dsimp only [p, a, s]
    field_simp [hden_pos.ne', h1ρ.ne']
  have hterm : ∀ ℓ ∈ Finset.Icc 1 i,
      (urnYLaw ρ hρ i ℓ k).toReal * urnDeltaNMean ρ m ℓ =
        m * q ^ k * p * a ^ i *
          ((Nat.choose (k + (i - ℓ)) k : ℝ) * s ^ (i - ℓ)) := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    have hℓle : ℓ ≤ i := hℓ.2
    have hnonneg : 0 ≤ (Nat.choose (k + (i - ℓ)) k : ℝ) *
        (ρ / (1 + ρ)) ^ (i - ℓ + 1) * (1 - ρ / (1 + ρ)) ^ k := by
      have hdiff : 0 ≤ 1 - ρ / (1 + ρ) := by
        rw [sub_nonneg]
        exact div_le_one_of_le₀ (by linarith) h1ρ.le
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg hp_pos.le _)) (pow_nonneg hdiff _)
    have hY : (urnYLaw ρ hρ i ℓ k).toReal =
        (Nat.choose (k + (i - ℓ)) k : ℝ) * p ^ (i - ℓ + 1) * q ^ k := by
      rw [urnYLaw_apply, ENNReal.toReal_ofReal hnonneg]
      have hbase : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by
        field_simp [h1ρ.ne']
        ring
      dsimp only [p, q]
      rw [hbase]
    have hDelta : urnDeltaNMean ρ m ℓ = m * a ^ ℓ := by
      unfold urnDeltaNMean
      rfl
    have hpow : p ^ (i - ℓ + 1) * a ^ ℓ = p * a ^ i * s ^ (i - ℓ) := by
      calc p ^ (i - ℓ + 1) * a ^ ℓ
          = (a * s) ^ (i - ℓ + 1) * a ^ ℓ := by rw [hpa]
        _ = (a ^ (i - ℓ + 1) * s ^ (i - ℓ + 1)) * a ^ ℓ := by rw [mul_pow]
        _ = (a ^ (i - ℓ + 1) * a ^ ℓ) * s ^ (i - ℓ + 1) := by ring
        _ = a ^ ((i - ℓ + 1) + ℓ) * s ^ (i - ℓ + 1) := by rw [← pow_add]
        _ = a ^ (i + 1) * s ^ (i - ℓ + 1) := by
            congr 1
            rw [Nat.add_right_comm, Nat.sub_add_cancel hℓle]
        _ = a ^ i * a * (s ^ (i - ℓ) * s) := by rw [pow_succ, pow_succ]
        _ = (a * s) * a ^ i * s ^ (i - ℓ) := by ring
        _ = p * a ^ i * s ^ (i - ℓ) := by rw [← hpa]
    rw [hY, hDelta]
    calc (Nat.choose (k + (i - ℓ)) k : ℝ) * p ^ (i - ℓ + 1) * q ^ k *
          (m * a ^ ℓ)
        = m * q ^ k * ((Nat.choose (k + (i - ℓ)) k : ℝ) *
            (p ^ (i - ℓ + 1) * a ^ ℓ)) := by ring
      _ = m * q ^ k * ((Nat.choose (k + (i - ℓ)) k : ℝ) *
            (p * a ^ i * s ^ (i - ℓ))) := by rw [hpow]
      _ = m * q ^ k * p * a ^ i *
            ((Nat.choose (k + (i - ℓ)) k : ℝ) * s ^ (i - ℓ)) := by ring
  rw [urnMatrixEntry_eq_tsum hρ hν_summ hρν i k]
  congr 1
  calc (∑ ℓ ∈ Finset.Icc 1 i,
        (urnYLaw ρ hρ i ℓ k).toReal * urnDeltaNMean ρ m ℓ)
      = ∑ ℓ ∈ Finset.Icc 1 i,
          m * q ^ k * p * a ^ i *
            ((Nat.choose (k + (i - ℓ)) k : ℝ) * s ^ (i - ℓ)) :=
        Finset.sum_congr rfl hterm
    _ = m * q ^ k * p * a ^ i *
          ∑ ℓ ∈ Finset.Icc 1 i,
            ((Nat.choose (k + (i - ℓ)) k : ℝ) * s ^ (i - ℓ)) := by
        rw [Finset.mul_sum]
    _ = m * q ^ k * p * a ^ i *
          ∑ r ∈ Finset.range i, ((Nat.choose (k + r) k : ℝ) * s ^ r) := by
        congr 1
        exact sum_Icc_sub_eq_sum_range i (fun r => (Nat.choose (k + r) k : ℝ) * s ^ r)


/-- Monotonicity of the urn expectation matrix in the starting type. -/
lemma urnMatrixEntry_mono_type {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal) :
    ∀ {i j : ℕ}, 1 ≤ i → i ≤ j → ∀ k : ℕ,
      urnMatrixEntry ρ hρ ν i k ≤ urnMatrixEntry ρ hρ ν j k := by
  let m : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  let p : ℝ := ρ / (1 + ρ)
  let q : ℝ := 1 / (1 + ρ)
  let a : ℝ := ρ / (ρ - m)
  let s : ℝ := (ρ - m) / (1 + ρ)
  have hm0 : 0 ≤ m := tsum_nonneg fun j =>
    mul_nonneg (Nat.cast_nonneg j) ENNReal.toReal_nonneg
  have hm_pos : 0 < m := by simpa [m] using hν_pos
  have hden_pos : 0 < ρ - m := by
    have : m < ρ := by simpa [m] using hρν
    linarith
  have h1ρ : 0 < 1 + ρ := by linarith
  have hp_pos : 0 < p := div_pos hρ h1ρ
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have ha1 : 1 ≤ a := by
    dsimp only [a]
    rw [le_div_iff₀ hden_pos]
    linarith
  have hs0 : 0 ≤ s := by
    dsimp only [s]
    positivity
  intro i j hi hij k
  rw [urnMatrixEntry_eq_closed hρ hν_summ hρν i k,
    urnMatrixEntry_eq_closed hρ hν_summ hρν j k]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only
  let c : ℝ := m * q ^ k * p
  let S : ℕ → ℝ := fun n => ∑ r ∈ Finset.range n,
    (Nat.choose (k + r) k : ℝ) * s ^ r
  have hc0 : 0 ≤ c := by
    dsimp only [c]
    have hqk : 0 ≤ q ^ k := pow_nonneg hq_pos.le k
    positivity
  have hSmono : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → S n₁ ≤ S n₂ := by
    intro n₁ n₂ hn
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · exact Finset.range_subset_range.mpr hn
    · intro r _ _
      have hterm : 0 ≤ (Nat.choose (k + r) k : ℝ) * s ^ r :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs0 r)
      exact hterm
  have hapow : a ^ i ≤ a ^ j := pow_le_pow_right₀ ha1 hij
  have hSle : S i ≤ S j := hSmono hij
  have hS0 : 0 ≤ S i := Finset.sum_nonneg fun r _ =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs0 r)
  have h1 : c * a ^ i * S i ≤ c * a ^ j * S i := by
    have h := mul_le_mul_of_nonneg_left hapow hc0
    have h' : c * a ^ i ≤ c * a ^ j := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hapow hc0
    exact mul_le_mul_of_nonneg_right h' hS0
  have h2 : c * a ^ j * S i ≤ c * a ^ j * S j :=
    mul_le_mul_of_nonneg_left hSle (mul_nonneg hc0 (pow_nonneg (le_trans zero_le_one ha1) j))
  change c * a ^ i * S i ≤ c * a ^ j * S j
  exact h1.trans h2

/-- Truncated matrix entries are monotone in the starting type. -/
lemma urnMatrixTrunc_mono_type {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    {K i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjK : j ≤ K) (k : ℕ) :
    urnMatrixTrunc ρ hρ ν K i k ≤ urnMatrixTrunc ρ hρ ν K j k := by
  unfold urnMatrixTrunc
  by_cases hk : k ≤ K
  · rw [ite_eq_left ⟨le_trans hij hjK, hk⟩,
      ite_eq_left ⟨hjK, hk⟩]
    exact urnMatrixEntry_mono_type hρ hν_summ hρν hν_pos hi1 hij k
  · rw [ite_eq_right (fun h => hk h.2), ite_eq_right (fun h => hk h.2)]

/-- Entrywise domination of the truncated power by the full power. -/
lemma urnMatrixPowTrunc_le {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ) :
    ∀ (d i k : ℕ), urnMatrixPowTrunc ρ hρ ν K d i k ≤ urnMatrixPow ρ hρ ν d i k := by
  intro d
  induction d with
  | zero =>
      intro i k
      simp [urnMatrixPowTrunc_zero, urnMatrixPow_zero]
  | succ d ih =>
      intro i k
      rw [urnMatrixPowTrunc_succ, urnMatrixPow_succ]
      refine tsum_le_tsum fun j => ?_
      refine mul_le_mul' (ih i j) ?_
      unfold urnMatrixTrunc
      split_ifs <;> simp

/-- For `d ≥ 1`, the truncated power matrix is entrywise monotone in the starting type. -/
lemma urnMatrixPowTrunc_mono_type {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    {K i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjK : j ≤ K) :
    ∀ {d : ℕ}, 1 ≤ d → ∀ k : ℕ,
      urnMatrixPowTrunc ρ hρ ν K d i k ≤ urnMatrixPowTrunc ρ hρ ν K d j k := by
  intro d hd
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  induction d' generalizing i j with
  | zero =>
      intro k
      simp only [Nat.succ_eq_add_one, urnMatrixPowTrunc_succ, urnMatrixPowTrunc_zero]
      have htsum : ∀ (s : ℕ),
          (∑' m : ℕ, (if s = m then (1 : ℝ≥0∞) else 0) *
            urnMatrixTrunc ρ hρ ν K m k) = urnMatrixTrunc ρ hρ ν K s k := by
        intro s
        rw [tsum_eq_single s]
        · simp
        · intro m hm
          have hms : ¬ s = m := fun h => hm h.symm
          simp [hms]
      rw [htsum i, htsum j]
      exact urnMatrixTrunc_mono_type hρ hν_summ hρν hν_pos hi1 hij hjK k
  | succ d' ih =>
      intro k
      have hstep : ∀ (s : ℕ),
          urnMatrixPowTrunc ρ hρ ν K (d' + 1 + 1) s k =
            ∑' m : ℕ, urnMatrixTrunc ρ hρ ν K s m *
              urnMatrixPowTrunc ρ hρ ν K (d' + 1) m k :=
        fun s => urnMatrixPowTrunc_succ_left ρ hρ ν K (d' + 1) s k
      rw [hstep i, hstep j]
      refine tsum_le_tsum fun m => ?_
      have hM : urnMatrixTrunc ρ hρ ν K i m ≤ urnMatrixTrunc ρ hρ ν K j m :=
        urnMatrixTrunc_mono_type hρ hν_summ hρν hν_pos hi1 hij hjK m
      exact mul_le_mul' hM le_rfl

/-- Full positive-type generation mass from a single type-`i` particle. -/
@[expose] noncomputable def bpPosRowMassFull (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (r i : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, urnMatrixPow ρ hρ ν r i (k + 1)

/-- Full positive-type row mass is monotone in the starting type. -/
lemma bpPosRowMassFull_mono_type {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal) :
    ∀ (r i j : ℕ), 1 ≤ i → i ≤ j →
      bpPosRowMassFull ρ hρ ν r i ≤ bpPosRowMassFull ρ hρ ν r j := by
  intro r i j hi hij
  cases r with
  | zero =>
      unfold bpPosRowMassFull
      have hval : ∀ s : ℕ, 1 ≤ s →
          (∑' k : ℕ, urnMatrixPow ρ hρ ν 0 s (k + 1)) = 1 := by
        intro s hs
        rw [tsum_eq_single (s - 1)]
        · rw [urnMatrixPow_zero]
          rw [ite_eq_left (show s = s - 1 + 1 by omega)]
        · intro k hk
          rw [urnMatrixPow_zero]
          rw [ite_eq_right]
          intro h
          apply hk
          omega
      rw [hval i hi, hval j (le_trans hi hij)]
  | succ r =>
      unfold bpPosRowMassFull
      refine tsum_le_tsum fun k => ?_
      have hpowmono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → ∀ m : ℕ,
          urnMatrixPow ρ hρ ν (r + 1) a m ≤ urnMatrixPow ρ hρ ν (r + 1) b m := by
        intro a b ha1 hab m
        -- induction on the power starting from the one-step monotonicity
        have hbase : ∀ m : ℕ,
            urnMatrixPow ρ hρ ν 1 a m ≤ urnMatrixPow ρ hρ ν 1 b m := by
          intro m
          rw [urnMatrixPow_one, urnMatrixPow_one]
          exact urnMatrixEntry_mono_type hρ hν_summ hρν hν_pos ha1 hab m
        have hstep : ∀ d : ℕ, 1 ≤ d → ∀ m : ℕ,
            urnMatrixPow ρ hρ ν d a m ≤ urnMatrixPow ρ hρ ν d b m := by
          intro d hd
          obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
          induction d' with
          | zero => exact hbase
          | succ d' ih =>
              intro m
              have hleft : ∀ s : ℕ,
                  urnMatrixPow ρ hρ ν (d' + 1 + 1) s m =
                    ∑' t : ℕ, urnMatrixEntry ρ hρ ν s t *
                      urnMatrixPow ρ hρ ν (d' + 1) t m :=
                fun s => urnMatrixPow_left_step ρ hρ ν (d' + 1) s m
              rw [hleft a, hleft b]
              refine tsum_le_tsum fun t => ?_
              exact mul_le_mul' (urnMatrixEntry_mono_type hρ hν_summ hρν hν_pos ha1 hab t)
                le_rfl
        exact hstep (r + 1) (by omega) m
      exact hpowmono hi hij (k + 1)


/-- Truncated positive-type row mass is monotone in the starting type. -/
lemma bpPosRowMass_mono_type {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    {K i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjK : j ≤ K) :
    ∀ r : ℕ, bpPosRowMass ρ hρ ν K r i ≤ bpPosRowMass ρ hρ ν K r j := by
  intro r
  cases r with
  | zero =>
      unfold bpPosRowMass
      have hval : ∀ s : ℕ, 1 ≤ s →
          (∑' k : ℕ, urnMatrixPowTrunc ρ hρ ν K 0 s (k + 1)) = 1 := by
        intro s hs
        rw [tsum_eq_single (s - 1)]
        · rw [urnMatrixPowTrunc_zero]
          rw [ite_eq_left (show s = s - 1 + 1 by omega)]
        · intro k hk
          rw [urnMatrixPowTrunc_zero]
          rw [ite_eq_right]
          intro h
          apply hk
          omega
      rw [hval i hi1, hval j (le_trans hi1 hij)]
  | succ r =>
      unfold bpPosRowMass
      refine tsum_le_tsum fun k => ?_
      exact urnMatrixPowTrunc_mono_type hρ hν_summ hρν hν_pos hi1 hij hjK
        (d := r + 1) (by omega) (k + 1)

/-- Truncated positive-type row mass is dominated by the full positive-type row mass. -/
lemma bpPosRowMass_le_full {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (K r i : ℕ) :
    bpPosRowMass ρ hρ ν K r i ≤ bpPosRowMassFull ρ hρ ν r i := by
  unfold bpPosRowMass bpPosRowMassFull
  exact tsum_le_tsum fun k => urnMatrixPowTrunc_le hρ ν K r i (k + 1)

/-- Finiteness of the full positive-type row mass at criticality. -/
lemma bpPosRowMassFull_ne_top {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (r i : ℕ) :
    bpPosRowMassFull ρ hρ ν r i ≠ ⊤ := by
  have hrow := critical_tsum_urnMatrixPow_le hρ hν_summ hν_pos hcrit r i
  have hle : bpPosRowMassFull ρ hρ ν r i ≤
      ∑' k : ℕ, urnMatrixPow ρ hρ ν r i k := by
    unfold bpPosRowMassFull
    calc (∑' k : ℕ, urnMatrixPow ρ hρ ν r i (k + 1))
        ≤ urnMatrixPow ρ hρ ν r i 0 +
            ∑' k : ℕ, urnMatrixPow ρ hρ ν r i (k + 1) := le_add_self
      _ = ∑' k : ℕ, urnMatrixPow ρ hρ ν r i k :=
          tsum_eq_zero_add_nat (fun k : ℕ => urnMatrixPow ρ hρ ν r i k)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle.trans hrow)

/-- Eventually, the full positive-type row mass at generation `r` is uniformly bounded
below for *every* starting type `y ≥ 1`. -/
theorem eventually_posRowMassFull_ge_all_type {ρ t C c : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (ht : 1 ≤ t) (htρ : t < ρ) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ r : ℕ in atTop, ∀ y : ℕ, 1 ≤ y →
      ENNReal.ofReal c₁ ≤ bpPosRowMassFull ρ hρ ν r y := by
  obtain ⟨c1, hc1pos, hA⟩ := eventually_type_one_bpRowMass_ge (ρ := ρ) (t := t)
    (C := C) (c := c) hρ ν ht htρ hC0 hc hclog hC hfin hν_summ hρν hm_pos hcrit
  have hK1ev : ∀ᶠ d : ℕ in atTop, 1 ≤ ⌈c * Real.log d⌉₊ :=
    (tendsto_ceil_const_mul_log_atTop hc).eventually (eventually_ge_atTop 1)
  have hA' := Filter.eventually_atTop.mp hA
  have hK' := Filter.eventually_atTop.mp hK1ev
  obtain ⟨N, hN⟩ := hA'
  obtain ⟨NK, hNK⟩ := hK'
  refine ⟨c1 / (2 + ρ), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N NK + 1, fun r hr => ?_⟩
  intro y hy
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hdN : N ≤ d := by omega
  have hdNK : NK ≤ d := by omega
  have hK1 : 1 ≤ ⌈c * Real.log d⌉₊ := hNK d hdNK
  have hrow := hN d hdN
  have hpos_le := bpRowMass_le_posRowMass (ρ := ρ) hρ hν_summ hρν hK1 (d + 1)
  have htr : bpPosRowMass ρ hρ ν ⌈c * Real.log d⌉₊ (d + 1) 1 ≤
      bpPosRowMassFull ρ hρ ν (d + 1) 1 := bpPosRowMass_le_full hρ ν _ _ _
  have hfull_mono : bpPosRowMassFull ρ hρ ν (d + 1) 1 ≤
      bpPosRowMassFull ρ hρ ν (d + 1) y :=
    bpPosRowMassFull_mono_type hρ hν_summ hρν hm_pos (d + 1) 1 y le_rfl hy
  have hcomb : ENNReal.ofReal c1 ≤
      ENNReal.ofReal (2 + ρ) * bpPosRowMassFull ρ hρ ν (d + 1) y := by
    calc ENNReal.ofReal c1
        ≤ bpRowMass ρ hρ ν ⌈c * Real.log d⌉₊ (d + 1) 1 := hrow
      _ ≤ ENNReal.ofReal (2 + ρ) * bpPosRowMass ρ hρ ν ⌈c * Real.log d⌉₊ (d + 1) 1 :=
          hpos_le
      _ ≤ ENNReal.ofReal (2 + ρ) * bpPosRowMassFull ρ hρ ν (d + 1) 1 :=
          mul_le_mul' le_rfl htr
      _ ≤ ENNReal.ofReal (2 + ρ) * bpPosRowMassFull ρ hρ ν (d + 1) y :=
          mul_le_mul' le_rfl hfull_mono
  have hfin_y : bpPosRowMassFull ρ hρ ν (d + 1) y ≠ ⊤ :=
    bpPosRowMassFull_ne_top hρ hν_summ hm_pos hcrit (d + 1) y
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_y) hcomb
  rw [ENNReal.toReal_ofReal hc1pos.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 + ρ)] at hto
  have hdiv : c1 / (2 + ρ) ≤ (bpPosRowMassFull ρ hρ ν (d + 1) y).toReal := by
    rw [div_le_iff₀ (by positivity : 0 < 2 + ρ)]
    linarith
  have hnn : 0 ≤ (bpPosRowMassFull ρ hρ ν (d + 1) y).toReal := ENNReal.toReal_nonneg
  calc ENNReal.ofReal (c1 / (2 + ρ))
      ≤ ENNReal.ofReal (bpPosRowMassFull ρ hρ ν (d + 1) y).toReal :=
        ENNReal.ofReal_le_ofReal hdiv
    _ = bpPosRowMassFull ρ hρ ν (d + 1) y := ENNReal.ofReal_toReal hfin_y


/-- Positive-type generation length of the full process as a sum of expected type counts. -/
lemma lintegral_pos_length_gen_full (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i d : ℕ) :
    ∫⁻ Z, (((Z d).filter fun y => 1 ≤ y).length : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) =
      bpPosRowMassFull ρ hρ ν d i := by
  have hcongr : ∫⁻ Z, (((Z d).filter fun y => 1 ≤ y).length : ℝ≥0∞)
        ∂(bpTrajectory ρ hρ ν i) =
      ∫⁻ Z, (∑' k : ℕ, ((Z d).count (k + 1) : ℝ≥0∞))
        ∂(bpTrajectory ρ hρ ν i) :=
    lintegral_congr fun Z => list_pos_length_eq_tsum_count (Z d)
  rw [hcongr, lintegral_tsum]
  · exact tsum_congr fun k => bpTrajectory_count_expectation ρ hρ ν d i (k + 1)
  · intro k
    exact (((Measurable.of_discrete (f := fun L : List ℕ => (L.count (k + 1) : ℝ≥0∞))).comp
      (measurable_pi_apply d))).aemeasurable

/-- First moment of `bpPosVolume` in the full process via full positive row masses. -/
lemma lintegral_bpPosVolume_full_eq_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i D : ℕ) :
    ∫⁻ Z, ((bpPosVolume D Z : ℕ) : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν i) =
      ∑ r ∈ Finset.range D, bpPosRowMassFull ρ hρ ν r i := by
  have hcongr : ∫⁻ Z, ((bpPosVolume D Z : ℕ) : ℝ≥0∞)
        ∂(bpTrajectory ρ hρ ν i) =
      ∫⁻ Z, (∑ r ∈ Finset.range D,
        (((Z r).filter fun y => 1 ≤ y).length : ℝ≥0∞))
        ∂(bpTrajectory ρ hρ ν i) := by
    refine lintegral_congr fun Z => ?_
    simp [bpPosVolume, Nat.cast_sum]
  rw [hcongr, lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun r _ => ?_
    exact lintegral_pos_length_gen_full ρ hρ ν i r
  · intro r _
    have hm : Measurable fun Z : ℕ → List ℕ =>
        (((Z r).filter fun y => 1 ≤ y).length : ℝ≥0∞) :=
      (Measurable.of_discrete (f := fun L : List ℕ =>
        (((L.filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞))).comp (measurable_pi_apply r)
    exact hm

/-- Real first-moment identity for `bpPosVolume` in the full process. -/
lemma integral_bpPosVolume_full_eq_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i D : ℕ)
    (hfin : ∀ r : ℕ, bpPosRowMassFull ρ hρ ν r i ≠ ⊤) :
    ∫ Z, ((bpPosVolume D Z : ℕ) : ℝ) ∂(bpTrajectory ρ hρ ν i) =
      ∑ r ∈ Finset.range D, (bpPosRowMassFull ρ hρ ν r i).toReal := by
  have hnn : ∀ Z : ℕ → List ℕ, 0 ≤ ((bpPosVolume D Z : ℕ) : ℝ) :=
    fun Z => Nat.cast_nonneg _
  have hmeas : AEStronglyMeasurable (fun Z : ℕ → List ℕ => ((bpPosVolume D Z : ℕ) : ℝ))
      (bpTrajectory ρ hρ ν i) := (measurable_bpPosVolumeReal D).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas]
  have hof : (fun Z : ℕ → List ℕ => ENNReal.ofReal ((bpPosVolume D Z : ℕ) : ℝ)) =
      fun Z : ℕ → List ℕ => ((bpPosVolume D Z : ℕ) : ℝ≥0∞) := by
    funext Z
    exact ENNReal.ofReal_natCast (bpPosVolume D Z)
  rw [hof, lintegral_bpPosVolume_full_eq_sum]
  exact ENNReal.toReal_sum (fun r _ => hfin r)

/-- **Uniform first-moment lower bound for the full positive volume.** For every starting
type `y ≥ 1`, `E_y[bpPosVolume D] ≥ c' D` eventually for a single `c' > 0` independent
of `y`. -/
theorem eventually_all_type_bpPosVolume_first_moment_ge {ρ t C c : ℝ}
    (hρ : 0 < ρ) (ν : PMF ℕ) (ht : 1 ≤ t) (htρ : t < ρ)
    (hC0 : 0 ≤ C) (hc : 0 < c) (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ D : ℕ in atTop, ∀ y : ℕ, 1 ≤ y →
      c' * (D : ℝ) ≤
        ∫ Z, ((bpPosVolume D Z : ℕ) : ℝ) ∂(bpTrajectory ρ hρ ν y) := by
  obtain ⟨c1, hc1pos, hrow⟩ := eventually_posRowMassFull_ge_all_type (ρ := ρ) (t := t)
    (C := C) (c := c) hρ ν ht htρ hC0 hc hclog hC hfin hν_summ hρν hm_pos hcrit
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hrow
  refine ⟨c1 / 2, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 * N + 2, fun D hD => ?_⟩
  intro y hy
  have hInt := integral_bpPosVolume_full_eq_sum ρ hρ ν y D
    (fun r => bpPosRowMassFull_ne_top hρ hν_summ hm_pos hcrit r y)
  rw [hInt]
  have hterm : ∀ r ∈ Finset.Icc N (D - 1),
      c1 ≤ (bpPosRowMassFull ρ hρ ν r y).toReal := by
    intro r hr
    obtain ⟨hrN, hrD⟩ := Finset.mem_Icc.mp hr
    have hrow_r := hN r hrN y hy
    have hne := bpPosRowMassFull_ne_top hρ hν_summ hm_pos hcrit r y
    have hto := ENNReal.toReal_mono hne hrow_r
    simpa [ENNReal.toReal_ofReal hc1pos.le] using hto
  have hsum_ge : ((D - 1 - N + 1 : ℕ) : ℝ) * c1 ≤
      ∑ r ∈ Finset.Icc N (D - 1), (bpPosRowMassFull ρ hρ ν r y).toReal := by
    calc ((D - 1 - N + 1 : ℕ) : ℝ) * c1
        = ∑ _r ∈ Finset.Icc N (D - 1), c1 := by
          have hcardeq : (D - 1 + 1 - N : ℕ) = D - 1 - N + 1 := by omega
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, hcardeq]
      _ ≤ ∑ r ∈ Finset.Icc N (D - 1), (bpPosRowMassFull ρ hρ ν r y).toReal :=
          Finset.sum_le_sum hterm
  have hsub : ∑ r ∈ Finset.Icc N (D - 1), (bpPosRowMassFull ρ hρ ν r y).toReal ≤
      ∑ r ∈ Finset.range D, (bpPosRowMassFull ρ hρ ν r y).toReal := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro r hr
      have := (Finset.mem_Icc.mp hr).2
      exact Finset.mem_range.mpr (by omega)
    · intro r _ _
      exact ENNReal.toReal_nonneg
  have hcard : (D : ℝ) / 2 ≤ ((D - 1 - N + 1 : ℕ) : ℝ) := by
    have hnat : D ≤ 2 * (D - 1 - N + 1) := by omega
    have hreal : (D : ℝ) ≤ 2 * ((D - 1 - N + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  calc (c1 / 2) * (D : ℝ) = (D : ℝ) / 2 * c1 := by ring
    _ ≤ ((D - 1 - N + 1 : ℕ) : ℝ) * c1 :=
        mul_le_mul_of_nonneg_right hcard hc1pos.le
    _ ≤ ∑ r ∈ Finset.Icc N (D - 1), (bpPosRowMassFull ρ hρ ν r y).toReal := hsum_ge
    _ ≤ ∑ r ∈ Finset.range D, (bpPosRowMassFull ρ hρ ν r y).toReal := hsub


/-- Lower bound for the truncated left-eigenvector weights:
`π_K(y) ≥ (1 - ρ⁻¹) ρ^{-y}` for all `y ≤ K`. -/
lemma piK_ge_geometric {ρ : ℝ} (hρ1 : 1 < ρ) {K y : ℕ} (hy : y ≤ K) :
    (1 - ρ⁻¹) * (ρ⁻¹) ^ y ≤ piK ρ K y := by
  have hρpos : 0 < ρ := by linarith
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρpos.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have h1rpos : 0 < 1 - ρ⁻¹ := sub_pos.mpr hr1
  have hZpos : 0 < ∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j := piK_denom_pos hρpos K
  have hZle : ∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j ≤ (1 - ρ⁻¹)⁻¹ := by
    have hsumm : Summable fun j : ℕ => (ρ⁻¹ : ℝ) ^ j :=
      summable_geometric_of_lt_one hr0 hr1
    calc ∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j
        ≤ ∑' j : ℕ, (ρ⁻¹ : ℝ) ^ j :=
          hsumm.sum_le_tsum (Finset.range (K + 1)) (fun j _ => pow_nonneg hr0 j)
      _ = (1 - ρ⁻¹)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
  rw [piK_of_le hy, le_div_iff₀ hZpos]
  have hZmul : (1 - ρ⁻¹) * (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j) ≤ 1 := by
    calc (1 - ρ⁻¹) * (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j)
        ≤ (1 - ρ⁻¹) * (1 - ρ⁻¹)⁻¹ :=
          mul_le_mul_of_nonneg_left hZle h1rpos.le
      _ = 1 := mul_inv_cancel₀ h1rpos.ne'
  calc (1 - ρ⁻¹) * (ρ⁻¹) ^ y *
        (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j)
      = (ρ⁻¹) ^ y *
          ((1 - ρ⁻¹) * (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j)) := by ring
    _ ≤ (ρ⁻¹) ^ y * 1 :=
        mul_le_mul_of_nonneg_left hZmul (pow_nonneg hr0 y)
    _ = (ρ⁻¹) ^ y := mul_one _

/-- Uniform-in-type generation second-moment bound for the truncated process, via the
`π_K`-mixture second moment. -/
lemma lintegral_length_sq_bpTrajectoryTrunc_le_of_piK {ρ : ℝ} (hρ1 : 1 < ρ)
    {ν : PMF ℕ} {K y Y₀ r : ℕ} (hy : y ≤ K) (hY : y ≤ Y₀) {B : ℝ}
    (hW : piKWeightedSecondMoment ρ (by linarith : 0 < ρ) ν K r ≤ ENNReal.ofReal B) :
    ∫⁻ Z, ((Z r).length : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ (by linarith : 0 < ρ) ν K y) ≤
      ENNReal.ofReal (B / ((1 - ρ⁻¹) * (ρ⁻¹) ^ Y₀)) := by
  have hρpos : 0 < ρ := by linarith
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρpos.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have h1rpos : 0 < 1 - ρ⁻¹ := sub_pos.mpr hr1
  let cY : ℝ := (1 - ρ⁻¹) * (ρ⁻¹) ^ Y₀
  have hcYpos : 0 < cY := by
    dsimp only [cY]
    exact mul_pos h1rpos (pow_pos (inv_pos.mpr hρpos) Y₀)
  have hpi_ge : cY ≤ piK ρ K y := by
    have h1 := piK_ge_geometric hρ1 hy
    have hrpow : (ρ⁻¹) ^ Y₀ ≤ (ρ⁻¹) ^ y :=
      pow_le_pow_of_le_one hr0 hr1.le hY
    calc cY = (1 - ρ⁻¹) * (ρ⁻¹) ^ Y₀ := rfl
      _ ≤ (1 - ρ⁻¹) * (ρ⁻¹) ^ y :=
          mul_le_mul_of_nonneg_left hrpow h1rpos.le
      _ ≤ piK ρ K y := h1
  let I : ℝ≥0∞ := ∫⁻ Z, ((Z r).length : ℝ≥0∞) ^ 2
    ∂(bpTrajectoryTrunc ρ hρpos ν K y)
  have hmix : ENNReal.ofReal (piK ρ K y) * I ≤
      piKWeightedSecondMoment ρ hρpos ν K r := by
    dsimp only [I]
    unfold piKWeightedSecondMoment
    simpa using le_tsum
      (fun i : ℕ => ENNReal.ofReal (piK ρ K i) *
        ∫⁻ Z, ((Z r).length : ℝ≥0∞) ^ 2 ∂(bpTrajectoryTrunc ρ hρpos ν K i)) y
  have hle : ENNReal.ofReal cY * I ≤ ENNReal.ofReal B := by
    calc ENNReal.ofReal cY * I
        ≤ ENNReal.ofReal (piK ρ K y) * I :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hpi_ge) le_rfl
      _ ≤ piKWeightedSecondMoment ρ hρpos ν K r := hmix
      _ ≤ ENNReal.ofReal B := hW
  have hIdiv : I ≤ ENNReal.ofReal B / ENNReal.ofReal cY := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hcYpos))
      (Or.inl ENNReal.ofReal_ne_top)]
    rw [mul_comm]
    exact hle
  rw [← ENNReal.ofReal_div_of_pos hcYpos] at hIdiv
  simpa [cY] using hIdiv


/-- **Uniform-in-type truncated positive-volume second moment.** For a fixed type cutoff
`Y₀`, eventually for `K = ⌈c log D⌉` and every `1 ≤ y ≤ Y₀`,
`E_y[(V_D^{(K), ≥1})²] ≤ C_{Y₀} D³ log D`. -/
theorem eventually_bpPosVolume_sq_le_uniform_type {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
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
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (Y₀ : ℕ) :
    ∃ Cvol : ℝ, 0 < Cvol ∧ ∀ᶠ D : ℕ in atTop, ∀ y : ℕ, 1 ≤ y → y ≤ Y₀ →
      (∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) y)
        ≤ ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ)))) ∧
      (∫ Z, (((bpPosVolume D Z : ℕ) : ℝ)) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) y)
        ≤ Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
  have hρ1 : 1 < ρ := by rw [hρ]; linarith
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρpos.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have h1rpos : 0 < 1 - ρ⁻¹ := sub_pos.mpr hr1
  let Dcoef : ℝ := C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2)
  let Ecoef : ℝ := C ^ 2 / (1 - t ^ 2 / ρ)
  let Kc : ℝ := 1 + Ecoef + Dcoef * (c + 2)
  let cY : ℝ := (1 - ρ⁻¹) * (ρ⁻¹) ^ Y₀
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
  have hcYpos : 0 < cY := by
    dsimp only [cY]
    exact mul_pos h1rpos (pow_pos (inv_pos.mpr hρpos) Y₀)
  let Cvol : ℝ := Kc / cY
  have hCvolpos : 0 < Cvol := div_pos (by
    dsimp only [Kc]
    have hprod : 0 ≤ Dcoef * (c + 2) := mul_nonneg hD0 hc2
    linarith) hcYpos
  refine ⟨Cvol, hCvolpos, ?_⟩
  have hlog1 : ∀ᶠ D : ℕ in atTop, 1 ≤ Real.log (D : ℝ) :=
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop 1)
  have hKev : ∀ᶠ D : ℕ in atTop, max Y₀ 1 ≤ ⌈c * Real.log D⌉₊ :=
    (tendsto_ceil_const_mul_log_atTop hc).eventually (eventually_ge_atTop (max Y₀ 1))
  filter_upwards [hlog1, eventually_ge_atTop (1 : ℕ), hKev] with D hlogD hD1 hKYmax
  intro y hy1 hyY
  set K : ℕ := ⌈c * Real.log D⌉₊ with hKdef
  have hKY : Y₀ ≤ K := le_trans (le_max_left _ _) hKYmax
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hKYmax
  have hyK : y ≤ K := le_trans hyY hKY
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
  -- weighted second moment at any generation r < D is at most Kc * D log D
  have hWbound : ∀ r : ℕ, r ≤ D →
      piKWeightedSecondMoment ρ hρpos ν K r ≤
        ENNReal.ofReal (Kc * ((D : ℝ) * Real.log (D : ℝ))) := by
    intro r hrD
    have hmon := piKWeightedSecondMoment_le_dlogd (ρ := ρ) (t := t) (C := C) ν K
      hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0
      hC hν_summ hρν hm_pos hcrit r
    have hrD' : (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast hrD
    have hr_nonneg : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hKpos : 0 ≤ ((K + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    -- convert the ENNReal expression into `ofReal` of its real envelope
    have hRHS_eq : (1 : ℝ≥0∞) + ((r : ℕ) : ℝ≥0∞) *
          (ENNReal.ofReal Dcoef * ((K + 1 : ℕ) : ℝ≥0∞)) + ENNReal.ofReal Ecoef =
        ENNReal.ofReal (1 + (r : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ)) + Ecoef) := by
      have hKcast : ((K + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((K + 1 : ℕ) : ℝ) :=
        (ENNReal.ofReal_natCast (K + 1)).symm
      have hdcast : ((r : ℕ) : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) :=
        (ENNReal.ofReal_natCast r).symm
      rw [hKcast, hdcast, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul (Nat.cast_nonneg r)]
      have h12 : ENNReal.ofReal (1 : ℝ) +
            ENNReal.ofReal ((r : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ))) =
          ENNReal.ofReal (1 + (r : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ))) := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity)]
      rw [h12]
      have hpos : 0 ≤ 1 + (r : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ)) := by positivity
      rw [← ENNReal.ofReal_add hpos hE0]
    have hnum_le : 1 + (r : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ)) + Ecoef ≤
        Kc * ((D : ℝ) * Real.log (D : ℝ)) := by
      have hprod : 1 ≤ (D : ℝ) * Real.log (D : ℝ) := by
        have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
        nlinarith
      have h1 : (1 : ℝ) ≤ 1 * ((D : ℝ) * Real.log (D : ℝ)) := by simpa using hprod
      have h2 : Ecoef ≤ Ecoef * ((D : ℝ) * Real.log (D : ℝ)) := by nlinarith [hE0]
      have h3 : (r : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ)) ≤
          Dcoef * (c + 2) * ((D : ℝ) * Real.log (D : ℝ)) := by
        have hKr : (r : ℝ) * ((K + 1 : ℕ) : ℝ) ≤
            (D : ℝ) * ((c + 2) * Real.log (D : ℝ)) :=
          mul_le_mul hrD' hKle hKpos (Nat.cast_nonneg D)
        calc (r : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ))
            = Dcoef * ((r : ℝ) * ((K + 1 : ℕ) : ℝ)) := by ring
          _ ≤ Dcoef * ((D : ℝ) * ((c + 2) * Real.log (D : ℝ))) :=
              mul_le_mul_of_nonneg_left hKr hD0
          _ = Dcoef * (c + 2) * ((D : ℝ) * Real.log (D : ℝ)) := by ring
      have hsum := add_le_add (add_le_add h1 h3) h2
      dsimp only [Kc]
      calc 1 + (r : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ)) + Ecoef
          ≤ 1 * ((D : ℝ) * Real.log (D : ℝ)) +
              Dcoef * (c + 2) * ((D : ℝ) * Real.log (D : ℝ)) +
              Ecoef * ((D : ℝ) * Real.log (D : ℝ)) := hsum
        _ = (1 + Ecoef + Dcoef * (c + 2)) * ((D : ℝ) * Real.log (D : ℝ)) := by ring
    have hreal_le : 1 + (r : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ)) + Ecoef ≤
        Kc * ((D : ℝ) * Real.log (D : ℝ)) := hnum_le
    calc piKWeightedSecondMoment ρ hρpos ν K r
        ≤ (1 : ℝ≥0∞) + ((r : ℕ) : ℝ≥0∞) *
            (ENNReal.ofReal Dcoef * ((K + 1 : ℕ) : ℝ≥0∞)) + ENNReal.ofReal Ecoef := hmon
      _ = ENNReal.ofReal (1 + (r : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ)) + Ecoef) := hRHS_eq
      _ ≤ ENNReal.ofReal (Kc * ((D : ℝ) * Real.log (D : ℝ))) :=
          ENNReal.ofReal_le_ofReal hreal_le
  -- generation-wise integrated bound for each r < D
  have hgen : ∀ r ∈ Finset.range D,
      ∫⁻ Z, ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν K y)
        ≤ ENNReal.ofReal (Kc * ((D : ℝ) * Real.log (D : ℝ)) / cY) := by
    intro r hr
    have hrD : r ≤ D := Nat.le_of_lt (Finset.mem_range.mp hr)
    have hgen_full := lintegral_length_sq_bpTrajectoryTrunc_le_of_piK (ρ := ρ) hρ1
      (ν := ν) (K := K) (y := y) (Y₀ := Y₀) (r := r) hyK hyY
      (B := Kc * ((D : ℝ) * Real.log (D : ℝ))) (hWbound r hrD)
    have hpos_le : ∀ Z : ℕ → List ℕ,
        ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞) ^ 2 ≤
          ((Z r).length : ℝ≥0∞) ^ 2 := by
      intro Z
      have hlen : (((Z r).filter fun y => 1 ≤ y).length : ℕ) ≤ (Z r).length :=
        List.length_filter_le _ _
      have hcast : ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞) ≤
          ((Z r).length : ℝ≥0∞) := by exact_mod_cast hlen
      exact pow_le_pow_left' hcast 2
    exact (lintegral_mono hpos_le).trans (by simpa [cY] using hgen_full)
  -- pointwise Cauchy–Schwarz for the positive volume
  have hpoint : ∀ Z : ℕ → List ℕ,
      (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 ≤
        (D : ℝ≥0∞) * ∑ r ∈ Finset.range D,
          ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞) ^ 2 := by
    intro Z
    have hreal : ((((bpPosVolume D Z : ℕ) : ℝ)) ^ 2) ≤
        (D : ℝ) * ∑ r ∈ Finset.range D,
          ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ) ^ 2 := by
      have hsum_eq : (((bpPosVolume D Z : ℕ) : ℝ)) =
          ∑ r ∈ Finset.range D,
            ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ) := by
        simp [bpPosVolume, Nat.cast_sum]
      rw [hsum_eq]
      have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.range D)
        (f := fun r : ℕ => ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ))
      simpa using hsq
    calc (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        = ENNReal.ofReal ((((bpPosVolume D Z : ℕ) : ℝ)) ^ 2) := by
            rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal
            ((D : ℝ) * ∑ r ∈ Finset.range D,
              ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ) ^ 2) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = (D : ℝ≥0∞) * ∑ r ∈ Finset.range D,
            ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞) ^ 2 := by
          have hsum_of : ENNReal.ofReal
                (∑ r ∈ Finset.range D,
                  ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ) ^ 2) =
              ∑ r ∈ Finset.range D,
                ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞) ^ 2 := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => sq_nonneg _)]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          have hDcast : (D : ℝ≥0∞) = ENNReal.ofReal (D : ℝ) := by simp
          rw [hDcast, ← hsum_of, ← ENNReal.ofReal_mul (Nat.cast_nonneg D)]
  have hmeasL2 : ∀ r ∈ Finset.range D,
      Measurable fun Z : ℕ → List ℕ =>
        ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞) ^ 2 := by
    intro r _
    let f : List ℕ → ℝ≥0∞ := fun L => (((L.filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞)
    have hf : Measurable f := Measurable.of_discrete
    have hcomp : Measurable fun Z : ℕ → List ℕ => f (Z r) :=
      hf.comp (measurable_pi_apply r)
    exact hcomp.pow_const 2
  have hint_vol : ∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
      ∂(bpTrajectoryTrunc ρ hρpos ν K y) ≤
      ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
    let μ := bpTrajectoryTrunc ρ hρpos ν K y
    have hmono := lintegral_mono (μ := μ) (fun Z => hpoint Z)
    have hsum_int : ∫⁻ Z, (∑ r ∈ Finset.range D,
          ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞) ^ 2) ∂μ =
        ∑ r ∈ Finset.range D, ∫⁻ Z,
          ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞) ^ 2 ∂μ :=
      lintegral_finsetSum (Finset.range D) hmeasL2
    have hsum_meas : Measurable fun Z : ℕ → List ℕ =>
        ∑ r ∈ Finset.range D,
          ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞) ^ 2 :=
      Finset.measurable_sum _ hmeasL2
    calc ∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 ∂μ
        ≤ ∫⁻ Z, (D : ℝ≥0∞) * (∑ r ∈ Finset.range D,
            ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞) ^ 2) ∂μ := hmono
      _ = (D : ℝ≥0∞) * ∫⁻ Z, (∑ r ∈ Finset.range D,
            ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞) ^ 2) ∂μ :=
          lintegral_const_mul _ hsum_meas
      _ = (D : ℝ≥0∞) * ∑ r ∈ Finset.range D, ∫⁻ Z,
            ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞) ^ 2 ∂μ := by
          rw [hsum_int]
      _ ≤ (D : ℝ≥0∞) * ∑ _r ∈ Finset.range D,
            ENNReal.ofReal (Kc * ((D : ℝ) * Real.log (D : ℝ)) / cY) := by
          refine mul_le_mul' le_rfl (Finset.sum_le_sum ?_)
          intro r hr
          simpa [μ, K] using hgen r hr
      _ = ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hcastD : (D : ℝ≥0∞) = ENNReal.ofReal (D : ℝ) := by simp
          have hDnn : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
          have hBnn : 0 ≤ Kc * ((D : ℝ) * Real.log (D : ℝ)) / cY :=
            div_nonneg (mul_nonneg hKc_nonneg (mul_nonneg hDnn hlogD0)) hcYpos.le
          calc (D : ℝ≥0∞) * ((D : ℝ≥0∞) *
                ENNReal.ofReal (Kc * ((D : ℝ) * Real.log (D : ℝ)) / cY))
              = (ENNReal.ofReal (D : ℝ) * ENNReal.ofReal (D : ℝ)) *
                  ENNReal.ofReal (Kc * ((D : ℝ) * Real.log (D : ℝ)) / cY) := by
                  rw [hcastD]
                  exact (mul_assoc _ _ _).symm
            _ = ENNReal.ofReal ((D : ℝ) * (D : ℝ)) *
                  ENNReal.ofReal (Kc * ((D : ℝ) * Real.log (D : ℝ)) / cY) := by
                  rw [← ENNReal.ofReal_mul hDnn]
            _ = ENNReal.ofReal (((D : ℝ) * (D : ℝ)) *
                  (Kc * ((D : ℝ) * Real.log (D : ℝ)) / cY)) := by
                  rw [← ENNReal.ofReal_mul (mul_nonneg hDnn hDnn)]
            _ = ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
                  congr 1
                  dsimp only [Cvol]
                  field_simp [hcYpos.ne']
  have hInt_real_eq : ∫ Z, (((bpPosVolume D Z : ℕ) : ℝ)) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν K y) =
      (∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν K y)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun Z : ℕ → List ℕ => sq_nonneg (((bpPosVolume D Z : ℕ) : ℝ)))
      (measurable_bpPosVolumeSqReal D).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun Z => ?_
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine ⟨by simpa [K] using hint_vol, ?_⟩
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hint_vol
  rw [ENNReal.toReal_ofReal (by
    have hDnn : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
    have hD3 : 0 ≤ (D : ℝ) ^ 3 := pow_nonneg hDnn 3
    have hCvol_nn : 0 ≤ Cvol := hCvolpos.le
    positivity)] at hto
  rw [hInt_real_eq]
  simpa [K] using hto


/-- Positive-type volume counted only over the second half of the generations `[D/2, D)`. -/
@[expose] noncomputable def bpPosHalfVolume (D : ℕ) (Z : ℕ → List ℕ) : ℕ :=
  ∑ d ∈ Finset.Ico (D / 2) D, ((Z d).filter fun y => 1 ≤ y).length

lemma bpPosHalfVolume_le_bpPosVolume (D : ℕ) (Z : ℕ → List ℕ) :
    bpPosHalfVolume D Z ≤ bpPosVolume D Z := by
  unfold bpPosHalfVolume bpPosVolume
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro d hd
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hd).2
  · intro d _ _
    exact Nat.zero_le _

/-- Truncated expectation matrix entries are monotone in the truncation cutoff. -/
lemma urnMatrixTrunc_mono_level (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (i k : ℕ) :
    urnMatrixTrunc ρ hρ ν K₁ i k ≤ urnMatrixTrunc ρ hρ ν K₂ i k := by
  unfold urnMatrixTrunc
  by_cases h1 : i ≤ K₁ ∧ k ≤ K₁
  · rw [ite_eq_left h1,
      ite_eq_left ⟨le_trans h1.1 hK, le_trans h1.2 hK⟩]
  · rw [ite_eq_right h1]
    exact zero_le

/-- Iterated truncated matrices are monotone in the truncation cutoff. -/
lemma urnMatrixPowTrunc_mono_level (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    ∀ (d i k : ℕ), urnMatrixPowTrunc ρ hρ ν K₁ d i k ≤
      urnMatrixPowTrunc ρ hρ ν K₂ d i k := by
  intro d
  induction d with
  | zero =>
      intro i k
      simp
  | succ d ih =>
      intro i k
      rw [urnMatrixPowTrunc_succ, urnMatrixPowTrunc_succ]
      refine tsum_le_tsum fun j => ?_
      exact mul_le_mul' (ih i j) (urnMatrixTrunc_mono_level ρ hρ ν hK j k)

/-- Truncated positive-type row masses are monotone in the truncation cutoff. -/
lemma bpPosRowMass_mono_level (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (r i : ℕ) :
    bpPosRowMass ρ hρ ν K₁ r i ≤ bpPosRowMass ρ hρ ν K₂ r i := by
  unfold bpPosRowMass
  exact tsum_le_tsum fun k =>
    urnMatrixPowTrunc_mono_level ρ hρ ν hK r i (k + 1)

/-- Finiteness of truncated positive-type row masses at criticality. -/
lemma bpPosRowMass_ne_top {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (K r i : ℕ) :
    bpPosRowMass ρ hρ ν K r i ≠ ⊤ :=
  ne_top_of_le_ne_top
    (bpPosRowMassFull_ne_top hρ hν_summ hν_pos hcrit r i)
    (bpPosRowMass_le_full hρ ν K r i)

/-- First-moment identity for `bpPosHalfVolume` in the truncated process. -/
lemma lintegral_bpPosHalfVolume_eq_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K i D : ℕ) :
    ∫⁻ Z, ((bpPosHalfVolume D Z : ℕ) : ℝ≥0∞)
        ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      ∑ r ∈ Finset.Ico (D / 2) D, bpPosRowMass ρ hρ ν K r i := by
  have hcongr : ∫⁻ Z, ((bpPosHalfVolume D Z : ℕ) : ℝ≥0∞)
        ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      ∫⁻ Z, (∑ r ∈ Finset.Ico (D / 2) D,
        (((Z r).filter fun y => 1 ≤ y).length : ℝ≥0∞))
        ∂(bpTrajectoryTrunc ρ hρ ν K i) := by
    refine lintegral_congr fun Z => ?_
    simp [bpPosHalfVolume, Nat.cast_sum]
  rw [hcongr, lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun r _ => ?_
    exact lintegral_pos_length_gen ρ hρ ν K i r
  · intro r _
    have hm : Measurable fun Z : ℕ → List ℕ =>
        (((Z r).filter fun y => 1 ≤ y).length : ℝ≥0∞) :=
      (Measurable.of_discrete (f := fun L : List ℕ =>
        (((L.filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞))).comp (measurable_pi_apply r)
    exact hm

/-- Real first-moment identity for `bpPosHalfVolume` in the truncated process. -/
lemma integral_bpPosHalfVolume_eq_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K i D : ℕ) (hfin : ∀ r : ℕ, bpPosRowMass ρ hρ ν K r i ≠ ⊤) :
    ∫ Z, ((bpPosHalfVolume D Z : ℕ) : ℝ) ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      ∑ r ∈ Finset.Ico (D / 2) D, (bpPosRowMass ρ hρ ν K r i).toReal := by
  have hnn : ∀ Z : ℕ → List ℕ, 0 ≤ ((bpPosHalfVolume D Z : ℕ) : ℝ) :=
    fun Z => Nat.cast_nonneg _
  have hmeas : AEStronglyMeasurable (fun Z : ℕ → List ℕ => ((bpPosHalfVolume D Z : ℕ) : ℝ))
      (bpTrajectoryTrunc ρ hρ ν K i) := by
    have hEq : (fun Z : ℕ → List ℕ => ((bpPosHalfVolume D Z : ℕ) : ℝ)) =
        fun Z => ∑ r ∈ Finset.Ico (D / 2) D,
          ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ) := by
      funext Z
      simp [bpPosHalfVolume, Nat.cast_sum]
    have hsum_meas : Measurable fun Z : ℕ → List ℕ =>
        ∑ r ∈ Finset.Ico (D / 2) D,
          ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ) := by
      refine Finset.measurable_sum _ fun r _ => ?_
      let f : List ℕ → ℝ := fun L => (((L.filter fun y => 1 ≤ y).length : ℕ) : ℝ)
      have hf : Measurable f := Measurable.of_discrete
      exact hf.comp (measurable_pi_apply r)
    rw [hEq]
    exact hsum_meas.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas]
  have hof : (fun Z : ℕ → List ℕ => ENNReal.ofReal ((bpPosHalfVolume D Z : ℕ) : ℝ)) =
      fun Z : ℕ → List ℕ => ((bpPosHalfVolume D Z : ℕ) : ℝ≥0∞) := by
    funext Z
    exact ENNReal.ofReal_natCast (bpPosHalfVolume D Z)
  rw [hof, lintegral_bpPosHalfVolume_eq_sum]
  exact ENNReal.toReal_sum (fun r _ => hfin r)

/-- **Uniform first-moment lower bound for the truncated second-half positive volume.**
For fixed `Y₀` and every `1 ≤ y ≤ Y₀`, the expected positive-type volume over generations
`[D/2, D)` under the truncated law at `K = ⌈c log D⌉` is at least `c' D` eventually. -/
theorem eventually_bpPosHalfVolume_first_moment_ge_uniform {ρ t C c : ℝ}
    (hρ : 0 < ρ) (ν : PMF ℕ) (ht : 1 ≤ t) (htρ : t < ρ)
    (hC0 : 0 ≤ C) (hc : 0 < c) (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (Y₀ : ℕ) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ D : ℕ in atTop, ∀ y : ℕ, 1 ≤ y → y ≤ Y₀ →
      c' * (D : ℝ) ≤
        ∫ Z, ((bpPosHalfVolume D Z : ℕ) : ℝ)
          ∂(bpTrajectoryTrunc ρ hρ ν (⌈c * Real.log D⌉₊) y) := by
  obtain ⟨c1, hc1pos, hA⟩ := eventually_type_one_bpRowMass_ge (ρ := ρ) (t := t)
    (C := C) (c := c) hρ ν ht htρ hC0 hc hclog hC hfin hν_summ hρν hm_pos hcrit
  have hKev : ∀ᶠ d : ℕ in atTop, max Y₀ 1 ≤ ⌈c * Real.log d⌉₊ :=
    (tendsto_ceil_const_mul_log_atTop hc).eventually (eventually_ge_atTop (max Y₀ 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hA
  obtain ⟨NK, hNK⟩ := Filter.eventually_atTop.mp hKev
  let L : ℕ := max N NK
  refine ⟨c1 / (2 * (2 + ρ)), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 * L + 2, fun D hD => ?_⟩
  intro y hy1 hyY
  set K : ℕ := ⌈c * Real.log D⌉₊ with hKdef
  have hK_Y : Y₀ ≤ K := by
    have hc1' : max Y₀ 1 ≤ K := by
      rw [hKdef]
      exact hNK D (by omega)
    exact le_trans (le_max_left _ _) hc1'
  have hK_1 : 1 ≤ K := by
    have hc1' : max Y₀ 1 ≤ K := by
      rw [hKdef]
      exact hNK D (by omega)
    exact le_trans (le_max_right _ _) hc1'
  have hyK : y ≤ K := le_trans hyY hK_Y
  have hrow_term : ∀ r ∈ Finset.Ico (D / 2) D,
      c1 / (2 + ρ) ≤ (bpPosRowMass ρ hρ ν K r y).toReal := by
    intro r hr
    obtain ⟨hrlo, hrhi⟩ := Finset.mem_Ico.mp hr
    have hr1 : 1 ≤ r := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hdN : N ≤ d := by
      have : L ≤ d := by omega
      exact le_trans (le_max_left _ _) this
    have hdNK : NK ≤ d := by
      have : L ≤ d := by omega
      exact le_trans (le_max_right _ _) this
    have hKmax : max Y₀ 1 ≤ ⌈c * Real.log d⌉₊ := hNK d hdNK
    have hKd_Y : y ≤ ⌈c * Real.log d⌉₊ := le_trans hyY (le_trans (le_max_left _ _) hKmax)
    have hKd_1 : 1 ≤ ⌈c * Real.log d⌉₊ := le_trans (le_max_right _ _) hKmax
    have hrow := hN d hdN
    have hpos_le := bpRowMass_le_posRowMass (ρ := ρ) hρ hν_summ hρν hKd_1 (d + 1)
    have htype_le := bpPosRowMass_mono_type hρ hν_summ hρν hm_pos le_rfl hy1 hKd_Y (d + 1)
    have hdpos_nat : 0 < d := by
      by_contra h
      have hd0 : d = 0 := by omega
      rw [hd0] at hKmax
      simp at hKmax
    have hd_le_D : d ≤ D := by omega
    have hlog_le : Real.log (d : ℝ) ≤ Real.log (D : ℝ) := by
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos_nat
      have hle : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hd_le_D
      exact Real.log_le_log hdpos hle
    have hKdK : ⌈c * Real.log d⌉₊ ≤ K := by
      rw [hKdef]
      exact Nat.ceil_mono (mul_le_mul_of_nonneg_left hlog_le hc.le)
    have hlevel := bpPosRowMass_mono_level ρ hρ ν hKdK (d + 1) y
    have hcomb : ENNReal.ofReal c1 ≤ ENNReal.ofReal (2 + ρ) *
        bpPosRowMass ρ hρ ν K (d + 1) y := by
      calc ENNReal.ofReal c1
          ≤ bpRowMass ρ hρ ν ⌈c * Real.log d⌉₊ (d + 1) 1 := hrow
        _ ≤ ENNReal.ofReal (2 + ρ) *
              bpPosRowMass ρ hρ ν ⌈c * Real.log d⌉₊ (d + 1) 1 := hpos_le
        _ ≤ ENNReal.ofReal (2 + ρ) *
              bpPosRowMass ρ hρ ν ⌈c * Real.log d⌉₊ (d + 1) y :=
            mul_le_mul' le_rfl htype_le
        _ ≤ ENNReal.ofReal (2 + ρ) * bpPosRowMass ρ hρ ν K (d + 1) y :=
            mul_le_mul' le_rfl hlevel
    have hne := bpPosRowMass_ne_top hρ hν_summ hm_pos hcrit K (d + 1) y
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) hcomb
    rw [ENNReal.toReal_ofReal hc1pos.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 + ρ)] at hto
    rw [div_le_iff₀ (by positivity : 0 < 2 + ρ)]
    linarith
  rw [integral_bpPosHalfVolume_eq_sum ρ hρ ν K y D
    (fun r => bpPosRowMass_ne_top hρ hν_summ hm_pos hcrit K r y)]
  have hsum_ge : ((Finset.Ico (D / 2) D).card : ℝ) * (c1 / (2 + ρ)) ≤
      ∑ r ∈ Finset.Ico (D / 2) D, (bpPosRowMass ρ hρ ν K r y).toReal := by
    calc ((Finset.Ico (D / 2) D).card : ℝ) * (c1 / (2 + ρ))
        = ∑ _r ∈ Finset.Ico (D / 2) D, (c1 / (2 + ρ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.Ico (D / 2) D, (bpPosRowMass ρ hρ ν K r y).toReal :=
          Finset.sum_le_sum hrow_term
  have hcard : (D : ℝ) / 2 ≤ ((Finset.Ico (D / 2) D).card : ℝ) := by
    rw [Nat.card_Ico]
    have hnat : D ≤ 2 * (D - D / 2) := by omega
    have hreal : (D : ℝ) ≤ 2 * ((D - D / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  calc (c1 / (2 * (2 + ρ))) * (D : ℝ)
      = (c1 / (2 + ρ)) * ((D : ℝ) / 2) := by
          field_simp [show (2 + ρ) ≠ 0 by positivity]
    _ ≤ (c1 / (2 + ρ)) * ((Finset.Ico (D / 2) D).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = ((Finset.Ico (D / 2) D).card : ℝ) * (c1 / (2 + ρ)) := by ring
    _ ≤ ∑ r ∈ Finset.Ico (D / 2) D, (bpPosRowMass ρ hρ ν K r y).toReal := hsum_ge


/-- A Markov chain whose transition from `empty` is deterministic `pure empty` stays at
`empty` forever almost surely. -/
lemma trajFrom_ae_stays_of_pure {S : Type*} [Countable S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (step : S → PMF S) (s₀ empty : S)
    (hempty : step empty = PMF.pure empty) :
    ∀ᵐ x ∂(trajFrom step s₀), ∀ n : ℕ, x n = empty → x (n + 1) = empty := by
  classical
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  let E : Set (ℕ → S) :=
    ((fun x : ℕ → S => x n) ⁻¹' {empty}) ∩
      ((fun x : ℕ → S => x (n + 1)) ⁻¹' {empty})ᶜ
  have hE : {x : ℕ → S | ¬ (x n = empty → x (n + 1) = empty)} = E := by
    ext x
    simp [E, not_imp]
  rw [hE]
  let A : Set (Π _ : Finset.Iic n, S) :=
    (fun p => p ⟨n, Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' {empty}
  let B : Set (ℕ → S) := ((fun y : ℕ → S => y 1) ⁻¹' {empty})ᶜ
  let h : (Π _ : Finset.Iic n, S) → ℝ≥0∞ := A.indicator (fun _ => 1)
  let g : (ℕ → S) → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hA : MeasurableSet A :=
    (measurable_pi_apply (X := fun _ : Finset.Iic n => S)
      ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurableSet_singleton empty)
  have hB : MeasurableSet B := by
    have : MeasurableSet ((fun y : ℕ → S => y 1) ⁻¹' {empty}) :=
      (measurable_pi_apply (X := fun _ : ℕ => S) 1) (measurableSet_singleton empty)
    exact this.compl
  have hh : Measurable h := measurable_const.indicator hA
  have hg : Measurable g := measurable_const.indicator hB
  have hdet := lintegral_trajFrom_shift_det step n s₀ hh hg
  have hEm : MeasurableSet E := by
    have h1 : MeasurableSet ((fun x : ℕ → S => x n) ⁻¹' {empty}) :=
      (measurable_pi_apply (X := fun _ : ℕ => S) n) (measurableSet_singleton empty)
    have h2 : MeasurableSet ((fun x : ℕ → S => x (n + 1)) ⁻¹' {empty}) :=
      (measurable_pi_apply (X := fun _ : ℕ => S) (n + 1)) (measurableSet_singleton empty)
    exact h1.inter h2.compl
  have hleft : ∫⁻ x, h (Preorder.frestrictLe n x) * g (mcDrop n x)
      ∂(trajFrom step s₀) = (trajFrom step s₀) E := by
    have hind : (fun x : ℕ → S => h (Preorder.frestrictLe n x) * g (mcDrop n x)) =
        E.indicator (fun _ => 1) := by
      funext x
      have hhval : h (Preorder.frestrictLe n x) =
          (if x n = empty then (1 : ℝ≥0∞) else 0) := by
        simp [h, A, Set.indicator, Preorder.frestrictLe]
      have hgval : g (mcDrop n x) =
          (if x (n + 1) ≠ empty then (1 : ℝ≥0∞) else 0) := by
        have harg : (mcDrop n x) 1 = x (n + 1) := by
          simp [mcDrop, Nat.add_comm]
        simp [g, B, Set.indicator, harg]
      rw [hhval, hgval]
      by_cases hx1 : x n = empty <;> by_cases hx2 : x (n + 1) = empty
      · simp [E, Set.indicator, hx1, hx2]
      · simp [E, Set.indicator, hx1, hx2]
      · simp [E, Set.indicator, hx1, hx2]
      · simp [E, Set.indicator, hx1, hx2]
    rw [hind]
    exact lintegral_indicator_one (μ := trajFrom step s₀) hEm
  have hzero_at : ∫⁻ y, g y ∂(trajFrom step empty) = 0 := by
    rw [lintegral_trajFrom step empty hg, hempty]
    rw [tsum_eq_single empty]
    · have hcongr : ∀ᵐ y ∂(trajFrom step empty), g (mcCons empty y) = 0 := by
        filter_upwards [trajFrom_ae_zero step empty] with y hy
        have h1 : (mcCons empty y) 1 = empty := hy
        simp [g, B, h1]
      rw [lintegral_congr_ae hcongr, lintegral_zero]
      simp [PMF.pure_apply]
    · intro s' hs'
      simp [PMF.pure_apply, hs']
  have hright : ∫⁻ x, h (Preorder.frestrictLe n x) *
      (∫⁻ y, g y ∂(trajFrom step (x n))) ∂(trajFrom step s₀) = 0 := by
    have hzero : ∀ x : ℕ → S, x n = empty →
        ∫⁻ y, g y ∂(trajFrom step (x n)) = 0 := by
      intro x hx
      rw [hx]
      exact hzero_at
    have hpoint_zero : (fun x : ℕ → S => h (Preorder.frestrictLe n x) *
        (∫⁻ y, g y ∂(trajFrom step (x n)))) = fun _ => 0 := by
      funext x
      by_cases hx : x n = empty
      · have hhval : h (Preorder.frestrictLe n x) =
            (if x n = empty then (1 : ℝ≥0∞) else 0) := by
          simp [h, A, Set.indicator, Preorder.frestrictLe]
        have hh1 : (if x n = empty then (1 : ℝ≥0∞) else 0) = 1 := by simp [hx]
        rw [hhval, hh1, one_mul]
        simpa [hx] using hzero x hx
      · have hhval : h (Preorder.frestrictLe n x) =
            (if x n = empty then (1 : ℝ≥0∞) else 0) := by
          simp [h, A, Set.indicator, Preorder.frestrictLe]
        have hh0 : (if x n = empty then (1 : ℝ≥0∞) else 0) = 0 := by simp [hx]
        rw [hhval, hh0, zero_mul]
    rw [hpoint_zero, lintegral_zero]
  rw [hdet] at hleft
  rw [hright] at hleft
  exact hleft.symm

/-- Under the truncated branching trajectory, once the population is empty it stays empty
almost surely. -/
lemma bpTrajectoryTrunc_ae_empty_stays (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K i : ℕ) :
    ∀ᵐ Z ∂(bpTrajectoryTrunc ρ hρ ν K i), ∀ d : ℕ, Z d = [] → Z (d + 1) = [] :=
  trajFrom_ae_stays_of_pure (bpStepPMFTrunc ρ hρ ν K) [i] []
    (show bpStepPMFTrunc ρ hρ ν K [] = PMF.pure [] from rfl)

/-- Under the full branching trajectory, once the population is empty it stays empty
almost surely. -/
lemma bpTrajectory_ae_empty_stays (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i : ℕ) :
    ∀ᵐ Z ∂(bpTrajectory ρ hρ ν i), ∀ d : ℕ, Z d = [] → Z (d + 1) = [] :=
  trajFrom_ae_stays_of_pure (bpStepPMF ρ hρ ν) [i] []
    (show bpStepPMF ρ hρ ν [] = PMF.pure [] from rfl)


lemma measurable_bpPosHalfVolumeReal (D : ℕ) :
    Measurable fun Z : ℕ → List ℕ => ((bpPosHalfVolume D Z : ℕ) : ℝ) := by
  have hEq : (fun Z : ℕ → List ℕ => ((bpPosHalfVolume D Z : ℕ) : ℝ)) =
      fun Z => ∑ r ∈ Finset.Ico (D / 2) D,
        ((((Z r).filter fun y => 1 ≤ y).length : ℕ) : ℝ) := by
    funext Z
    simp [bpPosHalfVolume, Nat.cast_sum]
  rw [hEq]
  refine Finset.measurable_sum _ fun r _ => ?_
  let f : List ℕ → ℝ := fun L => (((L.filter fun y => 1 ≤ y).length : ℕ) : ℝ)
  have hf : Measurable f := Measurable.of_discrete
  exact hf.comp (measurable_pi_apply r)

lemma measurable_bpPosHalfVolumeSqReal (D : ℕ) :
    Measurable fun Z : ℕ → List ℕ => ((bpPosHalfVolume D Z : ℕ) : ℝ) ^ 2 :=
  (measurable_bpPosHalfVolumeReal D).pow_const 2

/-- Truncated survival event as a real measure. -/
lemma measureReal_bpTrajectoryTrunc_ne_empty_eq_survTruncE
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K d i : ℕ) :
    (bpTrajectoryTrunc ρ hρ ν K i).real {Z : ℕ → List ℕ | Z d ≠ []} =
      (survTruncE ρ hρ ν K d [i]).toReal := by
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

/-- Almost-sure vanishing of the second-half positive volume when generation `D/2` is empty. -/
lemma ae_bpPosHalfVolume_eq_zero_of_half_empty
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K i D : ℕ) :
    ∀ᵐ Z ∂(bpTrajectoryTrunc ρ hρ ν K i),
      Z (D / 2) = [] → bpPosHalfVolume D Z = 0 := by
  filter_upwards [bpTrajectoryTrunc_ae_empty_stays ρ hρ ν K i] with Z hZ hzero
  unfold bpPosHalfVolume
  refine Finset.sum_eq_zero fun r hr => ?_
  obtain ⟨hrlo, _⟩ := Finset.mem_Ico.mp hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrlo
  have hgen : ∀ k : ℕ, Z (D / 2 + k) = [] := by
    intro k
    induction k with
    | zero => simpa using hzero
    | succ k ih =>
        have hstep := hZ (D / 2 + k) ih
        simpa [Nat.add_assoc] using hstep
  simp [hgen k]

/-- The lower-tail event `bpPosHalfVolume D > 0` implies survival to time `D/2`. -/
lemma measureReal_bpPosHalfVolume_pos_le_survTruncE
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K i D : ℕ) :
    (bpTrajectoryTrunc ρ hρ ν K i).real
        {Z : ℕ → List ℕ | 0 < ((bpPosHalfVolume D Z : ℕ) : ℝ)} ≤
      (survTruncE ρ hρ ν K (D / 2) [i]).toReal := by
  let μ := bpTrajectoryTrunc ρ hρ ν K i
  have hae := ae_bpPosHalfVolume_eq_zero_of_half_empty ρ hρ ν K i D
  have hle_ae : {Z : ℕ → List ℕ | 0 < ((bpPosHalfVolume D Z : ℕ) : ℝ)} ≤ᵐ[μ]
      {Z : ℕ → List ℕ | Z (D / 2) ≠ []} := by
    filter_upwards [hae] with Z hZ hmem
    intro hzero
    have h0 : bpPosHalfVolume D Z = 0 := hZ hzero
    simp [h0] at hmem
  have hlt : μ.real {Z : ℕ → List ℕ | 0 < ((bpPosHalfVolume D Z : ℕ) : ℝ)} ≤
      μ.real {Z : ℕ → List ℕ | Z (D / 2) ≠ []} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle_ae)
  rw [measureReal_bpTrajectoryTrunc_ne_empty_eq_survTruncE ρ hρ ν K (D / 2) i] at hlt
  simpa [μ] using hlt


/-- **Truncated positive-volume window lower bound, uniform over bounded starting types.**
For every fixed `Y₀`, there exist constants `Lcoef, Ucoef, c₄ > 0` such that eventually,
for every `1 ≤ y ≤ Y₀`, the truncated positive-type volume over generations `[D/2, D)`
lies in `[Lcoef D²/log D, Ucoef D² log D]` with probability at least `c₄/(D log D)`. -/
theorem eventually_bpPosHalfVolume_window_ge_uniform {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht_lt : t < 1 + m)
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
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (ht_gt1 : 1 < t)
    (hαt : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t)
    (Y₀ : ℕ) :
    ∃ Lcoef Ucoef c₄ : ℝ, 0 < Lcoef ∧ 0 < Ucoef ∧ 0 < c₄ ∧
      ∀ᶠ D : ℕ in atTop, ∀ y : ℕ, 1 ≤ y → y ≤ Y₀ →
        c₄ / ((D : ℝ) * Real.log (D : ℝ)) ≤
          (bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) y).real
            {Z : ℕ → List ℕ |
              Lcoef * ((D : ℝ) ^ 2 / Real.log (D : ℝ)) ≤
                  ((bpPosHalfVolume D Z : ℕ) : ℝ) ∧
                ((bpPosHalfVolume D Z : ℕ) : ℝ) ≤
                  Ucoef * ((D : ℝ) ^ 2 * Real.log (D : ℝ))} := by
  have hρ1 : 1 < ρ := by rw [hρ]; linarith
  have htρ : t < ρ := by nlinarith [ht_gt1, ht2]
  obtain ⟨cA, hcApos, hA⟩ := eventually_bpPosHalfVolume_first_moment_ge_uniform
    (ρ := ρ) (t := t) (C := C) (c := c) hρpos ν ht htρ hC0 hc hclog hC hfin
    hν_summ hρν hm_pos hcrit Y₀
  obtain ⟨Cvol, hCvolpos, hB⟩ := eventually_bpPosVolume_sq_le_uniform_type (ρ := ρ) (t := t)
    (C := C) (c := c) ν hm hρ hρpos ht_lt ht ht2 hκ hk1 hmean hsecond hmean_top
    hsecond_top hconst ha hC0 hc hC hν_summ hρν hm_pos hcrit Y₀
  obtain ⟨Csurv, hCsurvpos, hSurv⟩ := survReal_le_pow_mul_log_div (ρ := ρ) hρpos
    hν_summ hm_pos hcrit ht_gt1 ht2 hαt
  let C3 : ℝ := 4 * Csurv * t ^ Y₀
  let Lcoef : ℝ := cA / (4 * C3)
  let Ucoef : ℝ := 4 * Cvol / cA
  let c₄ : ℝ := cA / (2 * Ucoef)
  have hC3pos : 0 < C3 := by
    dsimp only [C3]
    have htpos : 0 < t := lt_trans zero_lt_one ht_gt1
    positivity
  have hLpos : 0 < Lcoef := by
    dsimp only [Lcoef]
    positivity
  have hUpos : 0 < Ucoef := by
    dsimp only [Ucoef]
    positivity
  have hc4pos : 0 < c₄ := by
    dsimp only [c₄]
    positivity
  refine ⟨Lcoef, Ucoef, c₄, hLpos, hUpos, hc4pos, ?_⟩
  have hlog_ge : ∀ᶠ D : ℕ in atTop,
      max 1 (Lcoef / Ucoef) ≤ Real.log (D : ℝ) :=
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop (max 1 (Lcoef / Ucoef)))
  filter_upwards [hA, hB, hlog_ge, eventually_ge_atTop (4 : ℕ)] with D hAD hBD hlogD hD4
  intro y hy1 hyY
  set K : ℕ := ⌈c * Real.log D⌉₊ with hKdef
  let μ := bpTrajectoryTrunc ρ hρpos ν K y
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hlog_pos : 0 < Real.log (D : ℝ) := lt_of_lt_of_le zero_lt_one
    (le_trans (le_max_left _ _) hlogD)
  have hlog1 : 1 ≤ Real.log (D : ℝ) := le_trans (le_max_left _ _) hlogD
  have hD1 : 1 ≤ D := by omega
  -- first moment lower bound
  have hmean_ge : cA * (D : ℝ) ≤
      ∫ Z, ((bpPosHalfVolume D Z : ℕ) : ℝ) ∂μ := by
    simpa [μ, K] using hAD y hy1 hyY
  -- second moment upper bound for the full positive volume, hence for the half volume
  have hvol_sq := hBD y hy1 hyY
  have hL2_half : ∫⁻ Z, (((bpPosHalfVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 ∂μ ≤
      ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
    have hpt : ∀ Z : ℕ → List ℕ,
        (((bpPosHalfVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 ≤
          (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 := by
      intro Z
      have hle : (((bpPosHalfVolume D Z : ℕ)) : ℝ≥0∞) ≤
          (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) := by
        exact_mod_cast bpPosHalfVolume_le_bpPosVolume D Z
      exact pow_le_pow_left' hle 2
    exact (lintegral_mono hpt).trans (by simpa [μ, K] using hvol_sq.1)
  have hInt_half : ∫ Z, (((bpPosHalfVolume D Z : ℕ) : ℝ)) ^ 2 ∂μ ≤
      Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ)) := by
    have heq : ∫ Z, (((bpPosHalfVolume D Z : ℕ) : ℝ)) ^ 2 ∂μ =
        (∫⁻ Z, (((bpPosHalfVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 ∂μ).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun Z : ℕ → List ℕ => sq_nonneg (((bpPosHalfVolume D Z : ℕ) : ℝ)))
        (measurable_bpPosHalfVolumeSqReal D).aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun Z => ?_
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [heq]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL2_half
    rw [ENNReal.toReal_ofReal (by
      have hDnn : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
      have hD3 : 0 ≤ (D : ℝ) ^ 3 := pow_nonneg hDnn 3
      positivity)] at hto
    exact hto
  -- integrability
  have hInt2_int : Integrable (fun Z : ℕ → List ℕ =>
      (((bpPosHalfVolume D Z : ℕ) : ℝ)) ^ 2) μ := by
    refine ⟨(measurable_bpPosHalfVolumeSqReal D).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z : ℕ → List ℕ =>
      sq_nonneg (((bpPosHalfVolume D Z : ℕ) : ℝ)))]
    have hcongr : (fun Z : ℕ → List ℕ =>
          ENNReal.ofReal ((((bpPosHalfVolume D Z : ℕ) : ℝ)) ^ 2)) =
        fun Z : ℕ → List ℕ => (((bpPosHalfVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 := by
      funext Z
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hcongr]
    exact lt_of_le_of_lt hL2_half ENNReal.ofReal_lt_top
  have hInt1_int : Integrable (fun Z : ℕ → List ℕ =>
      (((bpPosHalfVolume D Z : ℕ) : ℝ))) μ := by
    have hg : Integrable (fun Z : ℕ → List ℕ =>
        (1 : ℝ) + (((bpPosHalfVolume D Z : ℕ) : ℝ)) ^ 2) μ :=
      (integrable_const (1 : ℝ)).add hInt2_int
    refine hg.mono' (measurable_bpPosHalfVolumeReal D).aestronglyMeasurable ?_
    refine Eventually.of_forall fun Z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hx : 0 ≤ (((bpPosHalfVolume D Z : ℕ) : ℝ)) := Nat.cast_nonneg _
    nlinarith [sq_nonneg ((((bpPosHalfVolume D Z : ℕ) : ℝ)) - 1 / 2)]
  -- survival upper bound
  have hsurv_le : μ.real {Z : ℕ → List ℕ |
      0 < ((bpPosHalfVolume D Z : ℕ) : ℝ)} ≤ C3 * Real.log (D : ℝ) / (D : ℝ) := by
    have h1 := measureReal_bpPosHalfVolume_pos_le_survTruncE ρ hρpos ν K y D
    have hdom := (surv_trunc_dom_full ρ hρpos ν K (D / 2)).2 [y] [y]
      (List.Sublist.refl [y])
    have hto := ENNReal.toReal_mono (survFullE_ne_top ρ hρpos ν (D / 2) [y]) hdom
    have hhalf2 : 2 ≤ D / 2 := by omega
    have hsurv_real := hSurv (D / 2) y hhalf2
    have hhalf_pos_nat : 0 < D / 2 := by omega
    have hhalf_pos : (0 : ℝ) < ((D / 2 : ℕ) : ℝ) := by exact_mod_cast hhalf_pos_nat
    have hlog_half_le : Real.log (((D / 2 : ℕ) : ℝ)) ≤ Real.log (D : ℝ) := by
      have hle : ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.div_le_self D 2
      exact Real.log_le_log hhalf_pos hle
    have htpow : t ^ y ≤ t ^ Y₀ := pow_le_pow_right₀ ht_gt1.le hyY
    have hhalf_ge : (D : ℝ) / 4 ≤ ((D / 2 : ℕ) : ℝ) := by
      have hnat : D ≤ 4 * (D / 2) := by omega
      have hreal : (D : ℝ) ≤ 4 * ((D / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hnum_nonneg : 0 ≤ Csurv * t ^ Y₀ * Real.log (D : ℝ) := by positivity
    calc μ.real {Z : ℕ → List ℕ | 0 < ((bpPosHalfVolume D Z : ℕ) : ℝ)}
        ≤ (survTruncE ρ hρpos ν K (D / 2) [y]).toReal := by
            simpa [μ] using h1
      _ ≤ (survFullE ρ hρpos ν (D / 2) [y]).toReal := hto
      _ = survReal ρ hρpos ν (D / 2) y := rfl
      _ ≤ Csurv * t ^ y * Real.log (((D / 2 : ℕ) : ℝ)) /
            (((D / 2 : ℕ) : ℝ)) := hsurv_real
      _ ≤ Csurv * t ^ Y₀ * Real.log (D : ℝ) / (((D / 2 : ℕ) : ℝ)) := by
            have hnum_le : Csurv * t ^ y * Real.log (((D / 2 : ℕ) : ℝ)) ≤
                Csurv * t ^ Y₀ * Real.log (D : ℝ) := by
              have h1' : Csurv * t ^ y ≤ Csurv * t ^ Y₀ :=
                mul_le_mul_of_nonneg_left htpow hCsurvpos.le
              have hlog_nonneg : 0 ≤ Real.log (((D / 2 : ℕ) : ℝ)) := by
                have : (1 : ℝ) ≤ ((D / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ D / 2)
                exact Real.log_nonneg this
              calc Csurv * t ^ y * Real.log (((D / 2 : ℕ) : ℝ))
                  = (Csurv * t ^ y) * Real.log (((D / 2 : ℕ) : ℝ)) := rfl
                _ ≤ (Csurv * t ^ Y₀) * Real.log (((D / 2 : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_right h1' hlog_nonneg
                _ ≤ (Csurv * t ^ Y₀) * Real.log (D : ℝ) :=
                    mul_le_mul_of_nonneg_left hlog_half_le (by positivity)
            exact div_le_div_of_nonneg_right hnum_le hhalf_pos.le
      _ ≤ Csurv * t ^ Y₀ * Real.log (D : ℝ) / ((D : ℝ) / 4) := by
            exact div_le_div_of_nonneg_left hnum_nonneg (by positivity) hhalf_ge
      _ = C3 * Real.log (D : ℝ) / (D : ℝ) := by
            dsimp only [C3]
            field_simp [hDpos.ne']
  -- assemble the abstract window lemma
  let aD : ℝ := cA * (D : ℝ)
  let bD : ℝ := Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))
  let sD : ℝ := C3 * Real.log (D : ℝ) / (D : ℝ)
  let LD : ℝ := Lcoef * ((D : ℝ) ^ 2 / Real.log (D : ℝ))
  let UD : ℝ := Ucoef * ((D : ℝ) ^ 2 * Real.log (D : ℝ))
  have hsD_pos : 0 < sD := by
    dsimp only [sD]
    positivity
  have hbD_pos : 0 < bD := by
    dsimp only [bD]
    positivity
  have hLD_pos : 0 < LD := by
    dsimp only [LD]
    exact mul_pos hLpos (div_pos (pow_pos hDpos 2) hlog_pos)
  have hUD_pos : 0 < UD := by
    dsimp only [UD]
    exact mul_pos hUpos (mul_pos (pow_pos hDpos 2) hlog_pos)
  have hLD_le_UD : LD ≤ UD := by
    dsimp only [LD, UD, Lcoef, Ucoef]
    have hlogge : Lcoef / Ucoef ≤ Real.log (D : ℝ) := le_trans (le_max_right _ _) hlogD
    have hmul : Lcoef ≤ Ucoef * Real.log (D : ℝ) * Real.log (D : ℝ) := by
      have h1 : Lcoef ≤ (Lcoef / Ucoef) * Ucoef := by
        rw [div_mul_cancel₀ _ hUpos.ne']
      have h2 : (Lcoef / Ucoef) * Ucoef ≤ Real.log (D : ℝ) * Ucoef :=
        mul_le_mul_of_nonneg_right hlogge hUpos.le
      have h3 : Real.log (D : ℝ) * Ucoef ≤
          Ucoef * Real.log (D : ℝ) * Real.log (D : ℝ) := by
        have hbase : Real.log (D : ℝ) * Ucoef = Ucoef * Real.log (D : ℝ) := mul_comm _ _
        rw [hbase]
        exact le_mul_of_one_le_right (mul_nonneg hUpos.le hlog_pos.le) hlog1
      exact h1.trans (h2.trans h3)
    have hLeq : Lcoef * ((D : ℝ) ^ 2 / Real.log (D : ℝ)) =
        (Lcoef / Real.log (D : ℝ)) * (D : ℝ) ^ 2 := by
      field_simp [hlog_pos.ne']
    have hUeq : Ucoef * ((D : ℝ) ^ 2 * Real.log (D : ℝ)) =
        (Ucoef * Real.log (D : ℝ)) * (D : ℝ) ^ 2 := by ring
    rw [hLeq, hUeq]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_iff₀ hlog_pos]
    exact hmul
  have hLs : LD * sD ≤ aD / 4 := by
    dsimp only [LD, sD, aD, Lcoef, C3]
    field_simp [hDpos.ne', hlog_pos.ne', hcApos.ne', hCsurvpos.ne', ht_gt1.ne']
    norm_num
  have hbU : 4 * bD ≤ aD * UD := by
    dsimp only [bD, aD, UD, Ucoef]
    field_simp [hDpos.ne', hlog_pos.ne', hcApos.ne']
    norm_num
  have hwin := measureReal_window_ge_of_moments_surv
    (μ := μ) (X := fun Z : ℕ → List ℕ => ((bpPosHalfVolume D Z : ℕ) : ℝ))
    (measurable_bpPosHalfVolumeReal D) (fun Z => Nat.cast_nonneg _)
    hInt1_int hInt2_int
    (a := aD) (b := bD) (s := sD) (L := LD) (U := UD)
    hmean_ge hInt_half hsurv_le hLD_pos hLD_le_UD hLs hUD_pos hbU
  have heq : aD / (2 * UD) = c₄ / ((D : ℝ) * Real.log (D : ℝ)) := by
    dsimp only [aD, UD, c₄, Ucoef]
    field_simp [hDpos.ne', hlog_pos.ne', hcApos.ne', hCvolpos.ne']
  rw [heq] at hwin
  simpa [μ, K, LD, UD] using hwin

end EJP.P25_EJP1460
