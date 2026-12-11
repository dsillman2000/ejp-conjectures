module

public import EJP.P25_EJP1465.EpochScheduleDeltaD

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 2000000

public section

namespace EJP.P25_EJP1465

/-!
# The `ΔA` split and its threshold estimates

The `ΔA` drift tolerance splits into a `γ`-proportional part and an absolute part
when `γt = γ`. The absolute threshold `tφ + tμ` and the remaining absolute terms are
all `O(N^{3/8})`.
-/

/-- The `γ`-proportional part of `schedDeltaA` at `γt = γ`. -/
@[expose] noncomputable def schedPropA (q ε η γ : ℝ) (L N : ℕ) : ℝ :=
  32 * (1 - q) * γ * (L : ℝ) / ((N : ℝ) * η * (1 - η))
    + 16 * (1 - q) * γ * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ))

/-- The absolute part of `schedDeltaA` at `γt`. -/
@[expose] noncomputable def schedAbsA (q ε η γt : ℝ) (L N : ℕ) (tφ tμ : ℝ) : ℝ :=
  12 * (1 - q) / q + tφ + 2 * tμ
    + 16 * (1 - q) * (L : ℝ) / ((N : ℝ) ^ 2 * η * (1 - η))
    + 16 * (1 - q) * (1 + γt) * (L : ℝ) / ((N : ℝ) ^ 2 * η * (1 - η))
    + 16 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
    + 8 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
    + 16 * (1 - q) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)

/-- `schedDeltaA` at `γt = γ` splits into its proportional and absolute parts. -/
theorem schedDeltaA_eq_prop_add_abs (q ε η γ : ℝ) (L N : ℕ) (tφ tμ : ℝ)
    (hq : q ≠ 0) (hη : η ≠ 0) (hη1 : 1 - η ≠ 0) (hε : ε ≠ 0) (hN : (N : ℝ) ≠ 0) :
    schedDeltaA q ε η γ γ L N tφ tμ =
      schedPropA q ε η γ L N + schedAbsA q ε η γ L N tφ tμ := by
  unfold schedDeltaA schedPropA schedAbsA
  field_simp [hq, hη, hη1, hε, hN]
  ring

/-- The `φφᵀ` Freedman threshold is `O(N^{3/8})`. -/
theorem schedTPhi_le_three_eighths {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {L : ℕ → ℕ}
    (hL_le : ∀ᶠ N : ℕ in Filter.atTop,
      (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      schedTPhi q L N ≤ 512 * (1 - q) / q * (N : ℝ) ^ (3 / 8 : ℝ) := by
  filter_upwards [hL_le, eventually_log_le_quarter, Filter.eventually_ge_atTop 1]
    with N hL hlog hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq1q : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hbase : 0 ≤ 64 * (1 - q) / q := by positivity
  have hLlog : (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hLL : (L N : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
      calc (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hL
        _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_one, Real.sqrt_eq_rpow]
        _ = (N : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add hN0]; norm_num
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hprod : (L N : ℝ) * Real.log (N : ℝ) ≤
        (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_mul hLL hlog hlog0 (Real.rpow_nonneg hN0.le _)
    have hpow : (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) =
        (N : ℝ) ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    have hdiv : (N : ℝ) ^ (7 / 4 : ℝ) / (N : ℝ) ^ 3 = (N : ℝ) ^ (-5 / 4 : ℝ) := by
      rw [show (N : ℝ) ^ 3 = (N : ℝ) ^ (3 : ℝ) by
        exact (Real.rpow_natCast (N : ℝ) 3).symm]
      rw [← Real.rpow_sub hN0]; norm_num
    -- \(L \log N / N \le N^{3/4}\) via \(N^{7/4}/N^3 \cdot N^2\).
    rw [hpow] at hprod
    have hprod' : (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ^ 3 ≤
        (N : ℝ) ^ (7 / 4 : ℝ) / (N : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right hprod (by positivity)
    rw [hdiv] at hprod'
    have hNN : (N : ℝ) ^ (-5 / 4 : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) by
        exact (Real.rpow_natCast (N : ℝ) 2).symm]
      rw [← Real.rpow_add hN0]; norm_num
    calc (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ)
        = ((L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ^ 3) * (N : ℝ) ^ 2 := by
          field_simp
      _ ≤ (N : ℝ) ^ (-5 / 4 : ℝ) * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hprod' (by positivity)
      _ = (N : ℝ) ^ (3 / 4 : ℝ) := hNN
  have hinner : phiVarBudget N (L N) q * Real.log (N : ℝ) ≤
      (64 * (1 - q) / q) ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hcoe : 0 ≤ 4096 * (1 - q) ^ 2 / q ^ 2 := by positivity
    calc phiVarBudget N (L N) q * Real.log (N : ℝ)
        = (4096 * (1 - q) ^ 2 / q ^ 2) *
            ((L N : ℝ) * Real.log (N : ℝ) / (N : ℝ)) := by
          unfold phiVarBudget
          field_simp
          ring
      _ ≤ (4096 * (1 - q) ^ 2 / q ^ 2) * (N : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hLlog hcoe
      _ = (64 * (1 - q) / q) ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by ring
  have hsqrt := Real.sqrt_le_sqrt hinner
  calc schedTPhi q L N
      = 8 * Real.sqrt (phiVarBudget N (L N) q * Real.log (N : ℝ)) := rfl
    _ ≤ 8 * Real.sqrt ((64 * (1 - q) / q) ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ)) := by
        gcongr
    _ = 512 * (1 - q) / q * (N : ℝ) ^ (3 / 8 : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg (64 * (1 - q) / q)), Real.sqrt_sq hbase]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
        norm_num
        ring

/-- The matrix-`μφ` Freedman threshold is `O(N^{3/8})`. -/
theorem schedTMu_le_three_eighths {q ε η : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) {L : ℕ → ℕ}
    (hL_le : ∀ᶠ N : ℕ in Filter.atTop,
      (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      schedTMu q ε η L N ≤
        16 * muPhiJumpConst q ε η * (1 - q) / q * (N : ℝ) ^ (3 / 8 : ℝ) := by
  filter_upwards [hL_le, eventually_log_le_quarter, Filter.eventually_ge_atTop 1]
    with N hL hlog hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq1q : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hJ : 0 < muPhiJumpConst q ε η := by unfold muPhiJumpConst; positivity
  have hbase : 0 ≤ 2 * muPhiJumpConst q ε η * (1 - q) / q := by positivity
  have hLlog : (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hLL : (L N : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
      calc (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hL
        _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_one, Real.sqrt_eq_rpow]
        _ = (N : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add hN0]; norm_num
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hprod : (L N : ℝ) * Real.log (N : ℝ) ≤
        (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_mul hLL hlog hlog0 (Real.rpow_nonneg hN0.le _)
    have hpow : (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) =
        (N : ℝ) ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    have hdiv : (N : ℝ) ^ (7 / 4 : ℝ) / (N : ℝ) ^ 3 = (N : ℝ) ^ (-5 / 4 : ℝ) := by
      rw [show (N : ℝ) ^ 3 = (N : ℝ) ^ (3 : ℝ) by
        exact (Real.rpow_natCast (N : ℝ) 3).symm]
      rw [← Real.rpow_sub hN0]; norm_num
    rw [hpow] at hprod
    have hprod' : (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ^ 3 ≤
        (N : ℝ) ^ (7 / 4 : ℝ) / (N : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right hprod (by positivity)
    rw [hdiv] at hprod'
    have hNN : (N : ℝ) ^ (-5 / 4 : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) by
        exact (Real.rpow_natCast (N : ℝ) 2).symm]
      rw [← Real.rpow_add hN0]; norm_num
    calc (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ)
        = ((L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ^ 3) * (N : ℝ) ^ 2 := by
          field_simp
      _ ≤ (N : ℝ) ^ (-5 / 4 : ℝ) * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hprod' (by positivity)
      _ = (N : ℝ) ^ (3 / 4 : ℝ) := hNN
  have hinner : muPhiVarBudget N (L N) q ε η * Real.log (N : ℝ) ≤
      (2 * muPhiJumpConst q ε η * (1 - q) / q) ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hcoe : 0 ≤ 4 * muPhiJumpConst q ε η ^ 2 * (1 - q) ^ 2 / q ^ 2 := by positivity
    calc muPhiVarBudget N (L N) q ε η * Real.log (N : ℝ)
        = (4 * muPhiJumpConst q ε η ^ 2 * (1 - q) ^ 2 / q ^ 2) *
            ((L N : ℝ) * Real.log (N : ℝ) / (N : ℝ)) := by
          unfold muPhiVarBudget
          field_simp
          rw [Real.sq_sqrt hN0.le]
          ring
      _ ≤ (4 * muPhiJumpConst q ε η ^ 2 * (1 - q) ^ 2 / q ^ 2) *
            (N : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hLlog hcoe
      _ = (2 * muPhiJumpConst q ε η * (1 - q) / q) ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
          ring
  have hsqrt := Real.sqrt_le_sqrt hinner
  calc schedTMu q ε η L N
      = 8 * Real.sqrt (muPhiVarBudget N (L N) q ε η * Real.log (N : ℝ)) := rfl
    _ ≤ 8 * Real.sqrt ((2 * muPhiJumpConst q ε η * (1 - q) / q) ^ 2 *
          (N : ℝ) ^ (3 / 4 : ℝ)) := by
        gcongr
    _ = 16 * muPhiJumpConst q ε η * (1 - q) / q * (N : ℝ) ^ (3 / 8 : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg (2 * muPhiJumpConst q ε η * (1 - q) / q)),
          Real.sqrt_sq hbase]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
        norm_num
        ring

/-- The `L/N²` term of `schedAbsA` is bounded by its constant. -/
theorem schedAbsA_termL2_le {q η : ℝ} {N : ℕ} {L : ℝ} (_hq0 : 0 < q) (hq1 : q < 1)
    (hη0 : 0 < η) (hη1 : η < 1) (hN : 0 < N) (_hL0 : 0 ≤ L) (hL : L ≤ (N : ℝ) ^ 2) :
    16 * (1 - q) * L / ((N : ℝ) ^ 2 * η * (1 - η)) ≤ 16 * (1 - q) / (η * (1 - η)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : 0 < (N : ℝ) ^ 2 * η * (1 - η) := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  have h1 : 16 * (1 - q) * L * (η * (1 - η)) ≤
      16 * (1 - q) * ((N : ℝ) ^ 2) * (η * (1 - η)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 16 * (1 - q)))
      (by positivity : (0 : ℝ) ≤ η * (1 - η))
  calc 16 * (1 - q) * L * (η * (1 - η))
      ≤ 16 * (1 - q) * ((N : ℝ) ^ 2) * (η * (1 - η)) := h1
    _ = 16 * (1 - q) * ((N : ℝ) ^ 2 * η * (1 - η)) := by ring

/-- The `(1+γt)L/N²` term of `schedAbsA` is bounded at `γt = 1/4`, `L = N²`. -/
theorem schedAbsA_termL2_one_add_le {q η Et : ℝ} {N : ℕ} {L : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η) (hη1 : η < 1) (hN : 0 < N)
    (hEt0 : 0 ≤ Et) (hEt : Et ≤ 1 / 4) (hL0 : 0 ≤ L) (hL : L ≤ (N : ℝ) ^ 2) :
    16 * (1 - q) * (1 + Et) * L / ((N : ℝ) ^ 2 * η * (1 - η)) ≤
      16 * (1 - q) * (5 / 4) / (η * (1 - η)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1Et : 1 + Et ≤ 5 / 4 := by linarith
  have hden : 0 < (N : ℝ) ^ 2 * η * (1 - η) := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  have hprod : (1 + Et) * L ≤ (5 / 4) * (N : ℝ) ^ 2 := by
    have hLnonneg : 0 ≤ L := hL0
    nlinarith [h1Et, hL, hLnonneg]
  calc 16 * (1 - q) * (1 + Et) * L * (η * (1 - η))
      = (16 * (1 - q) * (η * (1 - η))) * ((1 + Et) * L) := by ring
    _ ≤ (16 * (1 - q) * (η * (1 - η))) * ((5 / 4) * (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 16 * (1 - q) * (5 / 4) * ((N : ℝ) ^ 2 * η * (1 - η)) := by ring

/-- The `(1+γt)L/(εN²)` term of `schedAbsA` is bounded at `γt = 1/4`, `L = N²`. -/
theorem schedAbsA_termL2_eps_le {q ε η Et : ℝ} {N : ℕ} {L : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hN : 0 < N) (hEt0 : 0 ≤ Et) (hEt : Et ≤ 1 / 4) (hL0 : 0 ≤ L)
    (hL : L ≤ (N : ℝ) ^ 2) :
    16 * (1 - q) * (1 + Et) * L / (ε * η * (1 - η) * (N : ℝ) ^ 2) ≤
      16 * (1 - q) * (5 / 4) / (ε * η * (1 - η)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1Et : 1 + Et ≤ 5 / 4 := by linarith
  have hden : 0 < ε * η * (1 - η) * (N : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  have hprod : (1 + Et) * L ≤ (5 / 4) * (N : ℝ) ^ 2 := by
    have hLnonneg : 0 ≤ L := hL0
    nlinarith [h1Et, hL, hLnonneg]
  calc 16 * (1 - q) * (1 + Et) * L * (ε * η * (1 - η))
      = (16 * (1 - q) * (ε * η * (1 - η))) * ((1 + Et) * L) := by ring
    _ ≤ (16 * (1 - q) * (ε * η * (1 - η))) * ((5 / 4) * (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 16 * (1 - q) * (5 / 4) * (ε * η * (1 - η) * (N : ℝ) ^ 2) := by ring

/-- The `L/(εN²)` term of `schedAbsA` is bounded by its constant. -/
theorem schedAbsA_termL2_eps_const_le {q ε η : ℝ} {N : ℕ} {L : ℝ}
    (_hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hN : 0 < N) (_hL0 : 0 ≤ L) (hL : L ≤ (N : ℝ) ^ 2) :
    16 * (1 - q) * L / (ε * η * (1 - η) * (N : ℝ) ^ 2) ≤
      16 * (1 - q) / (ε * η * (1 - η)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : 0 < ε * η * (1 - η) * (N : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  have h1 : 16 * (1 - q) * L * (ε * η * (1 - η)) ≤
      16 * (1 - q) * ((N : ℝ) ^ 2) * (ε * η * (1 - η)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 16 * (1 - q)))
      (by positivity : (0 : ℝ) ≤ ε * η * (1 - η))
  calc 16 * (1 - q) * L * (ε * η * (1 - η))
      ≤ 16 * (1 - q) * ((N : ℝ) ^ 2) * (ε * η * (1 - η)) := h1
    _ = 16 * (1 - q) * (ε * η * (1 - η) * (N : ℝ) ^ 2) := by ring

/-- The absolute part of `ΔA` together with `tφ + tμ` is `O(N^{3/8})`. -/
theorem eventually_schedAbsA_le_three_eighths {q ε η : ℝ} {L : ℕ → ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hL_le : ∀ᶠ N : ℕ in Filter.atTop,
      (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ Et : ℝ, 0 ≤ Et → Et ≤ 1 / 4 →
        schedTPhi q L N + schedTMu q ε η L N +
            schedAbsA q ε η Et (L N) N (schedTPhi q L N) (schedTMu q ε η L N) ≤
          C * (N : ℝ) ^ (3 / 8 : ℝ) := by
  let C : ℝ := 12 * (1 - q) / q
      + 1024 * (1 - q) / q
      + 48 * muPhiJumpConst q ε η * (1 - q) / q
      + 16 * (1 - q) / (η * (1 - η))
      + 16 * (1 - q) * (5 / 4) / (η * (1 - η))
      + 16 * (1 - q) * (5 / 4) / (ε * η * (1 - η))
      + 8 * (1 - q)
      + 16 * (1 - q) / (ε * η * (1 - η))
  have hC0 : 0 ≤ C := by dsimp [C]; unfold muPhiJumpConst; positivity
  refine ⟨C, hC0, ?_⟩
  filter_upwards [schedTPhi_le_three_eighths hq0 hq1 hL_le,
    schedTMu_le_three_eighths hq0 hq1 hε0 hη0 hη1 hL_le,
    eventually_const_le_mul_three_eighths (c := 12 * (1 - q) / q) (by positivity),
    eventually_const_le_mul_three_eighths (c := 1024 * (1 - q) / q) (by positivity),
    eventually_const_le_mul_three_eighths
      (c := 48 * muPhiJumpConst q ε η * (1 - q) / q) (by unfold muPhiJumpConst; positivity),
    eventually_const_le_mul_three_eighths
      (c := 16 * (1 - q) / (η * (1 - η))) (by positivity),
    eventually_const_le_mul_three_eighths
      (c := 16 * (1 - q) * (5 / 4) / (η * (1 - η))) (by positivity),
    eventually_const_le_mul_three_eighths
      (c := 16 * (1 - q) * (5 / 4) / (ε * η * (1 - η))) (by positivity),
    eventually_const_le_mul_three_eighths (c := 8 * (1 - q)) (by positivity),
    eventually_const_le_mul_three_eighths
      (c := 16 * (1 - q) / (ε * η * (1 - η))) (by positivity),
    hL_le, Filter.eventually_ge_atTop 1]
    with N hPhi hMu hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hL hN
  intro Et hEt0 hEt
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hLNN : (L N : ℝ) ≤ (N : ℝ) ^ 2 := by
    calc (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hL
      _ ≤ (N : ℝ) * (N : ℝ) := by
          have hsqrtle : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
            rw [Real.sqrt_le_iff]; constructor <;> nlinarith [hN1]
          exact mul_le_mul_of_nonneg_left hsqrtle hN0.le
      _ = (N : ℝ) ^ 2 := by ring
  have ht1 := schedAbsA_termL2_le hq0 hq1 hη0 hη1 (by omega : 0 < N) (Nat.cast_nonneg _) hLNN
  have ht2 := schedAbsA_termL2_one_add_le hq0 hq1 hη0 hη1 (by omega : 0 < N) hEt0 hEt (Nat.cast_nonneg _) hLNN
  have ht3 := schedAbsA_termL2_eps_le hq0 hq1 hε0 hη0 hη1 (by omega : 0 < N) hEt0 hEt (Nat.cast_nonneg _) hLNN
  have ht4 : 8 * (1 - q) * (L N : ℝ) / (N : ℝ) ^ 2 ≤ 8 * (1 - q) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
    nlinarith [hLNN, hq0.le, hq1.le, (by positivity : (0 : ℝ) ≤ (L N : ℝ))]
  have ht5 := schedAbsA_termL2_eps_const_le hq0 hq1 hε0 hη0 hη1 (by omega : 0 < N) (Nat.cast_nonneg _) hLNN
  have h2Phi : 2 * schedTPhi q L N ≤
      2 * (512 * (1 - q) / q * (N : ℝ) ^ (3 / 8 : ℝ)) :=
    mul_le_mul_of_nonneg_left hPhi (by norm_num)
  have h3Mu : 3 * schedTMu q ε η L N ≤
      3 * (16 * muPhiJumpConst q ε η * (1 - q) / q * (N : ℝ) ^ (3 / 8 : ℝ)) :=
    mul_le_mul_of_nonneg_left hMu (by norm_num)
  have h2Phi' : 2 * schedTPhi q L N ≤
      (1024 * (1 - q) / q) * (N : ℝ) ^ (3 / 8 : ℝ) := by
    calc 2 * schedTPhi q L N
        ≤ 2 * (512 * (1 - q) / q * (N : ℝ) ^ (3 / 8 : ℝ)) := h2Phi
      _ = (1024 * (1 - q) / q) * (N : ℝ) ^ (3 / 8 : ℝ) := by ring
  have h3Mu' : 3 * schedTMu q ε η L N ≤
      (48 * muPhiJumpConst q ε η * (1 - q) / q) * (N : ℝ) ^ (3 / 8 : ℝ) := by
    calc 3 * schedTMu q ε η L N
        ≤ 3 * (16 * muPhiJumpConst q ε η * (1 - q) / q * (N : ℝ) ^ (3 / 8 : ℝ)) := h3Mu
      _ = (48 * muPhiJumpConst q ε η * (1 - q) / q) * (N : ℝ) ^ (3 / 8 : ℝ) := by ring
  have hdist : C * (N : ℝ) ^ (3 / 8 : ℝ) =
      (12 * (1 - q) / q) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (1024 * (1 - q) / q) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (48 * muPhiJumpConst q ε η * (1 - q) / q) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (16 * (1 - q) / (η * (1 - η))) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (16 * (1 - q) * (5 / 4) / (η * (1 - η))) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (16 * (1 - q) * (5 / 4) / (ε * η * (1 - η))) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (8 * (1 - q)) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (16 * (1 - q) / (ε * η * (1 - η))) * (N : ℝ) ^ (3 / 8 : ℝ) := by
    dsimp [C]
    ring
  rw [hdist]
  unfold schedAbsA
  linarith [hPhi, hMu, h2Phi', h3Mu', hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8,
    ht1, ht2, ht3, ht4, ht5, hq0.le, hq1.le, hε0.le, hη0.le, hη1.le, hEt0]

end EJP.P25_EJP1465
