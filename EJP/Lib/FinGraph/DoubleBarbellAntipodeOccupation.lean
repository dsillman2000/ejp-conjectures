module

public import EJP.Lib.FinGraph.DoubleBarbellAntipode
public import EJP.Lib.FinGraph.DoubleBarbellOccupation
public import EJP.Lib.Analysis.AbelSummation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

open scoped BigOperators
open EJP.Lib.Probability
open EJP.Lib.Analysis

public section

namespace EJP.Lib.FinGraph.Cycle

/-!
# Quadratic arc potential and occupation bound for the antipodal heavy arc

For `N ≥ 24`, let `a = N / 2`, `b = 3 * (N / 4) - 1`, `m₂' = b - a ≥ 4`, and
`m₂ = m₂' + 1 = 3 * (N / 4) - N / 2 ≥ 5`. This file mirrors `DoubleBarbellQuad` and
`DoubleBarbellOccupation` on `A' = {a, ..., b}` and derives
`lawAt_doubleBarbell_antipode_pot_ge`.
-/

/-- Quadratic potential on the antipodal heavy arc `A' = {N / 2, ..., 3 * (N / 4) - 1}`:
`(k - a) * (b - k) / (b - a)^2` for `a ≤ k ≤ b`, and `0` off `A'`. -/
@[expose] noncomputable def arcQuadPot2 (N : ℕ) (u : ZMod N) : ℝ :=
  let a := N / 2
  let b := 3 * (N / 4) - 1
  let m₂' := b - a
  if a ≤ u.val ∧ u.val ≤ b then
    ((u.val - a : ℕ) : ℝ) * ((b - u.val : ℕ) : ℝ) / ((m₂' : ℝ) ^ 2)
  else 0

theorem arcQuadPot2_nonneg (N : ℕ) (u : ZMod N) : 0 ≤ arcQuadPot2 N u := by
  unfold arcQuadPot2
  dsimp only
  split_ifs <;> positivity

theorem arcQuadPot2_le_quarter {N : ℕ} (hN : 24 ≤ N) (u : ZMod N) :
    arcQuadPot2 N u ≤ 1 / 4 := by
  have hm₂'pos : (0 : ℝ) < ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 3 * (N / 4) - 1 - N / 2)
  unfold arcQuadPot2
  dsimp only
  split_ifs with hu
  · have hle : u.val - N / 2 ≤ 3 * (N / 4) - 1 - N / 2 := by omega
    have hsub : ((3 * (N / 4) - 1 - u.val : ℕ) : ℝ) =
        ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) - ((u.val - N / 2 : ℕ) : ℝ) := by
      have : 3 * (N / 4) - 1 - u.val = (3 * (N / 4) - 1 - N / 2) - (u.val - N / 2) := by omega
      rw [this, Nat.cast_sub hle]
    rw [hsub, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((2 : ℝ) * ((u.val - N / 2 : ℕ) : ℝ) -
      ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ))]
  · norm_num

private theorem zmod_add_one_val3 {N : ℕ} [NeZero N] {u : ZMod N} (hu : u.val + 1 < N) :
    (u + 1).val = u.val + 1 := by
  have h : u + 1 = ((u.val + 1 : ℕ) : ZMod N) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast_of_lt hu]

private theorem zmod_sub_one_val3 {N : ℕ} [NeZero N] {u : ZMod N} (hu : 0 < u.val) :
    (u - 1).val = u.val - 1 := by
  have h : u - 1 = ((u.val - 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub hu, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast_of_lt (by have := ZMod.val_lt u; omega)]

private theorem zmod_sub_one_ne_add_one3 {N : ℕ} (hN : 3 ≤ N) (x : ZMod N) :
    x - 1 ≠ x + 1 := by
  intro h
  have h2 : (2 : ZMod N) = 0 := by
    have : (x + 1) - (x - 1) = 0 := sub_eq_zero.mpr h.symm
    have h2' : (x + 1) - (x - 1) = (2 : ZMod N) := by ring
    rw [h2'] at this
    exact this
  have hval : ((2 : ℕ) : ZMod N).val = 2 := ZMod.val_natCast_of_lt (by omega)
  have hzero : ((2 : ℕ) : ZMod N).val = 0 := by
    rw [show ((2 : ℕ) : ZMod N) = 0 by simpa using h2, ZMod.val_zero]
  omega

private theorem doubleBarbell_zero_off3 {N : ℕ} (alpha : ℝ) (t : ℕ) (x y : ZMod N)
    (h1 : y ≠ x + 1) (h2 : y ≠ x - 1) :
    doubleBarbell N alpha t x y = 0 := by
  unfold doubleBarbell
  have hnot : ¬ (y - x = 1 ∨ x - y = 1) := by
    rintro (h | h)
    · exact h1 (by linear_combination h)
    · exact h2 (by linear_combination -h)
  simp [hnot]

private theorem arcQuadPot2_eq_of_mem {N : ℕ} {u : ZMod N}
    (h1 : N / 2 ≤ u.val) (h2 : u.val ≤ 3 * (N / 4) - 1) :
    arcQuadPot2 N u =
      ((u.val - N / 2 : ℕ) : ℝ) * (((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) -
        ((u.val - N / 2 : ℕ) : ℝ)) / ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) ^ 2 := by
  unfold arcQuadPot2; dsimp only
  simp only [h1, h2, and_self, ite_true]
  have hle : u.val - N / 2 ≤ 3 * (N / 4) - 1 - N / 2 := by omega
  have hsub : 3 * (N / 4) - 1 - u.val = (3 * (N / 4) - 1 - N / 2) - (u.val - N / 2) := by omega
  rw [hsub, Nat.cast_sub hle]

private theorem arcQuadPot2_eq_zero_of_not_mem {N : ℕ} {u : ZMod N}
    (h : ¬ (N / 2 ≤ u.val ∧ u.val ≤ 3 * (N / 4) - 1)) :
    arcQuadPot2 N u = 0 := by
  unfold arcQuadPot2; dsimp only
  simp [h]

/-- One-step drift lower bound for `arcQuadPot2 N` under `lazyKernel (doubleBarbell N alpha) t`. -/
theorem arcQuadPot2_drift_ge {N : ℕ} [NeZero N] (hN : 24 ≤ N) (alpha : ℝ) (t : ℕ)
    (u : ZMod N) :
    (if u.val = N / 2 ∨ u.val = 3 * (N / 4) - 1 then
        ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) /
          (4 * ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) ^ 2) -
          1 / (2 * ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) ^ 2)
      else if N / 2 < u.val ∧ u.val < 3 * (N / 4) - 1 then
        -1 / (2 * ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) ^ 2)
      else 0) ≤
    (∑ v, lazyKernel (doubleBarbell N alpha) t u v * arcQuadPot2 N v) - arcQuadPot2 N u := by
  have hpm : PositiveMass (doubleBarbell N alpha) := fun s x =>
    mass_pos (doubleBarbell N alpha) (by norm_num) (doubleBarbell_nonnegative N alpha)
      (doubleBarbell_edgeLowerBound N alpha) s x
  have hnn : Nonnegative (doubleBarbell N alpha) := doubleBarbell_nonnegative N alpha
  have hKnn : ∀ v, 0 ≤ lazyKernel (doubleBarbell N alpha) t u v := fun v =>
    lazyKernel_nonneg (doubleBarbell N alpha) hnn t u v (hpm t u)
  set a := N / 2
  set b := 3 * (N / 4) - 1
  set m₂' := b - a
  have hm₂'pos : (0 : ℝ) < (m₂' : ℝ) := by exact_mod_cast (by omega : 0 < m₂')
  have hm₂'4 : 4 ≤ m₂' := by omega
  have hwpos : 0 < heavyWeight t alpha := heavyWeight_pos t alpha
  have hw1 : 1 ≤ heavyWeight t alpha := one_le_heavyWeight t alpha
  rw [lazyKernel_drift_eq (by omega) (doubleBarbell N alpha)
    (fun s x y h1 h2 => doubleBarbell_zero_off3 alpha s x y h1 h2) hpm t (arcQuadPot2 N) u]
  by_cases hA' : a ≤ u.val ∧ u.val ≤ b
  · have hu1_val : (u + 1).val = u.val + 1 := zmod_add_one_val3 (by omega)
    have hum1_val : (u - 1).val = u.val - 1 := zmod_sub_one_val3 (by omega)
    by_cases hua : u.val = a
    · -- Left boundary u.val = a
      have hu_heavy : heavyVertex N u := by right; right; omega
      have hu1_heavy : heavyVertex N (u + 1) := by right; right; omega
      have hum1_not : ¬ heavyVertex N (u - 1) := by unfold heavyVertex; omega
      have hc1 : doubleBarbell N alpha t u (u + 1) = (1 / 2) * heavyWeight t alpha := by
        unfold doubleBarbell; simp [hu_heavy, hu1_heavy]
      have hc2 : doubleBarbell N alpha t u (u - 1) = 1 / 2 := by
        unfold doubleBarbell; simp [hum1_not]
      have hmass : mass (doubleBarbell N alpha) t u = (1 / 2) * (heavyWeight t alpha + 1) := by
        rw [mass_eq_two (doubleBarbell N alpha) t u
          (fun y h1 h2 => doubleBarbell_zero_off3 alpha t u y h1 h2)
          (zmod_sub_one_ne_add_one3 (by omega) u), hc1, hc2]; ring
      have hK1_ge : (1 / 4 : ℝ) ≤ lazyKernel (doubleBarbell N alpha) t u (u + 1) := by
        unfold lazyKernel
        have hne : u ≠ u + 1 := by
          intro h; have := congrArg ZMod.val h; rw [hu1_val] at this; omega
        simp [hne, hc1, hmass]
        have hle : (1 : ℝ) / 4 ≤ (1 / 2) * heavyWeight t alpha / (heavyWeight t alpha + 1) := by
          rw [le_div_iff₀ (by linarith)]
          linarith
        linarith
      have hu_pot : arcQuadPot2 N u = 0 := by
        rw [arcQuadPot2_eq_of_mem hA'.1 hA'.2, hua, Nat.sub_self, Nat.cast_zero, zero_mul, zero_div]
      have hu1_pot : arcQuadPot2 N (u + 1) = ((m₂' : ℝ) - 1) / (m₂' : ℝ) ^ 2 := by
        rw [arcQuadPot2_eq_of_mem (by omega) (by omega), hu1_val, hua]
        have : a + 1 - a = 1 := by omega
        rw [this, Nat.cast_one, one_mul]
      have hum1_pot : arcQuadPot2 N (u - 1) = 0 :=
        arcQuadPot2_eq_zero_of_not_mem (by omega)
      have hu1_nonneg : 0 ≤ arcQuadPot2 N (u + 1) := arcQuadPot2_nonneg N (u + 1)
      have hcond : u.val = a ∨ u.val = b := Or.inl hua
      simp only [hcond, ite_true, hu_pot, hum1_pot, sub_zero, mul_zero, add_zero]
      calc ((m₂' : ℝ)) / (4 * (m₂' : ℝ) ^ 2) - 1 / (2 * (m₂' : ℝ) ^ 2)
          = (1 / 4 : ℝ) * (((m₂' : ℝ) - 1) / (m₂' : ℝ) ^ 2) - 1 / (4 * (m₂' : ℝ) ^ 2) := by ring
        _ ≤ (1 / 4 : ℝ) * (((m₂' : ℝ) - 1) / (m₂' : ℝ) ^ 2) := by
            have : 0 ≤ 1 / (4 * (m₂' : ℝ) ^ 2) := by positivity
            linarith
        _ = (1 / 4 : ℝ) * arcQuadPot2 N (u + 1) := by rw [hu1_pot]
        _ ≤ lazyKernel (doubleBarbell N alpha) t u (u + 1) * arcQuadPot2 N (u + 1) :=
            mul_le_mul_of_nonneg_right hK1_ge hu1_nonneg
    · by_cases hub : u.val = b
      · -- Right boundary u.val = b
        have hu_heavy : heavyVertex N u := by right; right; omega
        have hum1_heavy : heavyVertex N (u - 1) := by right; right; omega
        have hu1_not : ¬ heavyVertex N (u + 1) := by unfold heavyVertex; omega
        have hc1 : doubleBarbell N alpha t u (u + 1) = 1 / 2 := by
          unfold doubleBarbell; simp [hu1_not]
        have hc2 : doubleBarbell N alpha t u (u - 1) = (1 / 2) * heavyWeight t alpha := by
          unfold doubleBarbell; simp [hu_heavy, hum1_heavy]
        have hmass : mass (doubleBarbell N alpha) t u = (1 / 2) * (heavyWeight t alpha + 1) := by
          rw [mass_eq_two (doubleBarbell N alpha) t u
            (fun y h1 h2 => doubleBarbell_zero_off3 alpha t u y h1 h2)
            (zmod_sub_one_ne_add_one3 (by omega) u), hc1, hc2]; ring
        have hK2_ge : (1 / 4 : ℝ) ≤ lazyKernel (doubleBarbell N alpha) t u (u - 1) := by
          unfold lazyKernel
          have hne : u ≠ u - 1 := by
            intro h; have := congrArg ZMod.val h; rw [hum1_val] at this; omega
          simp [hne, hc2, hmass]
          have hle : (1 : ℝ) / 4 ≤ (1 / 2) * heavyWeight t alpha / (heavyWeight t alpha + 1) := by
            rw [le_div_iff₀ (by linarith)]
            linarith
          linarith
        have hu_pot : arcQuadPot2 N u = 0 := by
          rw [arcQuadPot2_eq_of_mem hA'.1 hA'.2, hub]
          have hsub : b - a = m₂' := rfl
          rw [hsub, sub_self, mul_zero, zero_div]
        have hum1_pot : arcQuadPot2 N (u - 1) = ((m₂' : ℝ) - 1) / (m₂' : ℝ) ^ 2 := by
          rw [arcQuadPot2_eq_of_mem (by omega) (by omega), hum1_val, hub]
          have hsub : ((b - 1 - a : ℕ) : ℝ) = (m₂' : ℝ) - 1 := by
            have : b - 1 - a = m₂' - 1 := by omega
            rw [this, Nat.cast_sub (by omega), Nat.cast_one]
          rw [hsub]
          ring
        have hu1_pot : arcQuadPot2 N (u + 1) = 0 :=
          arcQuadPot2_eq_zero_of_not_mem (by omega)
        have hum1_nonneg : 0 ≤ arcQuadPot2 N (u - 1) := arcQuadPot2_nonneg N (u - 1)
        have hcond : u.val = a ∨ u.val = b := Or.inr hub
        simp only [hcond, ite_true, hu_pot, hu1_pot, sub_zero, mul_zero, zero_add]
        calc ((m₂' : ℝ)) / (4 * (m₂' : ℝ) ^ 2) - 1 / (2 * (m₂' : ℝ) ^ 2)
            = (1 / 4 : ℝ) * (((m₂' : ℝ) - 1) / (m₂' : ℝ) ^ 2) - 1 / (4 * (m₂' : ℝ) ^ 2) := by ring
          _ ≤ (1 / 4 : ℝ) * (((m₂' : ℝ) - 1) / (m₂' : ℝ) ^ 2) := by
              have : 0 ≤ 1 / (4 * (m₂' : ℝ) ^ 2) := by positivity
              linarith
          _ = (1 / 4 : ℝ) * arcQuadPot2 N (u - 1) := by rw [hum1_pot]
          _ ≤ lazyKernel (doubleBarbell N alpha) t u (u - 1) * arcQuadPot2 N (u - 1) :=
              mul_le_mul_of_nonneg_right hK2_ge hum1_nonneg
      · -- Interior of A': a < u.val < b
        have hu_heavy : heavyVertex N u := by right; right; omega
        have hu1_heavy : heavyVertex N (u + 1) := by right; right; omega
        have hum1_heavy : heavyVertex N (u - 1) := by right; right; omega
        have hc1 : doubleBarbell N alpha t u (u + 1) = (1 / 2) * heavyWeight t alpha := by
          unfold doubleBarbell; simp [hu_heavy, hu1_heavy]
        have hc2 : doubleBarbell N alpha t u (u - 1) = (1 / 2) * heavyWeight t alpha := by
          unfold doubleBarbell; simp [hu_heavy, hum1_heavy]
        have hmass : mass (doubleBarbell N alpha) t u = heavyWeight t alpha := by
          rw [mass_eq_two (doubleBarbell N alpha) t u
            (fun y h1 h2 => doubleBarbell_zero_off3 alpha t u y h1 h2)
            (zmod_sub_one_ne_add_one3 (by omega) u), hc1, hc2]; ring
        have hK1 : lazyKernel (doubleBarbell N alpha) t u (u + 1) = 1 / 4 := by
          unfold lazyKernel
          have hne : u ≠ u + 1 := by
            intro h; have := congrArg ZMod.val h; rw [hu1_val] at this; omega
          simp [hne, hc1, hmass]
          field_simp
          ring
        have hK2 : lazyKernel (doubleBarbell N alpha) t u (u - 1) = 1 / 4 := by
          unfold lazyKernel
          have hne : u ≠ u - 1 := by
            intro h; have := congrArg ZMod.val h; rw [hum1_val] at this; omega
          simp [hne, hc2, hmass]
          field_simp
          ring
        have hu_pot := arcQuadPot2_eq_of_mem hA'.1 hA'.2
        have hu1_pot : arcQuadPot2 N (u + 1) =
            (((u.val - a : ℕ) : ℝ) + 1) * ((m₂' : ℝ) - (((u.val - a : ℕ) : ℝ) + 1)) /
              (m₂' : ℝ) ^ 2 := by
          rw [arcQuadPot2_eq_of_mem (by omega) (by omega), hu1_val]
          have hadd : ((u.val + 1 - a : ℕ) : ℝ) = ((u.val - a : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : u.val + 1 - a = u.val - a + 1)
          rw [hadd]
        have hum1_pot : arcQuadPot2 N (u - 1) =
            (((u.val - a : ℕ) : ℝ) - 1) * ((m₂' : ℝ) - (((u.val - a : ℕ) : ℝ) - 1)) /
              (m₂' : ℝ) ^ 2 := by
          rw [arcQuadPot2_eq_of_mem (by omega) (by omega), hum1_val]
          have hsub : ((u.val - 1 - a : ℕ) : ℝ) = ((u.val - a : ℕ) : ℝ) - 1 := by
            have hge : 1 ≤ u.val - a := by omega
            have : u.val - 1 - a = u.val - a - 1 := by omega
            rw [this, Nat.cast_sub hge, Nat.cast_one]
          rw [hsub]
        have hcond1 : ¬ (u.val = a ∨ u.val = b) := by omega
        have hcond2 : a < u.val ∧ u.val < b := ⟨by omega, by omega⟩
        simp only [hcond1, ite_false, hcond2, and_self, ite_true]
        rw [hK1, hK2, hu_pot, hu1_pot, hum1_pot]
        have heq : (1 / 4 : ℝ) *
              ((((u.val - a : ℕ) : ℝ) + 1) * ((m₂' : ℝ) - (((u.val - a : ℕ) : ℝ) + 1)) /
                  (m₂' : ℝ) ^ 2 -
                ((u.val - a : ℕ) : ℝ) * ((m₂' : ℝ) - ((u.val - a : ℕ) : ℝ)) / (m₂' : ℝ) ^ 2) +
            (1 / 4 : ℝ) *
              ((((u.val - a : ℕ) : ℝ) - 1) * ((m₂' : ℝ) - (((u.val - a : ℕ) : ℝ) - 1)) /
                  (m₂' : ℝ) ^ 2 -
                ((u.val - a : ℕ) : ℝ) * ((m₂' : ℝ) - ((u.val - a : ℕ) : ℝ)) / (m₂' : ℝ) ^ 2) =
            -1 / (2 * (m₂' : ℝ) ^ 2) := by
          field_simp; ring
        exact heq.ge
  · -- Off A': arcQuadPot2 N u = 0, and arcQuadPot2 ≥ 0 everywhere
    have hcond1 : ¬ (u.val = a ∨ u.val = b) := by omega
    have hcond2 : ¬ (a < u.val ∧ u.val < b) := by omega
    simp only [hcond1, ite_false, hcond2]
    rw [arcQuadPot2_eq_zero_of_not_mem hA', sub_zero, sub_zero]
    exact add_nonneg
      (mul_nonneg (hKnn (u + 1)) (arcQuadPot2_nonneg N (u + 1)))
      (mul_nonneg (hKnn (u - 1)) (arcQuadPot2_nonneg N (u - 1)))

/-- One-step quadratic boundary bound for `A'`:
`lawAt c t x a + lawAt c t x b ≤ 4 * m₂' * (u_{t+1} - u_t) + 2 / m₂'`. -/
theorem lawAt_doubleBarbell_antipode_boundary_le_quad {N : ℕ} [NeZero N] (hN : 24 ≤ N)
    (alpha : ℝ) (t : ℕ) (x : ZMod N) :
    lawAt (doubleBarbell N alpha) t x ((N / 2 : ℕ) : ZMod N) +
      lawAt (doubleBarbell N alpha) t x ((3 * (N / 4) - 1 : ℕ) : ZMod N) ≤
      4 * ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) *
          ((∑ v, lawAt (doubleBarbell N alpha) (t + 1) x v * arcQuadPot2 N v) -
            ∑ u, lawAt (doubleBarbell N alpha) t x u * arcQuadPot2 N u) +
        2 / ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) := by
  have hnn : Nonnegative (doubleBarbell N alpha) := doubleBarbell_nonnegative N alpha
  have hpm : PositiveMass (doubleBarbell N alpha) := fun s z =>
    mass_pos (doubleBarbell N alpha) (by norm_num) hnn
      (doubleBarbell_edgeLowerBound N alpha) s z
  set a := N / 2
  set b := 3 * (N / 4) - 1
  set m₂' := b - a
  have hm₂'4 : 4 ≤ m₂' := by omega
  have hm₂'pos : (0 : ℝ) < (m₂' : ℝ) := by exact_mod_cast (by omega : 0 < m₂')
  have hstep : ∑ v, lawAt (doubleBarbell N alpha) (t + 1) x v * arcQuadPot2 N v =
      ∑ u, lawAt (doubleBarbell N alpha) t x u *
        ∑ v, lazyKernel (doubleBarbell N alpha) (t + 1) u v * arcQuadPot2 N v := by
    simp only [lawAt, timeInhomogLaw]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hstep, ← Finset.sum_sub_distrib]
  have hterm : ∑ u, (if u.val = a ∨ u.val = b then
        lawAt (doubleBarbell N alpha) t x u *
          ((m₂' : ℝ) / (4 * (m₂' : ℝ) ^ 2) - 1 / (2 * (m₂' : ℝ) ^ 2))
      else if a < u.val ∧ u.val < b then
        lawAt (doubleBarbell N alpha) t x u * (-1 / (2 * (m₂' : ℝ) ^ 2))
      else 0) ≤
      ∑ u, (lawAt (doubleBarbell N alpha) t x u *
          ∑ v, lazyKernel (doubleBarbell N alpha) (t + 1) u v * arcQuadPot2 N v -
        lawAt (doubleBarbell N alpha) t x u * arcQuadPot2 N u) := by
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← mul_sub]
    have hmu := lawAt_nonneg (doubleBarbell N alpha) hnn hpm t x u
    have hd := arcQuadPot2_drift_ge hN alpha (t + 1) u
    have hmul := mul_le_mul_of_nonneg_left hd hmu
    split_ifs at hmul ⊢
    · exact hmul
    · exact hmul
    · simpa using hmul
  have hbnd_ne : ((a : ℕ) : ZMod N) ≠ ((b : ℕ) : ZMod N) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have hlower : (lawAt (doubleBarbell N alpha) t x ((a : ℕ) : ZMod N) +
        lawAt (doubleBarbell N alpha) t x ((b : ℕ) : ZMod N)) *
        ((m₂' : ℝ) / (4 * (m₂' : ℝ) ^ 2)) -
      1 / (2 * (m₂' : ℝ) ^ 2) ≤
      ∑ u, (if u.val = a ∨ u.val = b then
        lawAt (doubleBarbell N alpha) t x u *
          ((m₂' : ℝ) / (4 * (m₂' : ℝ) ^ 2) - 1 / (2 * (m₂' : ℝ) ^ 2))
      else if a < u.val ∧ u.val < b then
        lawAt (doubleBarbell N alpha) t x u * (-1 / (2 * (m₂' : ℝ) ^ 2))
      else 0) := by
    have hge_term : ∀ u : ZMod N,
        (if u.val = a ∨ u.val = b then
          lawAt (doubleBarbell N alpha) t x u * ((m₂' : ℝ) / (4 * (m₂' : ℝ) ^ 2))
        else 0) -
        lawAt (doubleBarbell N alpha) t x u * (1 / (2 * (m₂' : ℝ) ^ 2)) ≤
        (if u.val = a ∨ u.val = b then
          lawAt (doubleBarbell N alpha) t x u *
            ((m₂' : ℝ) / (4 * (m₂' : ℝ) ^ 2) - 1 / (2 * (m₂' : ℝ) ^ 2))
        else if a < u.val ∧ u.val < b then
          lawAt (doubleBarbell N alpha) t x u * (-1 / (2 * (m₂' : ℝ) ^ 2))
        else 0) := by
      intro u
      have hmu := lawAt_nonneg (doubleBarbell N alpha) hnn hpm t x u
      split_ifs
      · have : lawAt (doubleBarbell N alpha) t x u * (1 / (2 * (m₂' : ℝ) ^ 2)) =
            -(lawAt (doubleBarbell N alpha) t x u * (-1 / (2 * (m₂' : ℝ) ^ 2))) := by ring
        linarith
      · have : lawAt (doubleBarbell N alpha) t x u * (1 / (2 * (m₂' : ℝ) ^ 2)) =
            -(lawAt (doubleBarbell N alpha) t x u * (-1 / (2 * (m₂' : ℝ) ^ 2))) := by ring
        linarith
      · have : 0 ≤ lawAt (doubleBarbell N alpha) t x u * (1 / (2 * (m₂' : ℝ) ^ 2)) := by
          positivity
        linarith
    have hsum_ge := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hge_term u
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
      lawAt_sum (doubleBarbell N alpha) hpm t x, one_mul] at hsum_ge
    have hval_iff : ∀ u : ZMod N, (u.val = a ∨ u.val = b) ↔
        (u = ((a : ℕ) : ZMod N) ∨ u = ((b : ℕ) : ZMod N)) := by
      intro u
      constructor
      · rintro (h | h)
        · left; apply ZMod.val_injective; rw [h, ZMod.val_natCast_of_lt (by omega)]
        · right; apply ZMod.val_injective; rw [h, ZMod.val_natCast_of_lt (by omega)]
      · rintro (h | h)
        · left; rw [h, ZMod.val_natCast_of_lt (by omega)]
        · right; rw [h, ZMod.val_natCast_of_lt (by omega)]
    have hsum_bdry : (∑ u : ZMod N, if u.val = a ∨ u.val = b then
          lawAt (doubleBarbell N alpha) t x u * ((m₂' : ℝ) / (4 * (m₂' : ℝ) ^ 2))
        else 0) =
        (lawAt (doubleBarbell N alpha) t x ((a : ℕ) : ZMod N) +
          lawAt (doubleBarbell N alpha) t x ((b : ℕ) : ZMod N)) *
          ((m₂' : ℝ) / (4 * (m₂' : ℝ) ^ 2)) := by
      simp_rw [hval_iff]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : Finset.univ.filter
            (fun u : ZMod N => u = ((a : ℕ) : ZMod N) ∨ u = ((b : ℕ) : ZMod N)) =
          {((a : ℕ) : ZMod N), ((b : ℕ) : ZMod N)} := by
        ext u; simp [Finset.mem_insert, Finset.mem_singleton]
      rw [hfilt, Finset.sum_pair hbnd_ne, add_mul]
    linarith [hsum_ge, hsum_bdry]
  have hcomb := le_trans hlower hterm
  have hmul_pos : 0 < 4 * (m₂' : ℝ) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hcomb hmul_pos.le
  have hlhs : 4 * (m₂' : ℝ) *
      ((lawAt (doubleBarbell N alpha) t x ((a : ℕ) : ZMod N) +
          lawAt (doubleBarbell N alpha) t x ((b : ℕ) : ZMod N)) *
          ((m₂' : ℝ) / (4 * (m₂' : ℝ) ^ 2)) -
        1 / (2 * (m₂' : ℝ) ^ 2)) =
      (lawAt (doubleBarbell N alpha) t x ((a : ℕ) : ZMod N) +
        lawAt (doubleBarbell N alpha) t x ((b : ℕ) : ZMod N)) -
      2 / (m₂' : ℝ) := by
    field_simp; ring
  linarith

private theorem antipode_boundary_prob_sum_le_one {N : ℕ} [NeZero N] (hN : 24 ≤ N)
    (alpha : ℝ) (t : ℕ) (x : ZMod N) :
    lawAt (doubleBarbell N alpha) t x ((N / 2 : ℕ) : ZMod N) +
      lawAt (doubleBarbell N alpha) t x ((3 * (N / 4) - 1 : ℕ) : ZMod N) ≤ 1 := by
  have hnn : Nonnegative (doubleBarbell N alpha) := doubleBarbell_nonnegative N alpha
  have hpm : PositiveMass (doubleBarbell N alpha) := fun s z =>
    mass_pos (doubleBarbell N alpha) (by norm_num) hnn
      (doubleBarbell_edgeLowerBound N alpha) s z
  have hbnd_ne : ((N / 2 : ℕ) : ZMod N) ≠ ((3 * (N / 4) - 1 : ℕ) : ZMod N) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have hsub : ({((N / 2 : ℕ) : ZMod N), ((3 * (N / 4) - 1 : ℕ) : ZMod N)} : Finset (ZMod N)) ⊆
      Finset.univ := Finset.subset_univ _
  calc lawAt (doubleBarbell N alpha) t x ((N / 2 : ℕ) : ZMod N) +
        lawAt (doubleBarbell N alpha) t x ((3 * (N / 4) - 1 : ℕ) : ZMod N)
      = ∑ u ∈ ({((N / 2 : ℕ) : ZMod N), ((3 * (N / 4) - 1 : ℕ) : ZMod N)} : Finset (ZMod N)),
          lawAt (doubleBarbell N alpha) t x u := (Finset.sum_pair hbnd_ne).symm
    _ ≤ ∑ u : ZMod N, lawAt (doubleBarbell N alpha) t x u :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
          lawAt_nonneg (doubleBarbell N alpha) hnn hpm t x u
    _ = 1 := lawAt_sum (doubleBarbell N alpha) hpm t x

private theorem inv_heavyWeight_add_one_antitone2 {alpha : ℝ} (halpha : 0 ≤ alpha) :
    ∀ a b : ℕ, a ≤ b →
      (1 : ℝ) / (heavyWeight b alpha + 1) ≤ (1 : ℝ) / (heavyWeight a alpha + 1) := by
  intro a b hab
  have hpos : 0 < heavyWeight a alpha + 1 := by linarith [heavyWeight_pos a alpha]
  exact one_div_le_one_div_of_le hpos (add_le_add (heavyWeight_mono halpha hab) le_rfl)

private theorem sum_inv_heavyWeight_le2 {alpha : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight t alpha + 1) ≤
      1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha) := by
  calc ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight t alpha + 1)
      ≤ ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) ^ alpha + 1) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hpos : 0 < (t : ℝ) ^ alpha + 1 := by positivity
        exact one_div_le_one_div_of_le hpos (add_le_add (le_max_right _ _) le_rfl)
    _ ≤ 1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha) :=
        EJP.Lib.Analysis.sum_inv_rpow_add_one_le halpha0 halpha1 T

private theorem sum_inv_heavyWeight_succ_le2 {alpha : ℝ} (halpha0 : 0 < alpha)
    (halpha1 : alpha < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1) ≤
      1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha) := by
  calc ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1)
      ≤ ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight t alpha + 1) :=
        Finset.sum_le_sum fun t _ =>
          inv_heavyWeight_add_one_antitone2 halpha0.le t (t + 1) (Nat.le_succ t)
    _ ≤ 1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha) := sum_inv_heavyWeight_le2 halpha0 halpha1 T

/-- Weighted boundary occupation bound for the antipodal heavy arc `A'` (`N ≥ 24`, `0 < α < 1`). -/
theorem doubleBarbell_antipode_occupation_le {N : ℕ} [NeZero N] (hN : 24 ≤ N)
    {alpha : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (x : ZMod N) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        (lawAt (doubleBarbell N alpha) t x ((N / 2 : ℕ) : ZMod N) +
          lawAt (doubleBarbell N alpha) t x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
          (heavyWeight (t + 1) alpha + 1) ≤
      (1 + ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
        ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) +
        (2 / ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ)) * (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha)) := by
  set m₂ := 3 * (N / 4) - N / 2
  set m₂' := 3 * (N / 4) - 1 - N / 2
  have hm₂5 : 5 ≤ m₂ := by omega
  have hm₂'4 : 4 ≤ m₂' := by omega
  have hm₂pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : 0 < m₂)
  have hm₂'pos : (0 : ℝ) < (m₂' : ℝ) := by exact_mod_cast (by omega : 0 < m₂')
  have h1α : 0 < 1 - alpha := sub_pos.mpr halpha1
  have hinit_nonneg : 0 ≤ (m₂ : ℝ) ^ (1 - alpha) +
      (2 / (m₂' : ℝ)) * (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha)) := by positivity
  by_cases hTm : T ≤ m₂
  · have hsum1 : ∑ t ∈ Finset.range T,
        (lawAt (doubleBarbell N alpha) t x ((N / 2 : ℕ) : ZMod N) +
          lawAt (doubleBarbell N alpha) t x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
          (heavyWeight (t + 1) alpha + 1) ≤
        ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have hwpos : 0 < heavyWeight (t + 1) alpha + 1 := by linarith [heavyWeight_pos (t + 1) alpha]
      exact div_le_div_of_nonneg_right (antipode_boundary_prob_sum_le_one hN alpha t x) hwpos.le
    have hpow : (T : ℝ) ^ (1 - alpha) ≤ (m₂ : ℝ) ^ (1 - alpha) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hTm) h1α.le
    have hsum2 : ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1) ≤
        1 + (m₂ : ℝ) ^ (1 - alpha) / (1 - alpha) :=
      le_trans (sum_inv_heavyWeight_succ_le2 halpha0 halpha1 T)
        (add_le_add le_rfl (div_le_div_of_nonneg_right hpow h1α.le))
    linarith [le_trans hsum1 hsum2, hinit_nonneg]
  · have hm_lt : m₂ < T := Nat.lt_of_not_ge hTm
    have hTsplit : T = m₂ + (T - m₂) := (Nat.add_sub_cancel' hm_lt.le).symm
    have hsplit : ∑ t ∈ Finset.range T,
          (lawAt (doubleBarbell N alpha) t x ((N / 2 : ℕ) : ZMod N) +
            lawAt (doubleBarbell N alpha) t x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
            (heavyWeight (t + 1) alpha + 1) =
        (∑ t ∈ Finset.range m₂,
          (lawAt (doubleBarbell N alpha) t x ((N / 2 : ℕ) : ZMod N) +
            lawAt (doubleBarbell N alpha) t x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
            (heavyWeight (t + 1) alpha + 1)) +
        (∑ k ∈ Finset.range (T - m₂),
          (lawAt (doubleBarbell N alpha) (m₂ + k) x ((N / 2 : ℕ) : ZMod N) +
            lawAt (doubleBarbell N alpha) (m₂ + k) x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
            (heavyWeight (m₂ + k + 1) alpha + 1)) := by
      conv_lhs => rw [hTsplit, Finset.sum_range_add]
    rw [hsplit]
    have hpart1 : ∑ t ∈ Finset.range m₂,
          (lawAt (doubleBarbell N alpha) t x ((N / 2 : ℕ) : ZMod N) +
            lawAt (doubleBarbell N alpha) t x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
            (heavyWeight (t + 1) alpha + 1) ≤
        1 + (m₂ : ℝ) ^ (1 - alpha) / (1 - alpha) := by
      calc ∑ t ∈ Finset.range m₂,
            (lawAt (doubleBarbell N alpha) t x ((N / 2 : ℕ) : ZMod N) +
              lawAt (doubleBarbell N alpha) t x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
              (heavyWeight (t + 1) alpha + 1)
          ≤ ∑ t ∈ Finset.range m₂, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hwpos : 0 < heavyWeight (t + 1) alpha + 1 := by
              linarith [heavyWeight_pos (t + 1) alpha]
            exact div_le_div_of_nonneg_right
              (antipode_boundary_prob_sum_le_one hN alpha t x) hwpos.le
        _ ≤ 1 + (m₂ : ℝ) ^ (1 - alpha) / (1 - alpha) :=
            sum_inv_heavyWeight_succ_le2 halpha0 halpha1 m₂
    let w : ℕ → ℝ := fun k => 1 / (heavyWeight (m₂ + k + 1) alpha + 1)
    let u : ℕ → ℝ := fun k => ∑ v, lawAt (doubleBarbell N alpha) (m₂ + k) x v * arcQuadPot2 N v
    have hnn : Nonnegative (doubleBarbell N alpha) := doubleBarbell_nonnegative N alpha
    have hpm : PositiveMass (doubleBarbell N alpha) := fun s z =>
      mass_pos (doubleBarbell N alpha) (by norm_num) hnn
        (doubleBarbell_edgeLowerBound N alpha) s z
    have hw_nonneg : ∀ k, 0 ≤ w k := fun k => by
      dsimp [w]; have := heavyWeight_pos (m₂ + k + 1) alpha; positivity
    have hw_anti : ∀ a b, a ≤ b → w b ≤ w a := fun a b hab =>
      inv_heavyWeight_add_one_antitone2 halpha0.le (m₂ + a + 1) (m₂ + b + 1) (by omega)
    have hu_nonneg : ∀ k, 0 ≤ u k := fun k => Finset.sum_nonneg fun v _ =>
      mul_nonneg (lawAt_nonneg (doubleBarbell N alpha) hnn hpm (m₂ + k) x v) (arcQuadPot2_nonneg N v)
    have hu_le : ∀ k, u k ≤ 1 / 4 := fun k => by
      calc u k ≤ ∑ v, lawAt (doubleBarbell N alpha) (m₂ + k) x v * (1 / 4) := by
            refine Finset.sum_le_sum fun v _ => ?_
            exact mul_le_mul_of_nonneg_left (arcQuadPot2_le_quarter hN v)
              (lawAt_nonneg (doubleBarbell N alpha) hnn hpm (m₂ + k) x v)
        _ = (∑ v, lawAt (doubleBarbell N alpha) (m₂ + k) x v) * (1 / 4) := (Finset.sum_mul _ _ _).symm
        _ = 1 / 4 := by rw [lawAt_sum (doubleBarbell N alpha) hpm (m₂ + k) x, one_mul]
    have hquad_step : ∀ k,
        (lawAt (doubleBarbell N alpha) (m₂ + k) x ((N / 2 : ℕ) : ZMod N) +
          lawAt (doubleBarbell N alpha) (m₂ + k) x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
          (heavyWeight (m₂ + k + 1) alpha + 1) ≤
        4 * (m₂' : ℝ) * (w k * (u (k + 1) - u k)) + (2 / (m₂' : ℝ)) * w k := by
      intro k
      have hq := lawAt_doubleBarbell_antipode_boundary_le_quad hN alpha (m₂ + k) x
      have hmul := mul_le_mul_of_nonneg_left hq (hw_nonneg k)
      have heq1 : w k * (lawAt (doubleBarbell N alpha) (m₂ + k) x ((N / 2 : ℕ) : ZMod N) +
          lawAt (doubleBarbell N alpha) (m₂ + k) x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) =
          (lawAt (doubleBarbell N alpha) (m₂ + k) x ((N / 2 : ℕ) : ZMod N) +
            lawAt (doubleBarbell N alpha) (m₂ + k) x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
            (heavyWeight (m₂ + k + 1) alpha + 1) := by
        dsimp [w]; ring
      have heq2 : u (k + 1) = ∑ v, lawAt (doubleBarbell N alpha) (m₂ + k + 1) x v * arcQuadPot2 N v := by
        dsimp [u]; rw [Nat.add_assoc]
      rw [heq1, ← heq2] at hmul
      linarith
    have hpart2_sum : ∑ k ∈ Finset.range (T - m₂),
          (lawAt (doubleBarbell N alpha) (m₂ + k) x ((N / 2 : ℕ) : ZMod N) +
            lawAt (doubleBarbell N alpha) (m₂ + k) x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
            (heavyWeight (m₂ + k + 1) alpha + 1) ≤
        4 * (m₂' : ℝ) * (∑ k ∈ Finset.range (T - m₂), w k * (u (k + 1) - u k)) +
          (2 / (m₂' : ℝ)) * (∑ k ∈ Finset.range (T - m₂), w k) := by
      calc ∑ k ∈ Finset.range (T - m₂),
            (lawAt (doubleBarbell N alpha) (m₂ + k) x ((N / 2 : ℕ) : ZMod N) +
              lawAt (doubleBarbell N alpha) (m₂ + k) x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
              (heavyWeight (m₂ + k + 1) alpha + 1)
          ≤ ∑ k ∈ Finset.range (T - m₂),
              (4 * (m₂' : ℝ) * (w k * (u (k + 1) - u k)) + (2 / (m₂' : ℝ)) * w k) :=
            Finset.sum_le_sum fun k _ => hquad_step k
        _ = 4 * (m₂' : ℝ) * (∑ k ∈ Finset.range (T - m₂), w k * (u (k + 1) - u k)) +
              (2 / (m₂' : ℝ)) * (∑ k ∈ Finset.range (T - m₂), w k) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have habel : ∑ k ∈ Finset.range (T - m₂), w k * (u (k + 1) - u k) ≤ (1 / 4) * w 0 :=
      sum_mul_sub_le hw_nonneg (fun t => hw_anti t (t + 1) (Nat.le_succ t))
        hu_nonneg hu_le (T - m₂)
    have hw0_bound : 4 * (m₂' : ℝ) * ((1 / 4) * w 0) ≤ (m₂ : ℝ) ^ (1 - alpha) := by
      have hm₂'_le : (m₂' : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast (by omega : m₂' ≤ m₂)
      have hw0_le : w 0 ≤ (m₂ : ℝ) ^ (-alpha) := by
        dsimp [w]
        have hm1 : 1 ≤ m₂ := by omega
        have hmono : (1 : ℝ) / (heavyWeight (m₂ + 0 + 1) alpha + 1) ≤
            1 / (heavyWeight m₂ alpha + 1) :=
          inv_heavyWeight_add_one_antitone2 halpha0.le m₂ (m₂ + 0 + 1) (by omega)
        have hhw : heavyWeight m₂ alpha = (m₂ : ℝ) ^ alpha := heavyWeight_eq_rpow hm1 halpha0.le
        have hmrpos : 0 < (m₂ : ℝ) ^ alpha := Real.rpow_pos_of_pos hm₂pos alpha
        calc 1 / (heavyWeight (m₂ + 0 + 1) alpha + 1)
            ≤ 1 / (heavyWeight m₂ alpha + 1) := hmono
          _ = 1 / ((m₂ : ℝ) ^ alpha + 1) := by rw [hhw]
          _ ≤ 1 / (m₂ : ℝ) ^ alpha := one_div_le_one_div_of_le hmrpos (by linarith)
          _ = (m₂ : ℝ) ^ (-alpha) := by rw [Real.rpow_neg hm₂pos.le, one_div]
      calc 4 * (m₂' : ℝ) * ((1 / 4) * w 0)
          = (m₂' : ℝ) * w 0 := by ring
        _ ≤ (m₂ : ℝ) * (m₂ : ℝ) ^ (-alpha) := mul_le_mul hm₂'_le hw0_le (hw_nonneg 0) hm₂pos.le
        _ = (m₂ : ℝ) ^ (1 : ℝ) * (m₂ : ℝ) ^ (-alpha) := by rw [Real.rpow_one]
        _ = (m₂ : ℝ) ^ (1 - alpha) := by rw [← Real.rpow_add hm₂pos, sub_eq_add_neg]
    have habel_term : 4 * (m₂' : ℝ) * (∑ k ∈ Finset.range (T - m₂), w k * (u (k + 1) - u k)) ≤
        (m₂ : ℝ) ^ (1 - alpha) :=
      le_trans (mul_le_mul_of_nonneg_left habel (by positivity)) hw0_bound
    have hw_sum : ∑ k ∈ Finset.range (T - m₂), w k ≤ 1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha) := by
      have hshift_eq : ∑ k ∈ Finset.range (T - m₂), w k ≤
          ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1) := by
        have hsum_full : ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1) =
            (∑ t ∈ Finset.range m₂, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1)) +
              ∑ k ∈ Finset.range (T - m₂), w k := by
          conv_lhs => rw [hTsplit, Finset.sum_range_add]
        have hnonneg1 : 0 ≤ ∑ t ∈ Finset.range m₂, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1) :=
          Finset.sum_nonneg fun t _ => by
            have := heavyWeight_pos (t + 1) alpha; positivity
        linarith
      exact le_trans hshift_eq (sum_inv_heavyWeight_succ_le2 halpha0 halpha1 T)
    have hpart2 : ∑ k ∈ Finset.range (T - m₂),
          (lawAt (doubleBarbell N alpha) (m₂ + k) x ((N / 2 : ℕ) : ZMod N) +
            lawAt (doubleBarbell N alpha) (m₂ + k) x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
            (heavyWeight (m₂ + k + 1) alpha + 1) ≤
        (m₂ : ℝ) ^ (1 - alpha) +
          (2 / (m₂' : ℝ)) * (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha)) :=
      le_trans hpart2_sum (add_le_add habel_term
        (mul_le_mul_of_nonneg_left hw_sum (by positivity)))
    linarith [hpart1, hpart2]

/-- Combined lower bound on `∑ u, lawAt (doubleBarbell N alpha) T (N / 2) u * barbellPot N u`. -/
theorem lawAt_doubleBarbell_antipode_pot_ge {N : ℕ} [NeZero N] (hN : 24 ≤ N)
    {alpha : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (T : ℕ) :
    1 - (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
        ((1 + ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
          ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) +
          (2 / ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ)) * (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha))) ≤
      ∑ u, lawAt (doubleBarbell N alpha) T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u := by
  have hnn : Nonnegative (doubleBarbell N alpha) := doubleBarbell_nonnegative N alpha
  have hpm : PositiveMass (doubleBarbell N alpha) := fun s z =>
    mass_pos (doubleBarbell N alpha) (by norm_num) hnn
      (doubleBarbell_edgeLowerBound N alpha) s z
  have hLpos : (0 : ℝ) < (((N / 4) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < (N / 4) / 2)
  have hpot := lawAt_doubleBarbell_antipodePot_le hN alpha ((N / 2 : ℕ) : ZMod N) T
  have hanti0 : antipodePot N ((N / 2 : ℕ) : ZMod N) = 0 := by
    unfold antipodePot
    rw [barbellPot2_antipode hN, sub_self]
  rw [hanti0, zero_add] at hpot
  have hocc := doubleBarbell_antipode_occupation_le hN halpha0 halpha1 ((N / 2 : ℕ) : ZMod N) T
  have hsum_eq : ∑ t ∈ Finset.range T,
        (lawAt (doubleBarbell N alpha) t ((N / 2 : ℕ) : ZMod N) ((N / 2 : ℕ) : ZMod N) +
          lawAt (doubleBarbell N alpha) t ((N / 2 : ℕ) : ZMod N) ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
          (2 * (((N / 4) / 2 : ℕ) : ℝ) * (heavyWeight (t + 1) alpha + 1)) =
      (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
        ∑ t ∈ Finset.range T,
          (lawAt (doubleBarbell N alpha) t ((N / 2 : ℕ) : ZMod N) ((N / 2 : ℕ) : ZMod N) +
            lawAt (doubleBarbell N alpha) t ((N / 2 : ℕ) : ZMod N) ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
            (heavyWeight (t + 1) alpha + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp
  rw [hsum_eq] at hpot
  have hpot_bound := le_trans hpot (mul_le_mul_of_nonneg_left hocc (by positivity))
  have hle_barbellPot : ∑ u, lawAt (doubleBarbell N alpha) T ((N / 2 : ℕ) : ZMod N) u *
        barbellPot2 N u ≤
      ∑ u, lawAt (doubleBarbell N alpha) T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u := by
    refine Finset.sum_le_sum fun u _ => ?_
    exact mul_le_mul_of_nonneg_left (barbellPot2_le_barbellPot hN u)
      (lawAt_nonneg (doubleBarbell N alpha) hnn hpm T ((N / 2 : ℕ) : ZMod N) u)
  have hcomp : ∑ u, lawAt (doubleBarbell N alpha) T ((N / 2 : ℕ) : ZMod N) u * antipodePot N u =
      1 - ∑ u, lawAt (doubleBarbell N alpha) T ((N / 2 : ℕ) : ZMod N) u * barbellPot2 N u := by
    have hsplit : ∀ u, lawAt (doubleBarbell N alpha) T ((N / 2 : ℕ) : ZMod N) u * antipodePot N u =
        lawAt (doubleBarbell N alpha) T ((N / 2 : ℕ) : ZMod N) u -
          lawAt (doubleBarbell N alpha) T ((N / 2 : ℕ) : ZMod N) u * barbellPot2 N u := by
      intro u; unfold antipodePot; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, lawAt_sum (doubleBarbell N alpha) hpm T _]
  linarith

end EJP.Lib.FinGraph.Cycle
