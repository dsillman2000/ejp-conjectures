module

public import EJP.Lib.FinGraph.DoubleBarbellPotential
public import EJP.Lib.Analysis.WeightedOccupation
public import EJP.Lib.Analysis.PowerSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

open scoped BigOperators
open EJP.Lib.Probability

public section

namespace EJP.Lib.FinGraph.Cycle

/-!
# Antipode potential and occupation bounds for the double-barbell family

For `N ≥ 24`, let `a = N / 2`, `b = 3 * (N / 4) - 1`, `m₂ = b - a ≥ 4`, and `L = (N / 4) / 2 ≥ 3`.
This file mirrors `DoubleBarbellPotential`, `DoubleBarbellQuad`, and `DoubleBarbellOccupation`
on the antipodal heavy arc `A' = {a, ..., b}`:

* `barbellPot2 N u`: equals `1` on `A'`, ramps linearly to `0` over `L` steps into each
  bridge, and vanishes outside `[a - L, b + L]`. Everywhere `barbellPot2 N u ≤ barbellPot N u`.
* `antipodePot_drift_le`: one-step drift bound for `1 - barbellPot2 N`.
* `doubleBarbell_antipode_occupation_le`: weighted boundary occupation bound at `a` and `b`.
* `lawAt_doubleBarbell_antipode_pot_ge`: lower bound on `∑ u, lawAt c T (N / 2) u * barbellPot N u`.
-/

/-- The antipodal cut potential on `ZMod N` for `N ≥ 24`: `1` on `A' = [N/2, 3*(N/4)-1]`,
linearly ramping down to `0` over `L = (N/4)/2` steps on each side. -/
@[expose] noncomputable def barbellPot2 (N : ℕ) (u : ZMod N) : ℝ :=
  let a := N / 2
  let b := 3 * (N / 4) - 1
  let L := (N / 4) / 2
  if a ≤ u.val ∧ u.val ≤ b then 1
  else if a - L < u.val ∧ u.val < a then ((u.val - (a - L) : ℕ) : ℝ) / (L : ℝ)
  else if b < u.val ∧ u.val < b + L then ((b + L - u.val : ℕ) : ℝ) / (L : ℝ)
  else 0

theorem barbellPot2_nonneg (N : ℕ) (u : ZMod N) : 0 ≤ barbellPot2 N u := by
  unfold barbellPot2
  dsimp only
  split_ifs <;> positivity

theorem barbellPot2_le_one {N : ℕ} (hN : 24 ≤ N) (u : ZMod N) :
    barbellPot2 N u ≤ 1 := by
  have hLpos : (0 : ℝ) < ((N / 4) / 2 : ℕ) := by exact_mod_cast (by omega : 0 < (N / 4) / 2)
  unfold barbellPot2
  dsimp only
  split_ifs with h1 h2 h3
  · exact le_rfl
  · rw [div_le_one hLpos]
    exact_mod_cast (by omega : u.val - (N / 2 - (N / 4) / 2) ≤ (N / 4) / 2)
  · rw [div_le_one hLpos]
    exact_mod_cast (by omega : 3 * (N / 4) - 1 + (N / 4) / 2 - u.val ≤ (N / 4) / 2)
  · norm_num

theorem barbellPot2_antipode {N : ℕ} [NeZero N] (hN : 24 ≤ N) :
    barbellPot2 N ((N / 2 : ℕ) : ZMod N) = 1 := by
  unfold barbellPot2
  dsimp only
  rw [ZMod.val_natCast_of_lt (by omega : N / 2 < N)]
  simp [show N / 2 ≤ N / 2 ∧ N / 2 ≤ 3 * (N / 4) - 1 by omega]

theorem barbellPot2_le_barbellPot {N : ℕ} [NeZero N] (hN : 24 ≤ N) (u : ZMod N) :
    barbellPot2 N u ≤ barbellPot N u := by
  by_cases hmem : N / 2 - (N / 4) / 2 ≤ u.val ∧ u.val ≤ 3 * (N / 4) - 1 + (N / 4) / 2
  · have h1 : barbellPot N u = 1 := by
      apply barbellPot_eq_one_of_mem (by omega)
      · omega
      · omega
    rw [h1]
    exact barbellPot2_le_one hN u
  · have h0 : barbellPot2 N u = 0 := by
      unfold barbellPot2
      dsimp only
      split_ifs with h1 h2 h3
      · exfalso; exact hmem (by omega)
      · exfalso; exact hmem (by omega)
      · exfalso; exact hmem (by omega)
      · rfl
    rw [h0]
    exact barbellPot_nonneg N u

/-- Complement of `barbellPot2`, vanishing on `A'`. -/
@[expose] noncomputable def antipodePot (N : ℕ) (u : ZMod N) : ℝ :=
  1 - barbellPot2 N u

theorem antipodePot_nonneg {N : ℕ} (hN : 24 ≤ N) (u : ZMod N) : 0 ≤ antipodePot N u :=
  sub_nonneg.mpr (barbellPot2_le_one hN u)

theorem antipodePot_le_one (N : ℕ) (u : ZMod N) : antipodePot N u ≤ 1 :=
  sub_le_self 1 (barbellPot2_nonneg N u)

private theorem zmod_sub_one_ne_add_one2 {N : ℕ} (hN : 3 ≤ N) (x : ZMod N) :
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

private theorem zmod_add_one_val2 {N : ℕ} [NeZero N] {u : ZMod N} (hu : u.val + 1 < N) :
    (u + 1).val = u.val + 1 := by
  have h : u + 1 = ((u.val + 1 : ℕ) : ZMod N) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast_of_lt hu]

private theorem zmod_sub_one_val2 {N : ℕ} [NeZero N] {u : ZMod N} (hu : 0 < u.val) :
    (u - 1).val = u.val - 1 := by
  have h : u - 1 = ((u.val - 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub hu, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast_of_lt (by have := ZMod.val_lt u; omega)]

private theorem doubleBarbell_zero_off2 {N : ℕ} (alpha : ℝ) (t : ℕ) (x y : ZMod N)
    (h1 : y ≠ x + 1) (h2 : y ≠ x - 1) :
    doubleBarbell N alpha t x y = 0 := by
  unfold doubleBarbell
  have hnot : ¬ (y - x = 1 ∨ x - y = 1) := by
    rintro (h | h)
    · exact h1 (by linear_combination h)
    · exact h2 (by linear_combination -h)
  simp [hnot]

private theorem antipodePot_eq_zero_of_mem {N : ℕ} {u : ZMod N}
    (h1 : N / 2 ≤ u.val) (h2 : u.val ≤ 3 * (N / 4) - 1) :
    antipodePot N u = 0 := by
  unfold antipodePot barbellPot2
  dsimp only
  simp [h1, h2]

private theorem antipodePot_eq_left_of_mem {N : ℕ} {u : ZMod N}
    (h1 : N / 2 - (N / 4) / 2 < u.val) (h2 : u.val < N / 2) :
    antipodePot N u =
      1 - ((u.val - (N / 2 - (N / 4) / 2) : ℕ) : ℝ) / (((N / 4) / 2 : ℕ) : ℝ) := by
  unfold antipodePot barbellPot2
  dsimp only
  have hnot : ¬ (N / 2 ≤ u.val ∧ u.val ≤ 3 * (N / 4) - 1) := by omega
  simp [hnot, h1, h2]

private theorem antipodePot_eq_right_of_mem {N : ℕ} {u : ZMod N}
    (h1 : 3 * (N / 4) - 1 < u.val) (h2 : u.val < 3 * (N / 4) - 1 + (N / 4) / 2) :
    antipodePot N u =
      1 - ((3 * (N / 4) - 1 + (N / 4) / 2 - u.val : ℕ) : ℝ) / (((N / 4) / 2 : ℕ) : ℝ) := by
  unfold antipodePot barbellPot2
  dsimp only
  have hnot1 : ¬ (N / 2 ≤ u.val ∧ u.val ≤ 3 * (N / 4) - 1) := by omega
  have hnot2 : ¬ (N / 2 - (N / 4) / 2 < u.val ∧ u.val < N / 2) := by omega
  simp [hnot1, hnot2, h1, h2]

private theorem antipodePot_eq_one_of_le {N : ℕ} (hN : 24 ≤ N) {u : ZMod N}
    (h : u.val ≤ N / 2 - (N / 4) / 2 ∨ 3 * (N / 4) - 1 + (N / 4) / 2 ≤ u.val) :
    antipodePot N u = 1 := by
  unfold antipodePot barbellPot2
  dsimp only
  have hnot1 : ¬ (N / 2 ≤ u.val ∧ u.val ≤ 3 * (N / 4) - 1) := by omega
  have hnot2 : ¬ (N / 2 - (N / 4) / 2 < u.val ∧ u.val < N / 2) := by omega
  have hnot3 : ¬ (3 * (N / 4) - 1 < u.val ∧ u.val < 3 * (N / 4) - 1 + (N / 4) / 2) := by omega
  simp [hnot1, hnot2, hnot3]

/-- One-step drift bound for `antipodePot N` under `lazyKernel (doubleBarbell N alpha) t`. -/
theorem antipodePot_drift_le {N : ℕ} [NeZero N] (hN : 24 ≤ N) (alpha : ℝ) (t : ℕ)
    (u : ZMod N) :
    (∑ v, lazyKernel (doubleBarbell N alpha) t u v * antipodePot N v) - antipodePot N u ≤
      if u.val = N / 2 ∨ u.val = 3 * (N / 4) - 1 then
        1 / (2 * (((N / 4) / 2 : ℕ) : ℝ) * (heavyWeight t alpha + 1))
      else 0 := by
  have hpm : PositiveMass (doubleBarbell N alpha) := fun s x =>
    mass_pos (doubleBarbell N alpha) (by norm_num) (doubleBarbell_nonnegative N alpha)
      (doubleBarbell_edgeLowerBound N alpha) s x
  have hnn : Nonnegative (doubleBarbell N alpha) := doubleBarbell_nonnegative N alpha
  have hKnn : ∀ v, 0 ≤ lazyKernel (doubleBarbell N alpha) t u v := fun v =>
    lazyKernel_nonneg (doubleBarbell N alpha) hnn t u v (hpm t u)
  set a := N / 2
  set b := 3 * (N / 4) - 1
  set L := (N / 4) / 2
  have hLpos : 1 ≤ L := by omega
  have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hwpos : 0 < heavyWeight t alpha := heavyWeight_pos t alpha
  by_cases hA' : a ≤ u.val ∧ u.val ≤ b
  · -- Case 1: u ∈ A'
    rw [lazyKernel_drift_eq (by omega) (doubleBarbell N alpha)
      (fun s x y h1 h2 => doubleBarbell_zero_off2 alpha s x y h1 h2) hpm t (antipodePot N) u]
    have hu_pot : antipodePot N u = 0 := antipodePot_eq_zero_of_mem hA'.1 hA'.2
    have hu1_val : (u + 1).val = u.val + 1 := zmod_add_one_val2 (by omega)
    have hum1_val : (u - 1).val = u.val - 1 := zmod_sub_one_val2 (by omega)
    by_cases hua : u.val = a
    · -- Left boundary u.val = a
      have hu_heavy : heavyVertex N u := by right; right; omega
      have hu1_heavy : heavyVertex N (u + 1) := by right; right; omega
      have hum1_not : ¬ heavyVertex N (u - 1) := by
        unfold heavyVertex; omega
      have hadj1 : (u + 1) - u = 1 ∨ u - (u + 1) = 1 := Or.inl (by ring)
      have hadj2 : (u - 1) - u = 1 ∨ u - (u - 1) = 1 := Or.inr (by ring)
      have hc1 : doubleBarbell N alpha t u (u + 1) = (1 / 2) * heavyWeight t alpha := by
        unfold doubleBarbell; simp [hu_heavy, hu1_heavy]
      have hc2 : doubleBarbell N alpha t u (u - 1) = 1 / 2 := by
        unfold doubleBarbell; simp [hum1_not]
      have hmass : mass (doubleBarbell N alpha) t u = (1 / 2) * (heavyWeight t alpha + 1) := by
        rw [mass_eq_two (doubleBarbell N alpha) t u
          (fun y h1 h2 => doubleBarbell_zero_off2 alpha t u y h1 h2)
          (zmod_sub_one_ne_add_one2 (by omega) u), hc1, hc2]; ring
      have hK2 : lazyKernel (doubleBarbell N alpha) t u (u - 1) =
          1 / (2 * (heavyWeight t alpha + 1)) := by
        unfold lazyKernel
        have hne : u ≠ u - 1 := by
          intro h; have := congrArg ZMod.val h; rw [hum1_val] at this; omega
        simp [hne, hc2, hmass]
        field_simp
      have hu1_pot : antipodePot N (u + 1) = 0 :=
        antipodePot_eq_zero_of_mem (by omega) (by omega)
      have hum1_pot : antipodePot N (u - 1) = 1 / (L : ℝ) := by
        rw [antipodePot_eq_left_of_mem (by omega) (by omega), hum1_val, hua]
        have hsub : ((a - 1 - (a - L) : ℕ) : ℝ) = (L : ℝ) - 1 := by
          have : a - 1 - (a - L) = L - 1 := by omega
          rw [this, Nat.cast_sub hLpos, Nat.cast_one]
        change 1 - ((a - 1 - (a - L) : ℕ) : ℝ) / (L : ℝ) = 1 / (L : ℝ)
        rw [hsub]
        field_simp
        ring
      have hcond : u.val = a ∨ u.val = b := Or.inl hua
      simp only [hcond, ite_true, hu_pot, hu1_pot, hum1_pot, sub_zero, mul_zero, zero_add, hK2]
      have heq : 1 / (2 * (heavyWeight t alpha + 1)) * (1 / (L : ℝ)) =
          1 / (2 * (L : ℝ) * (heavyWeight t alpha + 1)) := by
        field_simp
      exact heq.le
    · by_cases hub : u.val = b
      · -- Right boundary u.val = b
        have hu_heavy : heavyVertex N u := by right; right; omega
        have hum1_heavy : heavyVertex N (u - 1) := by right; right; omega
        have hu1_not : ¬ heavyVertex N (u + 1) := by
          unfold heavyVertex; omega
        have hc1 : doubleBarbell N alpha t u (u + 1) = 1 / 2 := by
          unfold doubleBarbell; simp [hu1_not]
        have hc2 : doubleBarbell N alpha t u (u - 1) = (1 / 2) * heavyWeight t alpha := by
          unfold doubleBarbell; simp [hu_heavy, hum1_heavy]
        have hmass : mass (doubleBarbell N alpha) t u = (1 / 2) * (heavyWeight t alpha + 1) := by
          rw [mass_eq_two (doubleBarbell N alpha) t u
            (fun y h1 h2 => doubleBarbell_zero_off2 alpha t u y h1 h2)
            (zmod_sub_one_ne_add_one2 (by omega) u), hc1, hc2]; ring
        have hK1 : lazyKernel (doubleBarbell N alpha) t u (u + 1) =
            1 / (2 * (heavyWeight t alpha + 1)) := by
          unfold lazyKernel
          have hne : u ≠ u + 1 := by
            intro h; have := congrArg ZMod.val h; rw [hu1_val] at this; omega
          simp [hne, hc1, hmass]
          field_simp
        have hum1_pot : antipodePot N (u - 1) = 0 :=
          antipodePot_eq_zero_of_mem (by omega) (by omega)
        have hu1_pot : antipodePot N (u + 1) = 1 / (L : ℝ) := by
          rw [antipodePot_eq_right_of_mem (by omega) (by omega), hu1_val, hub]
          change 1 - ((b + L - (b + 1) : ℕ) : ℝ) / (L : ℝ) = 1 / (L : ℝ)
          have hsub : ((b + L - (b + 1) : ℕ) : ℝ) = (L : ℝ) - 1 := by
            have : b + L - (b + 1) = L - 1 := by omega
            rw [this, Nat.cast_sub hLpos, Nat.cast_one]
          rw [hsub]
          field_simp
          ring
        have hcond : u.val = a ∨ u.val = b := Or.inr hub
        simp only [hcond, ite_true, hu_pot, hu1_pot, hum1_pot, sub_zero, mul_zero, add_zero, hK1]
        have heq : 1 / (2 * (heavyWeight t alpha + 1)) * (1 / (L : ℝ)) =
            1 / (2 * (L : ℝ) * (heavyWeight t alpha + 1)) := by
          field_simp
        exact heq.le
      · -- Interior of A'
        have hu1_pot : antipodePot N (u + 1) = 0 :=
          antipodePot_eq_zero_of_mem (by omega) (by omega)
        have hum1_pot : antipodePot N (u - 1) = 0 :=
          antipodePot_eq_zero_of_mem (by omega) (by omega)
        have hcond : ¬ (u.val = a ∨ u.val = b) := by omega
        simp [hcond, hu_pot, hu1_pot, hum1_pot]
  · -- Case 2: u ∉ A'
    have hcond : ¬ (u.val = a ∨ u.val = b) := by omega
    simp only [hcond, ite_false]
    by_cases hL1 : a - L < u.val ∧ u.val < a
    · -- Left bridge ramp
      rw [lazyKernel_drift_eq (by omega) (doubleBarbell N alpha)
        (fun s x y h1 h2 => doubleBarbell_zero_off2 alpha s x y h1 h2) hpm t (antipodePot N) u]
      have hu_not : ¬ heavyVertex N u := by unfold heavyVertex; omega
      have hu1_val : (u + 1).val = u.val + 1 := zmod_add_one_val2 (by omega)
      have hum1_val : (u - 1).val = u.val - 1 := zmod_sub_one_val2 (by omega)
      have hc1 : doubleBarbell N alpha t u (u + 1) = 1 / 2 := by
        unfold doubleBarbell; simp [hu_not]
      have hc2 : doubleBarbell N alpha t u (u - 1) = 1 / 2 := by
        unfold doubleBarbell; simp [hu_not]
      have hmass : mass (doubleBarbell N alpha) t u = 1 := by
        rw [mass_eq_two (doubleBarbell N alpha) t u
          (fun y h1 h2 => doubleBarbell_zero_off2 alpha t u y h1 h2)
          (zmod_sub_one_ne_add_one2 (by omega) u), hc1, hc2]; norm_num
      have hK1 : lazyKernel (doubleBarbell N alpha) t u (u + 1) = 1 / 4 := by
        unfold lazyKernel
        have hne : u ≠ u + 1 := by
          intro h; have := congrArg ZMod.val h; rw [hu1_val] at this; omega
        simp [hne, hc1, hmass]; norm_num
      have hK2 : lazyKernel (doubleBarbell N alpha) t u (u - 1) = 1 / 4 := by
        unfold lazyKernel
        have hne : u ≠ u - 1 := by
          intro h; have := congrArg ZMod.val h; rw [hum1_val] at this; omega
        simp [hne, hc2, hmass]; norm_num
      have hu_pot : antipodePot N u =
          1 - ((u.val - (a - L) : ℕ) : ℝ) / (L : ℝ) :=
        antipodePot_eq_left_of_mem hL1.1 hL1.2
      have hu1_pot : antipodePot N (u + 1) =
          1 - ((u.val + 1 - (a - L) : ℕ) : ℝ) / (L : ℝ) := by
        by_cases ha : u.val + 1 = a
        · rw [antipodePot_eq_zero_of_mem (by omega) (by omega), ha]
          have : a - (a - L) = L := by omega
          rw [this, div_self hLposR.ne', sub_self]
        · rw [antipodePot_eq_left_of_mem (by omega) (by omega), hu1_val]
      have hum1_pot : antipodePot N (u - 1) =
          1 - ((u.val - 1 - (a - L) : ℕ) : ℝ) / (L : ℝ) := by
        by_cases hal : u.val - 1 = a - L
        · rw [antipodePot_eq_one_of_le hN (Or.inl (by omega)), hal, Nat.sub_self, Nat.cast_zero,
            zero_div, sub_zero]
        · rw [antipodePot_eq_left_of_mem (by omega) (by omega), hum1_val]
      have ha1 : ((u.val + 1 - (a - L) : ℕ) : ℝ) = ((u.val - (a - L) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : u.val + 1 - (a - L) = u.val - (a - L) + 1)
      have ha2 : ((u.val - 1 - (a - L) : ℕ) : ℝ) = ((u.val - (a - L) : ℕ) : ℝ) - 1 := by
        have hge : 1 ≤ u.val - (a - L) := by omega
        have : u.val - 1 - (a - L) = u.val - (a - L) - 1 := by omega
        rw [this, Nat.cast_sub hge, Nat.cast_one]
      rw [hK1, hK2, hu_pot, hu1_pot, hum1_pot, ha1, ha2]
      ring_nf; exact le_rfl
    · by_cases hR1 : b < u.val ∧ u.val < b + L
      · -- Right bridge ramp
        rw [lazyKernel_drift_eq (by omega) (doubleBarbell N alpha)
          (fun s x y h1 h2 => doubleBarbell_zero_off2 alpha s x y h1 h2) hpm t (antipodePot N) u]
        have hu_not : ¬ heavyVertex N u := by unfold heavyVertex; omega
        have hu1_val : (u + 1).val = u.val + 1 := zmod_add_one_val2 (by omega)
        have hum1_val : (u - 1).val = u.val - 1 := zmod_sub_one_val2 (by omega)
        have hc1 : doubleBarbell N alpha t u (u + 1) = 1 / 2 := by
          unfold doubleBarbell; simp [hu_not]
        have hc2 : doubleBarbell N alpha t u (u - 1) = 1 / 2 := by
          unfold doubleBarbell; simp [hu_not]
        have hmass : mass (doubleBarbell N alpha) t u = 1 := by
          rw [mass_eq_two (doubleBarbell N alpha) t u
            (fun y h1 h2 => doubleBarbell_zero_off2 alpha t u y h1 h2)
            (zmod_sub_one_ne_add_one2 (by omega) u), hc1, hc2]; norm_num
        have hK1 : lazyKernel (doubleBarbell N alpha) t u (u + 1) = 1 / 4 := by
          unfold lazyKernel
          have hne : u ≠ u + 1 := by
            intro h; have := congrArg ZMod.val h; rw [hu1_val] at this; omega
          simp [hne, hc1, hmass]; norm_num
        have hK2 : lazyKernel (doubleBarbell N alpha) t u (u - 1) = 1 / 4 := by
          unfold lazyKernel
          have hne : u ≠ u - 1 := by
            intro h; have := congrArg ZMod.val h; rw [hum1_val] at this; omega
          simp [hne, hc2, hmass]; norm_num
        have hu_pot : antipodePot N u =
            1 - ((b + L - u.val : ℕ) : ℝ) / (L : ℝ) :=
          antipodePot_eq_right_of_mem hR1.1 hR1.2
        have hu1_pot : antipodePot N (u + 1) =
            1 - ((b + L - (u.val + 1) : ℕ) : ℝ) / (L : ℝ) := by
          by_cases hbl : u.val + 1 = b + L
          · rw [antipodePot_eq_one_of_le hN (Or.inr (by omega)), hbl, Nat.sub_self, Nat.cast_zero,
              zero_div, sub_zero]
          · rw [antipodePot_eq_right_of_mem (by omega) (by omega), hu1_val]
        have hum1_pot : antipodePot N (u - 1) =
            1 - ((b + L - (u.val - 1) : ℕ) : ℝ) / (L : ℝ) := by
          by_cases hb1 : u.val - 1 = b
          · rw [antipodePot_eq_zero_of_mem (by omega) (by omega), hb1]
            have : b + L - b = L := by omega
            rw [this, div_self hLposR.ne', sub_self]
          · rw [antipodePot_eq_right_of_mem (by omega) (by omega), hum1_val]
        have ha1 : ((b + L - (u.val + 1) : ℕ) : ℝ) = ((b + L - u.val : ℕ) : ℝ) - 1 := by
          have hge : 1 ≤ b + L - u.val := by omega
          have : b + L - (u.val + 1) = b + L - u.val - 1 := by omega
          rw [this, Nat.cast_sub hge, Nat.cast_one]
        have ha2 : ((b + L - (u.val - 1) : ℕ) : ℝ) = ((b + L - u.val : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : b + L - (u.val - 1) = b + L - u.val + 1)
        rw [hK1, hK2, hu_pot, hu1_pot, hum1_pot, ha1, ha2]
        ring_nf; exact le_rfl
      · -- Outside (a - L, b + L): antipodePot N u = 1, and antipodePot ≤ 1 everywhere
        have hu_one : antipodePot N u = 1 := antipodePot_eq_one_of_le hN (by omega)
        rw [hu_one]
        have hsum : ∑ v, lazyKernel (doubleBarbell N alpha) t u v * antipodePot N v ≤
            ∑ v, lazyKernel (doubleBarbell N alpha) t u v := by
          refine Finset.sum_le_sum fun v _ => ?_
          simpa using mul_le_mul_of_nonneg_left (antipodePot_le_one N v) (hKnn v)
        rw [lazyKernel_sum (doubleBarbell N alpha) t u (hpm t u)] at hsum
        linarith

/-- Multi-step drift bound for `antipodePot N` under `doubleBarbell N alpha`. -/
theorem lawAt_doubleBarbell_antipodePot_le {N : ℕ} [NeZero N] (hN : 24 ≤ N) (alpha : ℝ)
    (x : ZMod N) (T : ℕ) :
    ∑ u, lawAt (doubleBarbell N alpha) T x u * antipodePot N u ≤
      antipodePot N x +
        ∑ t ∈ Finset.range T,
          (lawAt (doubleBarbell N alpha) t x ((N / 2 : ℕ) : ZMod N) +
            lawAt (doubleBarbell N alpha) t x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
            (2 * (((N / 4) / 2 : ℕ) : ℝ) * (heavyWeight (t + 1) alpha + 1)) := by
  have hnn : Nonnegative (doubleBarbell N alpha) := doubleBarbell_nonnegative N alpha
  have hpm : PositiveMass (doubleBarbell N alpha) := fun s u =>
    mass_pos (doubleBarbell N alpha) (by norm_num) hnn
      (doubleBarbell_edgeLowerBound N alpha) s u
  induction T with
  | zero =>
    simp [lawAt, timeInhomogLaw]
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hstep : ∑ v, lawAt (doubleBarbell N alpha) (T + 1) x v * antipodePot N v =
        ∑ u, lawAt (doubleBarbell N alpha) T x u *
          ∑ v, lazyKernel (doubleBarbell N alpha) (T + 1) u v * antipodePot N v := by
      simp only [lawAt, timeInhomogLaw]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
    have hdiff : (∑ u, lawAt (doubleBarbell N alpha) T x u *
          ∑ v, lazyKernel (doubleBarbell N alpha) (T + 1) u v * antipodePot N v) -
        ∑ u, lawAt (doubleBarbell N alpha) T x u * antipodePot N u ≤
        (lawAt (doubleBarbell N alpha) T x ((N / 2 : ℕ) : ZMod N) +
          lawAt (doubleBarbell N alpha) T x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
          (2 * (((N / 4) / 2 : ℕ) : ℝ) * (heavyWeight (T + 1) alpha + 1)) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∑ u, (lawAt (doubleBarbell N alpha) T x u *
            ∑ v, lazyKernel (doubleBarbell N alpha) (T + 1) u v * antipodePot N v -
          lawAt (doubleBarbell N alpha) T x u * antipodePot N u) ≤
          ∑ u : ZMod N, if u.val = N / 2 ∨ u.val = 3 * (N / 4) - 1 then
            lawAt (doubleBarbell N alpha) T x u /
              (2 * (((N / 4) / 2 : ℕ) : ℝ) * (heavyWeight (T + 1) alpha + 1))
          else 0 := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [← mul_sub]
        have hmu : 0 ≤ lawAt (doubleBarbell N alpha) T x u :=
          lawAt_nonneg (doubleBarbell N alpha) hnn hpm T x u
        have hd := antipodePot_drift_le hN alpha (T + 1) u
        have hmul := mul_le_mul_of_nonneg_left hd hmu
        split_ifs at hmul ⊢
        · simpa [div_eq_mul_inv] using hmul
        · simpa using hmul
      have hbnd_ne : ((N / 2 : ℕ) : ZMod N) ≠ ((3 * (N / 4) - 1 : ℕ) : ZMod N) := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      have hval_iff : ∀ u : ZMod N, (u.val = N / 2 ∨ u.val = 3 * (N / 4) - 1) ↔
          (u = ((N / 2 : ℕ) : ZMod N) ∨ u = ((3 * (N / 4) - 1 : ℕ) : ZMod N)) := by
        intro u
        constructor
        · rintro (h | h)
          · left; apply ZMod.val_injective; rw [h, ZMod.val_natCast_of_lt (by omega)]
          · right; apply ZMod.val_injective; rw [h, ZMod.val_natCast_of_lt (by omega)]
        · rintro (h | h)
          · left; rw [h, ZMod.val_natCast_of_lt (by omega)]
          · right; rw [h, ZMod.val_natCast_of_lt (by omega)]
      have hsum_bdry : (∑ u : ZMod N, if u.val = N / 2 ∨ u.val = 3 * (N / 4) - 1 then
            lawAt (doubleBarbell N alpha) T x u /
              (2 * (((N / 4) / 2 : ℕ) : ℝ) * (heavyWeight (T + 1) alpha + 1))
          else 0) =
          (lawAt (doubleBarbell N alpha) T x ((N / 2 : ℕ) : ZMod N) +
            lawAt (doubleBarbell N alpha) T x ((3 * (N / 4) - 1 : ℕ) : ZMod N)) /
            (2 * (((N / 4) / 2 : ℕ) : ℝ) * (heavyWeight (T + 1) alpha + 1)) := by
        simp_rw [hval_iff]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hfilt : Finset.univ.filter
              (fun u : ZMod N => u = ((N / 2 : ℕ) : ZMod N) ∨ u = ((3 * (N / 4) - 1 : ℕ) : ZMod N)) =
            {((N / 2 : ℕ) : ZMod N), ((3 * (N / 4) - 1 : ℕ) : ZMod N)} := by
          ext u; simp [Finset.mem_insert, Finset.mem_singleton]
        rw [hfilt, Finset.sum_pair hbnd_ne, add_div]
      exact le_trans hterm hsum_bdry.le
    rw [hstep]
    linarith

end EJP.Lib.FinGraph.Cycle
