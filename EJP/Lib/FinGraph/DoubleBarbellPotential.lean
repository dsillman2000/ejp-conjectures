module

public import EJP.Lib.FinGraph.DoubleBarbell
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

open scoped BigOperators
open EJP.Lib.Probability

public section

namespace EJP.Lib.FinGraph.Cycle

/-!
# Piecewise-linear cut potential for the double-barbell family

For `N ≥ 12`, let `m = N / 4` and `L = m / 2 ≥ 1`. The potential `barbellPot N`
vanishes on the heavy arc `A = {0, ..., m - 1}`, ramps linearly from `0` to `1`
across `L` steps into each light bridge, and equals `1` on the remaining vertices
(including the antipodal heavy arc `A'`).

Because `barbellPot N` is harmonic on the interior of both bridges and constant `0`
on the interior of `A`, its one-step drift under `lazyKernel (doubleBarbell N alpha) t`
is supported exclusively on the two boundary vertices `0` and `(m - 1 : ZMod N)`, where
it is `1 / (2 * L * (heavyWeight t alpha + 1))`.
-/

/-- The piecewise-linear cut potential on `ZMod N` for `N ≥ 12`. -/
@[expose] noncomputable def barbellPot (N : ℕ) (u : ZMod N) : ℝ :=
  let m := N / 4
  let L := m / 2
  if u.val < m then 0
  else if u.val < m - 1 + L then ((u.val - (m - 1) : ℕ) : ℝ) / (L : ℝ)
  else if u.val ≤ N - L then 1
  else ((N - u.val : ℕ) : ℝ) / (L : ℝ)

theorem barbellPot_nonneg (N : ℕ) (u : ZMod N) : 0 ≤ barbellPot N u := by
  unfold barbellPot
  dsimp only
  split_ifs <;> positivity

theorem barbellPot_le_one {N : ℕ} [NeZero N] (hN : 12 ≤ N) (u : ZMod N) :
    barbellPot N u ≤ 1 := by
  have hL : 1 ≤ (N / 4) / 2 := by omega
  have hLpos : (0 : ℝ) < ((N / 4) / 2 : ℕ) := by exact_mod_cast hL
  unfold barbellPot
  dsimp only
  split_ifs with h1 h2 h3
  · norm_num
  · rw [div_le_one hLpos]
    exact_mod_cast (by omega : u.val - (N / 4 - 1) ≤ (N / 4) / 2)
  · exact le_rfl
  · rw [div_le_one hLpos]
    have hu : u.val < N := ZMod.val_lt u
    exact_mod_cast (by omega : N - u.val ≤ (N / 4) / 2)

theorem barbellPot_eq_zero_of_lt {N : ℕ} {u : ZMod N} (hu : u.val < N / 4) :
    barbellPot N u = 0 := by
  unfold barbellPot
  dsimp only
  simp only [hu, ite_true]

theorem barbellPot_eq_one_of_mem {N : ℕ} (hN : 12 ≤ N) {u : ZMod N}
    (h1 : N / 4 - 1 + (N / 4) / 2 ≤ u.val) (h2 : u.val ≤ N - (N / 4) / 2) :
    barbellPot N u = 1 := by
  unfold barbellPot
  have hnot1 : ¬ u.val < N / 4 := by omega
  have hnot2 : ¬ u.val < N / 4 - 1 + (N / 4) / 2 := by omega
  simp [hnot1, hnot2, h2]

/-- One-step drift identity for any function `f : ZMod N → ℝ` under `lazyKernel c t`. -/
theorem lazyKernel_drift_eq {N : ℕ} [NeZero N] (hN : 3 ≤ N) (c : CondFamily N)
    (hzero : ∀ t x y, y ≠ x + 1 → y ≠ x - 1 → c t x y = 0)
    (hm : PositiveMass c) (t : ℕ) (f : ZMod N → ℝ) (u : ZMod N) :
    (∑ v, lazyKernel c t u v * f v) - f u =
      lazyKernel c t u (u + 1) * (f (u + 1) - f u) +
        lazyKernel c t u (u - 1) * (f (u - 1) - f u) := by
  have hsum1 : ∑ v, lazyKernel c t u v = 1 := lazyKernel_sum c t u (hm t u)
  have hdiff : (∑ v, lazyKernel c t u v * f v) - f u =
      ∑ v, lazyKernel c t u v * (f v - f u) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
  rw [hdiff]
  have hne : u - 1 ≠ u + 1 := by
    intro h
    have h2 : (2 : ZMod N) = 0 := by
      have : (u + 1) - (u - 1) = 0 := sub_eq_zero.mpr h.symm
      have h2' : (u + 1) - (u - 1) = (2 : ZMod N) := by ring
      rw [h2'] at this
      exact this
    have hval : ((2 : ℕ) : ZMod N).val = 2 := ZMod.val_natCast_of_lt (by omega)
    have hzero2 : ((2 : ℕ) : ZMod N).val = 0 := by
      rw [show ((2 : ℕ) : ZMod N) = 0 by simpa using h2, ZMod.val_zero]
    omega
  have hoff : ∀ v : ZMod N, v ≠ u + 1 → v ≠ u - 1 → lazyKernel c t u v * (f v - f u) = 0 := by
    intro v hv1 hv2
    by_cases hvu : u = v
    · subst hvu; simp
    · unfold lazyKernel
      simp only [hvu, ite_false]
      rw [hzero t u v hv1 hv2]
      simp
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (u + 1))]
  have h2 : ∑ v ∈ Finset.univ.erase (u + 1), lazyKernel c t u v * (f v - f u) =
      lazyKernel c t u (u - 1) * (f (u - 1) - f u) := by
    refine Finset.sum_eq_single (u - 1) ?_ ?_
    · intro b hb hne'
      exact hoff b (Finset.mem_erase.mp hb).1 hne'
    · intro hnot
      exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) hnot
  rw [h2]
  ring

private theorem doubleBarbell_zero_off {N : ℕ} (alpha : ℝ) (t : ℕ) (x y : ZMod N)
    (h1 : y ≠ x + 1) (h2 : y ≠ x - 1) :
    doubleBarbell N alpha t x y = 0 := by
  unfold doubleBarbell
  have hnot : ¬ (y - x = 1 ∨ x - y = 1) := by
    rintro (h | h)
    · exact h1 (by linear_combination h)
    · exact h2 (by linear_combination -h)
  simp [hnot]

private theorem zmod_add_one_val {N : ℕ} [NeZero N] {u : ZMod N} (hu : u.val + 1 < N) :
    (u + 1).val = u.val + 1 := by
  have h : u + 1 = ((u.val + 1 : ℕ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast_of_lt hu]

private theorem zmod_sub_one_val {N : ℕ} [NeZero N] {u : ZMod N} (hu : 0 < u.val) :
    (u - 1).val = u.val - 1 := by
  have h : u - 1 = ((u.val - 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub hu, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast_of_lt (by have := ZMod.val_lt u; omega)]

/-- One-step drift bound for `barbellPot N` under `lazyKernel (doubleBarbell N alpha) t`. -/
theorem barbellPot_drift_le {N : ℕ} [NeZero N] (hN : 12 ≤ N) (alpha : ℝ) (t : ℕ)
    (u : ZMod N) :
    (∑ v, lazyKernel (doubleBarbell N alpha) t u v * barbellPot N v) - barbellPot N u ≤
      if u = 0 ∨ u.val = N / 4 - 1 then
        1 / (2 * (((N / 4) / 2 : ℕ) : ℝ) * (heavyWeight t alpha + 1))
      else 0 := by
  have hpm : PositiveMass (doubleBarbell N alpha) := fun s x =>
    mass_pos (doubleBarbell N alpha) (by norm_num) (doubleBarbell_nonnegative N alpha)
      (doubleBarbell_edgeLowerBound N alpha) s x
  rw [lazyKernel_drift_eq (by omega) (doubleBarbell N alpha)
    (fun s x y h1 h2 => doubleBarbell_zero_off alpha s x y h1 h2) hpm t (barbellPot N) u]
  have hnn : Nonnegative (doubleBarbell N alpha) := doubleBarbell_nonnegative N alpha
  have hKnn : ∀ v, 0 ≤ lazyKernel (doubleBarbell N alpha) t u v := fun v =>
    lazyKernel_nonneg (doubleBarbell N alpha) hnn t u v (hpm t u)
  set m := N / 4
  set L := m / 2
  have hLpos : 1 ≤ L := by omega
  have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hwpos : 0 < heavyWeight t alpha := heavyWeight_pos t alpha
  by_cases hA : u.val < m
  · -- Case 1: u ∈ A
    by_cases hu0 : u.val = 0
    · -- u = 0
      have hu_eq : u = 0 := ZMod.val_injective N (by rw [hu0, ZMod.val_zero])
      have hif : (u = 0 ∨ u.val = m - 1) := Or.inl hu_eq
      simp only [hif, ite_true]
      have hu_pot : barbellPot N u = 0 := barbellPot_eq_zero_of_lt hA
      have hu1_val : (u + 1).val = 1 := by
        rw [zmod_add_one_val (by omega), hu0]
      have hu1_pot : barbellPot N (u + 1) = 0 := barbellPot_eq_zero_of_lt (by omega)
      have hum1_eq : u - 1 = ((N - 1 : ℕ) : ZMod N) := by
        rw [hu_eq, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, ZMod.natCast_self, zero_sub]
      have hum1_val : (u - 1).val = N - 1 := by
        rw [hum1_eq, ZMod.val_natCast_of_lt (by omega)]
      have hum1_pot : barbellPot N (u - 1) = 1 / (L : ℝ) := by
        unfold barbellPot
        dsimp only
        have hm3 : 3 ≤ N / 4 := by omega
        have hLge : 1 ≤ (N / 4) / 2 := Nat.div_pos (by omega) (by norm_num)
        have hLle : (N / 4) / 2 ≤ N / 4 := Nat.div_le_self _ _
        have h1 : ¬ N - 1 < N / 4 := by omega
        have h2 : ¬ N - 1 < N / 4 - 1 + (N / 4) / 2 := by omega
        rw [hum1_val]
        by_cases hL1 : (N / 4) / 2 = 1
        · have h3 : N - 1 ≤ N - (N / 4) / 2 := by omega
          simp only [h1, h2, h3, ite_false, ite_true]
          change (1 : ℝ) = 1 / (L : ℝ)
          rw [show L = 1 from hL1, Nat.cast_one, div_one]
        · have hL2 : 1 < (N / 4) / 2 := by omega
          have h3 : ¬ N - 1 ≤ N - (N / 4) / 2 :=
            Nat.not_le_of_lt (Nat.sub_lt_sub_left (by omega) hL2)
          simp only [h1, h2, h3, ite_false, show N - (N - 1) = 1 by omega, Nat.cast_one]
          rfl
      have hK_val : lazyKernel (doubleBarbell N alpha) t u (u - 1) =
          1 / (2 * (heavyWeight t alpha + 1)) := by
        have hmass : mass (doubleBarbell N alpha) t u =
            (1 / 2) * (heavyWeight t alpha + 1) := by
          have hne : u - 1 ≠ u + 1 := by
            intro h
            have := congrArg ZMod.val h
            rw [hum1_val, hu1_val] at this
            omega
          rw [mass_eq_two (doubleBarbell N alpha) t u
            (fun y h1 h2 => doubleBarbell_zero_off alpha t u y h1 h2) hne]
          have hheavy_u : heavyVertex N u := Or.inr (Or.inl hA)
          have hheavy_u1 : heavyVertex N (u + 1) := Or.inr (Or.inl (by omega))
          have hnot_um1 : ¬ heavyVertex N (u - 1) := by
            unfold heavyVertex
            omega
          have hadj1 : (u + 1) - u = 1 ∨ u - (u + 1) = 1 := Or.inl (by ring)
          have hadj2 : (u - 1) - u = 1 ∨ u - (u - 1) = 1 := Or.inr (by ring)
          have c1 : doubleBarbell N alpha t u (u + 1) = (1 / 2) * heavyWeight t alpha := by
            unfold doubleBarbell
            simp [hheavy_u, hheavy_u1]
          have c2 : doubleBarbell N alpha t u (u - 1) = 1 / 2 := by
            unfold doubleBarbell
            simp [hnot_um1]
          rw [c1, c2]
          ring
        have hnot_um1 : ¬ heavyVertex N (u - 1) := by unfold heavyVertex; omega
        have hadj2 : (u - 1) - u = 1 ∨ u - (u - 1) = 1 := Or.inr (by ring)
        have c2 : doubleBarbell N alpha t u (u - 1) = 1 / 2 := by
          unfold doubleBarbell
          simp [hnot_um1]
        have hne : u ≠ u - 1 := by
          intro h
          have := congrArg ZMod.val h
          rw [hu0, hum1_val] at this
          omega
        unfold lazyKernel
        simp only [hne, ite_false, c2, hmass]
        field_simp
        ring
      rw [hu_pot, hu1_pot, hum1_pot, hK_val]
      have hden : (0 : ℝ) < heavyWeight t alpha + 1 := by positivity
      field_simp
      linarith
    · by_cases hum : u.val = m - 1
      · -- u = m - 1
        have hif : (u = 0 ∨ u.val = m - 1) := Or.inr hum
        simp only [hif, ite_true]
        have hu_pot : barbellPot N u = 0 := barbellPot_eq_zero_of_lt hA
        have hum1_val : (u - 1).val = m - 2 := by
          rw [zmod_sub_one_val (by omega), hum]
          rfl
        have hum1_pot : barbellPot N (u - 1) = 0 := barbellPot_eq_zero_of_lt (by omega)
        have hu1_val : (u + 1).val = m := by
          rw [zmod_add_one_val (by omega), hum]
          omega
        have hu1_pot : barbellPot N (u + 1) = 1 / (L : ℝ) := by
          unfold barbellPot
          dsimp only
          have hm3 : 3 ≤ N / 4 := by omega
          have h1 : ¬ N / 4 < N / 4 := Nat.lt_irrefl _
          have hm_eq : m = N / 4 := rfl
          rw [hu1_val, hm_eq]
          by_cases h2 : N / 4 < N / 4 - 1 + (N / 4) / 2
          · simp only [h1, h2, ite_false, ite_true]
            have hsub : N / 4 - (N / 4 - 1) = 1 := by omega
            change ((N / 4 - (N / 4 - 1) : ℕ) : ℝ) / (((N / 4) / 2 : ℕ) : ℝ) = 1 / (L : ℝ)
            rw [hsub, Nat.cast_one]
          · have hL1 : (N / 4) / 2 = 1 := by omega
            have h3 : N / 4 ≤ N - (N / 4) / 2 := by omega
            simp only [h1, h2, h3, ite_false, ite_true]
            change (1 : ℝ) = 1 / (L : ℝ)
            rw [show L = 1 from hL1, Nat.cast_one, div_one]
        have hK_val : lazyKernel (doubleBarbell N alpha) t u (u + 1) =
            1 / (2 * (heavyWeight t alpha + 1)) := by
          have hmass : mass (doubleBarbell N alpha) t u =
              (1 / 2) * (heavyWeight t alpha + 1) := by
            have hne : u - 1 ≠ u + 1 := by
              intro h
              have := congrArg ZMod.val h
              rw [hum1_val, hu1_val] at this
              omega
            rw [mass_eq_two (doubleBarbell N alpha) t u
              (fun y h1 h2 => doubleBarbell_zero_off alpha t u y h1 h2) hne]
            have hheavy_u : heavyVertex N u := Or.inr (Or.inl hA)
            have hheavy_um1 : heavyVertex N (u - 1) := Or.inr (Or.inl (by omega))
            have hnot_u1 : ¬ heavyVertex N (u + 1) := by unfold heavyVertex; omega
            have hadj1 : (u + 1) - u = 1 ∨ u - (u + 1) = 1 := Or.inl (by ring)
            have hadj2 : (u - 1) - u = 1 ∨ u - (u - 1) = 1 := Or.inr (by ring)
            have c1 : doubleBarbell N alpha t u (u + 1) = 1 / 2 := by
              unfold doubleBarbell
              simp [hnot_u1]
            have c2 : doubleBarbell N alpha t u (u - 1) = (1 / 2) * heavyWeight t alpha := by
              unfold doubleBarbell
              simp [hheavy_u, hheavy_um1]
            rw [c1, c2]
            ring
          have hnot_u1 : ¬ heavyVertex N (u + 1) := by unfold heavyVertex; omega
          have hadj1 : (u + 1) - u = 1 ∨ u - (u + 1) = 1 := Or.inl (by ring)
          have c1 : doubleBarbell N alpha t u (u + 1) = 1 / 2 := by
            unfold doubleBarbell
            simp [hnot_u1]
          have hne : u ≠ u + 1 := by
            intro h
            have := congrArg ZMod.val h
            rw [hum, hu1_val] at this
            omega
          unfold lazyKernel
          simp only [hne, ite_false, c1, hmass]
          field_simp
          ring
        rw [hu_pot, hu1_pot, hum1_pot, hK_val]
        have hden : (0 : ℝ) < heavyWeight t alpha + 1 := by positivity
        field_simp
        linarith
      · -- Interior of A
        have hu_pot : barbellPot N u = 0 := barbellPot_eq_zero_of_lt hA
        have hu1_pot : barbellPot N (u + 1) = 0 :=
          barbellPot_eq_zero_of_lt (by rw [zmod_add_one_val (by omega)]; omega)
        have hum1_pot : barbellPot N (u - 1) = 0 :=
          barbellPot_eq_zero_of_lt (by rw [zmod_sub_one_val (by omega)]; omega)
        rw [hu_pot, hu1_pot, hum1_pot]
        simp only [sub_self, mul_zero, add_zero]
        split_ifs <;> positivity
  · -- Case 2: m ≤ u.val
    by_cases hB1 : u.val < m - 1 + L
    · -- First half-bridge interior: m ≤ u.val < m - 1 + L
      have hnot : ¬ (u = 0 ∨ u.val = m - 1) := by
        rintro (rfl | h)
        · simp [ZMod.val_zero] at hA
          omega
        · omega
      simp only [hnot, ite_false]
      have hnot_u : ¬ heavyVertex N u := by unfold heavyVertex; omega
      have hmass : mass (doubleBarbell N alpha) t u = 1 := by
        have hne : u - 1 ≠ u + 1 := by
          intro h
          have := congrArg ZMod.val h
          rw [zmod_sub_one_val (by omega), zmod_add_one_val (by omega)] at this
          omega
        rw [mass_eq_two (doubleBarbell N alpha) t u
          (fun y h1 h2 => doubleBarbell_zero_off alpha t u y h1 h2) hne]
        have hadj1 : (u + 1) - u = 1 ∨ u - (u + 1) = 1 := Or.inl (by ring)
        have hadj2 : (u - 1) - u = 1 ∨ u - (u - 1) = 1 := Or.inr (by ring)
        unfold doubleBarbell
        simp [hnot_u]
        norm_num
      have hK1 : lazyKernel (doubleBarbell N alpha) t u (u + 1) = 1 / 4 := by
        have hne : u ≠ u + 1 := by
          intro h; have := congrArg ZMod.val h
          rw [zmod_add_one_val (by omega)] at this; omega
        have hc : doubleBarbell N alpha t u (u + 1) = 1 / 2 := by
          unfold doubleBarbell; simp [hnot_u]
        unfold lazyKernel
        simp only [hne, ite_false]
        rw [hc, hmass]
        norm_num
      have hK2 : lazyKernel (doubleBarbell N alpha) t u (u - 1) = 1 / 4 := by
        have hne : u ≠ u - 1 := by
          intro h; have := congrArg ZMod.val h
          rw [zmod_sub_one_val (by omega)] at this; omega
        have hc : doubleBarbell N alpha t u (u - 1) = 1 / 2 := by
          unfold doubleBarbell; simp [hnot_u]
        unfold lazyKernel
        simp only [hne, ite_false]
        rw [hc, hmass]
        norm_num
      have hu_pot : barbellPot N u = ((u.val - (m - 1) : ℕ) : ℝ) / (L : ℝ) := by
        unfold barbellPot
        dsimp only
        have hA' : ¬ u.val < N / 4 := hA
        have hB1' : u.val < N / 4 - 1 + (N / 4) / 2 := hB1
        simp only [hA', hB1', ite_false, ite_true]
        rfl
      have hu1_val : (u + 1).val = u.val + 1 := zmod_add_one_val (by omega)
      have hu1_pot : barbellPot N (u + 1) = ((u.val + 1 - (m - 1) : ℕ) : ℝ) / (L : ℝ) := by
        unfold barbellPot
        dsimp only
        have h1 : ¬ (u.val + 1) < N / 4 := by omega
        by_cases h2 : u.val + 1 < N / 4 - 1 + (N / 4) / 2
        · simp only [hu1_val, h1, h2, ite_false, ite_true]
          rfl
        · have h3 : u.val + 1 ≤ N - (N / 4) / 2 := by omega
          simp only [hu1_val, h1, h2, h3, ite_false, ite_true]
          have heq : u.val + 1 - (m - 1) = L := by omega
          rw [heq, div_self hLposR.ne']
      have hum1_val : (u - 1).val = u.val - 1 := zmod_sub_one_val (by omega)
      have hum1_pot : barbellPot N (u - 1) = ((u.val - 1 - (m - 1) : ℕ) : ℝ) / (L : ℝ) := by
        unfold barbellPot
        dsimp only
        by_cases h1 : u.val - 1 < N / 4
        · have heq : u.val - 1 - (m - 1) = 0 := by omega
          simp only [hum1_val, h1, heq, Nat.cast_zero, zero_div, ite_true]
        · have h2 : u.val - 1 < N / 4 - 1 + (N / 4) / 2 := by omega
          simp only [hum1_val, h1, h2, ite_false, ite_true]
          rfl
      rw [hK1, hK2, hu_pot, hu1_pot, hum1_pot]
      have ha1 : ((u.val + 1 - (m - 1) : ℕ) : ℝ) = ((u.val - (m - 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : u.val + 1 - (m - 1) = u.val - (m - 1) + 1)
      have ha2 : ((u.val - 1 - (m - 1) : ℕ) : ℝ) = ((u.val - (m - 1) : ℕ) : ℝ) - 1 := by
        have hge : 1 ≤ u.val - (m - 1) := by omega
        have : u.val - 1 - (m - 1) = u.val - (m - 1) - 1 := by omega
        rw [this, Nat.cast_sub hge, Nat.cast_one]
      rw [ha1, ha2]
      ring_nf
      exact le_rfl
    · by_cases hC : u.val ≤ N - L
      · -- Region where barbellPot = 1
        have hu_pot : barbellPot N u = 1 := barbellPot_eq_one_of_mem hN (by omega) hC
        have hd1 : barbellPot N (u + 1) - barbellPot N u ≤ 0 := by
          rw [hu_pot]; linarith [barbellPot_le_one hN (u + 1)]
        have hd2 : barbellPot N (u - 1) - barbellPot N u ≤ 0 := by
          rw [hu_pot]; linarith [barbellPot_le_one hN (u - 1)]
        have hle0 : lazyKernel (doubleBarbell N alpha) t u (u + 1) *
              (barbellPot N (u + 1) - barbellPot N u) +
            lazyKernel (doubleBarbell N alpha) t u (u - 1) *
              (barbellPot N (u - 1) - barbellPot N u) ≤ 0 :=
          add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hKnn _) hd1)
            (mul_nonpos_of_nonneg_of_nonpos (hKnn _) hd2)
        refine le_trans hle0 ?_
        split_ifs <;> positivity
      · -- Second half-bridge interior: N - L < u.val < N
        have hu_lt : u.val < N := ZMod.val_lt u
        have hnot : ¬ (u = 0 ∨ u.val = m - 1) := by
          rintro (rfl | h)
          · simp at hC
          · omega
        simp only [hnot, ite_false]
        have hnot_u : ¬ heavyVertex N u := by unfold heavyVertex; omega
        have hmass : mass (doubleBarbell N alpha) t u = 1 := by
          have hne : u - 1 ≠ u + 1 := by
            intro h
            have := congrArg ZMod.val h
            have hu1_v : (u + 1).val = if u.val + 1 = N then 0 else u.val + 1 := by
              by_cases htop : u.val + 1 = N
              · have hu1_0 : u + 1 = 0 := by
                  have hcast : u + 1 = ((u.val + 1 : ℕ) : ZMod N) := by
                    push_cast; rw [ZMod.natCast_zmod_val]
                  rw [hcast, htop, ZMod.natCast_self]
                simp [hu1_0, ZMod.val_zero, htop]
              · have hlt : u.val + 1 < N := by omega
                simp [zmod_add_one_val hlt, htop]
            rw [zmod_sub_one_val (by omega), hu1_v] at this
            split_ifs at this <;> omega
          rw [mass_eq_two (doubleBarbell N alpha) t u
            (fun y h1 h2 => doubleBarbell_zero_off alpha t u y h1 h2) hne]
          unfold doubleBarbell
          simp [hnot_u]
          norm_num
        have hK1 : lazyKernel (doubleBarbell N alpha) t u (u + 1) = 1 / 4 := by
          have hne : u ≠ u + 1 := by
            intro h
            have : (1 : ZMod N) = 0 := by linear_combination -h
            have hv : ((1 : ℕ) : ZMod N).val = 1 := ZMod.val_natCast_of_lt (by omega)
            have hz : ((1 : ℕ) : ZMod N).val = 0 := by
              rw [show ((1 : ℕ) : ZMod N) = 0 by simpa using this, ZMod.val_zero]
            omega
          have hc : doubleBarbell N alpha t u (u + 1) = 1 / 2 := by
            unfold doubleBarbell; simp [hnot_u]
          unfold lazyKernel
          simp only [hne, ite_false]
          rw [hc, hmass]
          norm_num
        have hK2 : lazyKernel (doubleBarbell N alpha) t u (u - 1) = 1 / 4 := by
          have hne : u ≠ u - 1 := by
            intro h
            have : (1 : ZMod N) = 0 := by linear_combination h
            have hv : ((1 : ℕ) : ZMod N).val = 1 := ZMod.val_natCast_of_lt (by omega)
            have hz : ((1 : ℕ) : ZMod N).val = 0 := by
              rw [show ((1 : ℕ) : ZMod N) = 0 by simpa using this, ZMod.val_zero]
            omega
          have hc : doubleBarbell N alpha t u (u - 1) = 1 / 2 := by
            unfold doubleBarbell; simp [hnot_u]
          unfold lazyKernel
          simp only [hne, ite_false]
          rw [hc, hmass]
          norm_num
        have hu_pot : barbellPot N u = ((N - u.val : ℕ) : ℝ) / (L : ℝ) := by
          unfold barbellPot
          dsimp only
          have hA' : ¬ u.val < N / 4 := hA
          have hB1' : ¬ u.val < N / 4 - 1 + (N / 4) / 2 := hB1
          have hC' : ¬ u.val ≤ N - (N / 4) / 2 := hC
          simp only [hA', hB1', hC', ite_false]
          rfl
        have hum1_val : (u - 1).val = u.val - 1 := zmod_sub_one_val (by omega)
        have hum1_pot : barbellPot N (u - 1) = ((N - (u.val - 1) : ℕ) : ℝ) / (L : ℝ) := by
          unfold barbellPot
          dsimp only
          have h1 : ¬ u.val - 1 < N / 4 := by omega
          have h2 : ¬ u.val - 1 < N / 4 - 1 + (N / 4) / 2 := by omega
          by_cases h3 : u.val - 1 ≤ N - (N / 4) / 2
          · simp only [hum1_val, h1, h2, h3, ite_false, ite_true]
            have heq : N - (u.val - 1) = L := by omega
            rw [heq, div_self hLposR.ne']
          · simp only [hum1_val, h1, h2, h3, ite_false]
            rfl
        have hu1_pot : barbellPot N (u + 1) = ((N - (u.val + 1) : ℕ) : ℝ) / (L : ℝ) := by
          by_cases htop : u.val + 1 = N
          · have hu1_0 : u + 1 = 0 := by
              have hcast : u + 1 = ((u.val + 1 : ℕ) : ZMod N) := by
                push_cast; rw [ZMod.natCast_zmod_val]
              rw [hcast, htop, ZMod.natCast_self]
            have hpot0 : barbellPot N (u + 1) = 0 := by
              rw [hu1_0]; exact barbellPot_eq_zero_of_lt (by simp [ZMod.val_zero]; omega)
            rw [hpot0, htop, Nat.sub_self, Nat.cast_zero, zero_div]
          · have hu1_val : (u + 1).val = u.val + 1 := zmod_add_one_val (by omega)
            unfold barbellPot
            dsimp only
            have h1 : ¬ u.val + 1 < N / 4 := by omega
            have h2 : ¬ u.val + 1 < N / 4 - 1 + (N / 4) / 2 := by omega
            have h3 : ¬ u.val + 1 ≤ N - (N / 4) / 2 := by omega
            simp only [hu1_val, h1, h2, h3, ite_false]
            rfl
        rw [hK1, hK2, hu_pot, hu1_pot, hum1_pot]
        have ha1 : ((N - (u.val + 1) : ℕ) : ℝ) = ((N - u.val : ℕ) : ℝ) - 1 := by
          have hge : 1 ≤ N - u.val := by omega
          have : N - (u.val + 1) = N - u.val - 1 := by omega
          rw [this, Nat.cast_sub hge, Nat.cast_one]
        have ha2 : ((N - (u.val - 1) : ℕ) : ℝ) = ((N - u.val : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : N - (u.val - 1) = N - u.val + 1)
        rw [ha1, ha2]
        ring_nf
        exact le_rfl

/-- Multi-step drift bound: expected `barbellPot N` at time `T` is bounded by the
initial potential plus the boundary occupation weighted by `1 / (2 * L * (heavyWeight t alpha + 1))`. -/
theorem lawAt_doubleBarbell_pot_le {N : ℕ} [NeZero N] (hN : 12 ≤ N) (alpha : ℝ)
    (x : ZMod N) (T : ℕ) :
    ∑ u, lawAt (doubleBarbell N alpha) T x u * barbellPot N u ≤
      barbellPot N x +
        ∑ t ∈ Finset.range T,
          (lawAt (doubleBarbell N alpha) t x 0 +
            lawAt (doubleBarbell N alpha) t x ((N / 4 - 1 : ℕ) : ZMod N)) /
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
    have hstep : ∑ v, lawAt (doubleBarbell N alpha) (T + 1) x v * barbellPot N v =
        ∑ u, lawAt (doubleBarbell N alpha) T x u *
          ∑ v, lazyKernel (doubleBarbell N alpha) (T + 1) u v * barbellPot N v := by
      simp only [lawAt, timeInhomogLaw]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
    have hdiff : (∑ u, lawAt (doubleBarbell N alpha) T x u *
          ∑ v, lazyKernel (doubleBarbell N alpha) (T + 1) u v * barbellPot N v) -
        ∑ u, lawAt (doubleBarbell N alpha) T x u * barbellPot N u ≤
        (lawAt (doubleBarbell N alpha) T x 0 +
          lawAt (doubleBarbell N alpha) T x ((N / 4 - 1 : ℕ) : ZMod N)) /
          (2 * (((N / 4) / 2 : ℕ) : ℝ) * (heavyWeight (T + 1) alpha + 1)) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∑ u, (lawAt (doubleBarbell N alpha) T x u *
            ∑ v, lazyKernel (doubleBarbell N alpha) (T + 1) u v * barbellPot N v -
          lawAt (doubleBarbell N alpha) T x u * barbellPot N u) ≤
          ∑ u : ZMod N, if u = 0 ∨ u.val = N / 4 - 1 then
            lawAt (doubleBarbell N alpha) T x u /
              (2 * (((N / 4) / 2 : ℕ) : ℝ) * (heavyWeight (T + 1) alpha + 1))
          else 0 := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [← mul_sub]
        have hmu : 0 ≤ lawAt (doubleBarbell N alpha) T x u :=
          lawAt_nonneg (doubleBarbell N alpha) hnn hpm T x u
        have hd := barbellPot_drift_le hN alpha (T + 1) u
        have hmul := mul_le_mul_of_nonneg_left hd hmu
        split_ifs at hmul ⊢
        · simpa [div_eq_mul_inv] using hmul
        · simpa using hmul
      have hbnd_ne : (0 : ZMod N) ≠ ((N / 4 - 1 : ℕ) : ZMod N) := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      have hval_iff : ∀ u : ZMod N, (u = 0 ∨ u.val = N / 4 - 1) ↔
          (u = 0 ∨ u = ((N / 4 - 1 : ℕ) : ZMod N)) := by
        intro u
        refine or_congr_right ⟨fun h => ?_, fun h => ?_⟩
        · apply ZMod.val_injective
          rw [h, ZMod.val_natCast_of_lt (by omega)]
        · rw [h, ZMod.val_natCast_of_lt (by omega)]
      have hsum_bdry : (∑ u : ZMod N, if u = 0 ∨ u.val = N / 4 - 1 then
            lawAt (doubleBarbell N alpha) T x u /
              (2 * (((N / 4) / 2 : ℕ) : ℝ) * (heavyWeight (T + 1) alpha + 1))
          else 0) =
          (lawAt (doubleBarbell N alpha) T x 0 +
            lawAt (doubleBarbell N alpha) T x ((N / 4 - 1 : ℕ) : ZMod N)) /
            (2 * (((N / 4) / 2 : ℕ) : ℝ) * (heavyWeight (T + 1) alpha + 1)) := by
        simp_rw [hval_iff]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hfilt : Finset.univ.filter (fun u : ZMod N => u = 0 ∨ u = ((N / 4 - 1 : ℕ) : ZMod N)) =
            {0, ((N / 4 - 1 : ℕ) : ZMod N)} := by
          ext u; simp [Finset.mem_insert, Finset.mem_singleton]
        rw [hfilt, Finset.sum_pair hbnd_ne, add_div]
      exact le_trans hterm hsum_bdry.le
    rw [hstep]
    linarith

end EJP.Lib.FinGraph.Cycle