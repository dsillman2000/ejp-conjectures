module

public import EJP.Lib.FinGraph.DoubleBarbellPotential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

open scoped BigOperators
open EJP.Lib.Probability

public section

namespace EJP.Lib.FinGraph.Cycle

/-!
# Quadratic arc potential for the double-barbell family

For `N ≥ 12`, let `m = N / 4` (`m ≥ 3`) and `m' = m - 1` (`m' ≥ 2`). The quadratic
potential `arcQuadPot N u` equals `u.val * (m' - u.val) / m'^2` on `A = {0, ..., m - 1}`
and `0` off `A`, so `0 ≤ arcQuadPot N u ≤ 1 / 4` everywhere.

Under `lazyKernel (doubleBarbell N alpha) t`, its one-step drift satisfies
- `(K_t g - g) u = -1 / (2 * m'^2)` on the interior of `A`,
- `(K_t g - g) u ≥ (m' - 1) / (4 * m'^2)` at the two boundary vertices `0` and `m'`,
- `(K_t g - g) u = 0` off `A`.

Hence `lawAt c t x 0 + lawAt c t x m' ≤ 4 * m' * (u_{t+1} - u_t) + 2 / m'`,
where `u_t = ∑ u, lawAt c t x u * arcQuadPot N u ∈ [0, 1 / 4]`.
-/

/-- Quadratic potential on the heavy arc `A = {0, ..., N / 4 - 1}`:
`k * (m' - k) / m'^2` for `k < N / 4` (with `m' = N / 4 - 1`), and `0` off `A`. -/
@[expose] noncomputable def arcQuadPot (N : ℕ) (u : ZMod N) : ℝ :=
  let m := N / 4
  let m' := m - 1
  if u.val < m then ((u.val : ℝ) * ((m' - u.val : ℕ) : ℝ)) / ((m' : ℝ) ^ 2)
  else 0

theorem arcQuadPot_nonneg (N : ℕ) (u : ZMod N) : 0 ≤ arcQuadPot N u := by
  unfold arcQuadPot
  dsimp only
  split_ifs <;> positivity

theorem arcQuadPot_le_quarter {N : ℕ} (hN : 12 ≤ N) (u : ZMod N) :
    arcQuadPot N u ≤ 1 / 4 := by
  have hm' : 2 ≤ N / 4 - 1 := by omega
  have hm'pos : (0 : ℝ) < ((N / 4 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / 4 - 1)
  unfold arcQuadPot
  dsimp only
  split_ifs with hu
  · have hle : u.val ≤ N / 4 - 1 := by omega
    have hk : (u.val : ℝ) ≤ (N / 4 - 1 : ℕ) := by exact_mod_cast hle
    have hsub : ((N / 4 - 1 - u.val : ℕ) : ℝ) = ((N / 4 - 1 : ℕ) : ℝ) - (u.val : ℝ) := by
      rw [Nat.cast_sub hle]
    rw [hsub, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((2 : ℝ) * (u.val : ℝ) - ((N / 4 - 1 : ℕ) : ℝ))]
  · norm_num

theorem arcQuadPot_eq_of_lt {N : ℕ} {u : ZMod N} (hu : u.val < N / 4) :
    arcQuadPot N u =
      ((u.val : ℝ) * (((N / 4 - 1 : ℕ) : ℝ) - (u.val : ℝ))) / ((N / 4 - 1 : ℕ) : ℝ) ^ 2 := by
  unfold arcQuadPot; dsimp only
  simp only [hu, ite_true]
  rw [Nat.cast_sub (by omega : u.val ≤ N / 4 - 1)]

theorem arcQuadPot_eq_zero_of_ge {N : ℕ} {u : ZMod N} (hu : ¬ u.val < N / 4) :
    arcQuadPot N u = 0 := by
  unfold arcQuadPot; dsimp only
  simp only [hu, ite_false]

private theorem zmod_add_one_val' {N : ℕ} [NeZero N] {u : ZMod N} (hu : u.val + 1 < N) :
    (u + 1).val = u.val + 1 := by
  have h : u + 1 = ((u.val + 1 : ℕ) : ZMod N) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast_of_lt hu]

private theorem zmod_sub_one_val' {N : ℕ} [NeZero N] {u : ZMod N} (hu : 0 < u.val) :
    (u - 1).val = u.val - 1 := by
  have h : u - 1 = ((u.val - 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub hu, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast_of_lt (by have := ZMod.val_lt u; omega)]

private theorem doubleBarbell_zero_off' {N : ℕ} (alpha : ℝ) (t : ℕ) (x y : ZMod N)
    (h1 : y ≠ x + 1) (h2 : y ≠ x - 1) :
    doubleBarbell N alpha t x y = 0 := by
  unfold doubleBarbell
  have hnot : ¬ (y - x = 1 ∨ x - y = 1) := by
    rintro (h | h)
    · exact h1 (by linear_combination h)
    · exact h2 (by linear_combination -h)
  simp [hnot]

/-- Pointwise drift lower bound for `arcQuadPot N` under `lazyKernel (doubleBarbell N alpha) t`. -/
theorem arcQuadPot_drift_ge {N : ℕ} [NeZero N] (hN : 12 ≤ N) (alpha : ℝ) (t : ℕ)
    (u : ZMod N) :
    (if u = 0 ∨ u.val = N / 4 - 1 then 1 / (4 * ((N / 4 - 1 : ℕ) : ℝ)) else 0) ≤
      ((∑ v, lazyKernel (doubleBarbell N alpha) t u v * arcQuadPot N v) - arcQuadPot N u) +
        1 / (2 * ((N / 4 - 1 : ℕ) : ℝ) ^ 2) := by
  have hpm : PositiveMass (doubleBarbell N alpha) := fun s x =>
    mass_pos (doubleBarbell N alpha) (by norm_num) (doubleBarbell_nonnegative N alpha)
      (doubleBarbell_edgeLowerBound N alpha) s x
  rw [lazyKernel_drift_eq (by omega) (doubleBarbell N alpha)
    (fun s x y h1 h2 => doubleBarbell_zero_off' alpha s x y h1 h2) hpm t (arcQuadPot N) u]
  set m := N / 4
  set m' := m - 1
  have hm3 : 3 ≤ m := by omega
  have hm'2 : 2 ≤ m' := by omega
  have hm'pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
  have hwge : 1 ≤ heavyWeight t alpha := one_le_heavyWeight t alpha
  have hwpos : 0 < heavyWeight t alpha := heavyWeight_pos t alpha
  by_cases hA : u.val < m
  · by_cases hu0 : u.val = 0
    · -- Case 1a: u = 0
      have hu_eq : u = 0 := ZMod.val_injective N (by rw [hu0, ZMod.val_zero])
      have hif : (u = 0 ∨ u.val = m') := Or.inl hu_eq
      simp only [hif, ite_true]
      have hg_u : arcQuadPot N u = 0 := by
        rw [arcQuadPot_eq_of_lt hA, hu0, Nat.cast_zero, zero_mul, zero_div]
      have hu1_val : (u + 1).val = 1 := by rw [zmod_add_one_val' (by omega), hu0]
      have hg_u1 : arcQuadPot N (u + 1) = ((m' - 1 : ℕ) : ℝ) / ((m' : ℝ) ^ 2) := by
        rw [arcQuadPot_eq_of_lt (by rw [hu1_val]; omega), hu1_val, Nat.cast_one, one_mul,
          Nat.cast_sub (by omega : 1 ≤ N / 4 - 1), Nat.cast_one]
      have hum1_eq : u - 1 = ((N - 1 : ℕ) : ZMod N) := by
        rw [hu_eq, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, ZMod.natCast_self, zero_sub]
      have hum1_val : (u - 1).val = N - 1 := by
        rw [hum1_eq, ZMod.val_natCast_of_lt (by omega)]
      have hg_um1 : arcQuadPot N (u - 1) = 0 :=
        arcQuadPot_eq_zero_of_ge (by rw [hum1_val]; omega)
      have hK_val : 1 / 4 ≤ lazyKernel (doubleBarbell N alpha) t u (u + 1) := by
        have hne : u - 1 ≠ u + 1 := by
          intro h; have := congrArg ZMod.val h; rw [hum1_val, hu1_val] at this; omega
        have hmass : mass (doubleBarbell N alpha) t u = (1 / 2) * (heavyWeight t alpha + 1) := by
          rw [mass_eq_two (doubleBarbell N alpha) t u
            (fun y h1 h2 => doubleBarbell_zero_off' alpha t u y h1 h2) hne]
          have hhu : heavyVertex N u := Or.inr (Or.inl hA)
          have hhu1 : heavyVertex N (u + 1) := Or.inr (Or.inl (by omega))
          have hhum1 : ¬ heavyVertex N (u - 1) := by unfold heavyVertex; omega
          have c1 : doubleBarbell N alpha t u (u + 1) = (1 / 2) * heavyWeight t alpha := by
            unfold doubleBarbell; simp [hhu, hhu1]
          have c2 : doubleBarbell N alpha t u (u - 1) = 1 / 2 := by
            unfold doubleBarbell; simp [hhum1]
          rw [c1, c2]; ring
        have hhu : heavyVertex N u := Or.inr (Or.inl hA)
        have hhu1 : heavyVertex N (u + 1) := Or.inr (Or.inl (by omega))
        have c1 : doubleBarbell N alpha t u (u + 1) = (1 / 2) * heavyWeight t alpha := by
          unfold doubleBarbell; simp [hhu, hhu1]
        have hne_u : u ≠ u + 1 := by
          intro h; have := congrArg ZMod.val h; rw [hu0, hu1_val] at this; omega
        unfold lazyKernel
        simp only [hne_u, ite_false, zero_add]
        rw [c1, hmass]
        have hden : 0 < heavyWeight t alpha + 1 := by positivity
        rw [show (1 / 2 * heavyWeight t alpha) / (2 * (1 / 2 * (heavyWeight t alpha + 1))) =
            heavyWeight t alpha / (2 * (heavyWeight t alpha + 1)) by field_simp]
        rw [le_div_iff₀ (by positivity)]
        linarith
      rw [hg_u, hg_u1, hg_um1, sub_zero, sub_zero, mul_zero, add_zero]
      have hmul : (1 / 4 : ℝ) * (((m' - 1 : ℕ) : ℝ) / ((m' : ℝ) ^ 2)) ≤
          lazyKernel (doubleBarbell N alpha) t u (u + 1) * (((m' - 1 : ℕ) : ℝ) / ((m' : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hK_val (by positivity)
      have hm'sub : ((m' - 1 : ℕ) : ℝ) = (m' : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m'), Nat.cast_one]
      have halg : 1 / (4 * (m' : ℝ)) ≤
          (1 / 4 : ℝ) * (((m' - 1 : ℕ) : ℝ) / ((m' : ℝ) ^ 2)) + 1 / (2 * (m' : ℝ) ^ 2) := by
        rw [hm'sub]
        field_simp
        linarith
      exact le_trans halg (add_le_add hmul le_rfl)
    · by_cases hum : u.val = m'
      · -- Case 1b: u.val = m'
        have hif : (u = 0 ∨ u.val = m') := Or.inr hum
        simp only [hif, ite_true]
        have hg_u : arcQuadPot N u = 0 := by
          rw [arcQuadPot_eq_of_lt hA, hum]
          rw [show (N / 4 - 1 : ℕ) = m' from rfl, sub_self, mul_zero, zero_div]
        have hum1_val : (u - 1).val = m' - 1 := by
          rw [zmod_sub_one_val' (by omega), hum]
        have hg_um1 : arcQuadPot N (u - 1) = ((m' - 1 : ℕ) : ℝ) / ((m' : ℝ) ^ 2) := by
          rw [arcQuadPot_eq_of_lt (by rw [hum1_val]; omega), hum1_val,
            Nat.cast_sub (by omega : 1 ≤ m'), Nat.cast_one]
          change (((m' : ℝ) - 1) * (((m' : ℝ)) - ((m' : ℝ) - 1))) / (m' : ℝ) ^ 2 =
            ((m' : ℝ) - 1) / (m' : ℝ) ^ 2
          ring
        have hu1_val : (u + 1).val = m := by
          rw [zmod_add_one_val' (by omega), hum]; omega
        have hg_u1 : arcQuadPot N (u + 1) = 0 :=
          arcQuadPot_eq_zero_of_ge (by rw [hu1_val]; omega)
        have hK_val : 1 / 4 ≤ lazyKernel (doubleBarbell N alpha) t u (u - 1) := by
          have hne : u - 1 ≠ u + 1 := by
            intro h; have := congrArg ZMod.val h; rw [hum1_val, hu1_val] at this; omega
          have hmass : mass (doubleBarbell N alpha) t u = (1 / 2) * (heavyWeight t alpha + 1) := by
            rw [mass_eq_two (doubleBarbell N alpha) t u
              (fun y h1 h2 => doubleBarbell_zero_off' alpha t u y h1 h2) hne]
            have hhu : heavyVertex N u := Or.inr (Or.inl hA)
            have hhum1 : heavyVertex N (u - 1) := Or.inr (Or.inl (by omega))
            have hhu1 : ¬ heavyVertex N (u + 1) := by unfold heavyVertex; omega
            have c1 : doubleBarbell N alpha t u (u + 1) = 1 / 2 := by
              unfold doubleBarbell; simp [hhu1]
            have c2 : doubleBarbell N alpha t u (u - 1) = (1 / 2) * heavyWeight t alpha := by
              unfold doubleBarbell; simp [hhu, hhum1]
            rw [c1, c2]; ring
          have hhu : heavyVertex N u := Or.inr (Or.inl hA)
          have hhum1 : heavyVertex N (u - 1) := Or.inr (Or.inl (by omega))
          have c2 : doubleBarbell N alpha t u (u - 1) = (1 / 2) * heavyWeight t alpha := by
            unfold doubleBarbell; simp [hhu, hhum1]
          have hne_u : u ≠ u - 1 := by
            intro h; have := congrArg ZMod.val h; rw [hum, hum1_val] at this; omega
          unfold lazyKernel
          simp only [hne_u, ite_false, zero_add]
          rw [c2, hmass]
          rw [show (1 / 2 * heavyWeight t alpha) / (2 * (1 / 2 * (heavyWeight t alpha + 1))) =
              heavyWeight t alpha / (2 * (heavyWeight t alpha + 1)) by field_simp]
          rw [le_div_iff₀ (by positivity)]
          linarith
        rw [hg_u, hg_u1, hg_um1, sub_zero, sub_zero, mul_zero, zero_add]
        have hmul : (1 / 4 : ℝ) * (((m' - 1 : ℕ) : ℝ) / ((m' : ℝ) ^ 2)) ≤
            lazyKernel (doubleBarbell N alpha) t u (u - 1) * (((m' - 1 : ℕ) : ℝ) / ((m' : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hK_val (by positivity)
        have hm'sub : ((m' - 1 : ℕ) : ℝ) = (m' : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m'), Nat.cast_one]
        have halg : 1 / (4 * (m' : ℝ)) ≤
            (1 / 4 : ℝ) * (((m' - 1 : ℕ) : ℝ) / ((m' : ℝ) ^ 2)) + 1 / (2 * (m' : ℝ) ^ 2) := by
          rw [hm'sub]
          field_simp
          linarith
        exact le_trans halg (add_le_add hmul le_rfl)
      · -- Case 1c: interior of A (0 < u.val < m')
        have hnot : ¬ (u = 0 ∨ u.val = m') := by
          rintro (rfl | h)
          · simp [ZMod.val_zero] at hu0
          · exact hum h
        simp only [hnot, ite_false]
        have hu1_val : (u + 1).val = u.val + 1 := zmod_add_one_val' (by omega)
        have hum1_val : (u - 1).val = u.val - 1 := zmod_sub_one_val' (by omega)
        have hhu : heavyVertex N u := Or.inr (Or.inl hA)
        have hhu1 : heavyVertex N (u + 1) := Or.inr (Or.inl (by omega))
        have hhum1 : heavyVertex N (u - 1) := Or.inr (Or.inl (by omega))
        have hmass : mass (doubleBarbell N alpha) t u = heavyWeight t alpha := by
          have hne : u - 1 ≠ u + 1 := by
            intro h; have := congrArg ZMod.val h; rw [hum1_val, hu1_val] at this; omega
          rw [mass_eq_two (doubleBarbell N alpha) t u
            (fun y h1 h2 => doubleBarbell_zero_off' alpha t u y h1 h2) hne]
          have c1 : doubleBarbell N alpha t u (u + 1) = (1 / 2) * heavyWeight t alpha := by
            unfold doubleBarbell; simp [hhu, hhu1]
          have c2 : doubleBarbell N alpha t u (u - 1) = (1 / 2) * heavyWeight t alpha := by
            unfold doubleBarbell; simp [hhu, hhum1]
          rw [c1, c2]; ring
        have hK1 : lazyKernel (doubleBarbell N alpha) t u (u + 1) = 1 / 4 := by
          have hne : u ≠ u + 1 := by
            intro h; have := congrArg ZMod.val h; rw [hu1_val] at this; omega
          have c1 : doubleBarbell N alpha t u (u + 1) = (1 / 2) * heavyWeight t alpha := by
            unfold doubleBarbell; simp [hhu, hhu1]
          unfold lazyKernel
          simp only [hne, ite_false]
          rw [c1, hmass]
          field_simp
          ring
        have hK2 : lazyKernel (doubleBarbell N alpha) t u (u - 1) = 1 / 4 := by
          have hne : u ≠ u - 1 := by
            intro h; have := congrArg ZMod.val h; rw [hum1_val] at this; omega
          have c2 : doubleBarbell N alpha t u (u - 1) = (1 / 2) * heavyWeight t alpha := by
            unfold doubleBarbell; simp [hhu, hhum1]
          unfold lazyKernel
          simp only [hne, ite_false]
          rw [c2, hmass]
          field_simp
          ring
        have hg_u : arcQuadPot N u = ((u.val : ℝ) * ((m' : ℝ) - (u.val : ℝ))) / (m' : ℝ) ^ 2 :=
          arcQuadPot_eq_of_lt hA
        have hg_u1 : arcQuadPot N (u + 1) =
            (((u.val : ℝ) + 1) * ((m' : ℝ) - ((u.val : ℝ) + 1))) / (m' : ℝ) ^ 2 := by
          rw [arcQuadPot_eq_of_lt (by rw [hu1_val]; omega), hu1_val, Nat.cast_add, Nat.cast_one]
        have hg_um1 : arcQuadPot N (u - 1) =
            (((u.val : ℝ) - 1) * ((m' : ℝ) - ((u.val : ℝ) - 1))) / (m' : ℝ) ^ 2 := by
          rw [arcQuadPot_eq_of_lt (by rw [hum1_val]; omega), hum1_val,
            Nat.cast_sub (by omega : 1 ≤ u.val), Nat.cast_one]
        rw [hK1, hK2, hg_u, hg_u1, hg_um1]
        field_simp
        linarith
  · -- Case 2: u ∉ A (m ≤ u.val < N)
    have hnot : ¬ (u = 0 ∨ u.val = m') := by
      rintro (rfl | h)
      · simp [ZMod.val_zero] at hA
        omega
      · omega
    simp only [hnot, ite_false]
    have hg_u : arcQuadPot N u = 0 := arcQuadPot_eq_zero_of_ge hA
    have hKnn : ∀ v, 0 ≤ lazyKernel (doubleBarbell N alpha) t u v := fun v =>
      lazyKernel_nonneg (doubleBarbell N alpha) (doubleBarbell_nonnegative N alpha) t u v (hpm t u)
    have h1 : 0 ≤ lazyKernel (doubleBarbell N alpha) t u (u + 1) * (arcQuadPot N (u + 1) - arcQuadPot N u) :=
      mul_nonneg (hKnn _) (by rw [hg_u, sub_zero]; exact arcQuadPot_nonneg N _)
    have h2 : 0 ≤ lazyKernel (doubleBarbell N alpha) t u (u - 1) * (arcQuadPot N (u - 1) - arcQuadPot N u) :=
      mul_nonneg (hKnn _) (by rw [hg_u, sub_zero]; exact arcQuadPot_nonneg N _)
    linarith [show (0 : ℝ) ≤ 1 / (2 * ((N / 4 - 1 : ℕ) : ℝ) ^ 2) by positivity]

/-- Expectation corollary for `arcQuadPot N`:
`lawAt c t x 0 + lawAt c t x m' ≤ 4 * m' * (u_{t+1} - u_t) + 2 / m'`,
where `u_t = ∑ u, lawAt c t x u * arcQuadPot N u`. -/
theorem lawAt_doubleBarbell_boundary_le_quad {N : ℕ} [NeZero N] (hN : 12 ≤ N)
    (alpha : ℝ) (t : ℕ) (x : ZMod N) :
    lawAt (doubleBarbell N alpha) t x 0 +
      lawAt (doubleBarbell N alpha) t x ((N / 4 - 1 : ℕ) : ZMod N) ≤
      4 * ((N / 4 - 1 : ℕ) : ℝ) *
        (∑ v, lawAt (doubleBarbell N alpha) (t + 1) x v * arcQuadPot N v -
          ∑ u, lawAt (doubleBarbell N alpha) t x u * arcQuadPot N u) +
        2 / ((N / 4 - 1 : ℕ) : ℝ) := by
  have hnn : Nonnegative (doubleBarbell N alpha) := doubleBarbell_nonnegative N alpha
  have hpm : PositiveMass (doubleBarbell N alpha) := fun s u =>
    mass_pos (doubleBarbell N alpha) (by norm_num) hnn
      (doubleBarbell_edgeLowerBound N alpha) s u
  have hm'pos : (0 : ℝ) < ((N / 4 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / 4 - 1)
  have hstep : ∑ v, lawAt (doubleBarbell N alpha) (t + 1) x v * arcQuadPot N v =
      ∑ u, lawAt (doubleBarbell N alpha) t x u *
        ∑ v, lazyKernel (doubleBarbell N alpha) (t + 1) u v * arcQuadPot N v := by
    simp only [lawAt, timeInhomogLaw]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hsum_ge : (lawAt (doubleBarbell N alpha) t x 0 +
        lawAt (doubleBarbell N alpha) t x ((N / 4 - 1 : ℕ) : ZMod N)) /
        (4 * ((N / 4 - 1 : ℕ) : ℝ)) ≤
      (∑ v, lawAt (doubleBarbell N alpha) (t + 1) x v * arcQuadPot N v -
        ∑ u, lawAt (doubleBarbell N alpha) t x u * arcQuadPot N u) +
        1 / (2 * ((N / 4 - 1 : ℕ) : ℝ) ^ 2) := by
    rw [hstep, ← Finset.sum_sub_distrib]
    have hterm : ∑ u : ZMod N, (if u = 0 ∨ u.val = N / 4 - 1 then
          lawAt (doubleBarbell N alpha) t x u / (4 * ((N / 4 - 1 : ℕ) : ℝ)) else 0) ≤
        ∑ u : ZMod N, (lawAt (doubleBarbell N alpha) t x u *
            (∑ v, lazyKernel (doubleBarbell N alpha) (t + 1) u v * arcQuadPot N v - arcQuadPot N u) +
          lawAt (doubleBarbell N alpha) t x u * (1 / (2 * ((N / 4 - 1 : ℕ) : ℝ) ^ 2))) := by
      refine Finset.sum_le_sum fun u _ => ?_
      have hmu : 0 ≤ lawAt (doubleBarbell N alpha) t x u :=
        lawAt_nonneg (doubleBarbell N alpha) hnn hpm t x u
      have hd := arcQuadPot_drift_ge hN alpha (t + 1) u
      have hmul := mul_le_mul_of_nonneg_left hd hmu
      rw [mul_add] at hmul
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
      · apply ZMod.val_injective; rw [h, ZMod.val_natCast_of_lt (by omega)]
      · rw [h, ZMod.val_natCast_of_lt (by omega)]
    have hlhs : (∑ u : ZMod N, if u = 0 ∨ u.val = N / 4 - 1 then
          lawAt (doubleBarbell N alpha) t x u / (4 * ((N / 4 - 1 : ℕ) : ℝ)) else 0) =
        (lawAt (doubleBarbell N alpha) t x 0 +
          lawAt (doubleBarbell N alpha) t x ((N / 4 - 1 : ℕ) : ZMod N)) /
          (4 * ((N / 4 - 1 : ℕ) : ℝ)) := by
      simp_rw [hval_iff]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : Finset.univ.filter (fun u : ZMod N => u = 0 ∨ u = ((N / 4 - 1 : ℕ) : ZMod N)) =
          {0, ((N / 4 - 1 : ℕ) : ZMod N)} := by
        ext u; simp [Finset.mem_insert, Finset.mem_singleton]
      rw [hfilt, Finset.sum_pair hbnd_ne, add_div]
    have hrhs : (∑ u : ZMod N, (lawAt (doubleBarbell N alpha) t x u *
            (∑ v, lazyKernel (doubleBarbell N alpha) (t + 1) u v * arcQuadPot N v - arcQuadPot N u) +
          lawAt (doubleBarbell N alpha) t x u * (1 / (2 * ((N / 4 - 1 : ℕ) : ℝ) ^ 2)))) =
        (∑ u, lawAt (doubleBarbell N alpha) t x u *
            ∑ v, lazyKernel (doubleBarbell N alpha) (t + 1) u v * arcQuadPot N v -
          ∑ u, lawAt (doubleBarbell N alpha) t x u * arcQuadPot N u) +
          1 / (2 * ((N / 4 - 1 : ℕ) : ℝ) ^ 2) := by
      rw [Finset.sum_add_distrib]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        lawAt_sum (doubleBarbell N alpha) hpm t x, one_mul]
    rw [hlhs, hrhs, ← Finset.sum_sub_distrib] at hterm
    exact hterm
  have hmul4 := mul_le_mul_of_nonneg_left hsum_ge (show (0 : ℝ) ≤ 4 * ((N / 4 - 1 : ℕ) : ℝ) by positivity)
  have hL : 4 * ((N / 4 - 1 : ℕ) : ℝ) * ((lawAt (doubleBarbell N alpha) t x 0 +
      lawAt (doubleBarbell N alpha) t x ((N / 4 - 1 : ℕ) : ZMod N)) /
      (4 * ((N / 4 - 1 : ℕ) : ℝ))) =
      lawAt (doubleBarbell N alpha) t x 0 +
      lawAt (doubleBarbell N alpha) t x ((N / 4 - 1 : ℕ) : ZMod N) := by
    field_simp
  have hR : 4 * ((N / 4 - 1 : ℕ) : ℝ) * (1 / (2 * ((N / 4 - 1 : ℕ) : ℝ) ^ 2)) =
      2 / ((N / 4 - 1 : ℕ) : ℝ) := by
    field_simp
    ring
  rw [hL, mul_add, hR] at hmul4
  exact hmul4

end EJP.Lib.FinGraph.Cycle