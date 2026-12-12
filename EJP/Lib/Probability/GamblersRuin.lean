module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace EJP.Lib.Probability

/-!
# Gambler's ruin on `{0, ..., L}` (generic library layer)

For a symmetric lazy random walk on `{0, ..., L}` absorbed at `0` and `L` with
transition weights `p_stay`, `p_left = p_right` summing to `1`, the linear
function `k ↦ k / L` is harmonic on the interior `{1, ..., L - 1}`.

Consequently:
1. Any harmonic function with boundary values `f 0 = 0` and `f L = 1` satisfies
   `f k = (k : ℝ) / L` for all `k ≤ L` (`harmonic_eq_div`).
2. The finite-time probability `hitRightProb L p_stay p_left p_right t k` of
   reaching `L` before `0` within `t` steps satisfies `≤ (k : ℝ) / L` for all `t`
   (`hitRightProb_le_div`), regardless of the laziness parameter `p_stay`.
-/

/-- Finite-time probability of hitting `L` before `0` within `t` steps starting from `k`,
for a walk on `{0, ..., L}` absorbed at `0` and `L`. -/
@[expose] noncomputable def hitRightProb (L : ℕ) (p_stay p_left p_right : ℝ) :
    ℕ → ℕ → ℝ
  | 0, k => if k = L then 1 else 0
  | t + 1, k =>
      if k = 0 then 0
      else if L ≤ k then 1
      else p_stay * hitRightProb L p_stay p_left p_right t k +
           p_left * hitRightProb L p_stay p_left p_right t (k - 1) +
           p_right * hitRightProb L p_stay p_left p_right t (k + 1)

/-- For a symmetric lazy walk (`p_stay + p_left + p_right = 1`, `p_left = p_right`),
`k ↦ (k : ℝ) / L` is invariant under one interior step. -/
theorem linear_harmonic_step {L : ℕ} (hL : 0 < L) {p_stay p_left p_right : ℝ}
    (hsum : p_stay + p_left + p_right = 1) (hsym : p_left = p_right)
    {k : ℕ} (hk0 : 0 < k) :
    p_stay * ((k : ℝ) / L) + p_left * (((k - 1 : ℕ) : ℝ) / L) +
      p_right * (((k + 1 : ℕ) : ℝ) / L) = (k : ℝ) / L := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk0, Nat.cast_one]
  have hk2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  rw [hk1, hk2, ← hsym]
  have hL_inv : p_stay * ((k : ℝ) / L) + p_left * (((k : ℝ) - 1) / L) +
      p_left * (((k : ℝ) + 1) / L) =
      (p_stay + p_left + p_left) * ((k : ℝ) / L) := by
    ring
  have hsum' : p_stay + p_left + p_left = 1 := by linarith
  rw [hL_inv, hsum', one_mul]

/-- Finite-time gambler's-ruin upper bound: `hitRightProb ... t k ≤ (k : ℝ) / L`
for all `t : ℕ` and `k ≤ L`, regardless of laziness. -/
theorem hitRightProb_le_div {L : ℕ} (hL : 0 < L) {p_stay p_left p_right : ℝ}
    (hp0 : 0 ≤ p_stay) (hpl0 : 0 ≤ p_left) (hpr0 : 0 ≤ p_right)
    (hsum : p_stay + p_left + p_right = 1) (hsym : p_left = p_right)
    (t : ℕ) : ∀ k, k ≤ L → hitRightProb L p_stay p_left p_right t k ≤ (k : ℝ) / L := by
  induction t with
  | zero =>
    intro k hk
    simp only [hitRightProb]
    split_ifs with h
    · rw [h]
      have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      rw [div_self hL0]
    · positivity
  | succ t ih =>
    intro k hk
    simp only [hitRightProb]
    split_ifs with hk0 hkL
    · positivity
    · have hL_eq : k = L := Nat.le_antisymm hk hkL
      rw [hL_eq]
      have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      rw [div_self hL0]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have h1 : hitRightProb L p_stay p_left p_right t k ≤ (k : ℝ) / L := ih k hk
      have h2 : hitRightProb L p_stay p_left p_right t (k - 1) ≤ ((k - 1 : ℕ) : ℝ) / L :=
        ih (k - 1) (Nat.le_trans (Nat.sub_le k 1) hk)
      have h3 : hitRightProb L p_stay p_left p_right t (k + 1) ≤ ((k + 1 : ℕ) : ℝ) / L :=
        ih (k + 1) (Nat.lt_of_not_ge hkL)
      have hstep : p_stay * hitRightProb L p_stay p_left p_right t k +
          p_left * hitRightProb L p_stay p_left p_right t (k - 1) +
          p_right * hitRightProb L p_stay p_left p_right t (k + 1) ≤
          p_stay * ((k : ℝ) / L) + p_left * (((k - 1 : ℕ) : ℝ) / L) +
          p_right * (((k + 1 : ℕ) : ℝ) / L) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left h1 hp0
        · exact mul_le_mul_of_nonneg_left h2 hpl0
        · exact mul_le_mul_of_nonneg_left h3 hpr0
      exact le_trans hstep (linear_harmonic_step hL hsum hsym hkpos).le

/-- Uniqueness of the linear harmonic function on `{0, ..., L}`: any `f : ℕ → ℝ`
with `f 0 = 0`, `f L = 1`, and `f k = p_stay * f k + p_left * f (k - 1) + p_right * f (k + 1)`
for `0 < k < L` (with `0 < p_left = p_right` and `p_stay + p_left + p_right = 1`)
satisfies `f k = (k : ℝ) / L` for all `k ≤ L`. -/
theorem harmonic_eq_div {L : ℕ} (_hL : 0 < L) {p_stay p_left p_right : ℝ}
    (hpl_pos : 0 < p_left) (hsum : p_stay + p_left + p_right = 1) (hsym : p_left = p_right)
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (hfL : f L = 1)
    (hharm : ∀ k, 0 < k → k < L →
      f k = p_stay * f k + p_left * f (k - 1) + p_right * f (k + 1)) :
    ∀ k, k ≤ L → f k = (k : ℝ) / L := by
  have hdiff : ∀ k, k < L → f (k + 1) - f k = f 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hf0]
    | succ k ih =>
      intro hk
      have hk' : k < L := Nat.lt_of_succ_lt hk
      have hrec := hharm (k + 1) (Nat.succ_pos k) hk
      have h1_eq : p_stay = 1 - 2 * p_left := by linarith
      have hstep : p_left * (f (k + 2) - f (k + 1)) = p_left * (f (k + 1) - f k) := by
        rw [h1_eq, ← hsym] at hrec
        simp only [Nat.add_sub_cancel] at hrec
        linarith
      have hne : p_left ≠ 0 := hpl_pos.ne'
      have hcancel : f (k + 2) - f (k + 1) = f (k + 1) - f k :=
        mul_left_cancel₀ hne hstep
      rw [hcancel, ih hk']
  have hmul : ∀ k, k ≤ L → f k = (k : ℝ) * f 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hf0]
    | succ k ih =>
      intro hk
      have hk' : k < L := hk
      have h1 := hdiff k hk'
      have hih := ih (Nat.le_of_lt hk')
      push_cast
      linarith
  have hf1 : f 1 = 1 / (L : ℝ) := by
    have hL_eq := hmul L le_rfl
    rw [hfL] at hL_eq
    exact eq_one_div_of_mul_eq_one_right hL_eq.symm
  intro k hk
  rw [hmul k hk, hf1, mul_one_div]

end EJP.Lib.Probability