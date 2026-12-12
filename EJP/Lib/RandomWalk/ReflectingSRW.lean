module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

open scoped BigOperators

public section

namespace EJP.Lib.RandomWalk

/-!
# Reflecting simple random walk on `{0, ..., m}` (generic library layer)

The reflecting simple random walk on `Fin (m + 1)` moves symmetrically `(1/2, 1/2)`
at interior vertices `0 < k < m`, and reflects deterministically from `0` to `1`
and from `m` to `m - 1`.

Its reversible probability measure `reflPi m` assigns weight `1 / (2 * m)` to the
two endpoints `0, m` and `1 / m` to each interior vertex. Since the uniform
distribution `1 / (m + 1)` is pointwise bounded by `2 * reflPi m`, the boundary
probability at any step `j` starting from `unifDist m` is at most `2 / m`
(`reflLaw_boundary_le`).
-/

/-- Reflecting SRW transition kernel on `Fin (m + 1)`. -/
@[expose] noncomputable def reflStep (m : ℕ) (k j : Fin (m + 1)) : ℝ :=
  if k.val = 0 then (if j.val = 1 then 1 else 0)
  else if k.val = m then (if j.val = m - 1 then 1 else 0)
  else (if j.val = k.val - 1 then 1 / 2 else 0) + (if j.val = k.val + 1 then 1 / 2 else 0)

/-- Reversible probability measure of the reflecting SRW on `Fin (m + 1)`. -/
@[expose] noncomputable def reflPi (m : ℕ) (k : Fin (m + 1)) : ℝ :=
  if k.val = 0 ∨ k.val = m then 1 / (2 * (m : ℝ)) else 1 / (m : ℝ)

/-- Uniform distribution on `Fin (m + 1)`. -/
@[expose] noncomputable def unifDist (m : ℕ) (_k : Fin (m + 1)) : ℝ :=
  1 / ((m : ℝ) + 1)

/-- Law at step `t` of the reflecting SRW started from `μ₀`. -/
@[expose] noncomputable def reflLaw (m : ℕ) (μ₀ : Fin (m + 1) → ℝ) :
    ℕ → Fin (m + 1) → ℝ
  | 0 => μ₀
  | t + 1 => fun j => ∑ k : Fin (m + 1), reflLaw m μ₀ t k * reflStep m k j

theorem reflStep_nonneg (m : ℕ) (k j : Fin (m + 1)) : 0 ≤ reflStep m k j := by
  unfold reflStep
  split_ifs <;> norm_num

theorem reflPi_nonneg (m : ℕ) (k : Fin (m + 1)) : 0 ≤ reflPi m k := by
  unfold reflPi
  split_ifs <;> positivity

theorem reflStep_sum {m : ℕ} (hm : 1 ≤ m) (k : Fin (m + 1)) :
    ∑ j : Fin (m + 1), reflStep m k j = 1 := by
  unfold reflStep
  split_ifs with h0 hm_eq
  · have h1 : (⟨1, by omega⟩ : Fin (m + 1)) ∈ (Finset.univ : Finset (Fin (m + 1))) :=
      Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp
    · intro b _ hb
      have hbv : b.val ≠ 1 := fun h => hb (Fin.ext h)
      simp [hbv]
    · intro hnot; exact absurd h1 hnot
  · have hpred : (⟨m - 1, by omega⟩ : Fin (m + 1)) ∈ (Finset.univ : Finset (Fin (m + 1))) :=
      Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
    · simp
    · intro b _ hb
      have hbv : b.val ≠ m - 1 := fun h => hb (Fin.ext h)
      simp [hbv]
    · intro hnot; exact absurd hpred hnot
  · have hk1 : k.val - 1 < m + 1 := by omega
    have hk2 : k.val + 1 < m + 1 := by omega
    rw [Finset.sum_add_distrib]
    have s1 : (∑ j : Fin (m + 1), if j.val = k.val - 1 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      rw [Finset.sum_eq_single ⟨k.val - 1, hk1⟩]
      · simp
      · intro b _ hb
        have hbv : b.val ≠ k.val - 1 := fun h => hb (Fin.ext h)
        simp [hbv]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have s2 : (∑ j : Fin (m + 1), if j.val = k.val + 1 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      rw [Finset.sum_eq_single ⟨k.val + 1, hk2⟩]
      · simp
      · intro b _ hb
        have hbv : b.val ≠ k.val + 1 := fun h => hb (Fin.ext h)
        simp [hbv]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [s1, s2, add_halves]

theorem reflPi_sum {m : ℕ} (hm : 1 ≤ m) :
    ∑ k : Fin (m + 1), reflPi m k = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum2 : ∑ k : Fin (m + 1), (if k.val = 0 ∨ k.val = m then (1 : ℝ) else 2) = 2 * (m : ℝ) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, true_or, ↓reduceIte, Fin.val_succ]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.succ_eq_add_one]
    have hmid : (∑ x : Fin n, if x.val + 1 = 0 ∨ x.val + 1 = n + 1 then (1 : ℝ) else 2) =
        2 * (n : ℝ) := by
      have heq : ∀ x : Fin n, (if x.val + 1 = 0 ∨ x.val + 1 = n + 1 then (1 : ℝ) else 2) = 2 := by
        intro x
        simp [x.isLt.ne]
      simp only [heq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hmid]
    simp only [or_true, ↓reduceIte]
    push_cast
    ring
  have hpi : ∀ k : Fin (m + 1), reflPi m k =
      (if k.val = 0 ∨ k.val = m then (1 : ℝ) else 2) / (2 * (m : ℝ)) := by
    intro k
    unfold reflPi
    split_ifs
    · ring
    · field_simp [hm0]
  simp_rw [hpi, div_eq_mul_inv]
  rw [← Finset.sum_mul, hsum2, mul_inv_cancel₀ (by positivity)]

private theorem reflPi_reversible_succ {m : ℕ} (hm : 1 ≤ m) {k j : Fin (m + 1)}
    (hkj : j.val = k.val + 1) :
    reflPi m k * reflStep m k j = reflPi m j * reflStep m j k := by
  have hk_lt : k.val < m := by have := j.isLt; omega
  have hj_pos : 0 < j.val := by omega
  have hL : reflStep m k j = if k.val = 0 then 1 else 1 / 2 := by
    unfold reflStep
    by_cases hk0 : k.val = 0
    · simp [hk0, hkj]
    · have hkm : k.val ≠ m := hk_lt.ne
      have h1 : k.val + 1 ≠ k.val - 1 := by omega
      simp [hk0, hkm, hkj, h1]
  have hR : reflStep m j k = if j.val = m then 1 else 1 / 2 := by
    unfold reflStep
    have hj0 : j.val ≠ 0 := hj_pos.ne'
    have hm0 : m ≠ 0 := by omega
    by_cases hjm : j.val = m
    · have hsub : k.val = m - 1 := by omega
      simp [hjm, hsub, hm0]
    · have h1 : k.val = j.val - 1 := by omega
      have h2 : j.val - 1 ≠ j.val + 1 := by omega
      simp [hj0, hjm, h1, h2]
  have hpiL : reflPi m k = if k.val = 0 then 1 / (2 * (m : ℝ)) else 1 / (m : ℝ) := by
    unfold reflPi
    have hkm : k.val ≠ m := hk_lt.ne
    simp [hkm]
  have hpiR : reflPi m j = if j.val = m then 1 / (2 * (m : ℝ)) else 1 / (m : ℝ) := by
    unfold reflPi
    have hj0 : j.val ≠ 0 := hj_pos.ne'
    simp [hj0]
  rw [hL, hR, hpiL, hpiR]
  by_cases hk0 : k.val = 0 <;> by_cases hjm : j.val = m <;> simp [hk0, hjm]

/-- Detailed balance for the reflecting SRW. -/
theorem reflPi_reversible {m : ℕ} (hm : 1 ≤ m) (k j : Fin (m + 1)) :
    reflPi m k * reflStep m k j = reflPi m j * reflStep m j k := by
  have hstep_zero : ∀ a b : Fin (m + 1), b.val ≠ a.val + 1 → a.val ≠ b.val + 1 →
      reflStep m a b = 0 := by
    intro a b h1 h2
    unfold reflStep
    by_cases ha0 : a.val = 0
    · simp [ha0, show b.val ≠ 1 by omega]
    · by_cases ham : a.val = m
      · have hm0 : m ≠ 0 := by omega
        simp [ham, hm0, show b.val ≠ m - 1 by omega]
      · simp [ha0, ham, show b.val ≠ a.val - 1 by omega, h1]
  by_cases hkj : j.val = k.val + 1
  · exact reflPi_reversible_succ hm hkj
  · by_cases hjk : k.val = j.val + 1
    · exact (reflPi_reversible_succ hm hjk).symm
    · rw [hstep_zero k j hkj hjk, hstep_zero j k hjk hkj, mul_zero, mul_zero]

/-- `reflPi m` is stationary for `reflStep m`. -/
theorem reflPi_invariant {m : ℕ} (hm : 1 ≤ m) (j : Fin (m + 1)) :
    ∑ k : Fin (m + 1), reflPi m k * reflStep m k j = reflPi m j := by
  simp_rw [reflPi_reversible hm _ j, ← Finset.mul_sum, reflStep_sum hm j, mul_one]

/-- Pointwise comparison: if `μ₀ ≤ C * reflPi m`, the bound persists at every step `t`. -/
theorem reflLaw_le_mul_reflPi {m : ℕ} (hm : 1 ≤ m) {μ₀ : Fin (m + 1) → ℝ} {C : ℝ}
    (h0 : ∀ k, μ₀ k ≤ C * reflPi m k) (t : ℕ) :
    ∀ k, reflLaw m μ₀ t k ≤ C * reflPi m k := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro j
    simp only [reflLaw]
    calc ∑ k : Fin (m + 1), reflLaw m μ₀ t k * reflStep m k j
        ≤ ∑ k : Fin (m + 1), (C * reflPi m k) * reflStep m k j :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (ih k) (reflStep_nonneg m k j)
      _ = C * ∑ k : Fin (m + 1), reflPi m k * reflStep m k j := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = C * reflPi m j := by rw [reflPi_invariant hm j]

theorem unifDist_le_two_mul_reflPi {m : ℕ} (hm : 1 ≤ m) (k : Fin (m + 1)) :
    unifDist m k ≤ 2 * reflPi m k := by
  unfold unifDist reflPi
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (m : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  split_ifs
  · have h2 : 2 * (1 / (2 * (m : ℝ))) = 1 / (m : ℝ) := by field_simp
    rw [h2]
    exact one_div_le_one_div_of_le hmpos hm1
  · have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hmpos hm1
    have h2 : 1 / (m : ℝ) ≤ 2 * (1 / (m : ℝ)) := by linarith [one_div_nonneg.mpr hmpos.le]
    exact le_trans h1 h2

/-- Uniform `2 / m` boundary bound for the reflecting jump chain started from `unifDist m`. -/
theorem reflLaw_boundary_le {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    reflLaw m (unifDist m) j ⟨0, Nat.zero_lt_succ m⟩ +
      reflLaw m (unifDist m) j ⟨m, Nat.lt_succ_self m⟩ ≤ 2 / (m : ℝ) := by
  have h1 := reflLaw_le_mul_reflPi hm (unifDist_le_two_mul_reflPi hm) j ⟨0, Nat.zero_lt_succ m⟩
  have h2 := reflLaw_le_mul_reflPi hm (unifDist_le_two_mul_reflPi hm) j ⟨m, Nat.lt_succ_self m⟩
  have hpi0 : reflPi m ⟨0, Nat.zero_lt_succ m⟩ = 1 / (2 * (m : ℝ)) := by
    unfold reflPi; simp
  have hpim : reflPi m ⟨m, Nat.lt_succ_self m⟩ = 1 / (2 * (m : ℝ)) := by
    unfold reflPi; simp
  have hsum : 2 * (1 / (2 * (m : ℝ))) + 2 * (1 / (2 * (m : ℝ))) = 2 / (m : ℝ) := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  linarith [h1, h2, hpi0, hpim, hsum]

end EJP.Lib.RandomWalk