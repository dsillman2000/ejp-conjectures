module

public import EJP.P25_EJP1456.Conjectures
public import EJP.Lib.FinGraph.DoubleBarbellPotential
public import EJP.Lib.FinGraph.DoubleBarbellOccupation
public import EJP.Lib.FinGraph.DoubleBarbellAntipodeOccupation
public import EJP.Lib.FinGraph.DoubleBarbellSmallN
public import EJP.Lib.Probability.TotalVariation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

open scoped BigOperators

public section

namespace EJP.P25_EJP1456

open EJP.Lib.FinGraph.Cycle
open EJP.Lib.Probability

/-!
# Towards the sharpness lower bound for the double barbell

This file assembles the pieces of the attack on Question 2.4. The final estimate — that
the drift bound is `< 1/4` at the time scale `b * N^(2/(1-alpha))` — is stated separately;
everything here converts the potential estimates into a lower bound on the total
variation distance between the laws started at the two endpoints.
-/

/-- The cut potential vanishes at the origin. -/
theorem barbellPot_origin {N : ℕ} [NeZero N] (hN : 12 ≤ N) :
    barbellPot N (0 : ZMod N) = 0 := by
  apply barbellPot_eq_zero_of_lt
  rw [ZMod.val_zero]
  omega

/-- The cut potential equals one at the antipode `N / 2`. -/
theorem barbellPot_antipode {N : ℕ} [NeZero N] (hN : 12 ≤ N) :
    barbellPot N ((N / 2 : ℕ) : ZMod N) = 1 := by
  have hNpos : 0 < N := by omega
  have hlt : N / 2 < N := by omega
  apply barbellPot_eq_one_of_mem hN
  · rw [ZMod.val_natCast_of_lt hlt]
    omega
  · rw [ZMod.val_natCast_of_lt hlt]
    omega

/-- **Potential gap gives distance.** If the potential expectation is at most `delta`
from the origin and at least `1 - delta` from the antipode, then the two laws are more
than `1/4` apart in total variation, provided `delta < 1/4`. -/
theorem tvDist_gt_quarter_of_pot {N : ℕ} [NeZero N] (hN : 12 ≤ N)
    (c : CondFamily N) (T : ℕ) (delta : ℝ) (hdelta : delta < 1 / 4)
    (h0 : ∑ u, lawAt c T 0 u * barbellPot N u ≤ delta)
    (h1 : 1 - delta ≤ ∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u) :
    1 / 4 < tvDist (lawAt c T 0) (lawAt c T ((N / 2 : ℕ) : ZMod N)) := by
  have hb0 : ∀ u, 0 ≤ barbellPot N u := fun u => barbellPot_nonneg N u
  have hb1 : ∀ u, barbellPot N u ≤ 1 := fun u => barbellPot_le_one hN u
  have hbridge := abs_sum_mul_sub_le_two_tvDist
    (lawAt c T 0) (lawAt c T ((N / 2 : ℕ) : ZMod N)) (barbellPot N) hb0 hb1
  have hdiff : 1 - 2 * delta ≤
      |(∑ u, lawAt c T 0 u * barbellPot N u) -
        ∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u| := by
    have hsub : 1 - 2 * delta ≤
        (∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u) -
          ∑ u, lawAt c T 0 u * barbellPot N u := by linarith
    calc 1 - 2 * delta ≤
        (∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u) -
          ∑ u, lawAt c T 0 u * barbellPot N u := hsub
      _ = -((∑ u, lawAt c T 0 u * barbellPot N u) -
            ∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u) := by
            rw [neg_sub]
      _ ≤ |(∑ u, lawAt c T 0 u * barbellPot N u) -
            ∑ u, lawAt c T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u| :=
            neg_le_abs _
  linarith

/-- Unified drift upper bound for `N ≥ 24`, `0 < α < 1`, `T < b * N ^ (2 / (1 - α))`,
and `N ≥ max 192 (ceil ((192 / (1 - α)) ^ (1 / α)) + 1)`. -/
private theorem doubleBarbell_delta_lt_quarter {N : ℕ} (hN : 192 ≤ N)
    {alpha : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {b : ℝ} (hb0 : 0 < b) (hb_le : b ≤ ((1 - alpha) / (32 * 96)) ^ (1 / (1 - alpha)))
    (hN_alpha : (192 / (1 - alpha)) ^ (1 / alpha) ≤ (N : ℝ))
    {T : ℕ} (hT : (T : ℝ) < b * (N : ℝ) ^ (2 / (1 - alpha))) :
    (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
        ((1 + ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
          ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) +
          (2 / ((N / 4 - 1 : ℕ) : ℝ)) * (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha))) < 1 / 4 ∧
      (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
        ((1 + ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
          ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) +
          (2 / ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ)) *
            (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha))) < 1 / 4 := by
  have h1α : 0 < 1 - alpha := sub_pos.mpr halpha1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : (0 : ℝ) < (((N / 4) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < (N / 4) / 2)
  have hmpos : (0 : ℝ) < ((N / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / 4)
  have hm'pos : (0 : ℝ) < ((N / 4 - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < N / 4 - 1)
  have hm₂pos : (0 : ℝ) < ((3 * (N / 4) - N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 3 * (N / 4) - N / 2)
  have hm₂'pos : (0 : ℝ) < ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 3 * (N / 4) - 1 - N / 2)
  have hL_ge : (N : ℝ) ≤ 12 * (((N / 4) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 12 * ((N / 4) / 2))
  have hm_le : ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N / 4 ≤ N)
  have hm₂_le : ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (by omega : 3 * (N / 4) - N / 2 ≤ N)
  have hm'_ge : (N : ℝ) ≤ 8 * ((N / 4 - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N ≤ 8 * (N / 4 - 1))
  have hm₂'_ge : (N : ℝ) ≤ 8 * ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N ≤ 8 * (3 * (N / 4) - 1 - N / 2))
  have hinvL : 1 / (2 * (((N / 4) / 2 : ℕ) : ℝ)) ≤ 6 / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hNpos]
    linarith
  have hinv_m' : 2 / ((N / 4 - 1 : ℕ) : ℝ) ≤ 16 / (N : ℝ) := by
    rw [div_le_div_iff₀ hm'pos hNpos]
    linarith
  have hinv_m₂' : 2 / ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ) ≤ 16 / (N : ℝ) := by
    rw [div_le_div_iff₀ hm₂'pos hNpos]
    linarith
  have hm_rpow : ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) ≤ (N : ℝ) ^ (1 - alpha) :=
    Real.rpow_le_rpow hmpos.le hm_le h1α.le
  have hm₂_rpow : ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) ≤ (N : ℝ) ^ (1 - alpha) :=
    Real.rpow_le_rpow hm₂pos.le hm₂_le h1α.le
  have hT_rpow : (T : ℝ) ^ (1 - alpha) ≤ b ^ (1 - alpha) * (N : ℝ) ^ 2 := by
    have h1 : (T : ℝ) ^ (1 - alpha) ≤ (b * (N : ℝ) ^ (2 / (1 - alpha))) ^ (1 - alpha) :=
      Real.rpow_le_rpow (by positivity) hT.le h1α.le
    rw [Real.mul_rpow hb0.le (by positivity), ← Real.rpow_mul hNpos.le] at h1
    have hexp : 2 / (1 - alpha) * (1 - alpha) = 2 := by field_simp
    rw [hexp, Real.rpow_two] at h1
    exact h1
  have hb_rpow : b ^ (1 - alpha) ≤ (1 - alpha) / (32 * 96) := by
    have h1 : b ^ (1 - alpha) ≤ (((1 - alpha) / (32 * 96)) ^ (1 / (1 - alpha))) ^ (1 - alpha) :=
      Real.rpow_le_rpow hb0.le hb_le h1α.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one] at h1
  have hN_rpow : 192 / (1 - alpha) ≤ (N : ℝ) ^ alpha := by
    have h1 := Real.rpow_le_rpow (by positivity) hN_alpha halpha0.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel halpha0.ne', Real.rpow_one] at h1
  have hN_neg_rpow : (N : ℝ) ^ (-alpha) ≤ (1 - alpha) / 192 := by
    rw [Real.rpow_neg hNpos.le, inv_eq_one_div]
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hNpos alpha) (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_left hN_rpow h1α.le
    rw [mul_div_cancel₀ _ h1α.ne'] at hmul
    linarith
  have hN_neg_rpow' : (N : ℝ) ^ (-alpha) ≤ 1 / 192 := by
    refine le_trans hN_neg_rpow ?_
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  have hmain : (6 / (N : ℝ)) *
      ((1 + (N : ℝ) ^ (1 - alpha) / (1 - alpha)) + (N : ℝ) ^ (1 - alpha) +
        (16 / (N : ℝ)) * (1 + (b ^ (1 - alpha) * (N : ℝ) ^ 2) / (1 - alpha))) < 1 / 4 := by
    have hsplit : (6 / (N : ℝ)) *
        ((1 + (N : ℝ) ^ (1 - alpha) / (1 - alpha)) + (N : ℝ) ^ (1 - alpha) +
          (16 / (N : ℝ)) * (1 + (b ^ (1 - alpha) * (N : ℝ) ^ 2) / (1 - alpha))) =
        6 / (N : ℝ) +
          6 * ((N : ℝ) ^ (-alpha)) / (1 - alpha) +
          6 * ((N : ℝ) ^ (-alpha)) +
          96 / (N : ℝ) ^ 2 +
          96 * b ^ (1 - alpha) / (1 - alpha) := by
      have hpow_mul : (N : ℝ) ^ (1 - alpha) / (N : ℝ) = (N : ℝ) ^ (-alpha) := by
        rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one]
        field_simp
      calc (6 / (N : ℝ)) *
            ((1 + (N : ℝ) ^ (1 - alpha) / (1 - alpha)) + (N : ℝ) ^ (1 - alpha) +
              (16 / (N : ℝ)) * (1 + (b ^ (1 - alpha) * (N : ℝ) ^ 2) / (1 - alpha)))
          = 6 / (N : ℝ) + 6 * ((N : ℝ) ^ (1 - alpha) / (N : ℝ)) / (1 - alpha) +
              6 * ((N : ℝ) ^ (1 - alpha) / (N : ℝ)) + 96 / (N : ℝ) ^ 2 +
              96 * b ^ (1 - alpha) / (1 - alpha) := by
            field_simp; ring
        _ = 6 / (N : ℝ) + 6 * ((N : ℝ) ^ (-alpha)) / (1 - alpha) +
              6 * ((N : ℝ) ^ (-alpha)) + 96 / (N : ℝ) ^ 2 +
              96 * b ^ (1 - alpha) / (1 - alpha) := by
            rw [hpow_mul]
    have ht1 : 6 / (N : ℝ) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ hNpos (by norm_num)]
      have : (192 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have ht2 : 6 * ((N : ℝ) ^ (-alpha)) / (1 - alpha) ≤ 1 / 32 := by
      rw [div_le_iff₀ h1α]
      calc 6 * (N : ℝ) ^ (-alpha) ≤ 6 * ((1 - alpha) / 192) := by linarith [hN_neg_rpow]
        _ = (1 / 32) * (1 - alpha) := by ring
    have ht3 : 6 * ((N : ℝ) ^ (-alpha)) ≤ 1 / 32 := by linarith [hN_neg_rpow']
    have ht4 : 96 / (N : ℝ) ^ 2 ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (192 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have ht5 : 96 * b ^ (1 - alpha) / (1 - alpha) ≤ 1 / 32 := by
      rw [div_le_iff₀ h1α]
      calc 96 * b ^ (1 - alpha) ≤ 96 * ((1 - alpha) / (32 * 96)) := by linarith [hb_rpow]
        _ = (1 / 32) * (1 - alpha) := by ring
    linarith
  have hleft_le : (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
      ((1 + ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
        ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) +
        (2 / ((N / 4 - 1 : ℕ) : ℝ)) * (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha))) ≤
      (6 / (N : ℝ)) *
        ((1 + (N : ℝ) ^ (1 - alpha) / (1 - alpha)) + (N : ℝ) ^ (1 - alpha) +
          (16 / (N : ℝ)) * (1 + (b ^ (1 - alpha) * (N : ℝ) ^ 2) / (1 - alpha))) := by
    refine mul_le_mul hinvL ?_ (by positivity) (by positivity)
    refine add_le_add (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hm_rpow h1α.le))
      hm_rpow) ?_
    exact mul_le_mul hinv_m' (add_le_add le_rfl (div_le_div_of_nonneg_right hT_rpow h1α.le))
      (by positivity) (by positivity)
  have hright_le : (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
      ((1 + ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
        ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) +
        (2 / ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ)) *
          (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha))) ≤
      (6 / (N : ℝ)) *
        ((1 + (N : ℝ) ^ (1 - alpha) / (1 - alpha)) + (N : ℝ) ^ (1 - alpha) +
          (16 / (N : ℝ)) * (1 + (b ^ (1 - alpha) * (N : ℝ) ^ 2) / (1 - alpha))) := by
    refine mul_le_mul hinvL ?_ (by positivity) (by positivity)
    refine add_le_add (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hm₂_rpow h1α.le))
      hm₂_rpow) ?_
    exact mul_le_mul hinv_m₂' (add_le_add le_rfl (div_le_div_of_nonneg_right hT_rpow h1α.le))
      (by positivity) (by positivity)
  exact ⟨lt_of_le_of_lt hleft_le hmain, lt_of_le_of_lt hright_le hmain⟩

/-- **Affirmative resolution of Question 2.4** (Moumeni, EJP 31 (2026), paper 6, p. 12):
for every `α ∈ (0, 1)`, there is `b > 0` such that for all `N ≥ 2` there exists a
non-decreasing symmetric edge-supported conductance family on `ℤ/Nℤ` with edge floor `1/2`
and mass growth `t^α` whose merging time at level `1/4` is at least `b * N^(2/(1-α))`. -/
theorem question_2_4_sharp : Question_2_4_sharp := by
  intro alpha halpha0 halpha1
  have h1α : 0 < 1 - alpha := sub_pos.mpr halpha1
  let N₀ : ℕ := max 192 (Nat.ceil ((192 / (1 - alpha)) ^ (1 / alpha)) + 1)
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  let b₀ : ℝ := ((1 - alpha) / (32 * 96)) ^ (1 / (1 - alpha))
  let b : ℝ := min b₀ ((N₀ : ℝ) ^ (-(2 / (1 - alpha))))
  have hb₀ : 0 < b₀ := Real.rpow_pos_of_pos (by positivity) _
  have hb : 0 < b := lt_min hb₀ (Real.rpow_pos_of_pos hN₀_pos _)
  refine ⟨b, hb, fun N _ hN => ?_⟩
  by_cases hlarge : N₀ ≤ N
  · have hN12 : 12 ≤ N := by omega
    have hN24 : 24 ≤ N := by omega
    have hN192 : 192 ≤ N := by omega
    refine ⟨doubleBarbell N alpha, doubleBarbell_nonnegative N alpha,
      doubleBarbell_edgeLowerBound N alpha, doubleBarbell_symmetric N alpha,
      doubleBarbell_edgeSupported N alpha, doubleBarbell_nondecreasing N alpha halpha0.le,
      fun t ht => doubleBarbell_growth hN12 ht halpha0.le,
      0, ((N / 2 : ℕ) : ZMod N), fun T hT => ?_⟩
    rw [not_mergesBy_iff]
    have hN_alpha : (192 / (1 - alpha)) ^ (1 / alpha) ≤ (N : ℝ) := by
      have hceil : (192 / (1 - alpha)) ^ (1 / alpha) ≤
          (Nat.ceil ((192 / (1 - alpha)) ^ (1 / alpha)) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil ((192 / (1 - alpha)) ^ (1 / alpha)) + 1 ≤ N := by omega
      have hleR : (Nat.ceil ((192 / (1 - alpha)) ^ (1 / alpha)) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((192 / (1 - alpha)) ^ (1 / alpha)) ≤ N)
      exact le_trans hceil hleR
    obtain ⟨hd1, hd2⟩ := doubleBarbell_delta_lt_quarter hN192 halpha0 halpha1 hb
      (min_le_left _ _) hN_alpha hT
    set delta₁ : ℝ := (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
        ((1 + ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
          ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) +
          (2 / ((N / 4 - 1 : ℕ) : ℝ)) * (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha)))
    set delta₂ : ℝ := (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
        ((1 + ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
          ((3 * (N / 4) - N / 2 : ℕ) : ℝ) ^ (1 - alpha) +
          (2 / ((3 * (N / 4) - 1 - N / 2 : ℕ) : ℝ)) *
            (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha)))
    set delta : ℝ := max delta₁ delta₂
    have hdelta : delta < 1 / 4 := max_lt hd1 hd2
    have h0 : ∑ u, lawAt (doubleBarbell N alpha) T 0 u * barbellPot N u ≤ delta := by
      have hpot := lawAt_doubleBarbell_pot_le hN12 alpha 0 T
      rw [barbellPot_origin hN12, zero_add] at hpot
      have hocc := doubleBarbell_boundary_occupation_le hN12 halpha0 halpha1 0 T
      have hsum_eq : ∑ t ∈ Finset.range T,
            (lawAt (doubleBarbell N alpha) t 0 0 +
              lawAt (doubleBarbell N alpha) t 0 ((N / 4 - 1 : ℕ) : ZMod N)) /
              (2 * (((N / 4) / 2 : ℕ) : ℝ) * (heavyWeight (t + 1) alpha + 1)) =
          (1 / (2 * (((N / 4) / 2 : ℕ) : ℝ))) *
            ∑ t ∈ Finset.range T,
              (lawAt (doubleBarbell N alpha) t 0 0 +
                lawAt (doubleBarbell N alpha) t 0 ((N / 4 - 1 : ℕ) : ZMod N)) /
                (heavyWeight (t + 1) alpha + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        field_simp
      rw [hsum_eq] at hpot
      have hle1 : ∑ u, lawAt (doubleBarbell N alpha) T 0 u * barbellPot N u ≤ delta₁ :=
        le_trans hpot (mul_le_mul_of_nonneg_left hocc (by positivity))
      exact le_trans hle1 (le_max_left _ _)
    have h1 : 1 - delta ≤
        ∑ u, lawAt (doubleBarbell N alpha) T ((N / 2 : ℕ) : ZMod N) u * barbellPot N u := by
      have hge := lawAt_doubleBarbell_antipode_pot_ge hN24 halpha0 halpha1 T
      have hle : delta₂ ≤ delta := le_max_right _ _
      linarith
    exact tvDist_gt_quarter_of_pot hN12 (doubleBarbell N alpha) T delta hdelta h0 h1
  · obtain ⟨c, hnn, hlow, hsym, hsupp, hnd, hgr⟩ := smallN_condFamily_exists hN halpha0.le
    refine ⟨c, hnn, hlow, hsym, hsupp, hnd, hgr, 0, 1, fun T hT => ?_⟩
    rw [not_mergesBy_iff]
    have hB : b * (N : ℝ) ^ (2 / (1 - alpha)) ≤ 1 := by
      have hb_le : b ≤ (N₀ : ℝ) ^ (-(2 / (1 - alpha))) := min_le_right _ _
      have hN_le : (N : ℝ) ^ (2 / (1 - alpha)) ≤ (N₀ : ℝ) ^ (2 / (1 - alpha)) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : N ≤ N₀)) (by positivity)
      calc b * (N : ℝ) ^ (2 / (1 - alpha))
          ≤ (N₀ : ℝ) ^ (-(2 / (1 - alpha))) * (N₀ : ℝ) ^ (2 / (1 - alpha)) :=
            mul_le_mul hb_le hN_le (by positivity) (by positivity)
        _ = (N₀ : ℝ) ^ (-(2 / (1 - alpha)) + (2 / (1 - alpha))) := by
            rw [← Real.rpow_add hN₀_pos]
        _ = 1 := by simp
    exact smallN_not_merges_of_le_one hN c hB T hT

end EJP.P25_EJP1456
