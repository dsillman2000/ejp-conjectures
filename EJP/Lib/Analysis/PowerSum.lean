module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

public section

namespace EJP.Lib.Analysis

/-- Elementary telescoping bound for negative power sums: for `α ∈ (0, 1)` and `T : ℕ`,
`∑ k ∈ Finset.Icc 1 T, (k : ℝ) ^ (-α) ≤ (T : ℝ) ^ (1 - α) / (1 - α)`. -/
theorem sum_rpow_neg_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, (k : ℝ) ^ (-α) ≤ (T : ℝ) ^ (1 - α) / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  suffices h : (1 - α) * ∑ k ∈ Finset.Icc 1 T, (k : ℝ) ^ (-α) ≤ (T : ℝ) ^ (1 - α) by
    exact (le_div_iff₀ h1α).mpr (by rw [mul_comm]; exact h)
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (1 - α) * (k : ℝ) ^ (-α) ≤ (k : ℝ) ^ (1 - α) - ((k - 1 : ℕ) : ℝ) ^ (1 - α) := by
    intro k hk
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
        Real.zero_rpow h1α.ne', sub_zero, mul_one]
      linarith
    · have hk2 : 2 ≤ k := by omega
      have hlo : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
      have hcont : ContinuousOn (fun x : ℝ => x ^ (1 - α)) (Set.Icc ((k - 1 : ℕ) : ℝ) k) := by
        refine ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl ?_
        exact (lt_of_lt_of_le hlo hx.1).ne'
      have hderiv : ∀ x ∈ Set.Ioo ((k - 1 : ℕ) : ℝ) k,
          HasDerivAt (fun y : ℝ => y ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
        intro x hx
        have hxpos : 0 < x := lt_trans hlo hx.1
        have hd := Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hxpos.ne')
        simpa [show (1 - α) - 1 = -α by ring] using hd
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ (1 - α))
        (fun y => (1 - α) * y ^ (-α)) hlt hcont hderiv
      have hsub : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
        ring
      rw [hsub, div_one] at hslope
      rw [← hslope]
      refine mul_le_mul_of_nonneg_left ?_ h1α.le
      have hξpos : 0 < ξ := lt_trans hlo hξ.1
      exact Real.rpow_le_rpow_of_nonpos hξpos hξ.2.le (by linarith)
  calc (1 - α) * ∑ k ∈ Finset.Icc 1 T, (k : ℝ) ^ (-α)
      = ∑ k ∈ Finset.Icc 1 T, (1 - α) * (k : ℝ) ^ (-α) := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 T, ((k : ℝ) ^ (1 - α) - ((k - 1 : ℕ) : ℝ) ^ (1 - α)) :=
        Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Icc.mp hk).1
    _ = (T : ℝ) ^ (1 - α) := by
        induction T with
        | zero => simp [Real.zero_rpow h1α.ne']
        | succ n ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          simp only [Nat.add_sub_cancel]
          ring

/-- Sum of `1 / (t^α + 1)` over `t ∈ Finset.range T` bounded by `1 + T^(1-α) / (1 - α)`. -/
theorem sum_inv_rpow_add_one_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) ^ α + 1) ≤ 1 + (T : ℝ) ^ (1 - α) / (1 - α) := by
  cases T with
  | zero =>
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    simp [Real.zero_rpow h1α.ne']
  | succ T =>
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos T)]
    have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) ^ α + 1) = 1 := by
      simp [Real.zero_rpow hα0.ne']
    rw [h0]
    refine add_le_add le_rfl ?_
    have hIco : Finset.Ico 1 (T + 1) ⊆ Finset.Icc 1 (T + 1) := Finset.Ico_subset_Icc_self
    have h1 : ∑ t ∈ Finset.Ico 1 (T + 1), (1 : ℝ) / ((t : ℝ) ^ α + 1) ≤
        ∑ t ∈ Finset.Icc 1 (T + 1), (t : ℝ) ^ (-α) := by
      refine le_trans (Finset.sum_le_sum fun t ht => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hIco fun t _ _ => by positivity)
      have htpos : (0 : ℝ) < (t : ℝ) := by
        exact_mod_cast (Finset.mem_Ico.mp ht).1
      have hrpos : (0 : ℝ) < (t : ℝ) ^ α := Real.rpow_pos_of_pos htpos α
      calc (1 : ℝ) / ((t : ℝ) ^ α + 1) ≤ (1 : ℝ) / (t : ℝ) ^ α :=
            one_div_le_one_div_of_le hrpos (by linarith)
        _ = (t : ℝ) ^ (-α) := by rw [Real.rpow_neg htpos.le, one_div]
    exact le_trans h1 (sum_rpow_neg_le hα0 hα1 (T + 1))

end EJP.Lib.Analysis