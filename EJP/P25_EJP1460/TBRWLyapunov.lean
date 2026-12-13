module

public import EJP.P25_EJP1460.UrnProcess

/-!
# 4A-2 Lyapunov statistics on urn states

Deterministic first- and second-moment statistics of the draw-count vector
`d : ℕ → ℕ` on the non-root colors of an urn state `u`:

`statA w t u d = ∑_{i=1}^{u.colors-1} w i * t^(d i)`,
`statB w t u d = ∑_{i=1}^{u.colors-1} w i^2 * (t^2)^(d i)`.

The lemmas below record the exact effect of drawing one non-root color. They are the
algebraic core of the Milestone 4A-2 Lyapunov drift; the trajectory-level
`urnWeightedA`/`urnWeightedB` are the zero-time specializations.
-/

public section

namespace EJP.P25_EJP1460

open scoped BigOperators

/-- First-moment statistic `∑ w_i t^{d_i}` over the non-root colors. -/
@[expose] noncomputable def statA (w : ℕ → ℝ) (t : ℝ) (u : UrnState) (d : ℕ → ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (u.colors - 1), w i * t ^ d i

/-- Second-moment statistic `∑ w_i^2 t^{2 d_i}` over the non-root colors. -/
@[expose] noncomputable def statB (w : ℕ → ℝ) (t : ℝ) (u : UrnState) (d : ℕ → ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (u.colors - 1), (w i) ^ 2 * (t ^ 2) ^ d i

theorem statA_nonneg {w : ℕ → ℝ} {t : ℝ} (hw : ∀ i, 0 ≤ w i) (ht : 0 ≤ t)
    (u : UrnState) (d : ℕ → ℕ) : 0 ≤ statA w t u d :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg ht _)

theorem statB_nonneg {w : ℕ → ℝ} {t : ℝ} (u : UrnState) (d : ℕ → ℕ) :
    0 ≤ statB w t u d :=
  Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg (w i)) (pow_nonneg (sq_nonneg t) _)

/-- Drawing a non-root color `c` adds `(t - 1) * w c * t^(d c)` to `statA`. -/
theorem statA_update {w : ℕ → ℝ} {t : ℝ} {u : UrnState} {d : ℕ → ℕ} {c : ℕ}
    (hc : c ∈ Finset.Icc 1 (u.colors - 1)) :
    statA w t u (Function.update d c (d c + 1)) =
      statA w t u d + (t - 1) * w c * t ^ d c := by
  rw [statA, statA]
  conv_lhs => rw [← Finset.sum_erase_add _ _ hc]
  conv_rhs => rw [← Finset.sum_erase_add _ _ hc]
  have hsum : (∑ x ∈ (Finset.Icc 1 (u.colors - 1)).erase c,
        w x * t ^ Function.update d c (d c + 1) x) =
      ∑ x ∈ (Finset.Icc 1 (u.colors - 1)).erase c, w x * t ^ d x := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ c := Finset.ne_of_mem_erase hi
    simp [Function.update_of_ne hne]
  rw [hsum]
  have hupd : t ^ Function.update d c (d c + 1) c = t ^ (d c + 1) := by
    rw [Function.update_self]
  rw [hupd, pow_succ]
  ring

/-- Drawing a non-root color `c` adds `(t^2 - 1) * w c^2 * (t^2)^(d c)` to `statB`. -/
theorem statB_update {w : ℕ → ℝ} {t : ℝ} {u : UrnState} {d : ℕ → ℕ} {c : ℕ}
    (hc : c ∈ Finset.Icc 1 (u.colors - 1)) :
    statB w t u (Function.update d c (d c + 1)) =
      statB w t u d + (t ^ 2 - 1) * (w c) ^ 2 * (t ^ 2) ^ d c := by
  rw [statB, statB]
  conv_lhs => rw [← Finset.sum_erase_add _ _ hc]
  conv_rhs => rw [← Finset.sum_erase_add _ _ hc]
  have hsum : (∑ x ∈ (Finset.Icc 1 (u.colors - 1)).erase c,
        (w x) ^ 2 * (t ^ 2) ^ Function.update d c (d c + 1) x) =
      ∑ x ∈ (Finset.Icc 1 (u.colors - 1)).erase c,
        (w x) ^ 2 * (t ^ 2) ^ d x := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ c := Finset.ne_of_mem_erase hi
    simp [Function.update_of_ne hne]
  rw [hsum]
  have hupd : (t ^ 2) ^ Function.update d c (d c + 1) c = (t ^ 2) ^ (d c + 1) := by
    rw [Function.update_self]
  rw [hupd, pow_succ]
  ring

end EJP.P25_EJP1460
