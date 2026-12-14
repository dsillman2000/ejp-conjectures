module

public import EJP.P25_EJP1460.UrnProcess
public import EJP.P25_EJP1460.UrnMatrix
public import Mathlib.Algebra.Order.Chebyshev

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

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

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

/-- Stopped root clock at horizon `T`: `min ((urnZeroTime x r).untopD T) T`. -/
@[expose] noncomputable def urnTau (T : ℕ) (x : ℕ → UrnState × ℕ) (r : ℕ) : ℕ :=
  min ((urnZeroTime x r).untopD T) T

@[simp] theorem urnTau_zero (x : ℕ → UrnState × ℕ) (r : ℕ) : urnTau 0 x r = 0 := by
  simp [urnTau]

/-- Remaining root draws at the stopped time. -/
@[expose] noncomputable def urnRRem (T : ℕ) (x : ℕ → UrnState × ℕ) (r : ℕ) : ℕ :=
  r - urnZeroCount x (urnTau T x r)

/-- Number of non-root colors at the stopped time. -/
@[expose] noncomputable def urnStopColors (T : ℕ) (x : ℕ → UrnState × ℕ) (r : ℕ) : ℕ :=
  (x (urnTau T x r)).1.colors - 1

/-- First-moment statistic at the stopped time. -/
@[expose] noncomputable def urnStopA (w : ℕ → ℝ) (t : ℝ) (T : ℕ)
    (x : ℕ → UrnState × ℕ) (r : ℕ) : ℝ :=
  statA w t (x (urnTau T x r)).1 (urnColorCount x (urnTau T x r))

/-- Second-moment statistic at the stopped time. -/
@[expose] noncomputable def urnStopB (w : ℕ → ℝ) (t : ℝ) (T : ℕ)
    (x : ℕ → UrnState × ℕ) (r : ℕ) : ℝ :=
  statB w t (x (urnTau T x r)).1 (urnColorCount x (urnTau T x r))

/-- The 4A-2 Lyapunov function
`Φ(r,c,A,B) = ρ^r ((A - κ c)^2 + k₁ B + (c + a)^2)`. -/
@[expose] noncomputable def lyapunovPhi (ρ κ k1 a : ℝ) (r : ℕ) (c A B : ℝ) : ℝ :=
  ρ ^ r * ((A - κ * c) ^ 2 + k1 * B + (c + a) ^ 2)

@[simp] theorem urnTau_zero_index (T : ℕ) (x : ℕ → UrnState × ℕ) : urnTau T x 0 = 0 := by
  simp [urnTau, urnZeroTime_zero]

theorem urnTau_urnCons_of_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 = 0) (r T : ℕ) (hr : 1 ≤ r) :
    urnTau (T + 1) (urnCons s₀ y) (r + 1) = urnTau T y r + 1 := by
  unfold urnTau
  by_cases htop : urnZeroTime y r = ⊤
  · have hx_top : urnZeroTime (urnCons s₀ y) (r + 1) = ⊤ := by
      by_contra h
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
      have hxle : urnZeroTime (urnCons s₀ y) (r + 1) ≤ ((t + 1 : ℕ) : WithTop ℕ) := by
        rw [← ht]
        exact WithTop.coe_le_coe.mpr (Nat.le_succ t)
      have hy_le := (urnZeroTime_urnCons_of_zero (s₀ := s₀) hy (r := r) hr (T := t)).mp hxle
      rw [htop] at hy_le
      exact (not_le_of_gt (WithTop.coe_lt_top t)) hy_le
    simp [htop, hx_top]
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htop
    have hx : urnZeroTime (urnCons s₀ y) (r + 1) = ((t + 1 : ℕ) : WithTop ℕ) := by
      have h := urnZeroTime_untopD_urnCons_of_zero (s₀ := s₀) hy (r := r) hr htop
      rw [← ht, WithTop.untopD_coe] at h
      rw [WithTop.untopD_eq_iff] at h
      rcases h with h | ⟨_, hzero⟩
      · exact h
      · omega
    rw [hx, ← ht]
    change min (t + 1) (T + 1) = min t T + 1
    omega

theorem urnTau_urnCons_of_ne_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 ≠ 0) (r T : ℕ) :
    urnTau (T + 1) (urnCons s₀ y) (r + 1) = urnTau T y (r + 1) + 1 := by
  unfold urnTau
  by_cases htop : urnZeroTime y (r + 1) = ⊤
  · have hx_top : urnZeroTime (urnCons s₀ y) (r + 1) = ⊤ := by
      by_contra h
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
      have hxle : urnZeroTime (urnCons s₀ y) (r + 1) ≤ ((t + 1 : ℕ) : WithTop ℕ) := by
        rw [← ht]
        exact WithTop.coe_le_coe.mpr (Nat.le_succ t)
      have hy_le := (urnZeroTime_urnCons_of_ne_zero (s₀ := s₀) hy (r := r + 1) (by omega)
        (T := t)).mp hxle
      rw [htop] at hy_le
      exact (not_le_of_gt (WithTop.coe_lt_top t)) hy_le
    simp [htop, hx_top]
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htop
    have hx : urnZeroTime (urnCons s₀ y) (r + 1) = ((t + 1 : ℕ) : WithTop ℕ) := by
      have h := urnZeroTime_untopD_urnCons_of_ne_zero (s₀ := s₀) hy (r := r + 1) (by omega) htop
      rw [← ht, WithTop.untopD_coe] at h
      rw [WithTop.untopD_eq_iff] at h
      rcases h with h | ⟨_, hzero⟩
      · exact h
      · omega
    rw [hx, ← ht]
    change min (t + 1) (T + 1) = min t T + 1
    omega

theorem urnZeroCount_urnTau_urnCons_of_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 = 0) (r T : ℕ) (hr : 1 ≤ r) :
    urnZeroCount (urnCons s₀ y) (urnTau (T + 1) (urnCons s₀ y) (r + 1)) =
      urnZeroCount y (urnTau T y r) + 1 := by
  rw [urnTau_urnCons_of_zero hy r T hr, urnZeroCount_urnCons, hy]
  ac_rfl

theorem urnZeroCount_urnTau_urnCons_of_ne_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 ≠ 0) (r T : ℕ) :
    urnZeroCount (urnCons s₀ y) (urnTau (T + 1) (urnCons s₀ y) (r + 1)) =
      urnZeroCount y (urnTau T y (r + 1)) := by
  rw [urnTau_urnCons_of_ne_zero hy r T, urnZeroCount_urnCons]
  simp [hy]

theorem urnRRem_urnCons_of_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 = 0) (r T : ℕ) (hr : 1 ≤ r) :
    urnRRem (T + 1) (urnCons s₀ y) (r + 1) = urnRRem T y r := by
  unfold urnRRem
  rw [urnZeroCount_urnTau_urnCons_of_zero hy r T hr]
  omega

theorem urnRRem_urnCons_of_ne_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 ≠ 0) (r T : ℕ) :
    urnRRem (T + 1) (urnCons s₀ y) (r + 1) = urnRRem T y (r + 1) := by
  unfold urnRRem
  rw [urnZeroCount_urnTau_urnCons_of_ne_zero hy r T]

theorem urnColorCount_urnTau_urnCons_of_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 = 0) (r T : ℕ) (hr : 1 ≤ r) {i : ℕ} (hi : 1 ≤ i) :
    urnColorCount (urnCons s₀ y) (urnTau (T + 1) (urnCons s₀ y) (r + 1)) i =
      urnColorCount y (urnTau T y r) i := by
  rw [urnTau_urnCons_of_zero hy r T hr, urnColorCount_urnCons, hy]
  simp [show ¬ (0 : ℕ) = i by omega]

theorem urnColorCount_urnTau_urnCons_of_ne_zero {s₀ : UrnState × ℕ}
    {y : ℕ → UrnState × ℕ} (hy : (y 0).2 ≠ 0) (r T : ℕ) (i : ℕ) :
    urnColorCount (urnCons s₀ y) (urnTau (T + 1) (urnCons s₀ y) (r + 1)) i =
      Function.update (urnColorCount y (urnTau T y (r + 1))) (y 0).2
        (urnColorCount y (urnTau T y (r + 1)) (y 0).2 + 1) i := by
  rw [urnTau_urnCons_of_ne_zero hy r T, urnColorCount_urnCons]
  by_cases h : i = (y 0).2
  · subst h
    rw [Function.update_self]
    simp [Nat.add_comm]
  · have h' : ¬(y 0).2 = i := fun hd => h hd.symm
    simp [Function.update_of_ne h, h']

theorem urnStopColors_urnCons_of_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 = 0) (r T : ℕ) (hr : 1 ≤ r) :
    urnStopColors (T + 1) (urnCons s₀ y) (r + 1) = urnStopColors T y r := by
  unfold urnStopColors
  rw [urnTau_urnCons_of_zero hy r T hr]
  simp [urnCons]

theorem urnStopColors_urnCons_of_ne_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 ≠ 0) (r T : ℕ) :
    urnStopColors (T + 1) (urnCons s₀ y) (r + 1) = urnStopColors T y (r + 1) := by
  unfold urnStopColors
  rw [urnTau_urnCons_of_ne_zero hy r T]
  simp [urnCons]

theorem statA_update_weight {w : ℕ → ℝ} {t : ℝ} (u : UrnState) (c : ℕ → ℕ) (d : ℕ) :
    statA (Function.update w d (t * w d)) t u c =
      statA w t u (Function.update c d (c d + 1)) := by
  rw [statA, statA]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = d
  · subst h
    simp only [Function.update_self, pow_succ]
    ring
  · simp [Function.update_of_ne h]

theorem statB_update_weight {w : ℕ → ℝ} {t : ℝ} (u : UrnState) (c : ℕ → ℕ) (d : ℕ) :
    statB (Function.update w d (t * w d)) t u c =
      statB w t u (Function.update c d (c d + 1)) := by
  rw [statB, statB]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = d
  · subst h
    simp only [Function.update_self, pow_succ]
    ring
  · simp [Function.update_of_ne h]

theorem urnColorCount_urnCons_succ_of_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 = 0) (m : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    urnColorCount (urnCons s₀ y) (m + 1) i = urnColorCount y m i := by
  rw [urnColorCount_urnCons, hy]
  simp [show ¬ (0 : ℕ) = i by omega]

theorem urnColorCount_urnCons_succ_of_ne_zero {s₀ : UrnState × ℕ}
    {y : ℕ → UrnState × ℕ} (m i : ℕ) :
    urnColorCount (urnCons s₀ y) (m + 1) i =
      Function.update (urnColorCount y m) (y 0).2
        (urnColorCount y m (y 0).2 + 1) i := by
  rw [urnColorCount_urnCons]
  by_cases h : i = (y 0).2
  · subst h
    rw [Function.update_self]
    simp [Nat.add_comm]
  · have h' : ¬(y 0).2 = i := fun hd => h hd.symm
    simp [Function.update_of_ne h, h']

theorem urnStopA_urnCons_of_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 = 0) (w : ℕ → ℝ) (t : ℝ) (r T : ℕ) (hr : 1 ≤ r) :
    urnStopA w t (T + 1) (urnCons s₀ y) (r + 1) = urnStopA w t T y r := by
  unfold urnStopA
  rw [urnTau_urnCons_of_zero hy r T hr]
  have hcolors : (urnCons s₀ y (urnTau T y r + 1)).1 = (y (urnTau T y r)).1 := by
    simp [urnCons]
  rw [hcolors]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [urnColorCount_urnCons_succ_of_zero hy (urnTau T y r) (Finset.mem_Icc.mp hi).1]

theorem urnStopA_urnCons_of_ne_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 ≠ 0) (w : ℕ → ℝ) (t : ℝ) (r T : ℕ) :
    urnStopA w t (T + 1) (urnCons s₀ y) (r + 1) =
      urnStopA (Function.update w (y 0).2 (t * w (y 0).2)) t T y (r + 1) := by
  unfold urnStopA
  rw [urnTau_urnCons_of_ne_zero hy r T]
  have hcolors : (urnCons s₀ y (urnTau T y (r + 1) + 1)).1 =
      (y (urnTau T y (r + 1))).1 := by simp [urnCons]
  rw [hcolors]
  rw [statA_update_weight (u := (y (urnTau T y (r + 1))).1)
    (c := urnColorCount y (urnTau T y (r + 1))) (d := (y 0).2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [urnColorCount_urnCons_succ_of_ne_zero (urnTau T y (r + 1)) i]

theorem urnStopB_urnCons_of_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 = 0) (w : ℕ → ℝ) (t : ℝ) (r T : ℕ) (hr : 1 ≤ r) :
    urnStopB w t (T + 1) (urnCons s₀ y) (r + 1) = urnStopB w t T y r := by
  unfold urnStopB
  rw [urnTau_urnCons_of_zero hy r T hr]
  have hcolors : (urnCons s₀ y (urnTau T y r + 1)).1 = (y (urnTau T y r)).1 := by
    simp [urnCons]
  rw [hcolors]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [urnColorCount_urnCons_succ_of_zero hy (urnTau T y r) (Finset.mem_Icc.mp hi).1]

theorem urnStopB_urnCons_of_ne_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 ≠ 0) (w : ℕ → ℝ) (t : ℝ) (r T : ℕ) :
    urnStopB w t (T + 1) (urnCons s₀ y) (r + 1) =
      urnStopB (Function.update w (y 0).2 (t * w (y 0).2)) t T y (r + 1) := by
  unfold urnStopB
  rw [urnTau_urnCons_of_ne_zero hy r T]
  have hcolors : (urnCons s₀ y (urnTau T y (r + 1) + 1)).1 =
      (y (urnTau T y (r + 1))).1 := by simp [urnCons]
  rw [hcolors]
  rw [statB_update_weight (u := (y (urnTau T y (r + 1))).1)
    (c := urnColorCount y (urnTau T y (r + 1))) (d := (y 0).2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [urnColorCount_urnCons_succ_of_ne_zero (urnTau T y (r + 1)) i]

/-- The stopped Lyapunov functional on a trajectory. -/
@[expose] noncomputable def urnPhi (ρ κ k1 a t : ℝ) (w : ℕ → ℝ) (T : ℕ)
    (x : ℕ → UrnState × ℕ) (r : ℕ) : ℝ :=
  lyapunovPhi ρ κ k1 a (urnRRem T x r) (urnStopColors T x r) (urnStopA w t T x r)
    (urnStopB w t T x r)

theorem urnPhi_urnCons_of_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 = 0) (ρ κ k1 a t : ℝ) (w : ℕ → ℝ) (r T : ℕ) (hr : 1 ≤ r) :
    urnPhi ρ κ k1 a t w (T + 1) (urnCons s₀ y) (r + 1) =
      urnPhi ρ κ k1 a t w T y r := by
  unfold urnPhi
  rw [urnRRem_urnCons_of_zero hy r T hr, urnStopColors_urnCons_of_zero hy r T hr,
    urnStopA_urnCons_of_zero hy w t r T hr, urnStopB_urnCons_of_zero hy w t r T hr]

theorem urnPhi_urnCons_of_ne_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 ≠ 0) (ρ κ k1 a t : ℝ) (w : ℕ → ℝ) (r T : ℕ) :
    urnPhi ρ κ k1 a t w (T + 1) (urnCons s₀ y) (r + 1) =
      urnPhi ρ κ k1 a t (Function.update w (y 0).2 (t * w (y 0).2)) T y (r + 1) := by
  unfold urnPhi
  rw [urnRRem_urnCons_of_ne_zero hy r T, urnStopColors_urnCons_of_ne_zero hy r T,
    urnStopA_urnCons_of_ne_zero hy w t r T, urnStopB_urnCons_of_ne_zero hy w t r T]

lemma k1_cancel (t ρ c : ℝ) (h : ρ - t ^ 2 ≠ 0) :
    ((t - 1) ^ 2 / (ρ - t ^ 2)) * (t ^ 2 + c) + (t - 1) ^ 2 =
      ((t - 1) ^ 2 / (ρ - t ^ 2)) * (ρ + c) := by
  field_simp [h]
  ring

lemma c_div_add_rho (c ρ : ℝ) (h : ρ + c ≠ 0) :
    c / (ρ + c) = 1 - ρ / (ρ + c) := by
  field_simp [h]
  ring

lemma c_shift_le {m ρ c a ξ : ℝ} (hm : 0 < m) (hρ : ρ = 1 + 2 * m)
    (hc : 0 ≤ c) (hξ : 0 ≤ ξ) :
    ((1 + (c + ξ)) / (ρ + (c + ξ))) * (c + ξ + a) ^ 2 ≤
      (c + a) ^ 2 + 2 * c * (ξ - m) + ξ ^ 2 + 2 * (a - m) * ξ - 4 * m * a + 2 * m * ρ := by
  have hden : 0 < ρ + (c + ξ) := by rw [hρ]; linarith
  have h1 : (1 + (c + ξ)) / (ρ + (c + ξ)) = 1 - 2 * m / (ρ + (c + ξ)) := by
    rw [hρ]
    field_simp [hden.ne']
    ring
  rw [h1]
  have h2 : (c + ξ) + 2 * a - ρ ≤ (c + ξ + a) ^ 2 / (ρ + (c + ξ)) := by
    rw [le_div_iff₀ hden]
    nlinarith [sq_nonneg (a - ρ)]
  have h3 : (1 - 2 * m / (ρ + (c + ξ))) * (c + ξ + a) ^ 2 =
      (c + ξ + a) ^ 2 - 2 * m * ((c + ξ + a) ^ 2 / (ρ + (c + ξ))) := by
    field_simp [hden.ne']
  rw [h3]
  nlinarith

lemma D_shift_identity {m ρ t κ c ξ D' : ℝ} (hm : 0 < m) (hρ : ρ = 1 + 2 * m)
    (hc : 0 ≤ c) (hξ : 0 ≤ ξ) :
    ((2 * t - 1 + (c + ξ)) * D' ^ 2 + 2 * (t - 1) * κ * (c + ξ) * D') /
        (ρ + (c + ξ)) =
      (D' ^ 2 + 2 * (t - 1) * κ * D') +
        (-2 * (1 + m - t) * D' ^ 2 - 2 * (t - 1) * κ * ρ * D') / (ρ + (c + ξ)) := by
  subst hρ
  have hne : 1 + 2 * m + (c + ξ) ≠ 0 := by linarith
  field_simp [hne]
  ring

lemma D_shift_le {m ρ t κ c ξ D' : ℝ} (hm : 0 < m) (hρ : ρ = 1 + 2 * m)
    (ht1 : t < 1 + m) (hc : 0 ≤ c) (hξ : 0 ≤ ξ) :
    (-2 * (1 + m - t) * D' ^ 2 - 2 * (t - 1) * κ * ρ * D') / (ρ + (c + ξ)) ≤
      ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) := by
  have hA : 0 < 1 + m - t := by linarith
  have hρpos : 0 < ρ := by rw [hρ]; linarith
  have hden : 0 < ρ + (c + ξ) := by positivity
  have hkey : -2 * (1 + m - t) * D' ^ 2 - 2 * (t - 1) * κ * ρ * D' ≤
      ((t - 1) * κ * ρ) ^ 2 / (2 * (1 + m - t)) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * (1 + m - t))]
    nlinarith [sq_nonneg (2 * (1 + m - t) * D' + (t - 1) * κ * ρ)]
  have hstep1 : (-2 * (1 + m - t) * D' ^ 2 - 2 * (t - 1) * κ * ρ * D') /
        (ρ + (c + ξ)) ≤
      (((t - 1) * κ * ρ) ^ 2 / (2 * (1 + m - t))) / (ρ + (c + ξ)) :=
    div_le_div_of_nonneg_right hkey hden.le
  have hnum : 0 ≤ ((t - 1) * κ * ρ) ^ 2 / (2 * (1 + m - t)) := by positivity
  have hden_ge : ρ ≤ ρ + (c + ξ) := by linarith
  have hstep2 : (((t - 1) * κ * ρ) ^ 2 / (2 * (1 + m - t))) / (ρ + (c + ξ)) ≤
      (((t - 1) * κ * ρ) ^ 2 / (2 * (1 + m - t))) / ρ :=
    div_le_div_of_nonneg_left hnum hρpos hden_ge
  refine hstep1.trans (hstep2.trans ?_)
  field_simp [hρpos.ne', hA.ne']
  rfl

lemma lyapunovPhi_draw_le {m t ρ κ k1 a c A B ξ : ℝ}
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (ht1 : t < 1 + m)
    (hκ : κ = m / (1 + m - t))
    (hc : 0 ≤ c) (hξ : 0 ≤ ξ) :
    let c' := c + ξ
    let D := A - κ * c
    let D' := D + (1 - κ) * ξ
    let B' := B + ξ
    ((2 * t - 1 + c') * D' ^ 2 + 2 * (t - 1) * κ * c' * D') / (ρ + c')
      + k1 * B'
      + ((1 + c') / (ρ + c')) * (c' + a) ^ 2
    ≤ (D ^ 2 + k1 * B + (c + a) ^ 2)
      + 2 * ((1 - t) / (1 + m - t)) * (ξ - m) * D
      + 2 * c * (ξ - m)
      + (1 + (1 - κ) ^ 2) * ξ ^ 2
      + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * ξ
      + (((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ) := by
  dsimp only
  set D : ℝ := A - κ * c
  set D' : ℝ := D + (1 - κ) * ξ
  have hden : 0 < 1 + m - t := by linarith
  have hD := D_shift_identity (m := m) (ρ := ρ) (t := t) (κ := κ) (c := c) (ξ := ξ)
    (D' := D') hm hρ hc hξ
  have hDle := D_shift_le (m := m) (ρ := ρ) (t := t) (κ := κ) (c := c) (ξ := ξ)
    (D' := D') hm hρ ht1 hc hξ
  have hc_le := c_shift_le (m := m) (ρ := ρ) (c := c) (a := a) (ξ := ξ) hm hρ hc hξ
  have hlin : (1 - κ) * ξ + (t - 1) * κ = ((1 - t) / (1 + m - t)) * (ξ - m) := by
    rw [hκ]
    field_simp [hden.ne']
    ring
  have hDexp : D' ^ 2 + 2 * (t - 1) * κ * D' =
      D ^ 2 + 2 * (((1 - t) / (1 + m - t)) * (ξ - m)) * D
        + (1 - κ) ^ 2 * ξ ^ 2 + 2 * (t - 1) * κ * (1 - κ) * ξ := by
    rw [show D' = D + (1 - κ) * ξ from rfl]
    linear_combination (2 * D) * hlin
  calc
    ((2 * t - 1 + (c + ξ)) * D' ^ 2 + 2 * (t - 1) * κ * (c + ξ) * D') / (ρ + (c + ξ))
        + k1 * (B + ξ)
        + ((1 + (c + ξ)) / (ρ + (c + ξ))) * (c + ξ + a) ^ 2
        = (D' ^ 2 + 2 * (t - 1) * κ * D') +
            (-2 * (1 + m - t) * D' ^ 2 - 2 * (t - 1) * κ * ρ * D') / (ρ + (c + ξ))
            + k1 * (B + ξ)
            + ((1 + (c + ξ)) / (ρ + (c + ξ))) * (c + ξ + a) ^ 2 := by
          rw [hD]
      _ ≤ (D' ^ 2 + 2 * (t - 1) * κ * D') +
            (((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)))
            + (k1 * B + k1 * ξ)
            + ((c + a) ^ 2 + 2 * c * (ξ - m) + ξ ^ 2 + 2 * (a - m) * ξ - 4 * m * a + 2 * m * ρ) := by
          have hk : k1 * (B + ξ) = k1 * B + k1 * ξ := by ring
          rw [hk]
          linarith [hDle, hc_le]
      _ = (D ^ 2 + k1 * B + (c + a) ^ 2)
            + 2 * ((1 - t) / (1 + m - t)) * (ξ - m) * D
            + 2 * c * (ξ - m)
            + (1 + (1 - κ) ^ 2) * ξ ^ 2
            + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * ξ
            + (((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ) := by
          rw [hDexp]
          ring

/-- The scalar value that multiplies `ρ^(r+1)` in the one-step Lyapunov drift. -/
@[expose] noncomputable def lyapunovDraw (t ρ κ k1 a c D B ξ : ℝ) : ℝ :=
  ((2 * t - 1 + (c + ξ)) * (D + (1 - κ) * ξ) ^ 2
      + 2 * (t - 1) * κ * (c + ξ) * (D + (1 - κ) * ξ)) / (ρ + (c + ξ))
    + k1 * (B + ξ)
    + ((1 + (c + ξ)) / (ρ + (c + ξ))) * (c + ξ + a) ^ 2

/-- `lyapunovDraw` is bounded below by the constant `-((t-1)κ)^2`, uniformly in `D` and `B`.

Completing the square in `D'` with the true leading coefficient
`(2t - 1 + c')/(ρ + c')` and using `c'^2 ≤ (ρ + c')(2t - 1 + c')` (valid for `t ≥ 1`,
`ρ > 0`, `c' ≥ 0`). This is what makes the `ν`-average of `lyapunovDraw` summable. -/
theorem lyapunovDraw_lower {m t ρ κ k1 a c D B ξ : ℝ}
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (ht : 1 ≤ t)
    (hk1 : 0 ≤ k1) (hc : 0 ≤ c) (hB : 0 ≤ B) (hξ : 0 ≤ ξ) :
    -((t - 1) ^ 2 * κ ^ 2) ≤ lyapunovDraw t ρ κ k1 a c D B ξ := by
  have hρpos : 0 < ρ := by rw [hρ]; linarith
  have hden : 0 < ρ + (c + ξ) := by positivity
  have hα : 0 < 2 * t - 1 + (c + ξ) := by linarith
  have hgap : (c + ξ) ^ 2 ≤ (2 * t - 1 + (c + ξ)) * (ρ + (c + ξ)) := by
    nlinarith [mul_nonneg hρpos.le (show (0 : ℝ) ≤ 2 * t - 1 by linarith),
      mul_nonneg (by linarith : (0 : ℝ) ≤ ρ + (c + ξ)) (show (0 : ℝ) ≤ 2 * t - 1 by linarith),
      mul_nonneg (by linarith : (0 : ℝ) ≤ c + ξ) (show (0 : ℝ) ≤ 2 * t - 1 by linarith)]
  have hnum : 0 ≤ (2 * t - 1 + (c + ξ)) * (D + (1 - κ) * ξ) ^ 2
      + 2 * (t - 1) * κ * (c + ξ) * (D + (1 - κ) * ξ)
      + (t - 1) ^ 2 * κ ^ 2 * (ρ + (c + ξ)) := by
    have hsq := sq_nonneg ((2 * t - 1 + (c + ξ)) * (D + (1 - κ) * ξ)
      + (t - 1) * κ * (c + ξ))
    have hgap2 : 0 ≤ (t - 1) ^ 2 * κ ^ 2 *
        ((2 * t - 1 + (c + ξ)) * (ρ + (c + ξ)) - (c + ξ) ^ 2) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)
    nlinarith [hsq, hgap2]
  have hkey : -((t - 1) ^ 2 * κ ^ 2) ≤
      ((2 * t - 1 + (c + ξ)) * (D + (1 - κ) * ξ) ^ 2
        + 2 * (t - 1) * κ * (c + ξ) * (D + (1 - κ) * ξ)) / (ρ + (c + ξ)) := by
    rw [le_div_iff₀ hden]
    linarith [hnum]
  have hkB : 0 ≤ k1 * (B + ξ) := mul_nonneg hk1 (by linarith)
  have hca : 0 ≤ ((1 + (c + ξ)) / (ρ + (c + ξ))) * (c + ξ + a) ^ 2 := by positivity
  unfold lyapunovDraw
  linarith

/-- Finiteness of the mean makes `ξ ↦ ν(ξ) ξ` summable. -/
theorem summable_pmf_mul_natCast (ν : PMF ℕ) (h : leafMean ν ≠ ⊤) :
    Summable fun ξ : ℕ => (ν ξ).toReal * (ξ : ℝ) := by
  have hs : Summable fun ξ : ℕ => (((ξ : ℝ≥0∞) * ν ξ)).toReal := by
    apply ENNReal.summable_toReal
    rwa [show (∑' (ξ : ℕ), (ξ : ℝ≥0∞) * ν ξ) = leafMean ν from rfl]
  exact hs.congr fun ξ => by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm]

/-- Finiteness of the second moment makes `ξ ↦ ν(ξ) ξ^2` summable. -/
theorem summable_pmf_mul_sq (ν : PMF ℕ) (h : leafSecondMoment ν ≠ ⊤) :
    Summable fun ξ : ℕ => (ν ξ).toReal * (ξ : ℝ) ^ 2 := by
  have hs : Summable fun ξ : ℕ => (((ξ : ℝ≥0∞) ^ 2 * ν ξ)).toReal := by
    apply ENNReal.summable_toReal
    rwa [show (∑' (ξ : ℕ), (ξ : ℝ≥0∞) ^ 2 * ν ξ) = leafSecondMoment ν from rfl]
  exact hs.congr fun ξ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, mul_comm]

/-- The real masses of a PMF are summable. -/
theorem summable_pmf_toReal (ν : PMF ℕ) : Summable fun ξ : ℕ => (ν ξ).toReal := by
  apply ENNReal.summable_toReal
  rw [PMF.tsum_coe]
  exact ENNReal.one_ne_top

/-- The real masses of a PMF sum to one. -/
theorem tsum_pmf_toReal (ν : PMF ℕ) : ∑' ξ : ℕ, (ν ξ).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun ξ => PMF.apply_ne_top ν ξ), PMF.tsum_coe]
  simp

/-- The first moment in real `tsum` form. -/
theorem tsum_pmf_mul_natCast_eq (ν : PMF ℕ) {m : ℝ} (h : (leafMean ν).toReal = m) :
    ∑' ξ : ℕ, (ν ξ).toReal * (ξ : ℝ) = m := by
  rw [← h, leafMean_toReal_eq_tsum]
  exact tsum_congr fun ξ => mul_comm _ _

/-- The second moment in real `tsum` form. -/
theorem tsum_pmf_mul_sq_eq (ν : PMF ℕ) {m₂ : ℝ} (h : (leafSecondMoment ν).toReal = m₂) :
    ∑' ξ : ℕ, (ν ξ).toReal * (ξ : ℝ) ^ 2 = m₂ := by
  rw [← h, leafSecondMoment_toReal_eq_tsum]
  exact tsum_congr fun ξ => mul_comm _ _

/-- The constant choice of `a` that makes the one-step drift constant vanish exactly. -/
theorem lyapunovPhi_const_eq_zero {m m₂ t ρ κ k1 : ℝ} (hm : 0 < m) :
    let C := ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t))
    let a := ((1 + (1 - κ) ^ 2) * m₂ + (k1 + 2 * (t - 1) * κ * (1 - κ) - 2 * m) * m
      + C + 2 * m * ρ) / (2 * m)
    (1 + (1 - κ) ^ 2) * m₂ + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
      + C - 4 * m * a + 2 * m * ρ = 0 := by
  dsimp only
  field_simp [hm.ne']
  ring

/-- One-step Lyapunov drift: the `ν`-average of the post-draw value is at most the current
value, given the scalar drift constant condition `hconst`.

The mean-zero terms `2L(ξ-m)D` and `2c(ξ-m)` cancel in the `ν`-average, using
`∑ ν(ξ) = 1`, `∑ ν(ξ) ξ = m` and `∑ ν(ξ) ξ² = m₂`. Summability is supplied by
`lyapunovDraw_lower` and the quadratic upper bound, so no growth estimate is needed. -/
theorem tsum_lyapunovDraw_le {m m₂ t ρ κ k1 a c D B : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (ht1 : t < 1 + m) (ht : 1 ≤ t)
    (hκ : κ = m / (1 + m - t)) (hk1 : 0 ≤ k1)
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0) :
    (∑' ξ : ℕ, (ν ξ).toReal * lyapunovDraw t ρ κ k1 a c D B (ξ : ℝ))
      ≤ D ^ 2 + k1 * B + (c + a) ^ 2 := by
  classical
  set R : ℕ → ℝ := fun ξ =>
      (D ^ 2 + k1 * B + (c + a) ^ 2)
      + 2 * ((1 - t) / (1 + m - t)) * ((ξ : ℝ) - m) * D
      + 2 * c * ((ξ : ℝ) - m)
      + (1 + (1 - κ) ^ 2) * (ξ : ℝ) ^ 2
      + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * (ξ : ℝ)
      + (((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ)
  have hpoint : ∀ ξ : ℕ, lyapunovDraw t ρ κ k1 a c D B (ξ : ℝ) ≤ R ξ := by
    intro ξ
    have h := lyapunovPhi_draw_le (m := m) (t := t) (ρ := ρ) (κ := κ) (k1 := k1)
      (a := a) (c := c) (A := D + κ * c) (B := B) (ξ := (ξ : ℝ))
      hm hρ ht1 hκ hc (Nat.cast_nonneg ξ)
    simp only at h
    simpa [lyapunovDraw, R] using h
  have hsum_nu : Summable fun ξ : ℕ => (ν ξ).toReal := summable_pmf_toReal ν
  have hsum1 : Summable fun ξ : ℕ => (ν ξ).toReal * (ξ : ℝ) :=
    summable_pmf_mul_natCast ν hmean_top
  have hsum2 : Summable fun ξ : ℕ => (ν ξ).toReal * (ξ : ℝ) ^ 2 :=
    summable_pmf_mul_sq ν hsecond_top
  have hR : Summable fun ξ : ℕ => (ν ξ).toReal * R ξ := by
    have h := (((hsum_nu.mul_left (D ^ 2 + k1 * B + (c + a) ^ 2)).add
      (hsum2.mul_left (1 + (1 - κ) ^ 2))).add
      (hsum1.mul_left (2 * ((1 - t) / (1 + m - t)) * D + 2 * c
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m)))).add
      (hsum_nu.mul_left (-2 * ((1 - t) / (1 + m - t)) * D * m - 2 * c * m
        + (((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ)))
    refine h.congr fun ξ => ?_
    simp only [R]
    ring
  have hdiff : Summable fun ξ : ℕ =>
      (ν ξ).toReal * (R ξ - lyapunovDraw t ρ κ k1 a c D B (ξ : ℝ)) := by
    have hnonneg : ∀ ξ : ℕ, 0 ≤
        (ν ξ).toReal * (R ξ - lyapunovDraw t ρ κ k1 a c D B (ξ : ℝ)) :=
      fun ξ => mul_nonneg (by positivity) (by linarith [hpoint ξ])
    have hb : Summable fun ξ : ℕ =>
        (ν ξ).toReal * (R ξ + (t - 1) ^ 2 * κ ^ 2) := by
      have h := hR.add (hsum_nu.mul_left ((t - 1) ^ 2 * κ ^ 2))
      refine h.congr fun ξ => ?_
      ring
    refine Summable.of_nonneg_of_le hnonneg (fun ξ => ?_) hb
    have hlow := lyapunovDraw_lower (m := m) (t := t) (ρ := ρ) (κ := κ) (k1 := k1)
      (a := a) (c := c) (D := D) (B := B) (ξ := (ξ : ℝ)) hm hρ ht hk1 hc hB
      (Nat.cast_nonneg ξ)
    have hν : 0 ≤ (ν ξ).toReal := by positivity
    nlinarith [hν, hlow]
  have hLsum : Summable fun ξ : ℕ =>
      (ν ξ).toReal * lyapunovDraw t ρ κ k1 a c D B (ξ : ℝ) := by
    have h := hR.sub hdiff
    refine h.congr fun ξ => ?_
    ring
  have hRval : (∑' ξ : ℕ, (ν ξ).toReal * R ξ)
      = (D ^ 2 + k1 * B + (c + a) ^ 2)
        + (1 + (1 - κ) ^ 2) * m₂
        + (2 * ((1 - t) / (1 + m - t)) * D + 2 * c
            + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m)) * m
        + (-2 * ((1 - t) / (1 + m - t)) * D * m - 2 * c * m
            + (((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ)) := by
    set A₂ := 1 + (1 - κ) ^ 2
    set Aa := 2 * ((1 - t) / (1 + m - t)) * D + 2 * c
      + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m)
    set Kq := -2 * ((1 - t) / (1 + m - t)) * D * m - 2 * c * m
      + (((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ)
    have hbase : Summable fun ξ : ℕ => (D ^ 2 + k1 * B + (c + a) ^ 2) * (ν ξ).toReal :=
      hsum_nu.mul_left _
    have hsq : Summable fun ξ : ℕ => A₂ * ((ν ξ).toReal * (ξ : ℝ) ^ 2) := hsum2.mul_left _
    have hlin : Summable fun ξ : ℕ => Aa * ((ν ξ).toReal * (ξ : ℝ)) := hsum1.mul_left _
    have hcst : Summable fun ξ : ℕ => Kq * (ν ξ).toReal := hsum_nu.mul_left _
    have hsplit : (∑' ξ : ℕ, (ν ξ).toReal * R ξ)
        = ∑' ξ : ℕ, (((D ^ 2 + k1 * B + (c + a) ^ 2) * (ν ξ).toReal
            + A₂ * ((ν ξ).toReal * (ξ : ℝ) ^ 2) + Aa * ((ν ξ).toReal * (ξ : ℝ)))
            + Kq * (ν ξ).toReal) :=
      tsum_congr fun ξ => by dsimp only [R, A₂, Aa, Kq]; ring
    rw [hsplit]
    rw [Summable.tsum_add ((hbase.add hsq).add hlin) hcst,
      Summable.tsum_add (hbase.add hsq) hlin, Summable.tsum_add hbase hsq]
    rw [tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
    rw [tsum_pmf_mul_sq_eq ν hsecond, tsum_pmf_mul_natCast_eq ν hmean, tsum_pmf_toReal ν]
    ring
  have hmain : (∑' ξ : ℕ, (ν ξ).toReal * lyapunovDraw t ρ κ k1 a c D B (ξ : ℝ))
      ≤ ∑' ξ : ℕ, (ν ξ).toReal * R ξ :=
    hLsum.tsum_le_tsum (fun ξ => mul_le_mul_of_nonneg_left (hpoint ξ) (by positivity)) hR
  rw [hRval] at hmain
  have hfin : (D ^ 2 + k1 * B + (c + a) ^ 2)
        + (1 + (1 - κ) ^ 2) * m₂
        + (2 * ((1 - t) / (1 + m - t)) * D + 2 * c
            + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m)) * m
        + (-2 * ((1 - t) / (1 + m - t)) * D * m - 2 * c * m
            + (((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ))
      ≤ D ^ 2 + k1 * B + (c + a) ^ 2 := by
    linarith [hconst]
  linarith [hmain, hfin]

/-- One-step Lyapunov drift with the explicit constant `a` that makes the drift vanish. -/
theorem tsum_lyapunovDraw_le_const {m m₂ t ρ κ k1 : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (ht1 : t < 1 + m) (ht : 1 ≤ t)
    (hκ : κ = m / (1 + m - t)) (hk1 : 0 ≤ k1)
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (c D B : ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B) :
    let C := ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t))
    let a := ((1 + (1 - κ) ^ 2) * m₂ + (k1 + 2 * (t - 1) * κ * (1 - κ) - 2 * m) * m
      + C + 2 * m * ρ) / (2 * m)
    (∑' ξ : ℕ, (ν ξ).toReal * lyapunovDraw t ρ κ k1 a c D B (ξ : ℝ))
      ≤ D ^ 2 + k1 * B + (c + a) ^ 2 := by
  dsimp only
  refine tsum_lyapunovDraw_le ν hm hρ ht1 ht hκ hk1 hmean hsecond hmean_top hsecond_top
    hc hB ?_
  have h := lyapunovPhi_const_eq_zero (m := m) (m₂ := m₂) (t := t) (ρ := ρ) (κ := κ)
    (k1 := k1) hm
  dsimp only at h
  linarith

/-- Effective colour weight `v_i = w_i t^{d_i}`, whose first and second moments over the
non-root colours are `statA` and `statB`. -/
@[expose] noncomputable def statV (w : ℕ → ℝ) (t : ℝ) (d : ℕ → ℕ) (i : ℕ) : ℝ :=
  w i * t ^ d i

/-- `statA` is the first moment of the effective weights `statV`. -/
theorem statA_eq_sum_statV {w : ℕ → ℝ} {t : ℝ} (u : UrnState) (d : ℕ → ℕ) :
    statA w t u d = ∑ i ∈ Finset.Icc 1 (u.colors - 1), statV w t d i := rfl

/-- `statB` is the second moment of the effective weights `statV`. -/
theorem statB_eq_sum_statV {w : ℕ → ℝ} {t : ℝ} (u : UrnState) (d : ℕ → ℕ) :
    statB w t u d = ∑ i ∈ Finset.Icc 1 (u.colors - 1), (statV w t d i) ^ 2 := by
  rw [statB]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [statV, mul_pow, ← pow_mul]
  ring_nf

/-- Pushing the `t` into the weight is the same as incrementing the draw count. -/
theorem statV_update_weight {w : ℕ → ℝ} {t : ℝ} {d : ℕ → ℕ} {i : ℕ} :
    statV (Function.update w i (t * w i)) t d =
      statV w t (Function.update d i (d i + 1)) := by
  funext k
  by_cases h : k = i
  · subst h
    simp only [statV, Function.update_self, pow_succ]
    ring
  · simp only [statV, Function.update_of_ne h]

/-- Adding one colour raises `statA` (at zero draw counts) by `1`. -/
theorem statA_addColors_one {w : ℕ → ℝ} {t : ℝ} (u : UrnState)
    (hw : ∀ i, u.colors ≤ i → w i = 1) :
    statA w t (addColors 1 u) (fun _ => 0) = statA w t u (fun _ => 0) + 1 := by
  rw [statA, statA, addColors_colors]
  have hu : 1 ≤ u.colors := u.one_le
  have h1 : u.colors + 1 - 1 = u.colors - 1 + 1 := by omega
  rw [h1, Finset.sum_Icc_succ_top (by omega : 1 ≤ u.colors - 1 + 1)]
  have hc : u.colors - 1 + 1 = u.colors := by omega
  simp [hc, hw u.colors le_rfl]

/-- Adding one colour raises `statB` (at zero draw counts) by `1`. -/
theorem statB_addColors_one {w : ℕ → ℝ} {t : ℝ} (u : UrnState)
    (hw : ∀ i, u.colors ≤ i → w i = 1) :
    statB w t (addColors 1 u) (fun _ => 0) = statB w t u (fun _ => 0) + 1 := by
  rw [statB, statB, addColors_colors]
  have hu : 1 ≤ u.colors := u.one_le
  have h1 : u.colors + 1 - 1 = u.colors - 1 + 1 := by omega
  rw [h1, Finset.sum_Icc_succ_top (by omega : 1 ≤ u.colors - 1 + 1)]
  have hc : u.colors - 1 + 1 = u.colors := by omega
  simp [hc, hw u.colors le_rfl]

/-- Adding `j` colours raises `statA` (at zero draw counts) by `j`. -/
theorem statA_addColors_zero {w : ℕ → ℝ} {t : ℝ} (u : UrnState)
    (hw : ∀ i, u.colors ≤ i → w i = 1) (j : ℕ) :
    statA w t (addColors j u) (fun _ => 0) = statA w t u (fun _ => 0) + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hw' : ∀ i, (addColors j u).colors ≤ i → w i = 1 := by
      intro i hi
      rw [addColors_colors] at hi
      exact hw i (by omega)
    rw [← addColors_add (j := j) (k := 1), statA_addColors_one (addColors j u) hw', ih]
    push_cast
    ring

/-- Adding `j` colours raises `statB` (at zero draw counts) by `j`. -/
theorem statB_addColors_zero {w : ℕ → ℝ} {t : ℝ} (u : UrnState)
    (hw : ∀ i, u.colors ≤ i → w i = 1) (j : ℕ) :
    statB w t (addColors j u) (fun _ => 0) = statB w t u (fun _ => 0) + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hw' : ∀ i, (addColors j u).colors ≤ i → w i = 1 := by
      intro i hi
      rw [addColors_colors] at hi
      exact hw i (by omega)
    rw [← addColors_add (j := j) (k := 1), statB_addColors_one (addColors j u) hw', ih]
    push_cast
    ring

/-- A non-root draw at colour `i`, recorded by pushing `t` into `w`, raises `statA`
(at zero draw counts) by `(t - 1) * w i`. -/
theorem statA_update_weight_zero {w : ℕ → ℝ} {t : ℝ} (u : UrnState) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 (u.colors - 1)) :
    statA (Function.update w i (t * w i)) t u (fun _ => 0)
      = statA w t u (fun _ => 0) + (t - 1) * w i := by
  rw [statA, statA]
  conv_lhs => rw [← Finset.sum_erase_add _ _ hi]
  conv_rhs => rw [← Finset.sum_erase_add _ _ hi]
  have hsum : ∑ x ∈ (Finset.Icc 1 (u.colors - 1)).erase i,
      (Function.update w i (t * w i)) x * t ^ (fun _ => 0) x
      = ∑ x ∈ (Finset.Icc 1 (u.colors - 1)).erase i, w x * t ^ (fun _ => 0) x := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsum]
  simp [Function.update_self]
  ring

/-- A non-root draw at colour `i`, recorded by pushing `t` into `w`, raises `statB`
(at zero draw counts) by `(t^2 - 1) * (w i)^2`. -/
theorem statB_update_weight_zero {w : ℕ → ℝ} {t : ℝ} (u : UrnState) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 (u.colors - 1)) :
    statB (Function.update w i (t * w i)) t u (fun _ => 0)
      = statB w t u (fun _ => 0) + (t ^ 2 - 1) * (w i) ^ 2 := by
  rw [statB, statB]
  conv_lhs => rw [← Finset.sum_erase_add _ _ hi]
  conv_rhs => rw [← Finset.sum_erase_add _ _ hi]
  have hsum : ∑ x ∈ (Finset.Icc 1 (u.colors - 1)).erase i,
      ((Function.update w i (t * w i)) x) ^ 2 * (t ^ 2) ^ (fun _ => 0) x
      = ∑ x ∈ (Finset.Icc 1 (u.colors - 1)).erase i,
          (w x) ^ 2 * (t ^ 2) ^ (fun _ => 0) x := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsum]
  simp [Function.update_self]
  ring

/-- The quadratic collapse at the heart of the colour-average identity: averaging
`(D' + (t-1) v)^2 + k1 (B' + (t^2-1) v^2) + (c'+a)^2` over a colour set with first and
second moments `A`, `B` gives a function of `D'`, `A`, `B`, `B'`, `c'` and the cardinality. -/
theorem sum_quadratic_collapse {t k1 a c' D' B' A B : ℝ} {v : ℕ → ℝ} {s : Finset ℕ}
    (hA : ∑ i ∈ s, v i = A) (hB : ∑ i ∈ s, (v i) ^ 2 = B) :
    ∑ i ∈ s, ((D' + (t - 1) * v i) ^ 2 + k1 * (B' + (t ^ 2 - 1) * (v i) ^ 2)
        + (c' + a) ^ 2)
      = (s.card : ℝ) * D' ^ 2 + 2 * (t - 1) * D' * A
        + ((t - 1) ^ 2 + k1 * (t ^ 2 - 1)) * B
        + (s.card : ℝ) * (k1 * B') + (s.card : ℝ) * (c' + a) ^ 2 := by
  have hterm : ∀ i ∈ s, ((D' + (t - 1) * v i) ^ 2 + k1 * (B' + (t ^ 2 - 1) * (v i) ^ 2)
        + (c' + a) ^ 2)
      = (D' ^ 2 + k1 * B' + (c' + a) ^ 2) + (2 * (t - 1) * D') * v i
        + ((t - 1) ^ 2 + k1 * (t ^ 2 - 1)) * (v i) ^ 2 := by
    intro i _
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hA, hB]
  simp only [nsmul_eq_mul]
  ring

/-- Scalar bracket identity closing the colour average: after the quadratic collapse the
bracket equals the `lyapunovDraw` numerator. Uses `ρ = 1 + 2m` and
`(t-1)^2 + k1(t^2-1) = 2mk1`. -/
theorem bracket_identity {m t ρ κ k1 a c A B : ℝ} (j : ℕ) (hρ : ρ = 1 + 2 * m)
    (hk : (t - 1) ^ 2 + k1 * (t ^ 2 - 1) = 2 * m * k1) :
    (1 + (c + j)) * (A + j - κ * (c + j)) ^ 2
      + 2 * (t - 1) * (A + j - κ * (c + j)) * (A + j)
      + ((t - 1) ^ 2 + k1 * (t ^ 2 - 1)) * (B + j)
      + k1 * (1 + (c + j)) * (B + j)
      + (1 + (c + j)) * (c + j + a) ^ 2
    = (2 * t - 1 + (c + j)) * (A + j - κ * (c + j)) ^ 2
      + 2 * (t - 1) * κ * (c + j) * (A + j - κ * (c + j))
      + k1 * (ρ + (c + j)) * (B + j)
      + (1 + (c + j)) * (c + j + a) ^ 2 := by
  subst hρ
  rw [hk]
  ring

/-- **Colour-average identity.** For a colour set `s` with `c + j` elements and effective
weights `v` whose first and second moments are `A + j` and `B + j`, the average of the
next-step Lyapunov functional over the root/non-root draw is exactly
`ρ^(r+1) * lyapunovDraw`: the root branch carries weight `ρ/(ρ+c')` and shifts `r+1 → r`,
each non-root branch carries weight `1/(ρ+c')` and shifts `w ↦ update w i (t*w i)`. -/
theorem lyapunovPhi_draw_expectation {m t ρ κ k1 a c A B : ℝ} (j r : ℕ) {s : Finset ℕ}
    {v : ℕ → ℝ}
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (ht2 : t ^ 2 < ρ)
    (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2)) (hc : 0 ≤ c)
    (hs : (s.card : ℝ) = c + j)
    (hA : ∑ i ∈ s, v i = A + j) (hB : ∑ i ∈ s, (v i) ^ 2 = B + j) :
    (ρ / (ρ + (c + j))) * lyapunovPhi ρ κ k1 a r (c + j) (A + j) (B + j)
      + ∑ i ∈ s, (1 / (ρ + (c + j))) * lyapunovPhi ρ κ k1 a (r + 1) (c + j)
          (A + (j : ℝ) + (t - 1) * v i) (B + (j : ℝ) + (t ^ 2 - 1) * (v i) ^ 2)
    = ρ ^ (r + 1) * lyapunovDraw t ρ κ k1 a c (A - κ * c) B (j : ℝ) := by
  have hρpos : 0 < ρ := by rw [hρ]; linarith
  have hne : ρ - t ^ 2 ≠ 0 := by linarith
  have hden : ρ + (c + (j : ℝ)) ≠ 0 := by positivity
  have hkp : k1 * (ρ - t ^ 2) = (t - 1) ^ 2 := by
    rw [hk1]; field_simp
  have hkt : (t - 1) ^ 2 + k1 * (t ^ 2 - 1) = 2 * m * k1 := by
    have h1 : ρ - 1 = 2 * m := by rw [hρ]; ring
    nlinarith [hkp, h1]
  have hsum : (∑ i ∈ s, (1 / (ρ + (c + (j : ℝ)))) * lyapunovPhi ρ κ k1 a (r + 1)
        (c + (j : ℝ)) (A + (j : ℝ) + (t - 1) * v i)
        (B + (j : ℝ) + (t ^ 2 - 1) * (v i) ^ 2) : ℝ)
      = (1 / (ρ + (c + (j : ℝ)))) * ρ ^ (r + 1) *
          ∑ i ∈ s, ((A + (j : ℝ) - κ * (c + (j : ℝ)) + (t - 1) * v i) ^ 2
            + k1 * ((B + (j : ℝ)) + (t ^ 2 - 1) * (v i) ^ 2)
            + (c + (j : ℝ) + a) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lyapunovPhi]
    ring
  have hroot : (ρ / (ρ + (c + (j : ℝ)))) * lyapunovPhi ρ κ k1 a r (c + (j : ℝ))
        (A + (j : ℝ)) (B + (j : ℝ))
      = ρ ^ (r + 1) / (ρ + (c + (j : ℝ))) *
          ((A + (j : ℝ) - κ * (c + (j : ℝ))) ^ 2 + k1 * (B + (j : ℝ))
            + (c + (j : ℝ) + a) ^ 2) := by
    simp only [lyapunovPhi, pow_succ]
    rw [mul_comm (ρ ^ r) ρ]
    field_simp
  have hcollapse := sum_quadratic_collapse (t := t) (k1 := k1) (a := a) (c' := c + (j : ℝ))
    (D' := A + (j : ℝ) - κ * (c + (j : ℝ))) (B' := B + (j : ℝ)) (A := A + (j : ℝ))
    (B := B + (j : ℝ)) (v := v) (s := s) hA hB
  have hbr := bracket_identity (m := m) (t := t) (ρ := ρ) (κ := κ) (k1 := k1) (a := a)
    (c := c) (A := A) (B := B) j hρ hkt
  rw [hsum, hroot, hcollapse, hs]
  simp only [lyapunovDraw]
  have hQST : ((A + (j : ℝ) - κ * (c + (j : ℝ))) ^ 2 + k1 * (B + (j : ℝ))
        + (c + (j : ℝ) + a) ^ 2)
      + ((c + (j : ℝ)) * (A + (j : ℝ) - κ * (c + (j : ℝ))) ^ 2
        + 2 * (t - 1) * (A + (j : ℝ) - κ * (c + (j : ℝ))) * (A + (j : ℝ))
        + ((t - 1) ^ 2 + k1 * (t ^ 2 - 1)) * (B + (j : ℝ))
        + (c + (j : ℝ)) * (k1 * (B + (j : ℝ))) + (c + (j : ℝ)) * (c + (j : ℝ) + a) ^ 2)
      = (2 * t - 1 + (c + (j : ℝ))) * (A + (j : ℝ) - κ * (c + (j : ℝ))) ^ 2
        + 2 * (t - 1) * κ * (c + (j : ℝ)) * (A + (j : ℝ) - κ * (c + (j : ℝ)))
        + k1 * (ρ + (c + (j : ℝ))) * (B + (j : ℝ))
        + (1 + (c + (j : ℝ))) * (c + (j : ℝ) + a) ^ 2 := by
    rw [← hbr]
    ring
  field_simp
  linear_combination hQST

/-- The Lyapunov functional is nonnegative, so `ENNReal.ofReal` commutes with sums of its
values. -/
theorem lyapunovPhi_nonneg {ρ κ k1 a : ℝ} (r : ℕ) (c A B : ℝ)
    (hρ : 0 ≤ ρ) (hk1 : 0 ≤ k1) (hB : 0 ≤ B) :
    0 ≤ lyapunovPhi ρ κ k1 a r c A B := by
  unfold lyapunovPhi
  have h1 : 0 ≤ (A - κ * c) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ k1 * B := mul_nonneg hk1 hB
  have h3 : 0 ≤ (c + a) ^ 2 := sq_nonneg _
  exact mul_nonneg (pow_nonneg hρ r) (by linarith)

theorem urnTotal_eq_ofReal' {ρ : ℝ} (hρ : 0 < ρ) (u : UrnState) :
    urnTotal ρ u = ENNReal.ofReal (ρ + (u.colors - 1 : ℕ)) := by
  rw [urnTotal, ENNReal.ofReal_add hρ.le (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The total urn weight is `ρ + c` on the reals. -/
theorem urnTotal_toReal {ρ : ℝ} (hρ : 0 ≤ ρ) (u : UrnState) :
    (urnTotal ρ u).toReal = ρ + (u.colors - 1 : ℕ) := by
  rw [urnTotal, ENNReal.toReal_add ENNReal.ofReal_ne_top (by simp),
    ENNReal.toReal_ofReal hρ, ENNReal.toReal_natCast]

/-- The root draw has real probability `ρ / (ρ + c)`. -/
theorem urnDraw_zero_toReal (ρ : ℝ) (hρ : 0 < ρ) (u : UrnState) :
    (urnDraw ρ hρ u ⟨0, by have := u.one_le; omega⟩).toReal =
      ρ / (ρ + (u.colors - 1 : ℕ)) := by
  rw [urnDraw_zero, ENNReal.toReal_div, ENNReal.toReal_ofReal hρ.le, urnTotal_toReal hρ.le]

/-- Every non-root draw has real probability `1 / (ρ + c)`. -/
theorem urnDraw_nonroot_toReal (ρ : ℝ) (hρ : 0 < ρ) (u : UrnState)
    (i : Fin u.colors) (hi : i.val ≠ 0) :
    (urnDraw ρ hρ u i).toReal = 1 / (ρ + (u.colors - 1 : ℕ)) := by
  rw [urnDraw, PMF.normalize_apply]
  have hwi : urnWeight ρ u i = 1 := by simp [urnWeight, urnWeightNat, hi]
  have ht : (∑' x, urnWeight ρ u x) = urnTotal ρ u := by
    rw [tsum_fintype, sum_urnWeight]
  rw [hwi, ht, ENNReal.toReal_mul, ENNReal.toReal_one, ENNReal.toReal_inv,
    urnTotal_toReal hρ.le, one_mul, one_div]

/-- The colour count of `addColors j u` exceeds that of `u` by exactly `j`, on the reals. -/
theorem addColors_colors_sub_one_cast (j : ℕ) (u : UrnState) :
    (((addColors j u).colors - 1 : ℕ) : ℝ) = ((u.colors - 1 : ℕ) : ℝ) + j := by
  rw [addColors_colors]
  have hu : 1 ≤ u.colors := u.one_le
  have hsub : u.colors + j - 1 = u.colors - 1 + j := by omega
  rw [hsub, Nat.cast_add]

/-- The non-root colour set of `addColors j u` has `c + j` elements. -/
theorem card_Icc_addColors (j : ℕ) (u : UrnState) :
    (Finset.Icc 1 ((addColors j u).colors - 1)).card = (u.colors - 1) + j := by
  rw [addColors_colors]
  have hu : 1 ≤ u.colors := u.one_le
  have hsub : u.colors + j - 1 = u.colors - 1 + j := by omega
  rw [hsub, Nat.card_Icc]
  omega

/-- Splitting a sum over `Fin n` into the root colour `0` and the non-root set
`Icc 1 (n-1)`. -/
theorem sum_fin_eq_zero_add_icc {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) :
    ∑ c : Fin n, f c.val = f 0 + ∑ i ∈ Finset.Icc 1 (n - 1), f i := by
  rw [Fin.sum_univ_eq_sum_range f n]
  cases n with
  | zero => omega
  | succ m =>
    rw [show m + 1 - 1 = m from rfl, Finset.sum_range_succ']
    have hset : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hset, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [Nat.add_comm]
    rw [add_comm]

set_option maxHeartbeats 1600000 in
/-- The colour average as a sum over `Fin (addColors j u).colors`: root branch weighted by
`ρ/(ρ+c')`, non-root branches by `1/(ρ+c')`. Equals `ρ^(r+1)·lyapunovDraw`. -/
theorem urnDraw_lyapunovPhi_eq {m t ρ κ k1 a : ℝ} (hm : 0 < m) (hρ : ρ = 1 + 2 * m)
    (hρpos : 0 < ρ) (ht2 : t ^ 2 < ρ) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (u : UrnState) (w : ℕ → ℝ) (hw : ∀ i, u.colors ≤ i → w i = 1) (j r : ℕ) :
    ∑ c : Fin (addColors j u).colors,
        (urnDraw ρ hρpos (addColors j u) c).toReal *
          (if c.val = 0 then
            lyapunovPhi ρ κ k1 a r ((((addColors j u).colors - 1 : ℕ) : ℝ))
              (statA w t (addColors j u) (fun _ => 0))
              (statB w t (addColors j u) (fun _ => 0))
          else
            lyapunovPhi ρ κ k1 a (r + 1) ((((addColors j u).colors - 1 : ℕ) : ℝ))
              (statA (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0))
              (statB (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0)))
      = ρ ^ (r + 1) * lyapunovDraw t ρ κ k1 a (((u.colors - 1 : ℕ) : ℝ))
          (statA w t u (fun _ => 0) - κ * (((u.colors - 1 : ℕ) : ℝ)))
          (statB w t u (fun _ => 0)) j := by
  classical
  set n := (addColors j u).colors with hn_def
  set c0 : ℝ := ((u.colors - 1 : ℕ) : ℝ) with hc0_def
  set A' : ℝ := statA w t (addColors j u) (fun _ => 0) with hA'_def
  set B' : ℝ := statB w t (addColors j u) (fun _ => 0) with hB'_def
  set A : ℝ := statA w t u (fun _ => 0) with hA_def
  set B : ℝ := statB w t u (fun _ => 0) with hB_def
  have hn1 : 1 ≤ n := by rw [hn_def]; exact (addColors j u).one_le
  set g : ℕ → ℝ := fun i =>
    if i = 0 then ρ / (ρ + (c0 + j)) * lyapunovPhi ρ κ k1 a r (c0 + j) A' B'
    else 1 / (ρ + (c0 + j)) * lyapunovPhi ρ κ k1 a (r + 1) (c0 + j)
      (statA (Function.update w i (t * w i)) t (addColors j u) (fun _ => 0))
      (statB (Function.update w i (t * w i)) t (addColors j u) (fun _ => 0)) with hg_def
  have hcp : (((n - 1 : ℕ)) : ℝ) = c0 + j := by
    rw [hn_def, hc0_def, addColors_colors_sub_one_cast]
  -- rewrite the `Fin`-sum as a sum of `g` over the values
  have hstep : (∑ c : Fin (addColors j u).colors,
        (urnDraw ρ hρpos (addColors j u) c).toReal *
          (if c.val = 0 then lyapunovPhi ρ κ k1 a r ((((addColors j u).colors - 1 : ℕ) : ℝ)) A' B'
           else lyapunovPhi ρ κ k1 a (r + 1) ((((addColors j u).colors - 1 : ℕ) : ℝ))
             (statA (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0))
             (statB (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0))))
      = ∑ c : Fin n, g c.val := by
    rw [hn_def] at hn1
    refine Finset.sum_congr rfl fun c _ => ?_
    have hcv : (((n - 1 : ℕ)) : ℝ) = c0 + j := hcp
    by_cases h : c.val = 0
    · have hc : c = ⟨0, by omega⟩ := by ext; simpa using h
      rw [hc]
      simp only [hg_def, ↓reduceIte]
      rw [urnDraw_zero_toReal ρ hρpos (addColors j u)]
      rw [show ((addColors j u).colors - 1 : ℕ) = n - 1 from by rw [hn_def]]
      rw [hcv]
    · have hc : ¬ c.val = 0 := h
      rw [ite_eq_right h]
      simp only [hg_def, ite_eq_right h]
      rw [urnDraw_nonroot_toReal ρ hρpos (addColors j u) c hc]
      rw [show ((addColors j u).colors - 1 : ℕ) = n - 1 from by rw [hn_def]]
      rw [hcv]
  rw [hstep, Fin.sum_univ_eq_sum_range g n]
  have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp [Finset.mem_Icc])]
  -- root plus non-root
  have hg0 : g 0 = ρ / (ρ + (c0 + j)) * lyapunovPhi ρ κ k1 a r (c0 + j) A' B' := by
    simp only [hg_def, ↓reduceIte]
  have hgn : ∑ i ∈ Finset.Icc 1 (n - 1), g i
      = ∑ i ∈ Finset.Icc 1 (n - 1), (1 / (ρ + (c0 + j))) *
          lyapunovPhi ρ κ k1 a (r + 1) (c0 + j)
            (A' + (t - 1) * w i) (B' + (t ^ 2 - 1) * (w i) ^ 2) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hin : i < n := by have := (Finset.mem_Icc.mp hi).2; omega
    have hmem : i ∈ Finset.Icc 1 ((addColors j u).colors - 1) := by
      rw [← hn_def]
      exact Finset.mem_Icc.mpr ⟨hi1, by omega⟩
    simp only [hg_def, ite_eq_right (by omega : ¬ i = 0)]
    rw [statA_update_weight_zero (addColors j u) hmem,
      statB_update_weight_zero (addColors j u) hmem]
  rw [hg0, hgn]
  -- apply the abstract colour-average identity
  have hcard : ((Finset.Icc 1 (n - 1)).card : ℝ) = c0 + j := by
    rw [hn_def, hc0_def]
    rw [card_Icc_addColors]
    push_cast
    ring
  have hsumA : ∑ i ∈ Finset.Icc 1 (n - 1), w i = A + j := by
    have h := statA_addColors_zero (t := t) u hw j
    rw [hA_def]
    simpa [statA, hn_def] using h
  have hsumB : ∑ i ∈ Finset.Icc 1 (n - 1), (w i) ^ 2 = B + j := by
    have h := statB_addColors_zero (t := t) u hw j
    rw [hB_def]
    simpa [statB, hn_def] using h
  have hA' : A' = A + j := by
    rw [hA'_def, hA_def]; exact statA_addColors_zero (t := t) u hw j
  have hB' : B' = B + j := by
    rw [hB'_def, hB_def]; exact statB_addColors_zero (t := t) u hw j
  rw [hA', hB']
  have hdraw := lyapunovPhi_draw_expectation (m := m) (t := t) (ρ := ρ) (κ := κ)
    (k1 := k1) (a := a) (c := c0) (A := A) (B := B) j r (s := Finset.Icc 1 (n - 1)) (v := w)
    hm hρ ht2 hk1 (by rw [hc0_def]; positivity) hcard hsumA hsumB
  exact hdraw


/-- `lyapunovDraw` is nonnegative in the urn context: it equals `ρ^(r+1)`-normalised
average of nonnegative `lyapunovPhi` values (by the colour-average identity), so it is a
sum of nonnegative terms divided by `ρ^(r+1) > 0`. -/
theorem lyapunovDraw_nonneg_of_urn {m t ρ κ k1 a : ℝ} (hm : 0 < m) (hρ : ρ = 1 + 2 * m)
    (hρpos : 0 < ρ) (ht2 : t ^ 2 < ρ) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (u : UrnState) (w : ℕ → ℝ) (hw : ∀ i, u.colors ≤ i → w i = 1) (j r : ℕ) :
    0 ≤ lyapunovDraw t ρ κ k1 a ((u.colors - 1 : ℕ) : ℝ)
        (statA w t u (fun _ => 0) - κ * ((u.colors - 1 : ℕ) : ℝ))
        (statB w t u (fun _ => 0)) j := by
  have hk1n : 0 ≤ k1 := by
    rw [hk1]
    have h : 0 < ρ - t ^ 2 := by linarith
    positivity
  have h := urnDraw_lyapunovPhi_eq (a := a) (κ := κ) hm hρ hρpos ht2 hk1 u w hw j r
  have hpos : 0 < ρ ^ (r + 1) := pow_pos hρpos _
  have hsum : 0 ≤ ∑ c : Fin (addColors j u).colors,
      (urnDraw ρ hρpos (addColors j u) c).toReal *
        (if c.val = 0 then
          lyapunovPhi ρ κ k1 a r ((((addColors j u).colors - 1 : ℕ) : ℝ))
            (statA w t (addColors j u) (fun _ => 0))
            (statB w t (addColors j u) (fun _ => 0))
        else
          lyapunovPhi ρ κ k1 a (r + 1) ((((addColors j u).colors - 1 : ℕ) : ℝ))
            (statA (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0))
            (statB (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0))) := by
    refine Finset.sum_nonneg fun c _ => mul_nonneg ENNReal.toReal_nonneg ?_
    split_ifs with hc
    · exact lyapunovPhi_nonneg _ _ _ _ hρpos.le hk1n (statB_nonneg _ _)
    · exact lyapunovPhi_nonneg _ _ _ _ hρpos.le hk1n (statB_nonneg _ _)
  rw [h] at hsum
  exact nonneg_of_mul_nonneg_right hsum hpos


/-- Summability of the `ν`-average of `lyapunovDraw`, extracted from
`tsum_lyapunovDraw_le`. Uses the uniform lower bound `lyapunovDraw_lower` and the explicit
quadratic upper bound. -/
theorem summable_pmf_mul_lyapunovDraw {m t ρ κ k1 a c D B : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (ht1 : t < 1 + m) (ht : 1 ≤ t)
    (hκ : κ = m / (1 + m - t)) (hk1 : 0 ≤ k1)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hc : 0 ≤ c) (hB : 0 ≤ B) :
    Summable fun ξ : ℕ => (ν ξ).toReal * lyapunovDraw t ρ κ k1 a c D B (ξ : ℝ) := by
  classical
  set R : ℕ → ℝ := fun ξ =>
      (D ^ 2 + k1 * B + (c + a) ^ 2)
      + 2 * ((1 - t) / (1 + m - t)) * ((ξ : ℝ) - m) * D
      + 2 * c * ((ξ : ℝ) - m)
      + (1 + (1 - κ) ^ 2) * (ξ : ℝ) ^ 2
      + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * (ξ : ℝ)
      + (((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ) with hRdef
  have hpoint : ∀ ξ : ℕ, lyapunovDraw t ρ κ k1 a c D B (ξ : ℝ) ≤ R ξ := by
    intro ξ
    have h := lyapunovPhi_draw_le (m := m) (t := t) (ρ := ρ) (κ := κ) (k1 := k1)
      (a := a) (c := c) (A := D + κ * c) (B := B) (ξ := (ξ : ℝ))
      hm hρ ht1 hκ hc (Nat.cast_nonneg ξ)
    simp only at h
    simpa [lyapunovDraw, R] using h
  have hsum_nu : Summable fun ξ : ℕ => (ν ξ).toReal := summable_pmf_toReal ν
  have hsum1 : Summable fun ξ : ℕ => (ν ξ).toReal * (ξ : ℝ) :=
    summable_pmf_mul_natCast ν hmean_top
  have hsum2 : Summable fun ξ : ℕ => (ν ξ).toReal * (ξ : ℝ) ^ 2 :=
    summable_pmf_mul_sq ν hsecond_top
  have hR : Summable fun ξ : ℕ => (ν ξ).toReal * R ξ := by
    have h := (((hsum_nu.mul_left (D ^ 2 + k1 * B + (c + a) ^ 2)).add
      (hsum2.mul_left (1 + (1 - κ) ^ 2))).add
      (hsum1.mul_left (2 * ((1 - t) / (1 + m - t)) * D + 2 * c
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m)))).add
      (hsum_nu.mul_left (-2 * ((1 - t) / (1 + m - t)) * D * m - 2 * c * m
        + (((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ)))
    refine h.congr fun ξ => ?_
    simp only [R]
    ring
  have hdiff : Summable fun ξ : ℕ =>
      (ν ξ).toReal * (R ξ - lyapunovDraw t ρ κ k1 a c D B (ξ : ℝ)) := by
    have hnonneg : ∀ ξ : ℕ, 0 ≤
        (ν ξ).toReal * (R ξ - lyapunovDraw t ρ κ k1 a c D B (ξ : ℝ)) :=
      fun ξ => mul_nonneg (by positivity) (by linarith [hpoint ξ])
    have hb : Summable fun ξ : ℕ =>
        (ν ξ).toReal * (R ξ + (t - 1) ^ 2 * κ ^ 2) := by
      have h := hR.add (hsum_nu.mul_left ((t - 1) ^ 2 * κ ^ 2))
      refine h.congr fun ξ => ?_
      ring
    refine Summable.of_nonneg_of_le hnonneg (fun ξ => ?_) hb
    have hlow := lyapunovDraw_lower (m := m) (t := t) (ρ := ρ) (κ := κ) (k1 := k1)
      (a := a) (c := c) (D := D) (B := B) (ξ := (ξ : ℝ)) hm hρ ht hk1 hc hB
      (Nat.cast_nonneg ξ)
    have hν : 0 ≤ (ν ξ).toReal := by positivity
    nlinarith [hν, hlow]
  have h := hR.sub hdiff
  refine h.congr fun ξ => ?_
  ring


set_option maxHeartbeats 1600000 in
/-- The `ν`-average of the (nonnegative) scaled draw functional is at most
`ofReal (lyapunovPhi (r+1) c A B)`. This is the `∑' j` form of the one-step drift. -/
theorem tsum_ofReal_lyapunovDraw_le {m m₂ t ρ κ k1 a : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (u : UrnState) (w : ℕ → ℝ) (hw : ∀ i, u.colors ≤ i → w i = 1) (r : ℕ)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0) :
    (∑' j : ℕ, ν j * ENNReal.ofReal (ρ ^ (r + 1) *
        lyapunovDraw t ρ κ k1 a ((u.colors - 1 : ℕ) : ℝ)
          (statA w t u (fun _ => 0) - κ * ((u.colors - 1 : ℕ) : ℝ))
          (statB w t u (fun _ => 0)) (j : ℝ)))
      ≤ ENNReal.ofReal (lyapunovPhi ρ κ k1 a (r + 1) ((u.colors - 1 : ℕ) : ℝ)
          (statA w t u (fun _ => 0)) (statB w t u (fun _ => 0))) := by
  classical
  have hk1n : 0 ≤ k1 := by
    rw [hk1]
    have h : 0 < ρ - t ^ 2 := by linarith
    positivity
  have hc : 0 ≤ ((u.colors - 1 : ℕ) : ℝ) := by positivity
  have hB : 0 ≤ statB w t u (fun _ => 0) := statB_nonneg u _
  set L : ℕ → ℝ := fun j => lyapunovDraw t ρ κ k1 a ((u.colors - 1 : ℕ) : ℝ)
    (statA w t u (fun _ => 0) - κ * ((u.colors - 1 : ℕ) : ℝ))
    (statB w t u (fun _ => 0)) (j : ℝ) with hLdef
  have hLnn : ∀ j : ℕ, 0 ≤ L j := by
    intro j
    rw [hLdef]
    exact lyapunovDraw_nonneg_of_urn hm hρ hρpos ht2 hk1 u w hw j r
  have hLsum : Summable fun j : ℕ => (ν j).toReal * L j := by
    rw [hLdef]
    exact summable_pmf_mul_lyapunovDraw (m := m) (t := t) (ρ := ρ) (κ := κ) (k1 := k1)
      (a := a) (c := ((u.colors - 1 : ℕ) : ℝ))
      (D := statA w t u (fun _ => 0) - κ * ((u.colors - 1 : ℕ) : ℝ))
      (B := statB w t u (fun _ => 0)) ν hm hρ ht1 ht hκ hk1n hmean_top hsecond_top hc hB
  -- step 1: `ofReal` onto the product
  have h1 : (∑' j : ℕ, ν j * ENNReal.ofReal (ρ ^ (r + 1) * L j))
      = ∑' j : ℕ, ENNReal.ofReal ((ν j).toReal * (ρ ^ (r + 1) * L j)) := by
    refine tsum_congr fun j => ?_
    conv_lhs => rw [show ν j = ENNReal.ofReal (ν j).toReal from
      (ENNReal.ofReal_toReal (PMF.apply_ne_top ν j)).symm]
    rw [← ENNReal.ofReal_mul (by positivity)]
  -- step 2: `ofReal` of the `ν`-sum
  have h2 : (∑' j : ℕ, ENNReal.ofReal ((ν j).toReal * (ρ ^ (r + 1) * L j)))
      = ENNReal.ofReal (∑' j : ℕ, (ν j).toReal * (ρ ^ (r + 1) * L j)) := by
    refine (ENNReal.ofReal_tsum_of_nonneg (fun j => ?_) (hLsum.mul_left (ρ ^ (r + 1)) |>.congr
      fun j => by ring)).symm
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hLnn j))
  rw [h1, h2]
  refine ENNReal.ofReal_le_ofReal ?_
  -- step 3: scale the real drift
  have hconst' : (∑' j : ℕ, (ν j).toReal * L j)
      ≤ (statA w t u (fun _ => 0) - κ * ((u.colors - 1 : ℕ) : ℝ)) ^ 2
        + k1 * statB w t u (fun _ => 0) + (((u.colors - 1 : ℕ) : ℝ) + a) ^ 2 := by
    rw [hLdef]
    exact tsum_lyapunovDraw_le (m := m) (m₂ := m₂) (t := t) (ρ := ρ) (κ := κ) (k1 := k1)
      (a := a) (c := ((u.colors - 1 : ℕ) : ℝ))
      (D := statA w t u (fun _ => 0) - κ * ((u.colors - 1 : ℕ) : ℝ))
      (B := statB w t u (fun _ => 0)) ν hm hρ ht1 ht hκ hk1n hmean hsecond hmean_top
      hsecond_top hc hB hconst
  have hscaled : (∑' j : ℕ, (ν j).toReal * (ρ ^ (r + 1) * L j))
      = ρ ^ (r + 1) * (∑' j : ℕ, (ν j).toReal * L j) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun j => by ring
  rw [hscaled, show lyapunovPhi ρ κ k1 a (r + 1) ((u.colors - 1 : ℕ) : ℝ)
        (statA w t u (fun _ => 0)) (statB w t u (fun _ => 0))
      = ρ ^ (r + 1) * ((statA w t u (fun _ => 0) - κ * ((u.colors - 1 : ℕ) : ℝ)) ^ 2
        + k1 * statB w t u (fun _ => 0) + (((u.colors - 1 : ℕ) : ℝ) + a) ^ 2) from rfl]
  exact mul_le_mul_of_nonneg_left hconst' (by positivity)


set_option maxHeartbeats 1600000 in
/-- The one-step drift for `urnStepPMF`: the `ENNReal` average of the next-step Lyapunov
functional is at most `ofReal (lyapunovPhi (r+1) c A B)`. -/
theorem urnStepPMF_ofReal_lyapunovPhi_le {m m₂ t ρ κ k1 a : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (u : UrnState) (w : ℕ → ℝ) (hw : ∀ i, u.colors ≤ i → w i = 1) (r : ℕ)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0) :
    (∑' p : UrnState × ℕ, urnStepPMF ρ hρpos ν u p *
        ENNReal.ofReal (if p.2 = 0 then
            lyapunovPhi ρ κ k1 a r (((p.1.colors - 1 : ℕ) : ℝ))
              (statA w t p.1 (fun _ => 0)) (statB w t p.1 (fun _ => 0))
          else
            lyapunovPhi ρ κ k1 a (r + 1) (((p.1.colors - 1 : ℕ) : ℝ))
              (statA (Function.update w p.2 (t * w p.2)) t p.1 (fun _ => 0))
              (statB (Function.update w p.2 (t * w p.2)) t p.1 (fun _ => 0))))
      ≤ ENNReal.ofReal (lyapunovPhi ρ κ k1 a (r + 1) (((u.colors - 1 : ℕ) : ℝ))
          (statA w t u (fun _ => 0)) (statB w t u (fun _ => 0))) := by
  classical
  have hk1n : 0 ≤ k1 := by
    rw [hk1]
    have h : 0 < ρ - t ^ 2 := by linarith
    positivity
  rw [tsum_urnStepPMF_mul ρ hρpos ν u]
  have hinner : ∀ j : ℕ,
      (∑ c : Fin (addColors j u).colors,
          urnDraw ρ hρpos (addColors j u) c *
            ENNReal.ofReal (if c.val = 0 then
                lyapunovPhi ρ κ k1 a r ((((addColors j u).colors - 1 : ℕ) : ℝ))
                  (statA w t (addColors j u) (fun _ => 0))
                  (statB w t (addColors j u) (fun _ => 0))
              else
                lyapunovPhi ρ κ k1 a (r + 1) ((((addColors j u).colors - 1 : ℕ) : ℝ))
                  (statA (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0))
                  (statB (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0))))
        = ENNReal.ofReal (ρ ^ (r + 1) *
            lyapunovDraw t ρ κ k1 a ((u.colors - 1 : ℕ) : ℝ)
              (statA w t u (fun _ => 0) - κ * ((u.colors - 1 : ℕ) : ℝ))
              (statB w t u (fun _ => 0)) (j : ℝ)) := by
    intro j
    have h1 : (∑ c : Fin (addColors j u).colors,
          urnDraw ρ hρpos (addColors j u) c *
            ENNReal.ofReal (if c.val = 0 then
                lyapunovPhi ρ κ k1 a r ((((addColors j u).colors - 1 : ℕ) : ℝ))
                  (statA w t (addColors j u) (fun _ => 0))
                  (statB w t (addColors j u) (fun _ => 0))
              else
                lyapunovPhi ρ κ k1 a (r + 1) ((((addColors j u).colors - 1 : ℕ) : ℝ))
                  (statA (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0))
                  (statB (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0))))
        = ∑ c : Fin (addColors j u).colors,
            ENNReal.ofReal ((urnDraw ρ hρpos (addColors j u) c).toReal *
              (if c.val = 0 then
                lyapunovPhi ρ κ k1 a r ((((addColors j u).colors - 1 : ℕ) : ℝ))
                  (statA w t (addColors j u) (fun _ => 0))
                  (statB w t (addColors j u) (fun _ => 0))
              else
                lyapunovPhi ρ κ k1 a (r + 1) ((((addColors j u).colors - 1 : ℕ) : ℝ))
                  (statA (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0))
                  (statB (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0)))) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      conv_lhs => rw [show urnDraw ρ hρpos (addColors j u) c =
        ENNReal.ofReal (urnDraw ρ hρpos (addColors j u) c).toReal from
        (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    have h2 : (∑ c : Fin (addColors j u).colors,
          ENNReal.ofReal ((urnDraw ρ hρpos (addColors j u) c).toReal *
            (if c.val = 0 then
                lyapunovPhi ρ κ k1 a r ((((addColors j u).colors - 1 : ℕ) : ℝ))
                  (statA w t (addColors j u) (fun _ => 0))
                  (statB w t (addColors j u) (fun _ => 0))
              else
                lyapunovPhi ρ κ k1 a (r + 1) ((((addColors j u).colors - 1 : ℕ) : ℝ))
                  (statA (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0))
                  (statB (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0)))))
        = ENNReal.ofReal (∑ c : Fin (addColors j u).colors,
            (urnDraw ρ hρpos (addColors j u) c).toReal *
              (if c.val = 0 then
                lyapunovPhi ρ κ k1 a r ((((addColors j u).colors - 1 : ℕ) : ℝ))
                  (statA w t (addColors j u) (fun _ => 0))
                  (statB w t (addColors j u) (fun _ => 0))
              else
                lyapunovPhi ρ κ k1 a (r + 1) ((((addColors j u).colors - 1 : ℕ) : ℝ))
                  (statA (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0))
                  (statB (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0)))) := by
      refine (ENNReal.ofReal_sum_of_nonneg (fun c _ => ?_)).symm
      refine mul_nonneg ENNReal.toReal_nonneg ?_
      split_ifs with hc0
      · exact lyapunovPhi_nonneg _ _ _ _ hρpos.le hk1n (statB_nonneg _ _)
      · exact lyapunovPhi_nonneg _ _ _ _ hρpos.le hk1n (statB_nonneg _ _)
    rw [h1, h2, urnDraw_lyapunovPhi_eq hm hρ hρpos ht2 hk1 u w hw j r]
  rw [show (∑' j : ℕ, ν j * ∑ c : Fin (addColors j u).colors,
        urnDraw ρ hρpos (addColors j u) c *
          ENNReal.ofReal (if c.val = 0 then
              lyapunovPhi ρ κ k1 a r ((((addColors j u).colors - 1 : ℕ) : ℝ))
                (statA w t (addColors j u) (fun _ => 0))
                (statB w t (addColors j u) (fun _ => 0))
            else
              lyapunovPhi ρ κ k1 a (r + 1) ((((addColors j u).colors - 1 : ℕ) : ℝ))
                (statA (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0))
                (statB (Function.update w c.val (t * w c.val)) t (addColors j u) (fun _ => 0))))
      = ∑' j : ℕ, ν j * ENNReal.ofReal (ρ ^ (r + 1) *
          lyapunovDraw t ρ κ k1 a ((u.colors - 1 : ℕ) : ℝ)
            (statA w t u (fun _ => 0) - κ * ((u.colors - 1 : ℕ) : ℝ))
            (statB w t u (fun _ => 0)) (j : ℝ)) from
    tsum_congr fun j => by rw [hinner j]]
  exact tsum_ofReal_lyapunovDraw_le ν hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond
    hmean_top hsecond_top u w hw r hconst


/-- Replace the second component of the trajectory's time-`0` state, leaving everything
else (including the time-`0` urn state) untouched. -/
@[expose] def urnResetSecond (x : ℕ → UrnState × ℕ) (d : ℕ) : ℕ → UrnState × ℕ :=
  fun n => if n = 0 then ((x 0).1, d) else x n

theorem urnResetSecond_fst (x : ℕ → UrnState × ℕ) (d n : ℕ) :
    (urnResetSecond x d n).1 = (x n).1 := by
  unfold urnResetSecond
  split_ifs with h
  · rw [h]
  · rfl

theorem urnResetSecond_snd (x : ℕ → UrnState × ℕ) (d : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (urnResetSecond x d n).2 = (x n).2 := by
  unfold urnResetSecond
  simp [hn]

theorem urnZeroCount_urnResetSecond (x : ℕ → UrnState × ℕ) (d n : ℕ) :
    urnZeroCount (urnResetSecond x d) n = urnZeroCount x n := by
  unfold urnZeroCount
  congr 1
  refine Finset.filter_congr fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [urnResetSecond_snd x d (by omega)]

theorem urnColorCount_urnResetSecond (x : ℕ → UrnState × ℕ) (d n : ℕ) :
    urnColorCount (urnResetSecond x d) n = urnColorCount x n := by
  funext i
  unfold urnColorCount
  congr 1
  refine Finset.filter_congr fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [urnResetSecond_snd x d (by omega)]

theorem urnZeroTime_urnResetSecond (x : ℕ → UrnState × ℕ) (d k : ℕ) :
    urnZeroTime (urnResetSecond x d) k = urnZeroTime x k := by
  have hfun : urnZeroCount (urnResetSecond x d) = urnZeroCount x := by
    funext n
    exact urnZeroCount_urnResetSecond x d n
  unfold urnZeroTime
  rw [hfun]

theorem urnTau_urnResetSecond (T : ℕ) (x : ℕ → UrnState × ℕ) (r d : ℕ) :
    urnTau T (urnResetSecond x d) r = urnTau T x r := by
  unfold urnTau
  rw [urnZeroTime_urnResetSecond]

theorem urnRRem_urnResetSecond (T x r d) :
    urnRRem T (urnResetSecond x d) r = urnRRem T x r := by
  unfold urnRRem
  rw [urnTau_urnResetSecond, urnZeroCount_urnResetSecond]

theorem urnStopColors_urnResetSecond (T x r d) :
    urnStopColors T (urnResetSecond x d) r = urnStopColors T x r := by
  unfold urnStopColors
  rw [urnTau_urnResetSecond, urnResetSecond_fst]

theorem urnStopA_urnResetSecond (w : ℕ → ℝ) (t : ℝ) (T x r d) :
    urnStopA w t T (urnResetSecond x d) r = urnStopA w t T x r := by
  unfold urnStopA
  rw [urnTau_urnResetSecond, urnColorCount_urnResetSecond, urnResetSecond_fst]

theorem urnStopB_urnResetSecond (w : ℕ → ℝ) (t : ℝ) (T x r d) :
    urnStopB w t T (urnResetSecond x d) r = urnStopB w t T x r := by
  unfold urnStopB
  rw [urnTau_urnResetSecond, urnColorCount_urnResetSecond, urnResetSecond_fst]

/-- `urnPhi` does not depend on the second component of the time-`0` state. -/
theorem urnPhi_urnResetSecond (ρ κ k1 a t : ℝ) (w : ℕ → ℝ) (T : ℕ)
    (x : ℕ → UrnState × ℕ) (r d : ℕ) :
    urnPhi ρ κ k1 a t w T (urnResetSecond x d) r = urnPhi ρ κ k1 a t w T x r := by
  unfold urnPhi
  rw [urnRRem_urnResetSecond, urnStopColors_urnResetSecond,
    urnStopA_urnResetSecond, urnStopB_urnResetSecond]


@[simp] theorem urnColorCount_zero (x : ℕ → UrnState × ℕ) :
    urnColorCount x 0 = 0 := by
  funext i
  unfold urnColorCount
  simp

/-- When the stopping time is `0`, `urnPhi` is the time-`0` statistic. -/
theorem urnPhi_of_urnTau_eq_zero {ρ κ k1 a t : ℝ} {w : ℕ → ℝ} {T : ℕ}
    {x : ℕ → UrnState × ℕ} {r : ℕ} (h : urnTau T x r = 0) :
    urnPhi ρ κ k1 a t w T x r
      = lyapunovPhi ρ κ k1 a r (((x 0).1.colors - 1 : ℕ) : ℝ)
          (statA w t (x 0).1 0) (statB w t (x 0).1 0) := by
  unfold urnPhi urnRRem urnStopColors urnStopA urnStopB
  rw [h, urnZeroCount_zero, Nat.sub_zero, urnColorCount_zero]

/-- The `T → ∞`-free base case: if the stopping time is identically `0`, the integral is
the initial `Φ`. -/
theorem lintegral_urnPhi_of_urnTau_zero {ρ κ k1 a t : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {w : ℕ → ℝ} {T : ℕ} {u : UrnState} {d : ℕ} {r : ℕ}
    (h : ∀ x : ℕ → UrnState × ℕ, urnTau T x r = 0) :
    ∫⁻ x, ENNReal.ofReal (urnPhi ρ κ k1 a t w T x r) ∂(urnTrajectoryFrom ρ hρ ν (u, d))
      = ENNReal.ofReal (lyapunovPhi ρ κ k1 a r ((u.colors - 1 : ℕ) : ℝ)
          (statA w t u 0) (statB w t u 0)) := by
  have hcongr : ∀ᵐ x ∂(urnTrajectoryFrom ρ hρ ν (u, d)),
      ENNReal.ofReal (urnPhi ρ κ k1 a t w T x r)
        = ENNReal.ofReal (lyapunovPhi ρ κ k1 a r ((u.colors - 1 : ℕ) : ℝ)
            (statA w t u 0) (statB w t u 0)) := by
    filter_upwards [urnTrajectoryFrom_ae_zero ρ hρ ν (u, d)] with x hx
    rw [urnPhi_of_urnTau_eq_zero (h x), hx]
  have : MeasureTheory.IsProbabilityMeasure (urnTrajectoryFrom ρ hρ ν (u, d)) := by
    unfold urnTrajectoryFrom; infer_instance
  rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]


/-- Evaluating a trajectory at a measurable, `x`-dependent index preserves measurability. -/
theorem measurable_apply_of_measurable {τ : (ℕ → UrnState × ℕ) → ℕ} (hτ : Measurable τ) :
    Measurable (fun x : ℕ → UrnState × ℕ => x (τ x)) := by
  refine measurable_to_countable' fun p => ?_
  have hset : {x : ℕ → UrnState × ℕ | x (τ x) = p} =
      ⋃ n : ℕ, ({x | τ x = n} ∩ {x | x n = p}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨τ x, rfl, h⟩, fun ⟨n, hn, hx⟩ => hn ▸ hx⟩
  change MeasurableSet {x : ℕ → UrnState × ℕ | x (τ x) = p}
  rw [hset]
  have hxn : ∀ n : ℕ, MeasurableSet {x : ℕ → UrnState × ℕ | x n = p} := fun n =>
    (measurable_pi_apply (X := fun _ => UrnState × ℕ) n) (measurableSet_singleton p)
  exact MeasurableSet.iUnion fun n =>
    MeasurableSet.inter (hτ (measurableSet_singleton n)) (hxn n)

/-- The colour count at an `x`-dependent index is measurable. -/
theorem measurable_urnColorCount_apply {τ : (ℕ → UrnState × ℕ) → ℕ} (hτ : Measurable τ)
    (i : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => urnColorCount x (τ x) i) := by
  refine measurable_to_countable' fun m => ?_
  have hset : {x : ℕ → UrnState × ℕ | urnColorCount x (τ x) i = m} =
      ⋃ n : ℕ, ({x | τ x = n} ∩ {x | urnColorCount x n i = m}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨τ x, rfl, h⟩, fun ⟨n, hn, hx⟩ => hn ▸ hx⟩
  change MeasurableSet {x : ℕ → UrnState × ℕ | urnColorCount x (τ x) i = m}
  rw [hset]
  exact MeasurableSet.iUnion fun n =>
    MeasurableSet.inter (hτ (measurableSet_singleton n))
      (measurable_urnColorCount n i (measurableSet_singleton m))


theorem measurableSet_urnZeroTime_eq_top (r : ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ | urnZeroTime x r = ⊤} := by
  have hset : {x : ℕ → UrnState × ℕ | urnZeroTime x r = ⊤} =
      (⋃ n : ℕ, {x | urnZeroTime x r = ((n : ℕ) : WithTop ℕ)})ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact ⟨fun h n => fun hn => WithTop.coe_ne_top (hn.symm.trans h), fun h => by
      rcases eq_or_ne (urnZeroTime x r) ⊤ with htop | hfin
      · exact htop
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
        exact absurd hk.symm (h k)⟩
  rw [hset]
  exact (MeasurableSet.iUnion fun n => measurableSet_urnZeroTime_eq r n).compl

theorem measurable_urnZeroTime_untopD_zero (r : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => (urnZeroTime x r).untopD 0) := by
  refine measurable_to_countable' fun m => ?_
  obtain rfl | hm := eq_or_ne m 0
  · have hset : {x : ℕ → UrnState × ℕ | (urnZeroTime x r).untopD 0 = 0} =
        {x | urnZeroTime x r = ((0 : ℕ) : WithTop ℕ)} ∪ {x | urnZeroTime x r = ⊤} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      rcases eq_or_ne (urnZeroTime x r) ⊤ with htop | hfin
      · simp [htop]
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
        rw [← hk, WithTop.untopD_coe]
        simp
    change MeasurableSet {x : ℕ → UrnState × ℕ | (urnZeroTime x r).untopD 0 = 0}
    rw [hset]
    exact (measurableSet_urnZeroTime_eq r 0).union (measurableSet_urnZeroTime_eq_top r)
  · have hset : {x : ℕ → UrnState × ℕ | (urnZeroTime x r).untopD 0 = m} =
        {x | urnZeroTime x r = ((m : ℕ) : WithTop ℕ)} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      rcases eq_or_ne (urnZeroTime x r) ⊤ with htop | hfin
      · simp [htop, Ne.symm hm]
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
        rw [← hk, WithTop.untopD_coe]
        simp
    change MeasurableSet {x : ℕ → UrnState × ℕ | (urnZeroTime x r).untopD 0 = m}
    rw [hset]
    exact measurableSet_urnZeroTime_eq r m

theorem measurable_urnTau (T : ℕ) (r : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => urnTau T x r) := by
  have hfun : (fun x : ℕ → UrnState × ℕ => urnTau T x r)
      = fun x => if urnZeroTime x r = ⊤ then T else min ((urnZeroTime x r).untopD 0) T := by
    funext x
    unfold urnTau
    rcases eq_or_ne (urnZeroTime x r) ⊤ with htop | hfin
    · simp [htop]
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
      rw [← hk, WithTop.untopD_coe, ite_eq_right WithTop.coe_ne_top, WithTop.untopD_coe]
  rw [hfun]
  refine Measurable.ite (measurableSet_urnZeroTime_eq_top r) measurable_const ?_
  exact (measurable_urnZeroTime_untopD_zero r).min measurable_const


/-- The root-draw count at an `x`-dependent index is measurable. -/
theorem measurable_urnZeroCount_apply {τ : (ℕ → UrnState × ℕ) → ℕ} (hτ : Measurable τ) :
    Measurable (fun x : ℕ → UrnState × ℕ => urnZeroCount x (τ x)) := by
  refine measurable_to_countable' fun m => ?_
  have hset : {x : ℕ → UrnState × ℕ | urnZeroCount x (τ x) = m} =
      ⋃ n : ℕ, ({x | τ x = n} ∩ {x | urnZeroCount x n = m}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨τ x, rfl, h⟩, fun ⟨n, hn, hx⟩ => hn ▸ hx⟩
  change MeasurableSet {x : ℕ → UrnState × ℕ | urnZeroCount x (τ x) = m}
  rw [hset]
  exact MeasurableSet.iUnion fun n =>
    MeasurableSet.inter (hτ (measurableSet_singleton n))
      (measurable_urnZeroCount n (measurableSet_singleton m))

/-- The remaining-root-draw count at the stopped time is measurable. -/
theorem measurable_urnRRem (T r : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => urnRRem T x r) := by
  have hfun : (fun x : ℕ → UrnState × ℕ => urnRRem T x r)
      = fun x => r - urnZeroCount x (urnTau T x r) := rfl
  rw [hfun]
  exact measurable_const.sub (measurable_urnZeroCount_apply (measurable_urnTau T r))

/-- The stopped non-root colour count, as a real, is measurable. -/
theorem measurable_urnStopColors (T r : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => ((urnStopColors T x r : ℕ) : ℝ)) := by
  have hfun : (fun x : ℕ → UrnState × ℕ => ((urnStopColors T x r : ℕ) : ℝ))
      = fun x => (((x (urnTau T x r)).1.colors - 1 : ℕ) : ℝ) := rfl
  rw [hfun]
  have h1 : Measurable (fun x : ℕ → UrnState × ℕ => (x (urnTau T x r)).1.colors) :=
    (measurable_from_top (f := fun u : UrnState => u.colors)).comp
      (measurable_fst.comp (measurable_apply_of_measurable (measurable_urnTau T r)))
  exact measurable_from_top.comp (h1.sub measurable_const)


/-- Projection of an infinite trajectory onto its first `T+1` states. -/
def trajProj (T : ℕ) (x : ℕ → UrnState × ℕ) : Fin (T + 1) → UrnState × ℕ :=
  fun k => x k.val

/-- Padding a finite prefix back to an infinite trajectory (garbage after `T`). -/
def trajPad (T : ℕ) (v : Fin (T + 1) → UrnState × ℕ) : ℕ → UrnState × ℕ :=
  fun n => v ⟨min n T, by have := Nat.min_le_right n T; omega⟩

theorem trajPad_trajProj (T : ℕ) (x : ℕ → UrnState × ℕ) {n : ℕ} (hn : n ≤ T) :
    trajPad T (trajProj T x) n = x n := by
  simp only [trajPad, trajProj, Nat.min_eq_left hn]

theorem urnZeroCount_trajPad_trajProj (T : ℕ) (x : ℕ → UrnState × ℕ) {n : ℕ} (hn : n ≤ T) :
    urnZeroCount (trajPad T (trajProj T x)) n = urnZeroCount x n := by
  unfold urnZeroCount
  congr 1
  refine Finset.filter_congr fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmT : m ≤ T := le_trans (Finset.mem_Icc.mp hm).2 hn
  rw [trajPad_trajProj T x hmT]

theorem urnColorCount_trajPad_trajProj (T : ℕ) (x : ℕ → UrnState × ℕ) {n : ℕ} (hn : n ≤ T) :
    urnColorCount (trajPad T (trajProj T x)) n = urnColorCount x n := by
  funext i
  unfold urnColorCount
  congr 1
  refine Finset.filter_congr fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmT : m ≤ T := le_trans (Finset.mem_Icc.mp hm).2 hn
  rw [trajPad_trajProj T x hmT]


theorem urnTau_eq_of_eq_le {x y : ℕ → UrnState × ℕ} {T r : ℕ}
    (h : ∀ n ≤ T, urnZeroCount x n = urnZeroCount y n) :
    urnTau T x r = urnTau T y r := by
  classical
  have hcoe : ∀ k : ℕ, WithTop.untopD T ((k : ℕ) : WithTop ℕ) = k :=
    fun k => WithTop.untopD_coe T k
  have htop : WithTop.untopD T (⊤ : WithTop ℕ) = T := WithTop.untopD_top T
  have helper : ∀ (z : ℕ → UrnState × ℕ),
      (¬ ∃ n ≤ T, urnZeroCount z n = r) → urnTau T z r = T := by
    intro z hno
    unfold urnTau urnZeroTime
    split_ifs with hz
    · rw [hcoe (Nat.find hz)]
      have hgt : T < Nat.find hz := by
        by_contra hle
        exact hno ⟨Nat.find hz, by omega, Nat.find_spec hz⟩
      omega
    · rw [htop]
      exact min_self T
  by_cases hex : ∃ n ≤ T, urnZeroCount x n = r
  · rcases hex with ⟨n₀, hn₀T, hn₀⟩
    have hx : ∃ n, urnZeroCount x n = r := ⟨n₀, hn₀⟩
    have hy : ∃ n, urnZeroCount y n = r := ⟨n₀, (h n₀ hn₀T).symm.trans hn₀⟩
    have hfx_le : Nat.find hx ≤ T := le_trans (Nat.find_min' hx hn₀) hn₀T
    have hfy_le : Nat.find hy ≤ T :=
      le_trans (Nat.find_min' hy ((h n₀ hn₀T).symm.trans hn₀)) hn₀T
    have hfx_eq : Nat.find hx = Nat.find hy := by
      refine le_antisymm ?_ ?_
      · exact Nat.find_min' hx ((h _ hfy_le).trans (Nat.find_spec hy))
      · exact Nat.find_min' hy ((h _ hfx_le).symm.trans (Nat.find_spec hx))
    unfold urnTau urnZeroTime
    rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hy), hfx_eq]
  · have hnoy : ¬ ∃ n ≤ T, urnZeroCount y n = r := by
      rintro ⟨n, hnT, hn⟩
      exact hex ⟨n, hnT, (h n hnT).trans hn⟩
    rw [helper x hex, helper y hnoy]

/-- `urnPhi` at horizon `T` only depends on the first `T+1` states. -/
theorem urnPhi_trajPad_trajProj (ρ κ k1 a t : ℝ) (w : ℕ → ℝ) (T r : ℕ)
    (x : ℕ → UrnState × ℕ) :
    urnPhi ρ κ k1 a t w T (trajPad T (trajProj T x)) r = urnPhi ρ κ k1 a t w T x r := by
  set y := trajPad T (trajProj T x) with hy
  have htau : urnTau T y r = urnTau T x r :=
    urnTau_eq_of_eq_le (fun n hn => urnZeroCount_trajPad_trajProj T x hn)
  have hle : urnTau T x r ≤ T := by unfold urnTau; exact min_le_right _ _
  have hcnt : urnZeroCount y (urnTau T x r) = urnZeroCount x (urnTau T x r) :=
    urnZeroCount_trajPad_trajProj T x hle
  have hcol : urnColorCount y (urnTau T x r) = urnColorCount x (urnTau T x r) :=
    urnColorCount_trajPad_trajProj T x hle
  have hst : y (urnTau T x r) = x (urnTau T x r) := trajPad_trajProj T x hle
  unfold urnPhi urnRRem urnStopColors urnStopA urnStopB
  rw [htau, hcnt, hcol, hst]

/-- Measurability of the `4A-2` Lyapunov functional at a fixed horizon. -/
theorem measurable_urnPhi (ρ κ k1 a t : ℝ) (w : ℕ → ℝ) (T r : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => ENNReal.ofReal (urnPhi ρ κ k1 a t w T x r)) := by
  have hfun : (fun x : ℕ → UrnState × ℕ => ENNReal.ofReal (urnPhi ρ κ k1 a t w T x r))
      = (fun v : Fin (T + 1) → UrnState × ℕ =>
          ENNReal.ofReal (urnPhi ρ κ k1 a t w T (trajPad T v) r)) ∘ trajProj T := by
    funext x
    simp only [Function.comp_apply, urnPhi_trajPad_trajProj]
  rw [hfun]
  have h1 : Measurable (fun v : Fin (T + 1) → UrnState × ℕ =>
      ENNReal.ofReal (urnPhi ρ κ k1 a t w T (trajPad T v) r)) := Measurable.of_discrete
  have h2 : Measurable (trajProj T) := by
    refine measurable_pi_iff.mpr fun k => ?_
    exact measurable_pi_apply k.val
  exact h1.comp h2


/-- The weight invariant is preserved by the non-root branch update. -/
theorem weight_invariant_update {w : ℕ → ℝ} {u u' : UrnState} {d : ℕ} {t : ℝ}
    (hcu : u.colors ≤ u'.colors) (hd : d < u'.colors)
    (hw : ∀ i, u.colors ≤ i → w i = 1) :
    ∀ i, u'.colors ≤ i → Function.update w d (t * w d) i = 1 := by
  intro i hi
  have hdi : i ≠ d := by omega
  rw [Function.update_of_ne hdi]
  exact hw i (le_trans hcu hi)

/-- Pointwise support form of `urnStepPMF`: any state of positive mass is obtained by
adding some `j` colours to `u` and then drawing one of the resulting colours. -/
theorem urnStepPMF_support {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (u : UrnState)
    {p : UrnState × ℕ} (hp : urnStepPMF ρ hρ ν u p ≠ 0) :
    u.colors ≤ p.1.colors ∧ p.2 < p.1.colors := by
  classical
  have hex : ∃ j : ℕ, ∃ i : Fin (addColors j u).colors,
      p = (addColors j u, i.val) := by
    by_contra hcon
    push Not at hcon
    apply hp
    unfold urnStepPMF
    rw [PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun j => ?_
    refine mul_eq_zero.mpr (Or.inr ?_)
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun i => ?_
    split_ifs with h
    · exact absurd h (hcon j i)
    · rfl
  rcases hex with ⟨j, i, rfl⟩
  exact ⟨by simp [addColors_colors], i.isLt⟩

/-- Consequently `p.1` has at least as many colours as `u` and the drawn colour `p.2` is a
valid non-root index candidate. -/
theorem urnStepPMF_support_colors {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (u : UrnState)
    {p : UrnState × ℕ} (hp : urnStepPMF ρ hρ ν u p ≠ 0) : u.colors ≤ p.1.colors :=
  (urnStepPMF_support hρ ν u hp).1


/-- `statA` ignores the value of the draw-count function at colour `0`: the sum runs over
`Icc 1 (u.colors - 1)`. -/
theorem statA_update_zero {w : ℕ → ℝ} {t : ℝ} (u : UrnState) (c : ℕ → ℕ) (v : ℕ) :
    statA w t u (Function.update c 0 v) = statA w t u c := by
  rw [statA, statA]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [Function.update_of_ne (by omega : i ≠ 0)]

/-- `statB` ignores the value of the draw-count function at colour `0`. -/
theorem statB_update_zero {w : ℕ → ℝ} {t : ℝ} (u : UrnState) (c : ℕ → ℕ) (v : ℕ) :
    statB w t u (Function.update c 0 v) = statB w t u c := by
  rw [statB, statB]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [Function.update_of_ne (by omega : i ≠ 0)]


theorem urnTau_urnCons_one_of_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 = 0) (T : ℕ) : urnTau (T + 1) (urnCons s₀ y) 1 = 1 := by
  have hcoe : ∀ k : ℕ, WithTop.untopD (T + 1) ((k : ℕ) : WithTop ℕ) = k :=
    fun k => WithTop.untopD_coe (T + 1) k
  have h1 : urnZeroCount (urnCons s₀ y) 1 = 1 := by
    rw [urnZeroCount_urnCons, hy]
    simp
  have h2 : ∀ k < 1, urnZeroCount (urnCons s₀ y) k ≠ 1 := by
    intro k hk hkeq
    have hk0 : k = 0 := by omega
    subst hk0
    rw [urnZeroCount_zero] at hkeq
    omega
  have hzt : urnZeroTime (urnCons s₀ y) 1 = ((1 : ℕ) : WithTop ℕ) := by
    rw [urnZeroTime_eq_coe_iff]
    exact ⟨h1, h2⟩
  unfold urnTau
  rw [hzt, hcoe]
  omega

/-- In the `r = 1` root branch the functional collapses to the time-`0` statistic. -/
theorem urnPhi_urnCons_one_of_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 = 0) (ρ κ k1 a t : ℝ) (w : ℕ → ℝ) (T : ℕ) :
    urnPhi ρ κ k1 a t w (T + 1) (urnCons s₀ y) 1
      = lyapunovPhi ρ κ k1 a 0 (((y 0).1.colors - 1 : ℕ) : ℝ)
          (statA w t (y 0).1 0) (statB w t (y 0).1 0) := by
  have htau := urnTau_urnCons_one_of_zero (s₀ := s₀) hy T
  have hzc : urnZeroCount (urnCons s₀ y) 1 = 1 := by
    rw [urnZeroCount_urnCons, hy]
    simp
  have hc : urnColorCount (urnCons s₀ y) 1 = Function.update (0 : ℕ → ℕ) 0 1 := by
    funext i
    rw [urnColorCount_urnCons, urnColorCount_zero, hy]
    by_cases hi : i = 0
    · subst hi
      simp
    · have h0i : ¬(0 : ℕ) = i := fun h => hi h.symm
      simp [Function.update, hi, h0i]
  unfold urnPhi urnRRem urnStopColors urnStopA urnStopB
  rw [htau, hzc, Nat.sub_self, hc, statA_update_zero, statB_update_zero]
  rfl


set_option maxHeartbeats 3200000 in
/-- **Finite-horizon Lyapunov bound.** For every horizon `T`, remaining root draws `r`,
starting urn `u`, starting second component `d` and admissible weight `w`, the expected
value of `urnPhi` at the stopped time is at most the initial `lyapunovPhi`. -/
theorem urnPhi_horizon_le {m m₂ t ρ κ k1 a : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0) :
    ∀ (T : ℕ) (r : ℕ) (u : UrnState) (d : ℕ) (w : ℕ → ℝ),
      (∀ i, u.colors ≤ i → w i = 1) →
      ∫⁻ x, ENNReal.ofReal (urnPhi ρ κ k1 a t w T x r) ∂(urnTrajectoryFrom ρ hρpos ν (u, d))
        ≤ ENNReal.ofReal (lyapunovPhi ρ κ k1 a r (((u.colors - 1 : ℕ) : ℝ))
            (statA w t u (fun _ => 0)) (statB w t u (fun _ => 0))) := by
  intro T
  induction T with
  | zero =>
    intro r u d w _
    exact le_of_eq (lintegral_urnPhi_of_urnTau_zero (ρ := ρ) (κ := κ) (k1 := k1) (a := a)
      (t := t) (w := w) (T := 0) (u := u) (d := d) (r := r) hρpos ν (fun x => urnTau_zero x r))
  | succ T IH =>
    intro r u d w hw
    rcases r with _ | r'
    · exact le_of_eq (lintegral_urnPhi_of_urnTau_zero (ρ := ρ) (κ := κ) (k1 := k1) (a := a)
        (t := t) (w := w) (T := T + 1) (u := u) (d := d) (r := 0) hρpos ν
        (fun x => urnTau_zero_index (T + 1) x))
    ·
      rw [lintegral_urnTrajectoryFrom ρ hρpos ν (u, d)
        (measurable_urnPhi ρ κ k1 a t w (T + 1) (r' + 1))]
      refine le_trans (tsum_le_tsum fun s₁ => ?_)
        (urnStepPMF_ofReal_lyapunovPhi_le ν hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond
          hmean_top hsecond_top u w hw r' hconst)
      by_cases h0 : urnStepPMF ρ hρpos ν u s₁ = 0
      · simp only [h0, zero_mul, le_refl]
      · obtain ⟨hcol, hlt⟩ := urnStepPMF_support hρpos ν u h0
        have hw' : ∀ i, s₁.1.colors ≤ i → w i = 1 := fun i hi => hw i (le_trans hcol hi)
        split_ifs with hz
        · match r' with
          | 0 =>
            have hprob : MeasureTheory.IsProbabilityMeasure
                (urnTrajectoryFrom ρ hρpos ν s₁) := by
              unfold urnTrajectoryFrom; infer_instance
            have hcongr : ∫⁻ y, ENNReal.ofReal
                  (urnPhi ρ κ k1 a t w (T + 1) (urnCons (u, d) y) 1)
                  ∂(urnTrajectoryFrom ρ hρpos ν s₁)
                = ENNReal.ofReal (lyapunovPhi ρ κ k1 a 0 (((s₁.1.colors - 1 : ℕ) : ℝ))
                    (statA w t s₁.1 (fun _ => 0)) (statB w t s₁.1 (fun _ => 0))) := by
              have hae : ∀ᵐ y ∂(urnTrajectoryFrom ρ hρpos ν s₁),
                  ENNReal.ofReal (urnPhi ρ κ k1 a t w (T + 1) (urnCons (u, d) y) 1)
                    = ENNReal.ofReal (lyapunovPhi ρ κ k1 a 0 (((s₁.1.colors - 1 : ℕ) : ℝ))
                        (statA w t s₁.1 (fun _ => 0)) (statB w t s₁.1 (fun _ => 0))) := by
                filter_upwards [urnTrajectoryFrom_ae_zero ρ hρpos ν s₁] with y hy0
                rw [urnPhi_urnCons_one_of_zero (by rw [hy0]; exact hz) ρ κ k1 a t w T, hy0]
                rfl
              rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
            rw [hcongr]
          | (r'' + 1) =>
            have hcongr : ∫⁻ y, ENNReal.ofReal
                  (urnPhi ρ κ k1 a t w (T + 1) (urnCons (u, d) y) (r'' + 1 + 1))
                  ∂(urnTrajectoryFrom ρ hρpos ν s₁)
                = ∫⁻ y, ENNReal.ofReal (urnPhi ρ κ k1 a t w T y (r'' + 1))
                    ∂(urnTrajectoryFrom ρ hρpos ν s₁) := by
              refine lintegral_congr_ae ?_
              filter_upwards [urnTrajectoryFrom_ae_zero ρ hρpos ν s₁] with y hy0
              rw [urnPhi_urnCons_of_zero (by rw [hy0]; exact hz) ρ κ k1 a t w (r'' + 1) T
                (by omega)]
            rw [hcongr]
            gcongr
            exact IH (r'' + 1) s₁.1 s₁.2 w hw'
        · have hcongr : ∫⁻ y, ENNReal.ofReal
              (urnPhi ρ κ k1 a t w (T + 1) (urnCons (u, d) y) (r' + 1))
              ∂(urnTrajectoryFrom ρ hρpos ν s₁)
              = ∫⁻ y, ENNReal.ofReal
                  (urnPhi ρ κ k1 a t (Function.update w s₁.2 (t * w s₁.2)) T y (r' + 1))
                ∂(urnTrajectoryFrom ρ hρpos ν s₁) := by
            refine lintegral_congr_ae ?_
            filter_upwards [urnTrajectoryFrom_ae_zero ρ hρpos ν s₁] with y hy0
            rw [urnPhi_urnCons_of_ne_zero (by rw [hy0]; exact hz) ρ κ k1 a t w r' T, hy0]
          rw [hcongr]
          gcongr
          exact IH (r' + 1) s₁.1 s₁.2 (Function.update w s₁.2 (t * w s₁.2))
            (weight_invariant_update hcol hlt hw)


/-- `A^2` is controlled by the Lyapunov bracket, so the stopping-time second moment of the
weighted colour count follows from the bound on `lyapunovPhi`. -/
theorem weightedA_sq_le {κ k1 a c A B : ℝ} (hk1 : 0 ≤ k1)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hB : 0 ≤ B) :
    A ^ 2 ≤ 2 * max 1 (κ ^ 2) * ((A - κ * c) ^ 2 + k1 * B + (c + a) ^ 2) := by
  have h1 : A ^ 2 ≤ 2 * (A - κ * c) ^ 2 + 2 * κ ^ 2 * c ^ 2 := by
    nlinarith [sq_nonneg ((A - κ * c) - κ * c)]
  have h2 : c ^ 2 ≤ (c + a) ^ 2 := by nlinarith [mul_nonneg hc ha]
  have h3 : (0 : ℝ) ≤ k1 * B := mul_nonneg hk1 hB
  have h4 : (1 : ℝ) ≤ max 1 (κ ^ 2) := le_max_left _ _
  have h5 : κ ^ 2 ≤ max 1 (κ ^ 2) := le_max_right _ _
  have h6 : (0 : ℝ) ≤ (A - κ * c) ^ 2 + k1 * B + (c + a) ^ 2 := by
    have := sq_nonneg (A - κ * c)
    have := sq_nonneg (c + a)
    linarith
  nlinarith [h1, h2, h3, h4, h5, h6]


/-- On the event that the `r`-th return to colour `0` happens, the stopped time is
eventually constant in the horizon. -/
theorem urnTau_eventually_const {x : ℕ → UrnState × ℕ} {r : ℕ}
    (hfin : urnZeroTime x r ≠ ⊤) :
    ∀ T : ℕ, (urnZeroTime x r).untopD 0 ≤ T →
      urnTau T x r = (urnZeroTime x r).untopD 0 := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hk0 : (urnZeroTime x r).untopD 0 = k := by
    rw [← hk]
    exact WithTop.untopD_coe 0 k
  intro T hT
  have hkT : k ≤ T := by rw [← hk0]; exact hT
  unfold urnTau
  rw [← hk, WithTop.untopD_coe]
  exact min_eq_left hkT

/-- Consequently the remaining-root-draw count vanishes eventually. -/
theorem urnRRem_eventually_zero {x : ℕ → UrnState × ℕ} {r : ℕ}
    (hfin : urnZeroTime x r ≠ ⊤) :
    ∀ T : ℕ, (urnZeroTime x r).untopD 0 ≤ T → urnRRem T x r = 0 := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hk0 : (urnZeroTime x r).untopD 0 = k := by
    rw [← hk]
    exact WithTop.untopD_coe 0 k
  have hcount : urnZeroCount x k = r := (urnZeroTime_eq_coe_iff x).mp hk.symm |>.1
  intro T hT
  unfold urnRRem
  rw [urnTau_eventually_const hfin T hT, hk0, hcount, Nat.sub_self]

/-- And the stopped colour count is eventually the colour count at the return time. -/
theorem urnStopColors_eventually_const {x : ℕ → UrnState × ℕ} {r : ℕ}
    (hfin : urnZeroTime x r ≠ ⊤) :
    ∀ T : ℕ, (urnZeroTime x r).untopD 0 ≤ T →
      urnStopColors T x r =
        (x ((urnZeroTime x r).untopD 0)).1.colors - 1 := by
  intro T hT
  unfold urnStopColors
  rw [urnTau_eventually_const hfin T hT]


set_option maxHeartbeats 1600000 in
/-- **Fatou step of 4A-2(d).** The `liminf` in `T` of the stopped Lyapunov functional is
still dominated by the initial `lyapunovPhi`. -/
theorem lintegral_liminf_urnPhi_le {m m₂ t ρ κ k1 a : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (u : UrnState) (d : ℕ) (w : ℕ → ℝ) (hw : ∀ i, u.colors ≤ i → w i = 1) (r : ℕ) :
    ∫⁻ x, liminf (fun T : ℕ => ENNReal.ofReal (urnPhi ρ κ k1 a t w T x r)) atTop
        ∂(urnTrajectoryFrom ρ hρpos ν (u, d))
      ≤ ENNReal.ofReal (lyapunovPhi ρ κ k1 a r (((u.colors - 1 : ℕ) : ℝ))
          (statA w t u (fun _ => 0)) (statB w t u (fun _ => 0))) := by
  refine le_trans (lintegral_liminf_le (f := fun T x =>
    ENNReal.ofReal (urnPhi ρ κ k1 a t w T x r)) (fun T => measurable_urnPhi ρ κ k1 a t w T r)) ?_
  refine Filter.liminf_le_of_le
    (u := fun T => ∫⁻ x, ENNReal.ofReal (urnPhi ρ κ k1 a t w T x r)
      ∂(urnTrajectoryFrom ρ hρpos ν (u, d)))
    ⟨0, Filter.Eventually.of_forall fun _ => zero_le⟩ (fun b hb => ?_)
  obtain ⟨n, hn⟩ := hb.exists
  exact le_trans hn (urnPhi_horizon_le ν hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond
    hmean_top hsecond_top hconst n r u d w hw)


/-- On the event that the `r`-th return to colour `0` happens, `urnPhi` is eventually the
limiting stopped value, whose arguments are read at the return time itself. -/
theorem urnPhi_eventually_const (ρ κ k1 a t : ℝ) (w : ℕ → ℝ) {x : ℕ → UrnState × ℕ} {r : ℕ}
    (hfin : urnZeroTime x r ≠ ⊤) :
    ∀ T : ℕ, (urnZeroTime x r).untopD 0 ≤ T →
      urnPhi ρ κ k1 a t w T x r
        = lyapunovPhi ρ κ k1 a 0
            (((x ((urnZeroTime x r).untopD 0)).1.colors - 1 : ℕ) : ℝ)
            (statA w t (x ((urnZeroTime x r).untopD 0)).1
              (urnColorCount x ((urnZeroTime x r).untopD 0)))
            (statB w t (x ((urnZeroTime x r).untopD 0)).1
              (urnColorCount x ((urnZeroTime x r).untopD 0))) := by
  intro T hT
  have htau := urnTau_eventually_const hfin T hT
  have hrrem := urnRRem_eventually_zero hfin T hT
  have hcol := urnStopColors_eventually_const hfin T hT
  unfold urnPhi urnStopA urnStopB
  rw [hrrem, hcol, htau]

/-- The `liminf` in the horizon equals the limiting stopped value. -/
theorem liminf_urnPhi_eq (ρ κ k1 a t : ℝ) (w : ℕ → ℝ) {x : ℕ → UrnState × ℕ} {r : ℕ}
    (hfin : urnZeroTime x r ≠ ⊤) :
    liminf (fun T : ℕ => ENNReal.ofReal (urnPhi ρ κ k1 a t w T x r)) atTop
      = ENNReal.ofReal (lyapunovPhi ρ κ k1 a 0
          (((x ((urnZeroTime x r).untopD 0)).1.colors - 1 : ℕ) : ℝ)
          (statA w t (x ((urnZeroTime x r).untopD 0)).1
            (urnColorCount x ((urnZeroTime x r).untopD 0)))
          (statB w t (x ((urnZeroTime x r).untopD 0)).1
            (urnColorCount x ((urnZeroTime x r).untopD 0)))) := by
  refine Filter.Tendsto.liminf_eq ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop ((urnZeroTime x r).untopD 0)] with T hT
  rw [urnPhi_eventually_const ρ κ k1 a t w hfin T hT]


/-- The stopped `statA` at the return time is the paper's `A_w = ∑ w_i t^{Y_r^i}`. -/
theorem statA_untopD_eq_urnWeightedA (w : ℕ → ℝ) (t : ℝ) (x : ℕ → UrnState × ℕ) (r : ℕ) :
    statA w t (x ((urnZeroTime x r).untopD 0)).1 (urnColorCount x ((urnZeroTime x r).untopD 0))
      = urnWeightedA w t x r := rfl

/-- The stopped `statB` at the return time is the paper's `B_w = ∑ w_i^2 t^{2 Y_r^i}`. -/
theorem statB_untopD_eq_urnWeightedB (w : ℕ → ℝ) (t : ℝ) (x : ℕ → UrnState × ℕ) (r : ℕ) :
    statB w t (x ((urnZeroTime x r).untopD 0)).1 (urnColorCount x ((urnZeroTime x r).untopD 0))
      = urnWeightedB w t x r := rfl

/-- The paper's weighted first moment is controlled by the limiting Lyapunov bracket. -/
theorem urnWeightedA_sq_le {ρ κ k1 a t : ℝ} (w : ℕ → ℝ)
    (hk1 : 0 ≤ k1) (ha : 0 ≤ a)
    (x : ℕ → UrnState × ℕ) (r : ℕ) :
    (urnWeightedA w t x r) ^ 2
      ≤ 2 * max 1 (κ ^ 2) * lyapunovPhi ρ κ k1 a 0 (urnColorsAtZeroTime x r)
          (urnWeightedA w t x r) (urnWeightedB w t x r) := by
  have hc : (0 : ℝ) ≤ (urnColorsAtZeroTime x r : ℕ) := by positivity
  have hB : (0 : ℝ) ≤ urnWeightedB w t x r := by
    unfold urnWeightedB
    refine Finset.sum_nonneg fun i _ => ?_
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg t) _)
  have := weightedA_sq_le (κ := κ) (k1 := k1) (a := a) (c := (urnColorsAtZeroTime x r : ℕ))
    (A := urnWeightedA w t x r) (B := urnWeightedB w t x r) hk1 hc ha hB
  simpa [lyapunovPhi] using this


/-- From the initial urn (a single root colour) with weight `1`, the Lyapunov functional
collapses to `a^2 ρ^r`, so `C₂ = 2 max(1, κ²) a²`. -/
theorem lyapunovPhi_initialUrn (ρ κ k1 a t : ℝ) (r : ℕ) :
    lyapunovPhi ρ κ k1 a r (((initialUrn.colors - 1 : ℕ)) : ℝ)
        (statA (fun _ => 1) t initialUrn (fun _ => 0))
        (statB (fun _ => 1) t initialUrn (fun _ => 0)) = a ^ 2 * ρ ^ r := by
  have hc : ((initialUrn.colors - 1 : ℕ) : ℝ) = 0 := by
    simp [initialUrn]
  have hA : statA (fun _ => 1) t initialUrn (fun _ => 0) = 0 := by
    unfold statA
    simp [initialUrn]
  have hB : statB (fun _ => 1) t initialUrn (fun _ => 0) = 0 := by
    unfold statB
    simp [initialUrn]
  unfold lyapunovPhi
  rw [hc, hA, hB]
  ring


set_option maxHeartbeats 2000000 in
/-- **4A-2(d): the stopping-time second moment bound.** The weighted first moment squared
at the `r`-th return to the root has expectation at most
`2 max(1, κ²) · lyapunovPhi r c A B`. -/
theorem lintegral_urnWeightedA_sq_le {m m₂ t ρ κ k1 a : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (u : UrnState) (d : ℕ) (w : ℕ → ℝ) (hw : ∀ i, u.colors ≤ i → w i = 1)
    (r : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((urnWeightedA w t x r) ^ 2) ∂(urnTrajectoryFrom ρ hρpos ν (u, d))
      ≤ ENNReal.ofReal (2 * max 1 (κ ^ 2) * lyapunovPhi ρ κ k1 a r (((u.colors - 1 : ℕ) : ℝ))
          (statA w t u (fun _ => 0)) (statB w t u (fun _ => 0))) := by
  have hk1n : 0 ≤ k1 := by
    rw [hk1]
    have h : 0 < ρ - t ^ 2 := by linarith
    positivity
  have hsummable : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal :=
    (summable_pmf_mul_natCast ν hmean_top).congr fun j => mul_comm _ _
  have hlt : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ := by
    have h : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) = m := by
      rw [tsum_congr fun j => mul_comm ((j : ℕ) : ℝ) (ν j).toReal]
      exact tsum_pmf_mul_natCast_eq ν hmean
    rw [h, hρ]
    linarith
  have hae := urnTrajectoryFrom_ae_zeroTime_ne_top hρpos hsummable hlt r u d
  have hc2 : (0 : ℝ) ≤ 2 * max 1 (κ ^ 2) := by
    nlinarith [le_max_left (1 : ℝ) (κ ^ 2), le_max_right (1 : ℝ) (κ ^ 2)]
  -- (A) pointwise bound by the limiting bracket
  have hA : ∫⁻ x, ENNReal.ofReal ((urnWeightedA w t x r) ^ 2)
        ∂(urnTrajectoryFrom ρ hρpos ν (u, d))
      ≤ ∫⁻ x, ENNReal.ofReal (2 * max 1 (κ ^ 2) * lyapunovPhi ρ κ k1 a 0
          (urnColorsAtZeroTime x r) (urnWeightedA w t x r) (urnWeightedB w t x r))
          ∂(urnTrajectoryFrom ρ hρpos ν (u, d)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with x _
    exact ENNReal.ofReal_le_ofReal (urnWeightedA_sq_le w hk1n ha x r)
  -- (B) pull the constant out
  have hB : ∫⁻ x, ENNReal.ofReal (2 * max 1 (κ ^ 2) * lyapunovPhi ρ κ k1 a 0
          (urnColorsAtZeroTime x r) (urnWeightedA w t x r) (urnWeightedB w t x r))
          ∂(urnTrajectoryFrom ρ hρpos ν (u, d))
      = ENNReal.ofReal (2 * max 1 (κ ^ 2)) *
        ∫⁻ x, ENNReal.ofReal (lyapunovPhi ρ κ k1 a 0 (urnColorsAtZeroTime x r)
          (urnWeightedA w t x r) (urnWeightedB w t x r))
          ∂(urnTrajectoryFrom ρ hρpos ν (u, d)) := by
    rw [← lintegral_const_mul' (ENNReal.ofReal (2 * max 1 (κ ^ 2))) _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul hc2]
  -- (C) the remaining integral is the initial lyapunovPhi
  have hC : ∫⁻ x, ENNReal.ofReal (lyapunovPhi ρ κ k1 a 0 (urnColorsAtZeroTime x r)
        (urnWeightedA w t x r) (urnWeightedB w t x r))
        ∂(urnTrajectoryFrom ρ hρpos ν (u, d))
      ≤ ENNReal.ofReal (lyapunovPhi ρ κ k1 a r (((u.colors - 1 : ℕ) : ℝ))
          (statA w t u (fun _ => 0)) (statB w t u (fun _ => 0))) := by
    have heq : ∫⁻ x, ENNReal.ofReal (lyapunovPhi ρ κ k1 a 0 (urnColorsAtZeroTime x r)
          (urnWeightedA w t x r) (urnWeightedB w t x r))
          ∂(urnTrajectoryFrom ρ hρpos ν (u, d))
        = ∫⁻ x, liminf (fun T : ℕ => ENNReal.ofReal (urnPhi ρ κ k1 a t w T x r)) atTop
          ∂(urnTrajectoryFrom ρ hρpos ν (u, d)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [liminf_urnPhi_eq ρ κ k1 a t w hx, statA_untopD_eq_urnWeightedA,
        statB_untopD_eq_urnWeightedB]
      rfl
    rw [heq]
    exact lintegral_liminf_urnPhi_le ν hm hρ hρpos ht1 ht ht2 hκ hk1
      hmean hsecond hmean_top hsecond_top hconst u d w hw r
  refine hA.trans ?_
  rw [hB]
  calc ENNReal.ofReal (2 * max 1 (κ ^ 2)) *
        ∫⁻ x, ENNReal.ofReal (lyapunovPhi ρ κ k1 a 0 (urnColorsAtZeroTime x r)
          (urnWeightedA w t x r) (urnWeightedB w t x r))
          ∂(urnTrajectoryFrom ρ hρpos ν (u, d))
      ≤ ENNReal.ofReal (2 * max 1 (κ ^ 2)) *
        ENNReal.ofReal (lyapunovPhi ρ κ k1 a r (((u.colors - 1 : ℕ) : ℝ))
          (statA w t u (fun _ => 0)) (statB w t u (fun _ => 0))) := by gcongr
    _ = ENNReal.ofReal (2 * max 1 (κ ^ 2) * lyapunovPhi ρ κ k1 a r
          (((u.colors - 1 : ℕ) : ℝ)) (statA w t u (fun _ => 0)) (statB w t u (fun _ => 0))) := by
        rw [ENNReal.ofReal_mul hc2]


/-- The type-truncated expectation matrix: types `> K` are killed. -/
@[expose] noncomputable def urnMatrixTrunc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (i k : ℕ) : ℝ≥0∞ :=
  if i ≤ K ∧ k ≤ K then urnMatrixEntry ρ hρ ν i k else 0

/-- Iterated `d`-step expectation matrix of the type-truncated process. -/
@[expose] noncomputable def urnMatrixPowTrunc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ) :
    ℕ → ℕ → ℕ → ℝ≥0∞
  | 0, i, k => if i = k then 1 else 0
  | n + 1, i, k =>
      ∑' j : ℕ, urnMatrixPowTrunc ρ hρ ν K n i j * urnMatrixTrunc ρ hρ ν K j k

@[simp] theorem urnMatrixPowTrunc_zero (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K i k : ℕ) :
    urnMatrixPowTrunc ρ hρ ν K 0 i k = if i = k then 1 else 0 := rfl

@[simp] theorem urnMatrixPowTrunc_succ (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K n i k : ℕ) :
    urnMatrixPowTrunc ρ hρ ν K (n + 1) i k =
      ∑' j : ℕ, urnMatrixPowTrunc ρ hρ ν K n i j * urnMatrixTrunc ρ hρ ν K j k := rfl

theorem urnMatrixTrunc_le_urnMatrixEntry (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K i k : ℕ) :
    urnMatrixTrunc ρ hρ ν K i k ≤ urnMatrixEntry ρ hρ ν i k := by
  unfold urnMatrixTrunc
  split_ifs
  · exact le_refl _
  · exact zero_le

/-- Truncating types only removes mass: the truncated `d`-step expectation matrix is
dominated by the full one. -/
theorem urnMatrixPowTrunc_le_urnMatrixPow (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ) :
    ∀ (d i k : ℕ), urnMatrixPowTrunc ρ hρ ν K d i k ≤ urnMatrixPow ρ hρ ν d i k := by
  intro d
  induction d with
  | zero =>
    intro i k
    rw [urnMatrixPowTrunc_zero, urnMatrixPow_zero]
  | succ n ih =>
    intro i k
    rw [urnMatrixPowTrunc_succ, urnMatrixPow_succ]
    refine tsum_le_tsum fun j => ?_
    exact mul_le_mul' (ih i j) (urnMatrixTrunc_le_urnMatrixEntry ρ hρ ν K j k)


/-- The truncated reference measure `π_K` on types `0, …, K`, proportional to the left
eigenvector `ρ^{-i}` of the urn expectation matrix. -/
@[expose] noncomputable def piK (ρ : ℝ) (K : ℕ) : ℕ → ℝ :=
  fun i => if i ≤ K then (ρ⁻¹ : ℝ) ^ i / (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j) else 0

theorem piK_of_le {ρ : ℝ} {K i : ℕ} (hi : i ≤ K) :
    piK ρ K i = (ρ⁻¹ : ℝ) ^ i / (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j) := by
  unfold piK
  rw [ite_eq_left hi]

theorem piK_of_gt {ρ : ℝ} {K i : ℕ} (hi : K < i) : piK ρ K i = 0 := by
  unfold piK
  rw [ite_eq_right (by omega)]

theorem piK_nonneg {ρ : ℝ} (hρ : 0 < ρ) (K i : ℕ) : 0 ≤ piK ρ K i := by
  unfold piK
  split_ifs with hi
  · refine div_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) _) ?_
    exact Finset.sum_nonneg fun j _ => pow_nonneg (inv_nonneg.mpr hρ.le) _
  · exact le_refl 0

theorem piK_denom_pos {ρ : ℝ} (hρ : 0 < ρ) (K : ℕ) :
    0 < ∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j := by
  refine Finset.sum_pos' (fun j _ => pow_nonneg (inv_nonneg.mpr hρ.le) _) ⟨0, ?_, ?_⟩
  · exact Finset.mem_range.mpr (by omega)
  · simp

/-- `π_K` is a probability measure on `{0, …, K}`. -/
theorem piK_sum {ρ : ℝ} (hρ : 0 < ρ) (K : ℕ) :
    ∑ i ∈ Finset.range (K + 1), piK ρ K i = 1 := by
  have hden : (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j) ≠ 0 :=
    (piK_denom_pos hρ K).ne'
  have h : ∀ i ∈ Finset.range (K + 1), piK ρ K i =
      (ρ⁻¹ : ℝ) ^ i / (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j) := by
    intro i hi
    exact piK_of_le (by have := Finset.mem_range.mp hi; omega)
  rw [Finset.sum_congr rfl h, ← Finset.sum_div]
  exact div_self hden

theorem piK_summable (ρ : ℝ) (K : ℕ) : Summable (piK ρ K) := by
  refine summable_of_ne_finset_zero (s := Finset.range (K + 1)) ?_
  intro i hi
  exact piK_of_gt (by simpa [Finset.mem_range] using hi)

theorem piK_tsum {ρ : ℝ} (hρ : 0 < ρ) (K : ℕ) : (∑' i : ℕ, piK ρ K i) = 1 := by
  rw [tsum_eq_sum (s := Finset.range (K + 1))
    (fun i hi => piK_of_gt (by simpa [Finset.mem_range] using hi))]
  exact piK_sum hρ K


/-- At criticality the left eigenvector `ρ^{-i}` has eigenvalue `1`:
`∑_i ρ^{-i} M_{i,k} = ρ^{-k}`. -/
theorem urnMatrix_left_eigenvector_critical {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) (k : ℕ) :
    (∑' i : ℕ, ρ⁻¹ ^ i * (urnMatrixEntry ρ hρ ν i k).toReal) = ρ⁻¹ ^ k := by
  set m := ∑' j : ℕ, (j : ℝ) * (ν j).toReal with hm_def
  have hmpos : 0 < m := hm_pos
  have hρν : m + 1 < ρ := by rw [hcrit]; linarith
  have h := urnMatrix_left_eigenvector hρ hν_summ hρν k
  have hcoef : m / (ρ - m - 1) = 1 := by
    rw [hcrit]
    have hsub : (1 + 2 * m) - m - 1 = m := by ring
    rw [hsub]
    exact div_self hmpos.ne'
  rw [hcoef, one_mul] at h
  exact h


/-- One step of the urn matrix power is the matrix itself. -/
theorem urnMatrixPow_one (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i k : ℕ) :
    urnMatrixPow ρ hρ ν 1 i k = urnMatrixEntry ρ hρ ν i k := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, urnMatrixPow_succ]
  simp only [urnMatrixPow_zero]
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    rw [ite_eq_right (Ne.symm hj), zero_mul]

/-- The `d = 1` case of the iterated left-eigenvector identity. -/
theorem tsum_urnMatrixPow_one {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) (k : ℕ) :
    (∑' i : ℕ, ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν 1 i k).toReal) = ρ⁻¹ ^ k := by
  simp_rw [urnMatrixPow_one]
  exact urnMatrix_left_eigenvector_critical hρ hν_summ hm_pos hcrit k


/-- A single entry of the `d`-step matrix is bounded by the whole row sum. -/
theorem urnMatrixPow_le_rowTsum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i k : ℕ) :
    urnMatrixPow ρ hρ ν d i k ≤ ∑' k' : ℕ, urnMatrixPow ρ hρ ν d i k' :=
  le_tsum (fun k' => urnMatrixPow ρ hρ ν d i k') k

/-- Consequently each entry is bounded by the geometric row bound of 4A-1. -/
theorem urnMatrixPow_toReal_le_of_rowBound {ρ t C : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤ ENNReal.ofReal (C * t ^ i))
    (ht : 0 ≤ t) (hC0 : 0 ≤ C) (d i k : ℕ) :
    (urnMatrixPow ρ hρ ν d i k).toReal ≤ C * t ^ i := by
  have h1 : urnMatrixPow ρ hρ ν d i k ≤ ENNReal.ofReal (C * t ^ i) :=
    (urnMatrixPow_le_rowTsum ρ hρ ν d i k).trans (hC d i)
  have h2 : (ENNReal.ofReal (C * t ^ i)).toReal = C * t ^ i :=
    ENNReal.toReal_ofReal (mul_nonneg hC0 (pow_nonneg ht i))
  calc (urnMatrixPow ρ hρ ν d i k).toReal
      ≤ (ENNReal.ofReal (C * t ^ i)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = C * t ^ i := h2


/-- The real-valued matrix entry is the negative-binomial mixture of the paper. -/
theorem urnMatrixEntry_toReal {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (i k : ℕ) :
    (urnMatrixEntry ρ hρ ν i k).toReal =
      ∑ ℓ ∈ Finset.Icc 1 i, (urnYLaw ρ hρ i ℓ k).toReal *
        urnDeltaNMean ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) ℓ := by
  rw [urnMatrixEntry_eq_tsum hρ hν_summ hρν i k, ENNReal.toReal_ofReal]
  refine Finset.sum_nonneg fun ℓ _ => mul_nonneg ENNReal.toReal_nonneg ?_
  unfold urnDeltaNMean
  positivity


/-- `d = 0` case of the iterated left-eigenvector identity, in `ℝ≥0∞` form: the
`ρ^{-i}`-weighted mass of the identity matrix is `ρ^{-k}`. -/
theorem tsum_ofReal_mul_urnMatrixPow_zero (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (k : ℕ) :
    (∑' i : ℕ, ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixPow ρ hρ ν 0 i k)
      = ENNReal.ofReal (ρ⁻¹ ^ k) := by
  simp only [urnMatrixPow_zero]
  rw [tsum_eq_single k]
  · simp
  · intro j hj
    rw [ite_eq_right hj, mul_zero]


/-- `d = 1` case of the iterated left-eigenvector identity, in `ℝ≥0∞` form:
`∑_i ofReal(ρ^{-i}) · M_{i,k} = ofReal(ρ^{-k})`.

Finiteness of the sum is obtained for free: its `toReal` is `ρ^{-k} > 0`, so the sum
cannot be `⊤`. -/
theorem tsum_ofReal_mul_urnMatrixEntry_eq {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) (k : ℕ) :
    (∑' i : ℕ, ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i k)
      = ENNReal.ofReal (ρ⁻¹ ^ k) := by
  have hterm_ne : ∀ i, ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i k ≠ ⊤ :=
    fun i => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (urnMatrixEntry_ne_top hρ hν_summ hρν i k)
  have h1 : (∑' i : ℕ, ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i k).toReal
      = ∑' i : ℕ, ρ⁻¹ ^ i * (urnMatrixEntry ρ hρ ν i k).toReal := by
    rw [ENNReal.tsum_toReal_eq hterm_ne]
    refine tsum_congr fun i => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by positivity) _)]
  have h2 : (∑' i : ℕ, ρ⁻¹ ^ i * (urnMatrixEntry ρ hρ ν i k).toReal) = ρ⁻¹ ^ k :=
    urnMatrix_left_eigenvector_critical hρ hν_summ hm_pos hcrit k
  have hfin : (∑' i : ℕ, ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i k) ≠ ⊤ := by
    intro htop
    have hpos : (0 : ℝ) < ρ⁻¹ ^ k := pow_pos (by positivity) k
    rw [htop] at h1
    simp only [ENNReal.toReal_top] at h1
    rw [← h1] at h2
    rw [h2] at hpos
    exact lt_irrefl _ hpos
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  rw [h1, h2]


/-- **Iterated left-eigenvector identity.** At criticality, the `ρ^{-i}`-weighted mass of
the `d`-step expectation matrix is `ρ^{-k}`, for every `d`. -/
theorem tsum_ofReal_mul_urnMatrixPow_eq {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∀ (d k : ℕ), (∑' i : ℕ, ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixPow ρ hρ ν d i k)
      = ENNReal.ofReal (ρ⁻¹ ^ k) := by
  intro d
  induction d with
  | zero =>
    intro k
    exact tsum_ofReal_mul_urnMatrixPow_zero ρ hρ ν k
  | succ n ih =>
    intro k
    simp_rw [urnMatrixPow_succ]
    simp_rw [← ENNReal.tsum_mul_left]
    simp_rw [← mul_assoc]
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_right]
    simp_rw [ih]
    exact tsum_ofReal_mul_urnMatrixEntry_eq hρ hν_summ hρν hm_pos hcrit k


/-- The colour-truncated row sum is bounded by the 4A-1 geometric row estimate: for each
starting type `i` the mass on the first `K+1` types is at most `C t^i`. -/
theorem sum_range_toReal_le_rowBound {ρ t C : ℝ} {ν : PMF ℕ} {hρ : 0 < ρ}
    (ht0 : 0 ≤ t) (hC0 : 0 ≤ C)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤ ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤)
    (d i K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (urnMatrixPow ρ hρ ν d i k).toReal) ≤ C * t ^ i := by
  have h1 : (∑ k ∈ Finset.range (K + 1), urnMatrixPow ρ hρ ν d i k)
      ≤ ENNReal.ofReal (C * t ^ i) :=
    (sum_le_tsum _).trans (hC d i)
  have h2 : (∑ k ∈ Finset.range (K + 1), urnMatrixPow ρ hρ ν d i k).toReal
      = ∑ k ∈ Finset.range (K + 1), (urnMatrixPow ρ hρ ν d i k).toReal :=
    ENNReal.toReal_sum (fun k _ => hfin d i k)
  have h3 : (ENNReal.ofReal (C * t ^ i)).toReal = C * t ^ i :=
    ENNReal.toReal_ofReal (mul_nonneg hC0 (pow_nonneg ht0 i))
  rw [← h2]
  calc (∑ k ∈ Finset.range (K + 1), urnMatrixPow ρ hρ ν d i k).toReal
      ≤ (ENNReal.ofReal (C * t ^ i)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = C * t ^ i := h3


/-- Geometric tail: `∑_{j} r^{j+K+1} = r^{K+1}/(1-r)` for `0 ≤ r < 1`. -/
theorem tsum_pow_shift_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑' j : ℕ, r ^ (j + K + 1)) = r ^ (K + 1) / (1 - r) := by
  have hsum : (∑' j : ℕ, r ^ j) = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
  have hmul : (∑' j : ℕ, r ^ (j + K + 1)) = r ^ (K + 1) * (∑' j : ℕ, r ^ j) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [show j + K + 1 = (K + 1) + j by omega, pow_add]
  rw [hmul, hsum, div_eq_mul_inv]

/-- The same tail, bounded by its first term over `1 - r`. -/
theorem tsum_pow_shift_geometric_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑' j : ℕ, r ^ (j + K + 1)) = r ^ (K + 1) * (1 - r)⁻¹ :=
  tsum_pow_shift_geometric hr0 hr1 K


/-- Tail of the `ρ^{-i}`-weighted mass of a single matrix entry beyond type `K`. -/
theorem entry_tail_le {ρ t C : ℝ} {ν : PMF ℕ} {hρ : 0 < ρ}
    (ht0 : 0 ≤ t) (hC0 : 0 ≤ C) (htρ : t < ρ)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤ ENNReal.ofReal (C * t ^ i))
    (d k K : ℕ) :
    (∑' i : ℕ, ρ⁻¹ ^ (i + K + 1) * (urnMatrixPow ρ hρ ν d (i + K + 1) k).toReal)
      ≤ C * ((t / ρ) ^ (K + 1) / (1 - t / ρ)) := by
  have hρinv : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  have hr0 : 0 ≤ t / ρ := div_nonneg ht0 hρ.le
  have hr1 : t / ρ < 1 := by rw [div_lt_one hρ]; exact htρ
  have halg : ∀ n : ℕ, ρ⁻¹ ^ n * (C * t ^ n) = C * (t / ρ) ^ n := by
    intro n
    simp only [div_eq_mul_inv, mul_pow]
    ring
  have hb : ∀ i : ℕ, ρ⁻¹ ^ (i + K + 1) *
      (urnMatrixPow ρ hρ ν d (i + K + 1) k).toReal ≤ C * (t / ρ) ^ (i + K + 1) := by
    intro i
    have h1 := urnMatrixPow_toReal_le_of_rowBound hρ ν hC ht0 hC0 d (i + K + 1) k
    calc ρ⁻¹ ^ (i + K + 1) * (urnMatrixPow ρ hρ ν d (i + K + 1) k).toReal
        ≤ ρ⁻¹ ^ (i + K + 1) * (C * t ^ (i + K + 1)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hρinv _)
      _ = C * (t / ρ) ^ (i + K + 1) := halg _
  have hsumR : Summable fun i : ℕ => C * (t / ρ) ^ (i + K + 1) := by
    have hgeo : Summable fun i : ℕ => (t / ρ) ^ i := summable_geometric_of_lt_one hr0 hr1
    have h2 : Summable fun i : ℕ => C * ((t / ρ) ^ (K + 1) * (t / ρ) ^ i) :=
      (hgeo.mul_left ((t / ρ) ^ (K + 1))).mul_left C
    refine h2.congr fun i => ?_
    rw [show i + K + 1 = (K + 1) + i by omega, pow_add]
    ring
  have hnonneg : ∀ i : ℕ, 0 ≤ ρ⁻¹ ^ (i + K + 1) *
      (urnMatrixPow ρ hρ ν d (i + K + 1) k).toReal :=
    fun i => mul_nonneg (pow_nonneg hρinv _) ENNReal.toReal_nonneg
  have hsumL : Summable fun i : ℕ => ρ⁻¹ ^ (i + K + 1) *
      (urnMatrixPow ρ hρ ν d (i + K + 1) k).toReal :=
    Summable.of_nonneg_of_le hnonneg hb hsumR
  refine (hsumL.tsum_le_tsum hb hsumR).trans (le_of_eq ?_)
  rw [tsum_mul_left, tsum_pow_shift_geometric hr0 hr1 K]


/-- Real-valued form of the `d`-step left-eigenvector identity. -/
theorem tsum_rho_pow_mul_toReal_eq {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤) (d k : ℕ) :
    (∑' i : ℕ, ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal) = ρ⁻¹ ^ k := by
  have hpos : (0 : ℝ) ≤ ρ⁻¹ := le_of_lt (inv_pos.mpr hρ)
  have hterm_ne : ∀ i : ℕ,
      ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixPow ρ hρ ν d i k ≠ ⊤ :=
    fun i => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin d i k)
  have h1 : (∑' i : ℕ, ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixPow ρ hρ ν d i k).toReal
      = ∑' i : ℕ, ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal := by
    rw [ENNReal.tsum_toReal_eq hterm_ne]
    refine tsum_congr fun i => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hpos i)]
  have h2 := tsum_ofReal_mul_urnMatrixPow_eq hρ hν_summ hρν hm_pos hcrit d k
  rw [h2, ENNReal.toReal_ofReal (pow_nonneg hpos k)] at h1
  exact h1.symm


/-- Splitting the weighted mass at type `K`: the finite prefix is `ρ^{-k}` minus the
`i > K` tail. -/
theorem sum_range_eq_rho_sub_tail {ρ t C : ℝ} {ν : PMF ℕ} {hρ : 0 < ρ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (ht0 : 0 ≤ t) (hC0 : 0 ≤ C) (htρ : t < ρ)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤ ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤)
    (d k K : ℕ) :
    (∑ i ∈ Finset.range (K + 1), ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal)
      = ρ⁻¹ ^ k - (∑' j : ℕ,
          ρ⁻¹ ^ (j + (K + 1)) * (urnMatrixPow ρ hρ ν d (j + (K + 1)) k).toReal) := by
  have hρinv : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  have hr0 : 0 ≤ t / ρ := div_nonneg ht0 hρ.le
  have hr1 : t / ρ < 1 := by rw [div_lt_one hρ]; exact htρ
  have hb : ∀ i : ℕ, ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal ≤ C * (t / ρ) ^ i := by
    intro i
    have h1 := urnMatrixPow_toReal_le_of_rowBound hρ ν hC ht0 hC0 d i k
    calc ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal
        ≤ ρ⁻¹ ^ i * (C * t ^ i) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hρinv _)
      _ = C * (t / ρ) ^ i := by
          simp only [div_eq_mul_inv, mul_pow]
          ring
  have hgeo : Summable fun i : ℕ => C * (t / ρ) ^ i :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hnonneg : ∀ i : ℕ, 0 ≤ ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal :=
    fun i => mul_nonneg (pow_nonneg hρinv _) ENNReal.toReal_nonneg
  have hs : Summable fun i : ℕ => ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal :=
    Summable.of_nonneg_of_le hnonneg hb hgeo
  have hsplit := hs.sum_add_tsum_nat_add (K + 1)
  rw [tsum_rho_pow_mul_toReal_eq hρ hν_summ hρν hm_pos hcrit hfin d k] at hsplit
  linarith


/-- Summed lower bound: the total `ρ^{-i}`-weighted mass of the truncated `d`-step matrix is
at least the normaliser `Z_K` minus `(K+1)` copies of the tail bound. -/
theorem sum_sum_lower {ρ t C : ℝ} {ν : PMF ℕ} {hρ : 0 < ρ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (ht0 : 0 ≤ t) (hC0 : 0 ≤ C) (htρ : t < ρ)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤ ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤)
    (d K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), ρ⁻¹ ^ k) -
        ((K + 1 : ℕ) : ℝ) * (C * ((t / ρ) ^ (K + 1) / (1 - t / ρ)))
      ≤ ∑ k ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (K + 1),
          ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal := by
  have h1 : ∀ k ∈ Finset.range (K + 1),
      ρ⁻¹ ^ k - C * ((t / ρ) ^ (K + 1) / (1 - t / ρ))
        ≤ ∑ i ∈ Finset.range (K + 1), ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal := by
    intro k _
    rw [sum_range_eq_rho_sub_tail hν_summ hρν hm_pos hcrit ht0 hC0 htρ hC hfin d k K]
    have htail := entry_tail_le (ρ := ρ) (t := t) (C := C) (ν := ν) (hρ := hρ)
      ht0 hC0 htρ hC d k K
    simp only [Nat.add_assoc] at htail ⊢
    linarith
  have h2 : (∑ k ∈ Finset.range (K + 1), ρ⁻¹ ^ k) -
      ((K + 1 : ℕ) : ℝ) * (C * ((t / ρ) ^ (K + 1) / (1 - t / ρ)))
      = ∑ k ∈ Finset.range (K + 1),
          (ρ⁻¹ ^ k - C * ((t / ρ) ^ (K + 1) / (1 - t / ρ))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    push_cast
    ring
  rw [h2]
  exact Finset.sum_le_sum h1


/-- The `π_K`-first moment of the truncated process, in normalised sum form. -/
@[expose] noncomputable def piKFirstMoment (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d K : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ k)⁻¹ *
    ∑ k ∈ Finset.range (K + 1),
      ∑ i ∈ Finset.range (K + 1), ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal

/-- Lower bound on the `π_K`-first moment by `1` minus the normalised truncation error. -/
theorem piKFirstMoment_lower {ρ t C : ℝ} {ν : PMF ℕ} {hρ : 0 < ρ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (ht0 : 0 ≤ t) (hC0 : 0 ≤ C) (htρ : t < ρ)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤ ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤)
    (d K : ℕ) :
    1 - ((K + 1 : ℕ) : ℝ) * (C * ((t / ρ) ^ (K + 1) / (1 - t / ρ))) /
        (∑ k ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ k)
      ≤ piKFirstMoment ρ hρ ν d K := by
  set Z : ℝ := ∑ k ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ k with hZdef
  have hZpos : 0 < Z := by rw [hZdef]; exact piK_denom_pos hρ K
  have hmain := sum_sum_lower (ρ := ρ) (t := t) (C := C) hν_summ hρν hm_pos hcrit
    ht0 hC0 htρ hC hfin d K
  rw [← hZdef] at hmain
  unfold piKFirstMoment
  rw [← hZdef]
  rw [show Z⁻¹ * ∑ k ∈ Finset.range (K + 1),
      ∑ i ∈ Finset.range (K + 1), ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal
      = (∑ k ∈ Finset.range (K + 1),
      ∑ i ∈ Finset.range (K + 1), ρ⁻¹ ^ i * (urnMatrixPow ρ hρ ν d i k).toReal) / Z from by
    rw [div_eq_mul_inv, mul_comm]]
  rw [le_div_iff₀ hZpos]
  have halg : (1 - ((K + 1 : ℕ) : ℝ) * (C * ((t / ρ) ^ (K + 1) / (1 - t / ρ))) / Z) * Z
      = Z - ((K + 1 : ℕ) : ℝ) * (C * ((t / ρ) ^ (K + 1) / (1 - t / ρ))) := by
    field_simp
  rw [halg]
  linarith [hmain]


/-- The normaliser `Z_K = ∑_{k≤K} ρ^{-k}` is at least `1` (its `k = 0` term). -/
theorem one_le_piK_denom {ρ : ℝ} (hρ : 0 < ρ) (K : ℕ) :
    1 ≤ ∑ k ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ k := by
  have hsingle := Finset.single_le_sum
    (f := fun k : ℕ => (ρ⁻¹ : ℝ) ^ k)
    (fun k _ => pow_nonneg (inv_nonneg.mpr hρ.le) k)
    (Finset.mem_range.mpr (by omega : 0 < K + 1))
  simpa using hsingle

/-- Hence the normalised error threshold is governed by `2`:
`err/Z_K ≤ err` when `1 ≤ Z_K`. -/
theorem error_div_le {ρ err : ℝ} (hρ : 0 < ρ) (K : ℕ) (herr : 0 ≤ err) :
    err / (∑ k ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ k) ≤ err := by
  have hZ := one_le_piK_denom hρ K
  have hZpos : 0 < ∑ k ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ k := lt_of_lt_of_le one_pos hZ
  rw [div_le_iff₀ hZpos]
  nlinarith


/-- `(n+1) r^{n+1} → 0` for `0 ≤ r < 1`; this is what makes the truncation error vanish
along `K = ⌈C₀ log d⌉`. -/
theorem tendsto_succ_mul_pow_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => (((n + 1 : ℕ)) : ℝ) * r ^ (n + 1)) atTop (𝓝 0) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hs : Summable fun n : ℕ => (n : ℝ) ^ 1 * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h0 : Tendsto (fun n : ℕ => (n : ℝ) * r ^ n) atTop (𝓝 0) := by
    have := hs.tendsto_atTop_zero
    simpa using this
  exact h0.comp (tendsto_add_atTop_nat 1)


/-- `log d → ∞` along the naturals. -/
theorem tendsto_log_nat_atTop : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `c · log d → ∞` for `c > 0`. -/
theorem tendsto_const_mul_log_nat_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun d : ℕ => c * Real.log d) atTop atTop :=
  Filter.Tendsto.const_mul_atTop hc tendsto_log_nat_atTop


/-- `Nat.ceil` preserves divergence to infinity. -/
theorem tendsto_nat_ceil_atTop {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    Tendsto (fun d : ℕ => ⌈x d⌉₊) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun a => ?_
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hx.eventually (eventually_ge_atTop (a : ℝ)))
  exact ⟨b, fun d hd => by
    have h1 : (a : ℝ) ≤ x d := hb d hd
    have h2 : x d ≤ ((⌈x d⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    exact_mod_cast le_trans h1 h2⟩

/-- The truncation horizon `K d = ⌈C₀ log d⌉` diverges to infinity. -/
theorem tendsto_ceil_const_mul_log_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun d : ℕ => ⌈c * Real.log d⌉₊) atTop atTop :=
  tendsto_nat_ceil_atTop (tendsto_const_mul_log_nat_atTop hc)


/-- The truncation error at horizon `K d = ⌈c log d⌉` is eventually at most `1/2`. -/
theorem eventually_truncation_error_le_half {ρ t C c : ℝ} (hρ : 0 < ρ)
    (ht0 : 0 ≤ t) (htρ : t < ρ) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop,
      ((⌈c * Real.log d⌉₊ + 1 : ℕ) : ℝ) *
        (C * ((t / ρ) ^ (⌈c * Real.log d⌉₊ + 1) / (1 - t / ρ))) ≤ 1 / 2 := by
  have hr0 : 0 ≤ t / ρ := div_nonneg ht0 hρ.le
  have hr1 : t / ρ < 1 := by rw [div_lt_one hρ]; exact htρ
  have hK := tendsto_ceil_const_mul_log_atTop hc
  have hseq : Tendsto (fun d : ℕ =>
      ((⌈c * Real.log d⌉₊ + 1 : ℕ) : ℝ) * (t / ρ) ^ (⌈c * Real.log d⌉₊ + 1))
      atTop (𝓝 0) :=
    (tendsto_succ_mul_pow_succ hr0 hr1).comp hK
  have herr : Tendsto (fun d : ℕ => C / (1 - t / ρ) *
      (((⌈c * Real.log d⌉₊ + 1 : ℕ) : ℝ) * (t / ρ) ^ (⌈c * Real.log d⌉₊ + 1)))
      atTop (𝓝 0) := by
    have := hseq.const_mul (C / (1 - t / ρ))
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  filter_upwards [herr.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with d hd
  have halg : ((⌈c * Real.log d⌉₊ + 1 : ℕ) : ℝ) *
        (C * ((t / ρ) ^ (⌈c * Real.log d⌉₊ + 1) / (1 - t / ρ)))
      = C / (1 - t / ρ) *
        (((⌈c * Real.log d⌉₊ + 1 : ℕ) : ℝ) * (t / ρ) ^ (⌈c * Real.log d⌉₊ + 1)) := by
    ring
  rw [halg]
  exact hd

/-- **4A-3, first conclusion.** At the critical bias, the `π_K`-first moment of the
type-truncated process with `K = ⌈C₀ log d⌉` is eventually at least `1/2`. -/
theorem piKFirstMoment_ge_half {ρ t C c : ℝ} {ν : PMF ℕ} {hρ : 0 < ρ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (ht0 : 0 ≤ t) (hC0 : 0 ≤ C) (htρ : t < ρ) (hc : 0 < c)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤ ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤) :
    ∀ᶠ d : ℕ in atTop, 1 / 2 ≤ piKFirstMoment ρ hρ ν d ⌈c * Real.log d⌉₊ := by
  have hr0 : 0 ≤ t / ρ := div_nonneg ht0 hρ.le
  have hr1 : t / ρ < 1 := by rw [div_lt_one hρ]; exact htρ
  have hden : 0 < 1 - t / ρ := by linarith
  filter_upwards [eventually_truncation_error_le_half (ρ := ρ) (t := t) (C := C) (c := c)
    hρ ht0 htρ hc] with d hd
  have h1 := piKFirstMoment_lower (ρ := ρ) (t := t) (C := C) hν_summ hρν hm_pos hcrit
    ht0 hC0 htρ hC hfin d (⌈c * Real.log d⌉₊)
  have herr_nonneg : 0 ≤ ((⌈c * Real.log d⌉₊ + 1 : ℕ) : ℝ) *
      (C * ((t / ρ) ^ (⌈c * Real.log d⌉₊ + 1) / (1 - t / ρ))) := by
    refine mul_nonneg (by positivity) (mul_nonneg hC0 ?_)
    exact div_nonneg (pow_nonneg hr0 _) hden.le
  have h2 := error_div_le (ρ := ρ) (err := ((⌈c * Real.log d⌉₊ + 1 : ℕ) : ℝ) *
    (C * ((t / ρ) ^ (⌈c * Real.log d⌉₊ + 1) / (1 - t / ρ)))) hρ (⌈c * Real.log d⌉₊) herr_nonneg
  linarith


/-- Cauchy-Schwarz reduction for the truncated second moment: the square of the weighted
count over `K+1` types is at most `(K+1)` times the sum of squares. -/
theorem sum_sq_le_card_mul_sum_sq {K : ℕ} (a : ℕ → ℝ) :
    (∑ i ∈ Finset.range (K + 1), a i) ^ 2
      ≤ ((K + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (K + 1), (a i) ^ 2 := by
  have h : (∑ i ∈ Finset.range (K + 1), a i) ^ 2
      ≤ ((Finset.range (K + 1)).card : ℝ) * ∑ i ∈ Finset.range (K + 1), (a i) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  simpa [Finset.card_range] using h

/-- **Paley-Zygmund inequality.** For a nonnegative real random variable with finite second
moment, `P(X > 0) * E[X²] ≥ (E[X])²`. -/
theorem sq_integral_le_meas_mul_sq_integral {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hXm : Measurable X) (hX : ∀ ω, 0 ≤ X ω)
    (hX2 : Integrable (fun ω => X ω ^ 2) μ) :
    (∫ ω, X ω ∂μ) ^ 2 ≤ μ.real {ω | 0 < X ω} * ∫ ω, X ω ^ 2 ∂μ := by
  classical
  set s : Set Ω := {ω | 0 < X ω} with hs
  have hsmeas : MeasurableSet s := by
    have hEq : X ⁻¹' Set.Ioi (0 : ℝ) = s := rfl
    rw [← hEq]
    exact hXm measurableSet_Ioi
  have hoff : ∀ ω ∈ sᶜ, X ω = 0 := by
    intro ω hω
    simp only [hs, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
    exact le_antisymm hω (hX ω)
  have hlinteg : MemLp X (ENNReal.ofReal 2) (μ.restrict s) := by
    simpa using (memLp_two_iff_integrable_sq hXm.aestronglyMeasurable.restrict).mpr hX2.restrict
  have hconst : MemLp (fun _ => (1 : ℝ)) (ENNReal.ofReal 2) (μ.restrict s) := by
    simpa using memLp_const (1 : ℝ)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict s)
    Real.HolderConjugate.two_two (f := X) (g := fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall hX) (Filter.Eventually.of_forall fun _ => zero_le_one)
    hlinteg hconst
  have hleft : ∫ ω in s, X ω * 1 ∂μ = ∫ ω in s, X ω ∂μ :=
    setIntegral_congr_fun hsmeas fun ω _ => by ring
  have hsq : ∫ ω in s, X ω ^ (2 : ℝ) ∂μ = ∫ ω in s, X ω ^ 2 ∂μ := by
    refine setIntegral_congr_fun hsmeas fun ω _ => ?_
    rw [Real.rpow_two]
  have hone : ∫ ω in s, (1 : ℝ) ^ (2 : ℝ) ∂μ = μ.real s := by
    simp [Measure.real]
  rw [hleft, hsq, hone] at hcs
  have hsum_nonneg : 0 ≤ ∫ ω in s, X ω ∂μ := integral_nonneg fun ω => hX ω
  have hsqint_nonneg : 0 ≤ ∫ ω in s, X ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hrhs_nonneg : 0 ≤ μ.real s := measureReal_nonneg
  have hsquared := mul_self_le_mul_self hsum_nonneg hcs
  have hsqR : ((∫ ω in s, X ω ^ 2 ∂μ) ^ (1/2:ℝ) * (μ.real s) ^ (1/2:ℝ)) *
      ((∫ ω in s, X ω ^ 2 ∂μ) ^ (1/2:ℝ) * (μ.real s) ^ (1/2:ℝ))
      = (∫ ω in s, X ω ^ 2 ∂μ) * μ.real s := by
    rw [mul_mul_mul_comm, ← sq, ← sq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt hsqint_nonneg, Real.sq_sqrt hrhs_nonneg]
  rw [hsqR] at hsquared
  rw [← sq] at hsquared
  have h1 : ∫ ω in s, X ω ∂μ = ∫ ω, X ω ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hoff
  have h2 : ∫ ω in s, X ω ^ 2 ∂μ = ∫ ω, X ω ^ 2 ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω => by rw [hoff ω hω]; ring
  rw [h1, h2] at hsquared
  rw [mul_comm]
  exact hsquared


/-- The truncated process inherits the 4A-1 geometric row estimate: killing types `> K`
only removes mass, so the truncated `d`-step row sum is still at most `C t^i`. -/
theorem tsum_urnMatrixPowTrunc_le_rowBound {ρ t C : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤ ENNReal.ofReal (C * t ^ i)) :
    ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPowTrunc ρ hρ ν K d i k) ≤ ENNReal.ofReal (C * t ^ i) := by
  intro d i
  refine (tsum_le_tsum fun k => urnMatrixPowTrunc_le_urnMatrixPow ρ hρ ν K d i k).trans (hC d i)

/-- Consequently each truncated entry is bounded by the same geometric row estimate. -/
theorem urnMatrixPowTrunc_toReal_le {ρ t C : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤ ENNReal.ofReal (C * t ^ i))
    (ht0 : 0 ≤ t) (hC0 : 0 ≤ C) (d i k : ℕ) :
    (urnMatrixPowTrunc ρ hρ ν K d i k).toReal ≤ C * t ^ i := by
  have h1 : urnMatrixPowTrunc ρ hρ ν K d i k
      ≤ ENNReal.ofReal (C * t ^ i) :=
    (le_tsum (fun k' => urnMatrixPowTrunc ρ hρ ν K d i k') k).trans
      (tsum_urnMatrixPowTrunc_le_rowBound hρ ν K hC d i)
  calc (urnMatrixPowTrunc ρ hρ ν K d i k).toReal
      ≤ (ENNReal.ofReal (C * t ^ i)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = C * t ^ i := ENNReal.toReal_ofReal (mul_nonneg hC0 (pow_nonneg ht0 i))


/-- Finite colour sum bound for the truncated process at a fixed starting type. -/
theorem sum_range_urnMatrixPowTrunc_toReal_le {ρ t C : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (ht0 : 0 ≤ t) (hC0 : 0 ≤ C)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤ ENNReal.ofReal (C * t ^ i))
    (d i : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (urnMatrixPowTrunc ρ hρ ν K d i k).toReal) ≤ C * t ^ i := by
  have hrow := tsum_urnMatrixPowTrunc_le_rowBound hρ ν K hC d i
  have h1 : (∑ k ∈ Finset.range (K + 1), urnMatrixPowTrunc ρ hρ ν K d i k)
      ≤ ENNReal.ofReal (C * t ^ i) := (sum_le_tsum _).trans hrow
  have hne : ∀ k ∈ Finset.range (K + 1), urnMatrixPowTrunc ρ hρ ν K d i k ≠ ⊤ := by
    intro k _
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_tsum _ k).trans hrow)
  rw [← ENNReal.toReal_sum hne]
  calc (∑ k ∈ Finset.range (K + 1), urnMatrixPowTrunc ρ hρ ν K d i k).toReal
      ≤ (ENNReal.ofReal (C * t ^ i)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = C * t ^ i := ENNReal.toReal_ofReal (mul_nonneg hC0 (pow_nonneg ht0 i))

/-- **Truncated resolvent bound.** Summing the truncated `d'`-step mass over `d' ≤ d` and
the first `K+1` colours costs only `(d+1) · C t^i` — the polynomial-in-`d` control the
4A-3 second-moment argument needs. -/
theorem sum_range_resolvent_urnMatrixPowTrunc_le {ρ t C : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (ht0 : 0 ≤ t) (hC0 : 0 ≤ C)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤ ENNReal.ofReal (C * t ^ i))
    (d i : ℕ) :
    (∑ d' ∈ Finset.range (d + 1),
        ∑ k ∈ Finset.range (K + 1), (urnMatrixPowTrunc ρ hρ ν K d' i k).toReal)
      ≤ ((d + 1 : ℕ) : ℝ) * (C * t ^ i) := by
  calc (∑ d' ∈ Finset.range (d + 1),
        ∑ k ∈ Finset.range (K + 1), (urnMatrixPowTrunc ρ hρ ν K d' i k).toReal)
      ≤ ∑ _d' ∈ Finset.range (d + 1), C * t ^ i :=
        Finset.sum_le_sum fun d' _ => sum_range_urnMatrixPowTrunc_toReal_le hρ ν K ht0 hC0 hC d' i
    _ = ((d + 1 : ℕ) : ℝ) * (C * t ^ i) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]


/-- `ρ^{-i}`-weighted form of the truncated resolvent bound: summing over generations and
types against the left eigenvector `ρ^{-i}` costs only `(d+1) · C/(1 - t/ρ)`. -/
theorem weighted_resolvent_urnMatrixPowTrunc_le {ρ t C : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (K : ℕ)
    (ht0 : 0 ≤ t) (hC0 : 0 ≤ C) (htρ : t < ρ)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤ ENNReal.ofReal (C * t ^ i))
    (d : ℕ) :
    (∑' i : ℕ, ρ⁻¹ ^ i * (∑ d' ∈ Finset.range (d + 1),
        ∑ k ∈ Finset.range (K + 1), (urnMatrixPowTrunc ρ hρ ν K d' i k).toReal))
      ≤ ((d + 1 : ℕ) : ℝ) * (C / (1 - t / ρ)) := by
  have hρinv : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  have hr0 : 0 ≤ t / ρ := div_nonneg ht0 hρ.le
  have hr1 : t / ρ < 1 := by rw [div_lt_one hρ]; exact htρ
  have hb : ∀ i : ℕ, ρ⁻¹ ^ i * (∑ d' ∈ Finset.range (d + 1),
      ∑ k ∈ Finset.range (K + 1), (urnMatrixPowTrunc ρ hρ ν K d' i k).toReal)
      ≤ ((d + 1 : ℕ) : ℝ) * C * (t / ρ) ^ i := by
    intro i
    have h1 := sum_range_resolvent_urnMatrixPowTrunc_le hρ ν K ht0 hC0 hC d i
    have h2 : ρ⁻¹ ^ i * (((d + 1 : ℕ) : ℝ) * (C * t ^ i))
        = ((d + 1 : ℕ) : ℝ) * C * (t / ρ) ^ i := by
      rw [div_eq_mul_inv, mul_pow]
      ring
    calc ρ⁻¹ ^ i * (∑ d' ∈ Finset.range (d + 1),
          ∑ k ∈ Finset.range (K + 1), (urnMatrixPowTrunc ρ hρ ν K d' i k).toReal)
        ≤ ρ⁻¹ ^ i * (((d + 1 : ℕ) : ℝ) * (C * t ^ i)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hρinv _)
      _ = ((d + 1 : ℕ) : ℝ) * C * (t / ρ) ^ i := h2
  have hgeo : Summable fun i : ℕ => ((d + 1 : ℕ) : ℝ) * C * (t / ρ) ^ i :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hnonneg : ∀ i : ℕ, 0 ≤ ρ⁻¹ ^ i * (∑ d' ∈ Finset.range (d + 1),
      ∑ k ∈ Finset.range (K + 1), (urnMatrixPowTrunc ρ hρ ν K d' i k).toReal) :=
    fun i => mul_nonneg (pow_nonneg hρinv _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hsum := (Summable.of_nonneg_of_le hnonneg hb hgeo).tsum_le_tsum hb hgeo
  refine hsum.trans (le_of_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  ring


end EJP.P25_EJP1460
