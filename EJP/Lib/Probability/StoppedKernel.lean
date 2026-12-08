module

public import EJP.Lib.Probability.PMF

open scoped BigOperators

public section

namespace EJP.Lib.Probability

/-!
# First-entry comparison for a kernel frozen on a stopping set

This file proves the finite-horizon estimate underlying the multi-epoch bootstrap:
if a kernel `K` is frozen on a stopping set `stop`, and `stop` is covered by a "bad"
region (terminal mass at most `1`), a "near" region (terminal mass at most `Cb`), and a
"zero" region (terminal mass `0`), then the terminal mass of the original kernel `P`
is bounded by the stopped-kernel masses on the bad and near regions.

No strong Markov property is needed: the proof is a direct induction on the horizon,
using only the one-step recursion and the fact that `K` fixes `stop`.
-/

/-- Mass of a singleton under `PMF.pure`. -/
theorem massOf_pure {α : Type*} [Fintype α] [DecidableEq α] (a : α) (s : Finset α) :
    massOf (PMF.pure a) s = if a ∈ s then 1 else 0 := by
  classical
  by_cases ha : a ∈ s
  · rw [ite_eq_left ha]
    unfold massOf
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp [PMF.pure_apply]
    · intro b _ hba
      simp [PMF.pure_apply, hba]
  · rw [ite_eq_right ha]
    unfold massOf
    apply Finset.sum_eq_zero
    intro b hb
    have hba : b ≠ a := by
      intro h
      subst h
      exact ha hb
    simp [PMF.pure_apply, hba]

/-- A state fixed by the kernel is fixed by every iterate. -/
theorem iterateKernel_fixed_of_fixed {α : Type*} (K : α → PMF α) {a : α}
    (h : K a = PMF.pure a) (n : ℕ) : iterateKernel K n a = PMF.pure a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterateKernel, ih, PMF.pure_bind, h]

/-- Peeling the first step of an iterate. -/
theorem iterateKernel_succ_eq_bind {α : Type*} (K : α → PMF α) (n : ℕ) (a : α) :
    iterateKernel K (n + 1) a = (K a).bind (iterateKernel K n) := by
  rw [show n + 1 = 1 + n by omega, ← iterateKernel_bind_iterateKernel]
  simp [iterateKernel]

/-- **Finite-horizon first-entry comparison.** Let `K` be frozen on `stop`, agree with `P`
off `stop`, and let `stop` be covered by `Bad`, `Near`, and a zero region. If the
terminal mass of `D` from `Near` is at most `Cb` and from the zero region is `0`, then
the horizon-`n` mass of `D` under `P` is bounded by the stopped-kernel masses on `Bad`
and `Near`. -/
theorem massOf_iterate_le_stopped
    {α : Type*} [Fintype α] [DecidableEq α]
    (P K : α → PMF α) (stop Bad Near : α → Prop)
    [DecidablePred stop] [DecidablePred Bad] [DecidablePred Near]
    (hK_stop : ∀ a, stop a → K a = PMF.pure a)
    (hK_off : ∀ a, ¬ stop a → K a = P a)
    (hBad_stop : ∀ a, Bad a → stop a)
    (hNear_stop : ∀ a, Near a → stop a)
    (hdisj : ∀ a, ¬ (Bad a ∧ Near a))
    (D : Finset α) (hD : ∀ a ∈ D, stop a)
    (Cb : ℝ) (hCb : 0 ≤ Cb)
    (hNear : ∀ a, Near a → ∀ n, massOf (iterateKernel P n a) D ≤ Cb)
    (hZero : ∀ a, stop a → ¬ Bad a → ¬ Near a → ∀ n, massOf (iterateKernel P n a) D = 0)
    {s₀ : α} (hs₀ : ¬ stop s₀) (n : ℕ) :
    massOf (iterateKernel P n s₀) D ≤
      massOf (iterateKernel K n s₀) (Finset.univ.filter Bad) +
        Cb * massOf (iterateKernel K n s₀) (Finset.univ.filter Near) := by
  classical
  induction n generalizing s₀ with
  | zero =>
      have hD0 : massOf (PMF.pure s₀) D = 0 := by
        rw [massOf_pure, ite_eq_right]
        intro hs
        exact hs₀ (hD s₀ hs)
      have hB0 : massOf (PMF.pure s₀) (Finset.univ.filter Bad) = 0 := by
        rw [massOf_pure, ite_eq_right]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hB
        exact hs₀ (hBad_stop s₀ hB)
      have hN0 : massOf (PMF.pure s₀) (Finset.univ.filter Near) = 0 := by
        rw [massOf_pure, ite_eq_right]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hN
        exact hs₀ (hNear_stop s₀ hN)
      simp [iterateKernel, hD0, hB0, hN0]
  | succ n ih =>
      have hP : iterateKernel P (n + 1) s₀ = (P s₀).bind (iterateKernel P n) :=
        iterateKernel_succ_eq_bind P n s₀
      have hK : iterateKernel K (n + 1) s₀ = (K s₀).bind (iterateKernel K n) :=
        iterateKernel_succ_eq_bind K n s₀
      rw [hP, hK, hK_off s₀ hs₀]
      simp only [massOf_bind]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro t _
      by_cases hB : Bad t
      · have hstop_t : stop t := hBad_stop t hB
        have hfix : iterateKernel K n t = PMF.pure t :=
          iterateKernel_fixed_of_fixed K (hK_stop t hstop_t) n
        have hM : massOf (iterateKernel K n t) (Finset.univ.filter Bad) = 1 := by
          rw [hfix, massOf_pure, ite_eq_left]
          simp [hB]
        have hN : massOf (iterateKernel K n t) (Finset.univ.filter Near) = 0 := by
          rw [hfix, massOf_pure, ite_eq_right]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro hNt
          exact hdisj t ⟨hB, hNt⟩
        have hF : massOf (iterateKernel P n t) D ≤ 1 := by
          have hle := massOf_le_massOf (iterateKernel P n t) (Finset.subset_univ D)
          rw [massOf_univ] at hle
          exact hle
        rw [hM, hN]
        have hp : 0 ≤ (P s₀ t).toReal := ENNReal.toReal_nonneg
        have h1 : (P s₀ t).toReal * 1 + Cb * ((P s₀ t).toReal * 0) = (P s₀ t).toReal := by ring
        rw [h1]
        exact mul_le_of_le_one_right hp hF
      · by_cases hN : Near t
        · have hstop_t : stop t := hNear_stop t hN
          have hfix : iterateKernel K n t = PMF.pure t :=
            iterateKernel_fixed_of_fixed K (hK_stop t hstop_t) n
          have hM : massOf (iterateKernel K n t) (Finset.univ.filter Bad) = 0 := by
            rw [hfix, massOf_pure, ite_eq_right]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro hBt
            exact hdisj t ⟨hBt, hN⟩
          have hNmass : massOf (iterateKernel K n t) (Finset.univ.filter Near) = 1 := by
            rw [hfix, massOf_pure, ite_eq_left]
            simp [hN]
          have hF := hNear t hN n
          rw [hM, hNmass]
          have hp : 0 ≤ (P s₀ t).toReal := ENNReal.toReal_nonneg
          calc (P s₀ t).toReal * massOf (iterateKernel P n t) D
              ≤ (P s₀ t).toReal * Cb := mul_le_mul_of_nonneg_left hF hp
            _ = (P s₀ t).toReal * 0 + Cb * ((P s₀ t).toReal * 1) := by ring
        · by_cases hstop_t : stop t
          · have hF := hZero t hstop_t hB hN n
            have hM : 0 ≤ massOf (iterateKernel K n t) (Finset.univ.filter Bad) :=
              massOf_nonneg _ _
            have hNmass : 0 ≤ massOf (iterateKernel K n t) (Finset.univ.filter Near) :=
              massOf_nonneg _ _
            have hp : 0 ≤ (P s₀ t).toReal := ENNReal.toReal_nonneg
            rw [hF]
            have h1 : 0 ≤ (P s₀ t).toReal * massOf (iterateKernel K n t) (Finset.univ.filter Bad) :=
              mul_nonneg hp hM
            have h2 : 0 ≤ Cb * ((P s₀ t).toReal * massOf (iterateKernel K n t) (Finset.univ.filter Near)) :=
              mul_nonneg hCb (mul_nonneg hp hNmass)
            nlinarith
          · have ih' := ih hstop_t
            have hp : 0 ≤ (P s₀ t).toReal := ENNReal.toReal_nonneg
            calc (P s₀ t).toReal * massOf (iterateKernel P n t) D
                ≤ (P s₀ t).toReal * (massOf (iterateKernel K n t) (Finset.univ.filter Bad) +
                    Cb * massOf (iterateKernel K n t) (Finset.univ.filter Near)) :=
                  mul_le_mul_of_nonneg_left ih' hp
              _ = (P s₀ t).toReal * massOf (iterateKernel K n t) (Finset.univ.filter Bad) +
                    Cb * ((P s₀ t).toReal * massOf (iterateKernel K n t) (Finset.univ.filter Near)) := by ring

end EJP.Lib.Probability
