module

public import EJP.P25_EJP1465.EpochScheduleFinal

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 2000000

public section

namespace EJP.P25_EJP1465

/-!
# Polynomial decay of the scheduled Freedman errors

The `A`, `D` and drift error functions are eventually below any fixed polynomial power
of `N`. This is the quantitative input to the final `δ`-smallness estimate.
-/

/-- `exp(-(k log N)) = 1/N^k` for positive `N`. -/
theorem exp_neg_three_log_le {N : ℕ} (hN : 0 < N) :
    Real.exp (-(3 * Real.log (N : ℝ))) ≤ 1 / (N : ℝ) ^ 3 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [show -(3 * Real.log (N : ℝ)) = -((3 : ℕ) * Real.log (N : ℝ)) by push_cast; ring]
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hNpos, one_div]

/-- `scheduleT²` in closed form. -/
theorem scheduleT_sq (ε η : ℝ) (N : ℕ) (h0 : 0 ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) :
    scheduleT ε η N ^ 2 = 4096 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := by
  unfold scheduleT
  rw [show (64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))) ^ 2 =
      64 ^ 2 * (Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))) ^ 2 by ring]
  rw [Real.sq_sqrt h0]
  norm_num

/-- The `A`-event error decays faster than `N⁻²`. -/
theorem eventually_scheduleErrA_le {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hη0 : 0 < η) (hη1 : η < 1) (hηsmall : η ≤ 3 / 4) :
    ∀ᶠ N : ℕ in Filter.atTop, scheduleErrA ε η scheduleL N ≤ 2 / (N : ℝ) ^ 2 := by
  have hηpos : 0 < η * (1 - η) := mul_pos hη0 (by linarith)
  -- eventual side conditions
  have hbig : ∀ᶠ N : ℕ in Filter.atTop,
      8 ≤ N ∧ 1 / (η * (1 - η)) ≤ (N : ℝ) ∧
      256 * Real.log (N : ℝ) ≤ ε * η * Real.sqrt (N : ℝ) := by
    have h1 : ∀ᶠ N : ℕ in Filter.atTop, (8 : ℕ) ≤ N := Filter.eventually_ge_atTop (8 : ℕ)
    have h2 : ∀ᶠ N : ℕ in Filter.atTop, 1 / (η * (1 - η)) ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (1 / (η * (1 - η))))
    have h3 : ∀ᶠ N : ℕ in Filter.atTop,
        256 * Real.log (N : ℝ) ≤ ε * η * Real.sqrt (N : ℝ) := by
      have hlog : ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
        eventually_log_le_quarter
      have hpow : ∀ᶠ N : ℕ in Filter.atTop,
          (256 : ℝ) / (ε * η) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
          tendsto_natCast_atTop_atTop
        exact ht.eventually (Filter.eventually_ge_atTop ((256 : ℝ) / (ε * η)))
      filter_upwards [hlog, hpow, Filter.eventually_ge_atTop 1] with N hlogN hpowN hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hroot : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
      have hεηpos : 0 < ε * η := mul_pos hε0 hη0
      have h1 : 256 * Real.log (N : ℝ) ≤ 256 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        have : (0:ℝ) ≤ 256 := by norm_num
        exact mul_le_mul_of_nonneg_left hlogN this
      have h2 : 256 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ ε * η * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by
        have h1' : 256 ≤ ε * η * (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [div_le_iff₀ hεηpos] at hpowN
          linarith [hpowN]
        calc 256 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (ε * η * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg (by positivity) _)
          _ = ε * η * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
      have h3 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      rw [h3] at h2
      rw [← hroot] at h2
      exact h1.trans h2
    exact h1.and (h2.and h3)
  filter_upwards [hbig] with N hbigN
  obtain ⟨hN8, hC, hlog⟩ := hbigN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
    linarith
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hεη : 0 < ε * η := mul_pos hε0 hη0
  have h1η : (0 : ℝ) < 1 - η := by linarith
  have hLle : (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
    unfold scheduleL
    exact Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ)) (by positivity)
  have hLge : (N : ℝ) * Real.sqrt (N : ℝ) / 2 ≤ (scheduleL N : ℝ) := by
    unfold scheduleL
    have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
    have hf := Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ))
      (show (0 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) by positivity)
    nlinarith
  have hVle : scheduleVA ε η scheduleL N ≤
      80 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by
    unfold scheduleVA
    rw [show 80 * (scheduleL N : ℝ) / (ε * (N : ℝ) * (η * (1 - η))) =
        80 * ((scheduleL N : ℝ) / (N : ℝ)) / (ε * η * (1 - η)) by
          field_simp]
    have hLN : (scheduleL N : ℝ) / (N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [div_le_iff₀ hN0]
      calc (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hLle
        _ = Real.sqrt (N : ℝ) * (N : ℝ) := by ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 80 * ((scheduleL N : ℝ) / (N : ℝ)) * (ε * η * (1 - η))
        = (80 * ((scheduleL N : ℝ) / (N : ℝ))) * (ε * η * (1 - η)) := by ring
      _ ≤ (80 * Real.sqrt (N : ℝ)) * (ε * η * (1 - η)) := by
          exact mul_le_mul_of_nonneg_right
            (by linarith [hLN]) (by positivity)
      _ = 80 * Real.sqrt (N : ℝ) * (ε * η * (1 - η)) := by ring
  have hVge : 40 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) ≤ scheduleVA ε η scheduleL N := by
    unfold scheduleVA
    rw [show 80 * (scheduleL N : ℝ) / (ε * (N : ℝ) * (η * (1 - η))) =
        80 * ((scheduleL N : ℝ) / (N : ℝ)) / (ε * η * (1 - η)) by
          field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hLN : Real.sqrt (N : ℝ) / 2 ≤ (scheduleL N : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN0]
      calc Real.sqrt (N : ℝ) / 2 * (N : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) / 2 := by ring
        _ ≤ (scheduleL N : ℝ) := hLge
    calc 40 * Real.sqrt (N : ℝ) * (ε * η * (1 - η))
        = (80 * (Real.sqrt (N : ℝ) / 2)) * (ε * η * (1 - η)) := by ring
      _ ≤ (80 * ((scheduleL N : ℝ) / (N : ℝ))) * (ε * η * (1 - η)) :=
          mul_le_mul_of_nonneg_right (by linarith [hLN]) (by positivity)
      _ = 80 * ((scheduleL N : ℝ) / (N : ℝ)) * (ε * η * (1 - η)) := by ring
  have ht_def : scheduleT ε η N =
      64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := rfl
  have ht_le : scheduleT ε η N ≤
      64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := le_rfl
  -- `8t/3 ≤ V`
  have hsmall : 8 * scheduleT ε η N / 3 ≤ scheduleVA ε η scheduleL N := by
    rw [ht_def]
    have hs : Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) ≤
        Real.sqrt (N : ℝ) / 16 := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · rw [div_pow, Real.sq_sqrt (by positivity)]
        have hlog' : Real.log (N : ℝ) ≤ ε * η * Real.sqrt (N : ℝ) / 256 := by linarith [hlog]
        rw [div_le_iff₀ hεη]
        have hmul := mul_le_mul_of_nonneg_left hlog' (Real.sqrt_nonneg (N : ℝ))
        have hsq := Real.sq_sqrt hN0.le
        nlinarith [hmul, hsq]
    have h1 : 8 * (64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))) / 3 ≤
        8 * (64 * (Real.sqrt (N : ℝ) / 16)) / 3 := by
      have : 8 * (64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))) / 3 =
          (8 * 64 / 3) * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := by ring
      rw [this]
      have h2 : (8 * 64 / 3) * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) ≤
          (8 * 64 / 3) * (Real.sqrt (N : ℝ) / 16) := by
        have : (0:ℝ) ≤ 8 * 64 / 3 := by norm_num
        exact mul_le_mul_of_nonneg_left hs this
      calc (8 * 64 / 3) * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))
          ≤ (8 * 64 / 3) * (Real.sqrt (N : ℝ) / 16) := h2
        _ = 8 * (64 * (Real.sqrt (N : ℝ) / 16)) / 3 := by ring
    refine h1.trans ?_
    calc 8 * (64 * (Real.sqrt (N : ℝ) / 16)) / 3
        = 32 / 3 * Real.sqrt (N : ℝ) := by ring
      _ ≤ 40 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by
          rw [le_div_iff₀ (by positivity)]
          have hεη1 : ε * η * (1 - η) ≤ 1 := by
            have h1 : ε * η ≤ 1 := by nlinarith [hε0.le, hε1, hη0.le]
            nlinarith [h1, h1η.le]
          have hεη1nn : 0 ≤ ε * η * (1 - η) := by positivity
          nlinarith [Real.sqrt_nonneg (N : ℝ), hεη1, hεη1nn]
      _ ≤ scheduleVA ε η scheduleL N := hVge
  -- exponent bound
  have hden : 2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3) ≤
      320 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by
    have h1 : 8 * scheduleT ε η N / 3 ≤ scheduleVA ε η scheduleL N := hsmall
    have h2 : scheduleVA ε η scheduleL N ≤ 80 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := hVle
    have h3 : 0 ≤ scheduleVA ε η scheduleL N := by
      unfold scheduleVA
      positivity
    have h4 : 0 ≤ 8 * scheduleT ε η N / 3 := by
      unfold scheduleT
      positivity
    calc 2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3)
        ≤ 2 * (scheduleVA ε η scheduleL N + scheduleVA ε η scheduleL N) := by
          nlinarith
      _ = 4 * scheduleVA ε η scheduleL N := by ring
      _ ≤ 4 * (80 * Real.sqrt (N : ℝ) / (ε * η * (1 - η))) := by linarith
      _ = 320 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by ring
  have ht2 : scheduleT ε η N ^ 2 =
      4096 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) :=
    scheduleT_sq ε η N (by positivity)
  have hexp : 3 * Real.log (N : ℝ) ≤
      scheduleT ε η N ^ 2 / (2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3)) := by
    have hdenpos : 0 < 2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3) := by
      have hVpos : 0 < scheduleVA ε η scheduleL N :=
        lt_of_lt_of_le (by positivity) hVge
      have htpos : 0 ≤ 8 * scheduleT ε η N / 3 := by
        unfold scheduleT
        positivity
      linarith
    rw [le_div_iff₀ hdenpos]
    have h1 : scheduleT ε η N ^ 2 = 4096 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := ht2
    calc 3 * Real.log (N : ℝ) * (2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3))
        ≤ 3 * Real.log (N : ℝ) * (320 * Real.sqrt (N : ℝ) / (ε * η * (1 - η))) := by
          have hlog3 : 0 ≤ 3 * Real.log (N : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_left hden hlog3
      _ ≤ 4096 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := by
          rw [show 4096 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) =
              4096 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η) by ring]
          rw [show 3 * Real.log (N : ℝ) * (320 * Real.sqrt (N : ℝ) / (ε * η * (1 - η))) =
              960 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η * (1 - η)) by ring]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1η' : (1 / 4 : ℝ) ≤ 1 - η := by linarith
          have hlog' : 0 ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
            mul_nonneg (Real.sqrt_nonneg _) hlog0
          have hmul := mul_le_mul_of_nonneg_right h1η'
            (show 0 ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) * (ε * η) by positivity)
          nlinarith [hmul]
      _ = scheduleT ε η N ^ 2 := h1.symm
  have hexp2 : Real.exp (-(scheduleT ε η N ^ 2) /
        (2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3))) ≤
      Real.exp (-(3 * Real.log (N : ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith [hexp]
  unfold scheduleErrA
  rw [ite_eq_left ⟨hN8, hC⟩]
  have he : 2 * (N : ℝ) * Real.exp (-(scheduleT ε η N ^ 2) /
        (2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3))) ≤
      2 * (N : ℝ) * Real.exp (-(3 * Real.log (N : ℝ))) := by
    have : (0:ℝ) ≤ 2 * (N : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hexp2 this
  have h3 : Real.exp (-(3 * Real.log (N : ℝ))) ≤ 1 / (N : ℝ) ^ 3 :=
    exp_neg_three_log_le (by omega : 0 < N)
  have hN2 : (0:ℝ) < (N : ℝ) ^ 2 := by positivity
  calc 2 * (N : ℝ) * Real.exp (-(scheduleT ε η N ^ 2) /
        (2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3)))
      ≤ 2 * (N : ℝ) * Real.exp (-(3 * Real.log (N : ℝ))) := he
    _ ≤ 2 * (N : ℝ) * (1 / (N : ℝ) ^ 3) := by
        have h6 : 0 ≤ 2 * (N : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left h3 h6
    _ = 2 / (N : ℝ) ^ 2 := by
        field_simp

/-- The `D`-event error decays faster than `1/N`. -/
theorem eventually_scheduleErrD_le {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hη0 : 0 < η) (hη1 : η < 1) (hηsmall : η ≤ 3 / 4) :
    ∀ᶠ N : ℕ in Filter.atTop, scheduleErrD ε η scheduleL N ≤ 2 / (N : ℝ) := by
  have hηpos : 0 < η * (1 - η) := mul_pos hη0 (by linarith)
  have hbig : ∀ᶠ N : ℕ in Filter.atTop,
      8 ≤ N ∧ 1 / (η * (1 - η)) ≤ (N : ℝ) ∧
      256 * Real.log (N : ℝ) ≤ ε * η * Real.sqrt (N : ℝ) := by
    have h1 : ∀ᶠ N : ℕ in Filter.atTop, (8 : ℕ) ≤ N := Filter.eventually_ge_atTop (8 : ℕ)
    have h2 : ∀ᶠ N : ℕ in Filter.atTop, 1 / (η * (1 - η)) ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (1 / (η * (1 - η))))
    have h3 : ∀ᶠ N : ℕ in Filter.atTop,
        256 * Real.log (N : ℝ) ≤ ε * η * Real.sqrt (N : ℝ) := by
      have hlog : ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
        eventually_log_le_quarter
      have hpow : ∀ᶠ N : ℕ in Filter.atTop,
          (256 : ℝ) / (ε * η) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
          tendsto_natCast_atTop_atTop
        exact ht.eventually (Filter.eventually_ge_atTop ((256 : ℝ) / (ε * η)))
      filter_upwards [hlog, hpow, Filter.eventually_ge_atTop 1] with N hlogN hpowN hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hroot : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
      have hεηpos : 0 < ε * η := mul_pos hε0 hη0
      have h1 : 256 * Real.log (N : ℝ) ≤ 256 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        have : (0:ℝ) ≤ 256 := by norm_num
        exact mul_le_mul_of_nonneg_left hlogN this
      have h2 : 256 * (N : ℝ) ^ (1 / 4 : ℝ) ≤
          ε * η * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by
        have h1' : 256 ≤ ε * η * (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [div_le_iff₀ hεηpos] at hpowN
          linarith [hpowN]
        calc 256 * (N : ℝ) ^ (1 / 4 : ℝ) ≤
            (ε * η * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg (by positivity) _)
          _ = ε * η * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
      have h4 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      rw [h4] at h2
      rw [← hroot] at h2
      exact h1.trans h2
    exact h1.and (h2.and h3)
  filter_upwards [hbig] with N hbigN
  obtain ⟨hN8, hC, hlog⟩ := hbigN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
    linarith
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hεη : 0 < ε * η := mul_pos hε0 hη0
  have h1η : (0 : ℝ) < 1 - η := by linarith
  have hεη1 : ε * η * (1 - η) ≤ 1 := by
    have h1 : ε * η ≤ 1 := by nlinarith [hε0.le, hε1, hη0.le]
    nlinarith [h1, h1η.le]
  have hLle : (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
    unfold scheduleL
    exact Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ)) (by positivity)
  have hLge : (N : ℝ) * Real.sqrt (N : ℝ) / 2 ≤ (scheduleL N : ℝ) := by
    unfold scheduleL
    have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
    have hf := Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ))
      (show (0 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) by positivity)
    have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    nlinarith
  have hVle : scheduleVD ε η scheduleL N ≤
      128 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by
    unfold scheduleVD
    rw [show 128 * (scheduleL N : ℝ) / (ε * (N : ℝ) * (η * (1 - η))) =
        128 * ((scheduleL N : ℝ) / (N : ℝ)) / (ε * η * (1 - η)) by
          field_simp]
    have hLN : (scheduleL N : ℝ) / (N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [div_le_iff₀ hN0]
      calc (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hLle
        _ = Real.sqrt (N : ℝ) * (N : ℝ) := by ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 128 * ((scheduleL N : ℝ) / (N : ℝ)) * (ε * η * (1 - η))
        = (128 * ((scheduleL N : ℝ) / (N : ℝ))) * (ε * η * (1 - η)) := by ring
      _ ≤ (128 * Real.sqrt (N : ℝ)) * (ε * η * (1 - η)) :=
          mul_le_mul_of_nonneg_right (by linarith [hLN]) (by positivity)
      _ = 128 * Real.sqrt (N : ℝ) * (ε * η * (1 - η)) := by ring
  have hVge : 64 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) ≤ scheduleVD ε η scheduleL N := by
    unfold scheduleVD
    rw [show 128 * (scheduleL N : ℝ) / (ε * (N : ℝ) * (η * (1 - η))) =
        128 * ((scheduleL N : ℝ) / (N : ℝ)) / (ε * η * (1 - η)) by
          field_simp]
    have hLN : Real.sqrt (N : ℝ) / 2 ≤ (scheduleL N : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN0]
      calc Real.sqrt (N : ℝ) / 2 * (N : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) / 2 := by ring
        _ ≤ (scheduleL N : ℝ) := hLge
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 64 * Real.sqrt (N : ℝ) * (ε * η * (1 - η))
        = (128 * (Real.sqrt (N : ℝ) / 2)) * (ε * η * (1 - η)) := by ring
      _ ≤ (128 * ((scheduleL N : ℝ) / (N : ℝ))) * (ε * η * (1 - η)) :=
          mul_le_mul_of_nonneg_right (by linarith [hLN]) (by positivity)
      _ = 128 * ((scheduleL N : ℝ) / (N : ℝ)) * (ε * η * (1 - η)) := by ring
  have htdef : scheduleT ε η N =
      64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := rfl
  have hsmall : 2 * scheduleT ε η N / 3 ≤ scheduleVD ε η scheduleL N := by
    rw [htdef]
    have hs : Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) ≤
        Real.sqrt (N : ℝ) / 16 := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · rw [div_pow, Real.sq_sqrt (by positivity)]
        have hlog' : Real.log (N : ℝ) ≤ ε * η * Real.sqrt (N : ℝ) / 256 := by linarith [hlog]
        rw [div_le_iff₀ hεη]
        have hmul := mul_le_mul_of_nonneg_left hlog' (Real.sqrt_nonneg (N : ℝ))
        have hsq := Real.sq_sqrt hN0.le
        nlinarith [hmul, hsq]
    have h1 : 2 * (64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))) / 3 ≤
        2 * (64 * (Real.sqrt (N : ℝ) / 16)) / 3 := by
      have : 2 * (64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))) / 3 =
          (2 * 64 / 3) * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := by ring
      rw [this]
      have h2 : (2 * 64 / 3) * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) ≤
          (2 * 64 / 3) * (Real.sqrt (N : ℝ) / 16) := by
        have : (0 : ℝ) ≤ 2 * 64 / 3 := by norm_num
        exact mul_le_mul_of_nonneg_left hs this
      calc (2 * 64 / 3) * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))
          ≤ (2 * 64 / 3) * (Real.sqrt (N : ℝ) / 16) := h2
        _ = 2 * (64 * (Real.sqrt (N : ℝ) / 16)) / 3 := by ring
    refine h1.trans ?_
    calc 2 * (64 * (Real.sqrt (N : ℝ) / 16)) / 3
        = 8 / 3 * Real.sqrt (N : ℝ) := by ring
      _ ≤ 64 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by
          rw [le_div_iff₀ (by positivity)]
          have hεη1' : 0 ≤ ε * η * (1 - η) := by positivity
          nlinarith [Real.sqrt_nonneg (N : ℝ), hεη1, hεη1']
      _ ≤ scheduleVD ε η scheduleL N := hVge
  have hden : 2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3) ≤
      512 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by
    have h1 : 2 * scheduleT ε η N / 3 ≤ scheduleVD ε η scheduleL N := hsmall
    have h2 : scheduleVD ε η scheduleL N ≤ 128 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := hVle
    have h3 : 0 ≤ scheduleVD ε η scheduleL N := by unfold scheduleVD; positivity
    have h4 : 0 ≤ 2 * scheduleT ε η N / 3 := by unfold scheduleT; positivity
    calc 2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3)
        ≤ 2 * (scheduleVD ε η scheduleL N + scheduleVD ε η scheduleL N) := by nlinarith
      _ = 4 * scheduleVD ε η scheduleL N := by ring
      _ ≤ 4 * (128 * Real.sqrt (N : ℝ) / (ε * η * (1 - η))) := by linarith
      _ = 512 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by ring
  have ht2 : scheduleT ε η N ^ 2 =
      4096 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) :=
    scheduleT_sq ε η N (by positivity)
  have hexp : 2 * Real.log (N : ℝ) ≤
      scheduleT ε η N ^ 2 / (2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3)) := by
    have hdenpos : 0 < 2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3) := by
      have hVpos : 0 < scheduleVD ε η scheduleL N := lt_of_lt_of_le (by positivity) hVge
      have htpos : 0 ≤ 2 * scheduleT ε η N / 3 := by unfold scheduleT; positivity
      linarith
    rw [le_div_iff₀ hdenpos]
    rw [ht2]
    rw [show 4096 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) =
        4096 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η) by ring]
    calc 2 * Real.log (N : ℝ) * (2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3))
        ≤ 2 * Real.log (N : ℝ) * (512 * Real.sqrt (N : ℝ) / (ε * η * (1 - η))) := by
          have hlog3 : 0 ≤ 2 * Real.log (N : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_left hden hlog3
      _ ≤ 4096 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η) := by
          rw [show 2 * Real.log (N : ℝ) * (512 * Real.sqrt (N : ℝ) / (ε * η * (1 - η))) =
              1024 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η * (1 - η)) by ring]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1η' : (1 / 4 : ℝ) ≤ 1 - η := by linarith
          have hmul := mul_le_mul_of_nonneg_right h1η'
            (show 0 ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) * (ε * η) by positivity)
          nlinarith [hmul]
  have hexp2 : Real.exp (-(scheduleT ε η N ^ 2) /
        (2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3))) ≤
      Real.exp (-(2 * Real.log (N : ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith [hexp]
  unfold scheduleErrD
  rw [ite_eq_left ⟨hN8, hC⟩]
  have h3 : Real.exp (-(2 * Real.log (N : ℝ))) ≤ 1 / (N : ℝ) ^ 2 := by
    rw [show -(2 * Real.log (N : ℝ)) = -((2 : ℕ) * Real.log (N : ℝ)) by push_cast; ring]
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN0, one_div]
  calc (N : ℝ) * (2 * Real.exp (-(scheduleT ε η N ^ 2) /
        (2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3))))
      ≤ (N : ℝ) * (2 * Real.exp (-(2 * Real.log (N : ℝ)))) := by
        have hNn : 0 ≤ (N : ℝ) := hN0.le
        have h2 : 2 * Real.exp (-(scheduleT ε η N ^ 2) /
            (2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3))) ≤
            2 * Real.exp (-(2 * Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp2 (by norm_num)
        exact mul_le_mul_of_nonneg_left h2 hNn
    _ ≤ (N : ℝ) * (2 * (1 / (N : ℝ) ^ 2)) := by
        have hNn : 0 ≤ (N : ℝ) := hN0.le
        have h2 : 2 * Real.exp (-(2 * Real.log (N : ℝ))) ≤ 2 * (1 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
        exact mul_le_mul_of_nonneg_left h2 hNn
    _ = 2 / (N : ℝ) := by
        field_simp

end EJP.P25_EJP1465
