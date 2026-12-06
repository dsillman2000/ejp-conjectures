module

public import Mathlib.Analysis.SpecificLimits.Basic
public import EJP.P25_EJP1465.Series
public import EJP.P25_EJP1465.Spectral
public import EJP.P25_EJP1465.Clock

public section

namespace EJP.P25_EJP1465

open Filter Topology

/-!
# Partial results towards Conjectures 4.1 and 4.2 (P25_EJP1465)

Theorem 3.1 (lower bound for segregation, even-$N$ form) and the observation that the literal
printed Conjecture 4.2 (with the printed series $b$) is false at $q=1/2$. No conjecture is
assumed here; the open conjectures live in a separate module that nothing imports.
-/

/-- Chebyshev bound for the deletion count: the lower binomial tail below $\binom{2M}{2}$ is
$O(1/M^2)$ when the number of trials is $\lfloor 4M^2x\rfloor$ with $x$ above the critical value. -/
theorem tendsto_binom_tail_zero (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ}
    (hx : 1 / (2 * (1 - q)) < x) :
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ᶠ M : ℕ in atTop,
        (∑ k ∈ Finset.range (Nat.choose (2 * M) 2),
          EJP.Lib.Probability.binomProb ⌊((2 * M : ℕ) : ℝ) ^ 2 * x⌋₊ (1 - q) k) ≤ B M := by
  have h1q : 0 < 1 - q := by linarith
  set e : ℝ := 4 * (1 - q) * (x - 1 / (2 * (1 - q))) with he
  have hepos : 0 < e := by
    have : 0 < x - 1 / (2 * (1 - q)) := by linarith
    positivity
  have he' : e = 4 * (1 - q) * x - 2 := by
    rw [he]; field_simp; ring
  have hxpos : 0 < x := lt_trans (by positivity) hx
  refine ⟨fun M => 16 * x / (e ^ 2 * (M : ℝ) ^ 2), ?_, ?_⟩
  · have h2 : Tendsto (fun M : ℕ => (e ^ 2) * (M : ℝ) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (tendsto_pow_atTop (two_ne_zero) |>.comp tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop h2
  · filter_upwards [eventually_ge_atTop 1,
      eventually_ge_atTop (⌈2 / e⌉₊ + 1)] with M hM1 hM2
    have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have hMe : 2 / e ≤ (M : ℝ) := by
      have : (⌈2 / e⌉₊ : ℝ) + 1 ≤ M := by exact_mod_cast hM2
      linarith [Nat.le_ceil (2 / e)]
    have hM2e : 2 ≤ e * (M : ℝ) ^ 2 := by
      have : 2 ≤ e * M := by
        calc 2 = e * (2 / e) := by field_simp
          _ ≤ e * M := by gcongr
      nlinarith
    set n := ⌊((2 * M : ℕ) : ℝ) ^ 2 * x⌋₊ with hn
    have hcast : ((2 * M : ℕ) : ℝ) ^ 2 * x = 4 * (M : ℝ) ^ 2 * x := by push_cast; ring
    have hnle : (n : ℝ) ≤ 4 * (M : ℝ) ^ 2 * x := by
      rw [← hcast]; exact Nat.floor_le (by positivity)
    have hnge : 4 * (M : ℝ) ^ 2 * x - 1 ≤ n := by
      rw [← hcast]; linarith [Nat.lt_floor_add_one (((2 * M : ℕ) : ℝ) ^ 2 * x)]
    have hm : ((Nat.choose (2 * M) 2 : ℕ) : ℝ) ≤ 2 * (M : ℝ) ^ 2 := by
      have h := Nat.div_mul_le_self ((2 * M) * (2 * M - 1)) 2
      rw [← Nat.choose_two_right] at h
      have h' : Nat.choose (2 * M) 2 * 2 ≤ (2 * M) * (2 * M) :=
        h.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have : ((Nat.choose (2 * M) 2 : ℕ) : ℝ) * 2 ≤ (2 * M) * (2 * M) := by exact_mod_cast h'
      nlinarith
    have hmean : (e / 2) * (M : ℝ) ^ 2 ≤ (n : ℝ) * (1 - q) - (Nat.choose (2 * M) 2 : ℕ) := by
      have : (n : ℝ) * (1 - q) ≥ (4 * (M : ℝ) ^ 2 * x - 1) * (1 - q) := by gcongr
      have h3 : (4 * (M : ℝ) ^ 2 * x - 1) * (1 - q) = (M : ℝ) ^ 2 * (e + 2) - (1 - q) := by
        rw [he']; ring
      nlinarith
    have hmpos : ((Nat.choose (2 * M) 2 : ℕ) : ℝ) < (n : ℝ) * (1 - q) := by
      have : 0 < (e / 2) * (M : ℝ) ^ 2 := by positivity
      linarith
    refine (EJP.Lib.Probability.binom_lower_tail_le n (1 - q) h1q.le (by linarith) _ hmpos).trans ?_
    have hnum : (n : ℝ) * (1 - q) * (1 - (1 - q)) ≤ 4 * (M : ℝ) ^ 2 * x := by
      have hpq : (1 - q) * (1 - (1 - q)) ≤ 1 := by nlinarith
      calc (n : ℝ) * (1 - q) * (1 - (1 - q)) = n * ((1 - q) * (1 - (1 - q))) := by ring
        _ ≤ n * 1 := by gcongr
        _ ≤ _ := by linarith
    have hden : (e / 2 * (M : ℝ) ^ 2) ^ 2 ≤ ((n : ℝ) * (1 - q) - (Nat.choose (2 * M) 2 : ℕ)) ^ 2 := by
      gcongr
    have hdpos : 0 < (e / 2 * (M : ℝ) ^ 2) ^ 2 := by positivity
    calc (n : ℝ) * (1 - q) * (1 - (1 - q)) / (((n : ℝ) * (1 - q) - (Nat.choose (2 * M) 2 : ℕ)) ^ 2)
        ≤ (4 * (M : ℝ) ^ 2 * x) / ((e / 2 * (M : ℝ) ^ 2) ^ 2) := by
          apply div_le_div₀ (by positivity) hnum hdpos hden
      _ = 16 * x / (e ^ 2 * (M : ℝ) ^ 2) := by
          have : (M : ℝ) ≠ 0 := by positivity
          field_simp
          ring

/-- **Theorem 3.1 (even-$N$ form).** For $x_0=q/(2(1-q))$ and every $\varepsilon>0$, eventually
$S(x_0)-\varepsilon\le P(A_{2M})$. -/
theorem theorem_3_1_eventually_ge (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in Filter.atTop,
      S (q / (2 * (1 - q))) - ε ≤ probA (2 * M) q hq0.le hq1.le := by
  have h1q : 0 < 1 - q := by linarith
  set x0 : ℝ := q / (2 * (1 - q)) with hx0
  have hx0pos : 0 < x0 := by positivity
  -- continuity of S at x0
  have hcont : ContinuousAt S x0 :=
    continuousOn_S.continuousAt (Ioi_mem_nhds hx0pos)
  obtain ⟨δ, hδ, hδS⟩ := Metric.continuousAt_iff.mp hcont (ε / 4) (by positivity)
  set y : ℝ := x0 + δ / 2 with hy
  have hypos : 0 < y := by positivity
  have hSy : S x0 - ε / 4 ≤ S y := by
    have := hδS (x := y) (by
      rw [Real.dist_eq, hy]; rw [abs_of_nonneg (by linarith)]; linarith)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  set x1 : ℝ := y / q with hx1
  have hx1pos : 0 < x1 := by positivity
  have hcrit : 1 / (2 * (1 - q)) < x1 := by
    rw [hx1, lt_div_iff₀ hq0]
    have : x0 * 1 < y := by rw [hy]; linarith
    have e1 : 1 / (2 * (1 - q)) * q = x0 := by rw [hx0]; field_simp
    linarith
  have hlim := tendsto_survProb_midpoint_S q x1 hq0 hq1 hx1pos
  have hqx : q * x1 = y := by rw [hx1]; field_simp
  rw [hqx] at hlim
  obtain ⟨B, hB0, hBle⟩ := tendsto_binom_tail_zero q hq0 hq1 hcrit
  have ev1 : ∀ᶠ M : ℕ in atTop,
      S y - ε / 4 < EJP.Lib.RandomWalk.survProb (2 * M) (1 - q) ⌊((2 * M : ℕ) : ℝ) ^ 2 * x1⌋₊ M :=
    hlim.eventually (lt_mem_nhds (by linarith))
  have ev2 : ∀ᶠ M : ℕ in atTop, B M < ε / 4 := hB0.eventually (gt_mem_nhds (by positivity))
  filter_upwards [ev1, ev2, hBle] with M h1 h2 h3
  have hlow := probA_ge_survProb_sub_binom (N := 2 * M) q hq0.le hq1.le
    ⌊((2 * M : ℕ) : ℝ) ^ 2 * x1⌋₊
  have hhalf : 2 * M / 2 = M := by omega
  rw [hhalf] at hlow
  linarith

theorem probA_le_one (N : ℕ) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    probA N q hq0.le hq1.le ≤ 1 := by
  have h := prob_partition (N := N) q hq0 hq1
  have hB : 0 ≤ probB N q hq0.le hq1.le := by
    unfold probB
    refine Finset.sum_nonneg fun _ _ => ?_
    unfold terminalStatePMF
    exact Real.sSup_nonneg (by rintro _ ⟨n, -, rfl⟩; exact ENNReal.toReal_nonneg)
  have hC : 0 ≤ probC N q hq0.le hq1.le := by
    unfold probC
    refine Finset.sum_nonneg fun _ _ => ?_
    unfold terminalStatePMF
    exact Real.sSup_nonneg (by rintro _ ⟨n, -, rfl⟩; exact ENNReal.toReal_nonneg)
  linarith

/-- **Theorem 3.1 (even-$N$ liminf form).** $S(q/(2(1-q)))\le\liminf_M P(A_{2M})$. -/
theorem theorem_3_1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    S (q / (2 * (1 - q))) ≤
      Filter.liminf (fun M : ℕ => probA (2 * M) q hq0.le hq1.le) Filter.atTop := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev := theorem_3_1_eventually_ge q hq0 hq1 hε
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun M : ℕ => probA (2 * M) q hq0.le hq1.le) :=
    isBoundedUnder_of ⟨1, fun M : ℕ => probA_le_one (2 * M) q hq0 hq1⟩
  have := le_liminf_of_le hbdd.isCoboundedUnder_ge hev
  linarith

/-- **The literal printed Conjecture 4.2 is false.** At $q=1/2$ the even-$N$ probabilities do
not converge to the printed series $b(1/2)$, because $S(1/2)>b(1/2)$ and Theorem 3.1 gives
the lower bound $S(1/2)$ up to $\varepsilon$. -/
theorem literal_conj_4_2_false :
    ¬ Filter.Tendsto
      (fun M : ℕ => probA (2 * M) (1 / 2) (by norm_num) (by norm_num))
      Filter.atTop (nhds (b (1 / 2))) := by
  intro h
  have hgap := S_half_gt_b_half
  set ε : ℝ := (S (1 / 2) - b (1 / 2)) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have h1 := theorem_3_1_eventually_ge (1 / 2) (by norm_num) (by norm_num) hεpos
  have h2 : ∀ᶠ M : ℕ in atTop,
      probA (2 * M) (1 / 2) (by norm_num) (by norm_num) < b (1 / 2) + ε :=
    h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨M, hM1, hM2⟩ := (h1.and h2).exists
  have hx : (1 / 2 : ℝ) / (2 * (1 - 1 / 2)) = 1 / 2 := by norm_num
  rw [hx] at hM1
  linarith

end EJP.P25_EJP1465
