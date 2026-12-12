module

public import EJP.Lib.FinGraph.DoubleBarbellPotential
public import EJP.Lib.FinGraph.DoubleBarbellQuad
public import EJP.Lib.Analysis.PowerSum
public import EJP.Lib.Analysis.AbelSummation

open scoped BigOperators
open EJP.Lib.Analysis
open EJP.Lib.Probability

public section

namespace EJP.Lib.FinGraph.Cycle

/-!
# Boundary occupation and potential-drift bound for the double barbell

Combines `lawAt_doubleBarbell_boundary_le_quad` (`DoubleBarbellQuad`),
`sum_mul_sub_le` (`AbelSummation`), `sum_inv_rpow_add_one_le` (`PowerSum`),
and `lawAt_doubleBarbell_pot_le` (`DoubleBarbellPotential`).

Splitting the time range `[0, T)` at `t₀ = m = N / 4`:
- On `[0, m)`: `P_t(0) + P_t(m') ≤ 1`, giving `≤ 1 + m^(1-α)/(1-α)`.
- On `[m, T)`: Abel summation on `u(k + m)` contributes `4 * m' * (1/4) * w(m) ≤ m^(1-α)`,
  plus `(2 / m') * (1 + T^(1-α)/(1-α))`.
-/

private theorem inv_heavyWeight_add_one_le {alpha : ℝ} (_halpha : 0 ≤ alpha) (t : ℕ) :
    1 / (heavyWeight t alpha + 1) ≤ 1 / ((t : ℝ) ^ alpha + 1) := by
  have h1 : (t : ℝ) ^ alpha ≤ heavyWeight t alpha := le_max_right _ _
  have h2 : (0 : ℝ) < (t : ℝ) ^ alpha + 1 := by positivity
  exact one_div_le_one_div_of_le h2 (by linarith)

private theorem inv_heavyWeight_add_one_antitone {alpha : ℝ} (halpha : 0 ≤ alpha) :
    ∀ a b, a ≤ b → 1 / (heavyWeight b alpha + 1) ≤ 1 / (heavyWeight a alpha + 1) := by
  intro a b hab
  have hmono : heavyWeight a alpha ≤ heavyWeight b alpha := heavyWeight_mono halpha hab
  have hpos : 0 < heavyWeight a alpha + 1 := by linarith [heavyWeight_pos a alpha]
  exact one_div_le_one_div_of_le hpos (by linarith)

private theorem boundary_prob_sum_le_one {N : ℕ} [NeZero N] (hN : 12 ≤ N)
    (alpha : ℝ) (t : ℕ) (x : ZMod N) :
    lawAt (doubleBarbell N alpha) t x 0 +
      lawAt (doubleBarbell N alpha) t x ((N / 4 - 1 : ℕ) : ZMod N) ≤ 1 := by
  have hnn : Nonnegative (doubleBarbell N alpha) := doubleBarbell_nonnegative N alpha
  have hpm : PositiveMass (doubleBarbell N alpha) := fun s u =>
    mass_pos (doubleBarbell N alpha) (by norm_num) hnn
      (doubleBarbell_edgeLowerBound N alpha) s u
  have hne : (0 : ZMod N) ≠ ((N / 4 - 1 : ℕ) : ZMod N) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  calc lawAt (doubleBarbell N alpha) t x 0 +
        lawAt (doubleBarbell N alpha) t x ((N / 4 - 1 : ℕ) : ZMod N)
      = ∑ u ∈ ({0, ((N / 4 - 1 : ℕ) : ZMod N)} : Finset (ZMod N)),
          lawAt (doubleBarbell N alpha) t x u := (Finset.sum_pair hne).symm
    _ ≤ ∑ u : ZMod N, lawAt (doubleBarbell N alpha) t x u :=
          Finset.sum_le_univ_sum_of_nonneg fun u => lawAt_nonneg (doubleBarbell N alpha) hnn hpm t x u
    _ = 1 := lawAt_sum (doubleBarbell N alpha) hpm t x

private theorem sum_inv_heavyWeight_le {alpha : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight t alpha + 1) ≤
      1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha) := by
  calc ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight t alpha + 1)
      ≤ ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) ^ alpha + 1) :=
        Finset.sum_le_sum fun t _ => inv_heavyWeight_add_one_le halpha0.le t
    _ ≤ 1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha) := sum_inv_rpow_add_one_le halpha0 halpha1 T

private theorem sum_inv_heavyWeight_succ_le {alpha : ℝ} (halpha0 : 0 < alpha)
    (halpha1 : alpha < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1) ≤
      1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha) := by
  calc ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1)
      ≤ ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight t alpha + 1) :=
        Finset.sum_le_sum fun t _ =>
          inv_heavyWeight_add_one_antitone halpha0.le t (t + 1) (Nat.le_succ t)
    _ ≤ 1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha) := sum_inv_heavyWeight_le halpha0 halpha1 T

/-- Weighted boundary occupation bound for `doubleBarbell N alpha` (`N ≥ 12`, `0 < α < 1`). -/
theorem doubleBarbell_boundary_occupation_le {N : ℕ} [NeZero N] (hN : 12 ≤ N)
    {alpha : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (x : ZMod N) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        (lawAt (doubleBarbell N alpha) t x 0 +
          lawAt (doubleBarbell N alpha) t x ((N / 4 - 1 : ℕ) : ZMod N)) /
          (heavyWeight (t + 1) alpha + 1) ≤
      (1 + ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) / (1 - alpha)) +
        ((N / 4 : ℕ) : ℝ) ^ (1 - alpha) +
        (2 / ((N / 4 - 1 : ℕ) : ℝ)) * (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha)) := by
  set m := N / 4
  set m' := m - 1
  have hm3 : 3 ≤ m := by omega
  have hm'2 : 2 ≤ m' := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm'pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
  have h1α : 0 < 1 - alpha := sub_pos.mpr halpha1
  have hinit_nonneg : 0 ≤ (m : ℝ) ^ (1 - alpha) +
      (2 / (m' : ℝ)) * (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha)) := by positivity
  by_cases hTm : T ≤ m
  · -- Case 1: T ≤ m
    have hsum1 : ∑ t ∈ Finset.range T,
        (lawAt (doubleBarbell N alpha) t x 0 +
          lawAt (doubleBarbell N alpha) t x ((m' : ℕ) : ZMod N)) /
          (heavyWeight (t + 1) alpha + 1) ≤
        ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have hwpos : 0 < heavyWeight (t + 1) alpha + 1 := by linarith [heavyWeight_pos (t + 1) alpha]
      exact div_le_div_of_nonneg_right (boundary_prob_sum_le_one hN alpha t x) hwpos.le
    have hpow : (T : ℝ) ^ (1 - alpha) ≤ (m : ℝ) ^ (1 - alpha) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hTm) h1α.le
    have hsum2 : ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1) ≤
        1 + (m : ℝ) ^ (1 - alpha) / (1 - alpha) :=
      le_trans (sum_inv_heavyWeight_succ_le halpha0 halpha1 T)
        (add_le_add le_rfl (div_le_div_of_nonneg_right hpow h1α.le))
    linarith [le_trans hsum1 hsum2, hinit_nonneg]
  · -- Case 2: m < T, split at m
    have hm_lt : m < T := Nat.lt_of_not_ge hTm
    have hTsplit : T = m + (T - m) := (Nat.add_sub_cancel' hm_lt.le).symm
    have hsplit : ∑ t ∈ Finset.range T,
          (lawAt (doubleBarbell N alpha) t x 0 +
            lawAt (doubleBarbell N alpha) t x ((m' : ℕ) : ZMod N)) /
            (heavyWeight (t + 1) alpha + 1) =
        (∑ t ∈ Finset.range m,
          (lawAt (doubleBarbell N alpha) t x 0 +
            lawAt (doubleBarbell N alpha) t x ((m' : ℕ) : ZMod N)) /
            (heavyWeight (t + 1) alpha + 1)) +
        (∑ k ∈ Finset.range (T - m),
          (lawAt (doubleBarbell N alpha) (m + k) x 0 +
            lawAt (doubleBarbell N alpha) (m + k) x ((m' : ℕ) : ZMod N)) /
            (heavyWeight (m + k + 1) alpha + 1)) := by
      conv_lhs => rw [hTsplit, Finset.sum_range_add]
    rw [hsplit]
    have hpart1 : ∑ t ∈ Finset.range m,
          (lawAt (doubleBarbell N alpha) t x 0 +
            lawAt (doubleBarbell N alpha) t x ((m' : ℕ) : ZMod N)) /
            (heavyWeight (t + 1) alpha + 1) ≤
        1 + (m : ℝ) ^ (1 - alpha) / (1 - alpha) := by
      calc ∑ t ∈ Finset.range m,
            (lawAt (doubleBarbell N alpha) t x 0 +
              lawAt (doubleBarbell N alpha) t x ((m' : ℕ) : ZMod N)) /
              (heavyWeight (t + 1) alpha + 1)
          ≤ ∑ t ∈ Finset.range m, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hwpos : 0 < heavyWeight (t + 1) alpha + 1 := by
              linarith [heavyWeight_pos (t + 1) alpha]
            exact div_le_div_of_nonneg_right (boundary_prob_sum_le_one hN alpha t x) hwpos.le
        _ ≤ 1 + (m : ℝ) ^ (1 - alpha) / (1 - alpha) :=
            sum_inv_heavyWeight_succ_le halpha0 halpha1 m
    let w : ℕ → ℝ := fun k => 1 / (heavyWeight (m + k + 1) alpha + 1)
    let u : ℕ → ℝ := fun k => ∑ v, lawAt (doubleBarbell N alpha) (m + k) x v * arcQuadPot N v
    have hnn : Nonnegative (doubleBarbell N alpha) := doubleBarbell_nonnegative N alpha
    have hpm : PositiveMass (doubleBarbell N alpha) := fun s z =>
      mass_pos (doubleBarbell N alpha) (by norm_num) hnn
        (doubleBarbell_edgeLowerBound N alpha) s z
    have hw_nonneg : ∀ k, 0 ≤ w k := fun k => by
      dsimp [w]; linarith [heavyWeight_pos (m + k + 1) alpha,
        show 0 < 1 / (heavyWeight (m + k + 1) alpha + 1) by
          have := heavyWeight_pos (m + k + 1) alpha; positivity]
    have hw_anti : ∀ a b, a ≤ b → w b ≤ w a := fun a b hab =>
      inv_heavyWeight_add_one_antitone halpha0.le (m + a + 1) (m + b + 1) (by omega)
    have hu_nonneg : ∀ k, 0 ≤ u k := fun k => Finset.sum_nonneg fun v _ =>
      mul_nonneg (lawAt_nonneg (doubleBarbell N alpha) hnn hpm (m + k) x v) (arcQuadPot_nonneg N v)
    have hu_le : ∀ k, u k ≤ 1 / 4 := fun k => by
      calc u k ≤ ∑ v, lawAt (doubleBarbell N alpha) (m + k) x v * (1 / 4) := by
            refine Finset.sum_le_sum fun v _ => ?_
            exact mul_le_mul_of_nonneg_left (arcQuadPot_le_quarter hN v)
              (lawAt_nonneg (doubleBarbell N alpha) hnn hpm (m + k) x v)
        _ = (∑ v, lawAt (doubleBarbell N alpha) (m + k) x v) * (1 / 4) := (Finset.sum_mul _ _ _).symm
        _ = 1 / 4 := by rw [lawAt_sum (doubleBarbell N alpha) hpm (m + k) x, one_mul]
    have hquad_step : ∀ k,
        (lawAt (doubleBarbell N alpha) (m + k) x 0 +
          lawAt (doubleBarbell N alpha) (m + k) x ((m' : ℕ) : ZMod N)) /
          (heavyWeight (m + k + 1) alpha + 1) ≤
        4 * (m' : ℝ) * (w k * (u (k + 1) - u k)) + (2 / (m' : ℝ)) * w k := by
      intro k
      have hq := lawAt_doubleBarbell_boundary_le_quad hN alpha (m + k) x
      have hmul := mul_le_mul_of_nonneg_left hq (hw_nonneg k)
      have heq1 : w k * (lawAt (doubleBarbell N alpha) (m + k) x 0 +
          lawAt (doubleBarbell N alpha) (m + k) x ((m' : ℕ) : ZMod N)) =
          (lawAt (doubleBarbell N alpha) (m + k) x 0 +
            lawAt (doubleBarbell N alpha) (m + k) x ((m' : ℕ) : ZMod N)) /
            (heavyWeight (m + k + 1) alpha + 1) := by
        dsimp [w]; ring
      have heq2 : u (k + 1) = ∑ v, lawAt (doubleBarbell N alpha) (m + k + 1) x v * arcQuadPot N v := by
        dsimp [u]; rw [Nat.add_assoc]
      rw [heq1, ← heq2] at hmul
      linarith
    have hpart2_sum : ∑ k ∈ Finset.range (T - m),
          (lawAt (doubleBarbell N alpha) (m + k) x 0 +
            lawAt (doubleBarbell N alpha) (m + k) x ((m' : ℕ) : ZMod N)) /
            (heavyWeight (m + k + 1) alpha + 1) ≤
        4 * (m' : ℝ) * (∑ k ∈ Finset.range (T - m), w k * (u (k + 1) - u k)) +
          (2 / (m' : ℝ)) * (∑ k ∈ Finset.range (T - m), w k) := by
      calc ∑ k ∈ Finset.range (T - m),
            (lawAt (doubleBarbell N alpha) (m + k) x 0 +
              lawAt (doubleBarbell N alpha) (m + k) x ((m' : ℕ) : ZMod N)) /
              (heavyWeight (m + k + 1) alpha + 1)
          ≤ ∑ k ∈ Finset.range (T - m),
              (4 * (m' : ℝ) * (w k * (u (k + 1) - u k)) + (2 / (m' : ℝ)) * w k) :=
            Finset.sum_le_sum fun k _ => hquad_step k
        _ = 4 * (m' : ℝ) * (∑ k ∈ Finset.range (T - m), w k * (u (k + 1) - u k)) +
              (2 / (m' : ℝ)) * (∑ k ∈ Finset.range (T - m), w k) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have habel : ∑ k ∈ Finset.range (T - m), w k * (u (k + 1) - u k) ≤ (1 / 4) * w 0 :=
      sum_mul_sub_le hw_nonneg (fun t => hw_anti t (t + 1) (Nat.le_succ t))
        hu_nonneg hu_le (T - m)
    have hw0_bound : 4 * (m' : ℝ) * ((1 / 4) * w 0) ≤ (m : ℝ) ^ (1 - alpha) := by
      have hm'_le : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
      have hw0_le : w 0 ≤ (m : ℝ) ^ (-alpha) := by
        dsimp [w]
        have hm1 : 1 ≤ m := by omega
        have hmono : (1 : ℝ) / (heavyWeight (m + 0 + 1) alpha + 1) ≤
            1 / (heavyWeight m alpha + 1) :=
          inv_heavyWeight_add_one_antitone halpha0.le m (m + 0 + 1) (by omega)
        have hhw : heavyWeight m alpha = (m : ℝ) ^ alpha := heavyWeight_eq_rpow hm1 halpha0.le
        have hmrpos : 0 < (m : ℝ) ^ alpha := Real.rpow_pos_of_pos hmpos alpha
        calc 1 / (heavyWeight (m + 0 + 1) alpha + 1)
            ≤ 1 / (heavyWeight m alpha + 1) := hmono
          _ = 1 / ((m : ℝ) ^ alpha + 1) := by rw [hhw]
          _ ≤ 1 / (m : ℝ) ^ alpha := one_div_le_one_div_of_le hmrpos (by linarith)
          _ = (m : ℝ) ^ (-alpha) := by rw [Real.rpow_neg hmpos.le, one_div]
      calc 4 * (m' : ℝ) * ((1 / 4) * w 0)
          = (m' : ℝ) * w 0 := by ring
        _ ≤ (m : ℝ) * (m : ℝ) ^ (-alpha) := mul_le_mul hm'_le hw0_le (hw_nonneg 0) hmpos.le
        _ = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-alpha) := by rw [Real.rpow_one]
        _ = (m : ℝ) ^ (1 - alpha) := by rw [← Real.rpow_add hmpos, sub_eq_add_neg]
    have habel_term : 4 * (m' : ℝ) * (∑ k ∈ Finset.range (T - m), w k * (u (k + 1) - u k)) ≤
        (m : ℝ) ^ (1 - alpha) :=
      le_trans (mul_le_mul_of_nonneg_left habel (by positivity)) hw0_bound
    have hw_sum : ∑ k ∈ Finset.range (T - m), w k ≤ 1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha) := by
      have hshift_eq : ∑ k ∈ Finset.range (T - m), w k ≤
          ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1) := by
        have hsum_full : ∑ t ∈ Finset.range T, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1) =
            (∑ t ∈ Finset.range m, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1)) +
              ∑ k ∈ Finset.range (T - m), w k := by
          conv_lhs => rw [hTsplit, Finset.sum_range_add]
        have hnonneg1 : 0 ≤ ∑ t ∈ Finset.range m, (1 : ℝ) / (heavyWeight (t + 1) alpha + 1) :=
          Finset.sum_nonneg fun t _ => by
            have := heavyWeight_pos (t + 1) alpha; positivity
        linarith
      exact le_trans hshift_eq (sum_inv_heavyWeight_succ_le halpha0 halpha1 T)
    have hpart2 : ∑ k ∈ Finset.range (T - m),
          (lawAt (doubleBarbell N alpha) (m + k) x 0 +
            lawAt (doubleBarbell N alpha) (m + k) x ((m' : ℕ) : ZMod N)) /
            (heavyWeight (m + k + 1) alpha + 1) ≤
        (m : ℝ) ^ (1 - alpha) +
          (2 / (m' : ℝ)) * (1 + (T : ℝ) ^ (1 - alpha) / (1 - alpha)) :=
      le_trans hpart2_sum (add_le_add habel_term
        (mul_le_mul_of_nonneg_left hw_sum (by positivity)))
    linarith [hpart1, hpart2]

end EJP.Lib.FinGraph.Cycle