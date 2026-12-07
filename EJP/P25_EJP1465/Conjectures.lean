module

public import Mathlib.Order.LiminfLimsup
public import EJP.P25_EJP1465.PartialResults

public section

namespace EJP.P25_EJP1465

open Filter

/-!
# The open conjectures, as propositions (P25_EJP1465)

This module states Conjectures 4.1 and 4.2 of Eichhorn–Hermann–Seiler (with the
corrected survival series `S`) as `Prop`-valued definitions. Nothing here asserts
them: both remain **open**, and no axiom or `sorry` is used. Only the literal
printed Conjecture 4.2 (with the typo series `b` and exponent `(j+1)^2`) is
refuted; see `literal_conj_4_2_false` in `PartialResults`.

The main result is a reduction of the pair of conjectures to a single lower bound
on the `liminf` of the connected-consensus probability `probC`, which is the
formal attack surface for future work. The eventual (`ε`-form) version
`conj_4_1_and_4_2_of_eventually_ge_probC` matches the shape of
`theorem_3_1_eventually_ge`.
-/

/-- **Conjecture 4.1** (EHS p. 8), as a proposition: for fixed `q`, the probability of
disconnected consensus `B_N` tends to `0` as `N → ∞`.

The hypotheses `0 ≤ q` and `q ≤ 1` are carried as arguments because `probB` is defined
for `q ∈ [0,1]`; the statement does not depend on the particular proofs. Outside `[0,1]`
one of the binders is uninhabited, so the proposition is vacuous; the reduction below is
stated for `q ∈ (0,1)`. -/
def Conjecture_4_1 (q : ℝ) : Prop :=
  ∀ (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
    Filter.Tendsto (fun N : ℕ => probB N q hq0 hq1) Filter.atTop (nhds 0)

/-- **Conjecture 4.2, corrected form** (EHS p. 9, with the series `S` of odd Dirichlet
modes), as a proposition: `P(A_N) → S(q / (2(1-q)))`.

The printed series `b` with exponent `(j+1)^2` is deliberately not used: the literal
printed statement is false at `q = 1/2` (`literal_conj_4_2_false`). As with Conjecture 4.1,
the hypothesis binders make the proposition vacuous outside `[0,1]`; the reduction below is
stated for `q ∈ (0,1)`. -/
def Conjecture_4_2_corrected (q : ℝ) : Prop :=
  ∀ (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
    Filter.Tendsto (fun N : ℕ => probA N q hq0 hq1) Filter.atTop
      (nhds (S (q / (2 * (1 - q)))))

/-- **Reduction of Conjectures 4.1 and 4.2 to a single `liminf` bound.**
For `q ∈ (0,1)`, the two conjectures hold if and only if
`1 - S(q/(2(1-q))) ≤ liminf_N probC N q`.

The forward direction uses the terminal partition `probA + probB + probC = 1`. The
converse combines the all-`N` Theorem 3.1 (`theorem_3_1_all_N`) with the partition
and the nonnegativity of `probB`: from `liminf probC ≥ 1 - S` we get
`probA → S` and then `probB → 0`. -/
theorem conj_4_1_and_4_2_iff_liminf_probC (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (Conjecture_4_1 q ∧ Conjecture_4_2_corrected q) ↔
      1 - S (q / (2 * (1 - q))) ≤
        Filter.liminf (fun N : ℕ => probC N q hq0.le hq1.le) Filter.atTop := by
  have hpart : ∀ N : ℕ, probA N q hq0.le hq1.le + probB N q hq0.le hq1.le +
      probC N q hq0.le hq1.le = 1 := fun N => prob_partition (N := N) q hq0 hq1
  have hbddC : IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ => probC N q hq0.le hq1.le) :=
    isBoundedUnder_of ⟨0, fun N => probC_nonneg N q hq0.le hq1.le⟩
  constructor
  · rintro ⟨h41, h42⟩
    have hA := h42 hq0.le hq1.le
    have hB := h41 hq0.le hq1.le
    have hC : Filter.Tendsto (fun N : ℕ => probC N q hq0.le hq1.le) Filter.atTop
        (nhds (1 - S (q / (2 * (1 - q))))) := by
      have hlim : Filter.Tendsto
          (fun N : ℕ => 1 - probA N q hq0.le hq1.le - probB N q hq0.le hq1.le)
          Filter.atTop (nhds (1 - S (q / (2 * (1 - q))))) := by
        simpa using (tendsto_const_nhds.sub hA).sub hB
      refine hlim.congr' ?_
      filter_upwards with N
      have := hpart N
      linarith
    rw [hC.liminf_eq]
  · intro hC
    have hCε : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        1 - S (q / (2 * (1 - q))) - ε ≤ probC N q hq0.le hq1.le := by
      intro ε hε
      have hlt : 1 - S (q / (2 * (1 - q))) - ε <
          Filter.liminf (fun N : ℕ => probC N q hq0.le hq1.le) Filter.atTop := by
        linarith
      exact (Filter.eventually_lt_of_lt_liminf hlt hbddC).mono fun N hN => le_of_lt hN
    have hA : Filter.Tendsto (fun N : ℕ => probA N q hq0.le hq1.le) Filter.atTop
        (nhds (S (q / (2 * (1 - q))))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hAε := theorem_3_1_eventually_ge_all_N q hq0 hq1 (half_pos hε)
      have hCε' := hCε (ε / 2) (half_pos hε)
      filter_upwards [hAε, hCε'] with N hA1 hC1
      have hpartN := hpart N
      have hBnn := probB_nonneg N q hq0.le hq1.le
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hB : Filter.Tendsto (fun N : ℕ => probB N q hq0.le hq1.le) Filter.atTop
        (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε4 : 0 < ε / 4 := by positivity
      have hAε := theorem_3_1_eventually_ge_all_N q hq0 hq1 hε4
      have hCε' := hCε (ε / 4) hε4
      filter_upwards [hAε, hCε'] with N hA1 hC1
      have hpartN := hpart N
      have hBnn := probB_nonneg N q hq0.le hq1.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hBnn]
      linarith
    exact ⟨fun _ _ => hB, fun _ _ => hA⟩

/-- **Eventual form of the reduction.** If for every `ε > 0` the connected-consensus
probability is eventually above `1 - S(q/(2(1-q))) - ε`, then both Conjecture 4.1 and
the corrected Conjecture 4.2 hold. This is the `ε`-eventually target matching
`theorem_3_1_eventually_ge`. -/
theorem conj_4_1_and_4_2_of_eventually_ge_probC (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop,
      1 - S (q / (2 * (1 - q))) - ε ≤ probC N q hq0.le hq1.le) :
    Conjecture_4_1 q ∧ Conjecture_4_2_corrected q := by
  refine (conj_4_1_and_4_2_iff_liminf_probC q hq0 hq1).mpr ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev := h ε hε
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => probC N q hq0.le hq1.le) :=
    isBoundedUnder_of ⟨1, fun N => probC_le_one N q hq0 hq1⟩
  have := le_liminf_of_le hbdd.isCoboundedUnder_ge hev
  linarith

end EJP.P25_EJP1465
