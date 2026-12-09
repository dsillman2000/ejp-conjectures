module

public import EJP.P25_EJP1465.EpochGatedDrift
public import EJP.P25_EJP1465.EpochStopped

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace EJP.P25_EJP1465

/-!
# The gated edge-bias estimate (paper Lemma B.2), as a named hypothesis

The epoch Gronwall closes once the per-epoch drift is a small fraction of `N`
(`EpochGatedDrift.geometric_schedule_gronwall`). What is missing is the estimate that
supplies that fraction: the average of the discordant adjacency over an epoch is close to
the uniform density matrix. This is the paper's edge-bias lemma, whose proof rests on the
fast spatial mixing lemma (Lemma B.1). It is *not* a consequence of `GoodGraph` alone:
`GoodGraph` controls `A - pJ`, while the drift involves the Hadamard product of `A - pJ`
with the discordant-edge mask, and that product is not bounded by `‖A - pJ‖`.

This file names the estimate so the remaining Part B frontier is a single `Prop`.
-/

/-- **Gated edge-bias estimate (paper Lemma B.2).** On the support of the stopped path
distribution, the gated drift is at most `N / (C (K+1))` in operator norm and per vertex.
The constant `C` is chosen large enough to absorb the `p(s0) ≥ ε` factor and the absolute
constants of the estimate. -/
@[expose] def GatedEpochDriftBound (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε η γ γt : ℝ) (N K L : ℕ) (C : ℝ) (s0 : State N) : Prop :=
  ∀ ω ∈ (EJP.Lib.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support,
    StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q L
      ((N : ℝ) / (C * ((K : ℝ) + 1))) ((N : ℝ) / (C * ((K : ℝ) + 1))) ω

/-- Elimination form: the named estimate is exactly the stopped drift control at the
gated scale. -/
theorem gatedEpochDriftBound_elim {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} {N K L : ℕ} {C : ℝ} {s0 : State N}
    (h : GatedEpochDriftBound q hq0 hq1 ε η γ γt N K L C s0)
    {ω : Fin (L + 1) → State N}
    (hω : ω ∈ (EJP.Lib.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support) :
    StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q L
      ((N : ℝ) / (C * ((K : ℝ) + 1))) ((N : ℝ) / (C * ((K : ℝ) + 1))) ω :=
  h ω hω

end EJP.P25_EJP1465
