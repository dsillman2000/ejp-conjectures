module

public import EJP.P25_EJP1465.EpochScheduleInstantiate
public import EJP.P25_EJP1465.EpochDriftMassSharp

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace EJP.P25_EJP1465

/-!
# Drift instantiation at the scheduled envelope

Thresholds for the five drift components, the `ΔA`/`Δd` expressions at `E_k`, and the
drift mass bound. Small `N` is absorbed into an indicator, so the statement is total.
-/

/-- The `φφᵀ` Freedman threshold. -/
noncomputable def schedTPhi (q : ℝ) (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  8 * Real.sqrt (phiVarBudget N (L N) q * Real.log (N : ℝ))

/-- The matrix `μφ` Freedman threshold. -/
noncomputable def schedTMu (q ε η : ℝ) (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  8 * Real.sqrt (muPhiVarBudget N (L N) q ε η * Real.log (N : ℝ))

/-- The coordinate `μφ` threshold (before the `(1−q)/(qN)` scaling). -/
noncomputable def schedTMuC (q ε η : ℝ) (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  8 * Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 * (L N : ℝ) /
      (q * (N : ℝ) ^ 3) * Real.log (N : ℝ)) /
    ((1 - q) / (q * (N : ℝ)))

/-- The μ-stability threshold. -/
noncomputable def schedDMu (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  8 * Real.sqrt ((L N : ℝ) * (4 / (N : ℝ)) ^ 2 * Real.log (N : ℝ))

/-- The uniform Duhamel threshold, evaluated at the envelope `γt`. -/
noncomputable def schedTW (q γt : ℝ) (N : ℕ) : ℝ :=
  8 * Real.sqrt ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) * Real.log (N : ℝ))

/-- The `ΔA` expression of `mass_badDrift_le` at `(γ, γt, L, N)`. -/
noncomputable def schedDeltaA (q ε η γ γt : ℝ) (L N : ℕ) (tφ tμ : ℝ) : ℝ :=
  12 * (1 - q) / q + tφ + 2 * tμ
    + 16 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η))
    + 16 * (1 - q) * (L : ℝ) * (1 + γt) / ((N : ℝ) ^ 2 * η * (1 - η))
    + 16 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
    + 8 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
    + 16 * (1 - q) * (γ + 1 / (N : ℝ)) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ))

/-- The `Δd` expression of `mass_badDrift_le` at `(γ, γt, L, N)`. -/
noncomputable def schedDeltaD (q ε η γ γt : ℝ) (L N : ℕ) (tμc tW : ℝ) : ℝ :=
  4 * (1 - q) / q + (1 - q) / q * tμc
    + 8 * (1 - q) * γt * (L : ℝ) / ((N : ℝ) * η * (1 - η))
    + 32 * (1 - q) * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) *
        (L : ℝ) / (ε * (N : ℝ) * η * (1 - η))
    + 32 * (1 - q) * (2 + γt) / (ε * q * η * (1 - η))
    + 512 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q)
    + 8 * (1 - q) * (L : ℝ) * tW / (ε * (N : ℝ) ^ 2 * η * (1 - η))
    + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
    + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
    + 16 * (1 - q) * (γ + 1 / (N : ℝ)) * (L : ℝ) / ((N : ℝ) * η * (1 - η))

/-- The total drift error at the envelope `γtmax`. -/
noncomputable def schedErrDrift (q ε η γtmax : ℝ) (L : ℕ → ℕ) (N : ℕ)
    (tφ tμ tμc δμ tW : ℝ) : ℝ :=
  errPhi N (L N) q tφ + errMuMatrix N (L N) q ε η tμ
    + (N : ℝ) * errMuCoord N (L N) q ε η (((1 - q) / (q * (N : ℝ))) * tμc)
    + errMuStab N (L N) δμ
    + errDuhamel N (L N) q γtmax tW

/-- The uniform Duhamel error is monotone in the envelope `γt`. -/
theorem errDuhamel_mono {N L : ℕ} {q γt γt' tW : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hγt0 : 0 ≤ γt) (htW : 0 < tW) (h : γt ≤ γt') :
    errDuhamel N L q γt tW ≤ errDuhamel N L q γt' tW := by
  unfold errDuhamel
  have hqpos : 0 < q * (1 - q) := mul_pos hq (by linarith)
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNq : 0 ≤ (N : ℝ) / (q * (1 - q)) := div_nonneg hN0 hqpos.le
  have h1t : 0 ≤ 1 + γt := by linarith
  have h1t' : 0 ≤ 1 + γt' := by linarith
  have hbase : (64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) ≤
      (64 * (1 + γt')) ^ 2 * (N : ℝ) / (q * (1 - q)) := by
    gcongr
  have hjump : (64 * (1 + γt)) * tW / 3 ≤ (64 * (1 + γt')) * tW / 3 := by
    have h1 : (64 * (1 + γt)) / 3 ≤ (64 * (1 + γt')) / 3 := by linarith
    calc (64 * (1 + γt)) * tW / 3 = ((64 * (1 + γt)) / 3) * tW := by ring
      _ ≤ ((64 * (1 + γt')) / 3) * tW := mul_le_mul_of_nonneg_right h1 htW.le
      _ = (64 * (1 + γt')) * tW / 3 := by ring
  have hden : (64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
        (64 * (1 + γt)) * tW / 3 ≤
      (64 * (1 + γt')) ^ 2 * (N : ℝ) / (q * (1 - q)) +
        (64 * (1 + γt')) * tW / 3 := add_le_add hbase hjump
  have hden0 : 0 < (64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
      (64 * (1 + γt)) * tW / 3 := by
    have hbase0 : 0 ≤ (64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) := by positivity
    have hjpos : 0 < (64 * (1 + γt)) * tW / 3 := by positivity
    linarith
  have h2den0 : 0 < 2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
      (64 * (1 + γt)) * tW / 3) := by positivity
  have h2den : 2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
        (64 * (1 + γt)) * tW / 3) ≤
      2 * ((64 * (1 + γt')) ^ 2 * (N : ℝ) / (q * (1 - q)) +
        (64 * (1 + γt')) * tW / 3) := by linarith
  have hinv : (2 * ((64 * (1 + γt')) ^ 2 * (N : ℝ) / (q * (1 - q)) +
        (64 * (1 + γt')) * tW / 3))⁻¹ ≤
      (2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
        (64 * (1 + γt)) * tW / 3))⁻¹ :=
    by simpa [one_div] using one_div_le_one_div_of_le h2den0 h2den
  have hexp : Real.exp (-(tW ^ 2) /
        (2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
          (64 * (1 + γt)) * tW / 3))) ≤
      Real.exp (-(tW ^ 2) /
        (2 * ((64 * (1 + γt')) ^ 2 * (N : ℝ) / (q * (1 - q)) +
          (64 * (1 + γt')) * tW / 3))) := by
    apply Real.exp_le_exp.mpr
    have ha : -(tW ^ 2) ≤ 0 := by nlinarith [sq_nonneg tW]
    calc -(tW ^ 2) /
          (2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
            (64 * (1 + γt)) * tW / 3))
        = (-(tW ^ 2)) *
            (2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
              (64 * (1 + γt)) * tW / 3))⁻¹ := by ring
      _ ≤ (-(tW ^ 2)) *
            (2 * ((64 * (1 + γt')) ^ 2 * (N : ℝ) / (q * (1 - q)) +
              (64 * (1 + γt')) * tW / 3))⁻¹ :=
          mul_le_mul_of_nonpos_left hinv ha
      _ = -(tW ^ 2) /
            (2 * ((64 * (1 + γt')) ^ 2 * (N : ℝ) / (q * (1 - q)) +
              (64 * (1 + γt')) * tW / 3)) := by ring
  have hpre : 0 ≤ (N : ℝ) * ((L : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num)) hpre

/-- **Drift mass bound at the scheduled envelope**, with the envelope `γt ≤ γtmax`. -/
theorem mass_bDrift_sched {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt γtmax : ℝ} (hF : External.DiscreteMatrixFreedmanStatement)
    (hq : 0 < q) (hq1lt : q < 1) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt) (hγ : γ ≤ η * (1 - η) / 16)
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ)) (hγt_le : γt ≤ γtmax)
    (s0 : State N) (hμ0 : |stateMeanSpin s0| ≤ 1 - 2 * η * (1 - η))
    {tφ tμ tμc δμ tW : ℝ}
    (htφ : 0 < tφ) (htμ : 0 < tμ) (htμc : 0 < tμc) (hδμ : 0 < δμ)
    (hδμ_le : δμ ≤ η * (1 - η) / 16) (htW : 0 < tW)
    (L : ℕ → ℕ) :
    EJP.Lib.Probability.massOf
      (EJP.Lib.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) (L N) s0)
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q (L N)
          (schedDeltaA q ε η γ γt (L N) N tφ tμ)
          (schedDeltaD q ε η γ γt (L N) N tμc tW) ω))
      ≤ schedErrDrift q ε η γtmax L N tφ tμ tμc δμ tW := by
  have hmain :
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q (L N)
            (schedDeltaA q ε η γ γt (L N) N tφ tμ)
            (schedDeltaD q ε η γ γt (L N) N tμc tW) ω))
        ≤ errDrift N (L N) q γt ε η tφ tμ tμc δμ tW := by
    simpa [schedDeltaA, schedDeltaD] using
      (mass_badDrift_le (N := N) (L := L N) (q := q) (γ := γ) (γt := γt)
        (ε := ε) (η := η) hF hq0 hq1 hq hq1lt hN hε0 hη0 hη1 hγ0 hγt0 hγ
        hNbig s0 hμ0 htφ htμ htμc hδμ hδμ_le htW)
  refine hmain.trans ?_
  unfold schedErrDrift errDrift
  have hduh := errDuhamel_mono (N := N) (L := L N) (q := q) (tW := tW)
    hq hq1lt hγt0 htW hγt_le
  linarith

end EJP.P25_EJP1465
