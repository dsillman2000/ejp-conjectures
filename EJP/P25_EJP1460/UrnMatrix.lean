module

public import EJP.P25_EJP1460.UrnProcess
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

public section

namespace EJP.P25_EJP1460

open MeasureTheory
open scoped ENNReal

/-!
# The urn expectation matrix

The expectation matrix `M` of the branching process `Z` (Section 3 of
Blanc-Renaudie–Cazaux–Conchon-Kerjan–Lions–Singh, EJP 31 (2026), article 23):
`M_{i,k}` is the expected number of children of type `k` of a particle of type `i`,
equivalently `E[∑_{ℓ=1}^{N_i} 1{Y_i^ℓ = k}]` (definitions (2.5)–(2.6), p. 10).

The left eigenvector `f(k) = ρ^{-k}` and the identity
`f M = (ν̄ / (ρ - ν̄ - 1)) f` (Corollary 3.5, p. 17) are the next targets.
-/

/-- `M_{i,k}`: expected number of type-`k` children of a type-`i` particle. -/
@[expose] noncomputable def urnMatrixEntry (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i k : ℕ) :
    ℝ≥0∞ :=
  ∫⁻ x, (∑ ℓ ∈ Finset.Icc 1 (urnColorsAtZeroTime x i),
      if urnDrawCountAtZeroTime x i ℓ = k then 1 else 0) ∂(urnTrajectory ρ hρ ν)


/-- The Proposition 3.4 closed form at `s = 1/ρ` reduces to the Corollary 3.5 factor. -/
theorem closedForm_at_inv_rho {ρ νMean : ℝ} (hρ : 0 < ρ) (hρν : νMean + 1 < ρ) (k : ℕ) :
    νMean * ρ ^ 2 * (1 / ρ) /
        ((ρ - νMean - ρ * (1 / ρ)) * (ρ + 1 - ρ * (1 / ρ))) *
        (1 / (ρ + 1 - ρ * (1 / ρ))) ^ k =
      νMean / (ρ - νMean - 1) * ρ⁻¹ ^ k := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hden : ρ - νMean - 1 ≠ 0 := by linarith
  have hρk : ρ ^ k ≠ 0 := pow_ne_zero k hρ0
  field_simp [hρ0, hden, hρk]
  ring

/-- **Corollary 3.5 (summability)**: For `νMean + 1 < ρ`, the left-eigenvector series
`∑' i, ρ⁻¹ ^ i * M_{i,k}` is summable. -/
theorem urnMatrixEntry_toReal_summable {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) + 1 < ρ) (k : ℕ) :
    Summable fun i : ℕ => ρ⁻¹ ^ i * (urnMatrixEntry ρ hρ ν i k).toReal := by
  have hs0 : 0 < 1 / ρ := div_pos one_pos hρ
  have hs1 : 1 / ρ < (ρ - ∑' j : ℕ, (j : ℝ) * (ν j).toReal) / ρ :=
    div_lt_div_of_pos_right (by linarith) hρ
  simpa only [one_div, urnMatrixEntry] using
    urn_genFun_summable hρ hν_summ (by linarith) hs0 hs1 k

/-- **Corollary 3.5**: `f(k) = ρ⁻¹ ^ k` is a left eigenvector of `M` with eigenvalue
`νMean / (ρ - νMean - 1)` when `νMean + 1 < ρ`. -/
theorem urnMatrix_left_eigenvector {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) + 1 < ρ) (k : ℕ) :
    (∑' i : ℕ, ρ⁻¹ ^ i * (urnMatrixEntry ρ hρ ν i k).toReal) =
      (∑' j : ℕ, (j : ℝ) * (ν j).toReal) /
        (ρ - (∑' j : ℕ, (j : ℝ) * (ν j).toReal) - 1) * ρ⁻¹ ^ k := by
  have hs0 : 0 < 1 / ρ := div_pos one_pos hρ
  have hs1 : 1 / ρ < (ρ - ∑' j : ℕ, (j : ℝ) * (ν j).toReal) / ρ :=
    div_lt_div_of_pos_right (by linarith) hρ
  have hgf := urn_genFun_eq hρ hν_summ (by linarith) hs0 hs1 k
  simpa only [one_div, urnMatrixEntry] using hgf.trans (closedForm_at_inv_rho hρ hρν k)

end EJP.P25_EJP1460
