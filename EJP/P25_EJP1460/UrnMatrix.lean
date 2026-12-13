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

end EJP.P25_EJP1460
