module

public import EJP.P25_EJP1465.EpochScheduleDrift

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace EJP.P25_EJP1465

/-!
# Budget arithmetic for the scheduled drift bounds

Reusable inequalities comparing a `γs(k+1)`-proportional drift term with the Gronwall
budget `γs k p0 N α`. The key input is `L = α εg C(N,2)` and `C(N,2) ≤ N²/2`, which makes
every such term a small multiple of the budget once `p0 ≥ ε` and `(1+α)² ≤ 2`.
-/

/-- A term `c·E·L/(N·η(1−η))` with `E = γs(k+1) = G(1+α)²` is at most
`2c εg/(η(1−η)ε)` times the budget `G p0 N α`. -/
theorem budget_term_linear {c E G L N α εg η ε C p0 : ℝ}
    (hc : 0 ≤ c) (hG : 0 ≤ G) (hE : E = G * (1 + α) ^ 2) (hα0 : 0 ≤ α)
    (hα2 : (1 + α) ^ 2 ≤ 2) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hεg0 : 0 < εg) (hN0 : 0 < N)
    (hαdef : α = L / (εg * C)) (hC0 : 0 < C) (hCle : C ≤ N ^ 2 / 2)
    (hp0 : ε ≤ p0) :
    c * E * L / (N * η * (1 - η)) ≤
      (2 * c * εg / (η * (1 - η) * ε)) * (G * p0 * N * α) := by
  have hη : 0 < η * (1 - η) := mul_pos hη0 (by linarith)
  have hGα : 0 ≤ G * α := mul_nonneg hG hα0
  have hLeq : L = α * (εg * C) := by
    rw [hαdef]
    field_simp
  rw [hE, hLeq]
  have hkey : c * (G * (1 + α) ^ 2) * (α * (εg * C)) / (N * η * (1 - η)) =
      (c * (1 + α) ^ 2 * εg * C / (N * η * (1 - η))) * (G * α) := by ring
  rw [hkey]
  have hcoef : 0 ≤ G * α := hGα
  have hred : (1 + α) ^ 2 * C * ε ≤ 2 * p0 * N ^ 2 := by
    have h1 : (1 + α) ^ 2 * C ≤ 2 * (N ^ 2 / 2) := by nlinarith [hα2, hCle]
    nlinarith [h1, hp0, hε0.le]
  have htarget : c * (1 + α) ^ 2 * εg * C / (N * η * (1 - η)) ≤
      2 * c * εg / (η * (1 - η) * ε) * (p0 * N) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hred
      (show 0 ≤ c * εg * (η * (1 - η)) by positivity)]
  calc (c * (1 + α) ^ 2 * εg * C / (N * η * (1 - η))) * (G * α)
      ≤ (2 * c * εg / (η * (1 - η) * ε) * (p0 * N)) * (G * α) :=
        mul_le_mul_of_nonneg_right htarget hcoef
    _ = (2 * c * εg / (η * (1 - η) * ε)) * (G * p0 * N * α) := by ring

/-- A term `c·E·L/(ε·N·η(1−η))` is at most `2c εg/(ε²η(1−η))` times the budget. -/
theorem budget_term_linear_eps {c E G L N α εg η ε C p0 : ℝ}
    (hc : 0 ≤ c) (hG : 0 ≤ G) (hE : E = G * (1 + α) ^ 2) (hα0 : 0 ≤ α)
    (hα2 : (1 + α) ^ 2 ≤ 2) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hεg0 : 0 < εg) (hN0 : 0 < N)
    (hαdef : α = L / (εg * C)) (hC0 : 0 < C) (hCle : C ≤ N ^ 2 / 2)
    (hp0 : ε ≤ p0) :
    c * E * L / (ε * N * η * (1 - η)) ≤
      (2 * c * εg / (ε * η * (1 - η) * ε)) * (G * p0 * N * α) := by
  have hη : 0 < η * (1 - η) := mul_pos hη0 (by linarith)
  have hGα : 0 ≤ G * α := mul_nonneg hG hα0
  have hLeq : L = α * (εg * C) := by
    rw [hαdef]
    field_simp
  rw [hE, hLeq]
  have hkey : c * (G * (1 + α) ^ 2) * (α * (εg * C)) / (ε * N * η * (1 - η)) =
      (c * (1 + α) ^ 2 * εg * C / (ε * N * η * (1 - η))) * (G * α) := by ring
  rw [hkey]
  have hred : (1 + α) ^ 2 * C * ε ≤ 2 * p0 * N ^ 2 := by
    have h1 : (1 + α) ^ 2 * C ≤ 2 * (N ^ 2 / 2) := by nlinarith [hα2, hCle]
    nlinarith [h1, hp0, hε0.le]
  have htarget : c * (1 + α) ^ 2 * εg * C / (ε * N * η * (1 - η)) ≤
      2 * c * εg / (ε * η * (1 - η) * ε) * (p0 * N) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hred
      (show 0 ≤ c * εg * (η * (1 - η)) by positivity)]
  calc (c * (1 + α) ^ 2 * εg * C / (ε * N * η * (1 - η))) * (G * α)
      ≤ (2 * c * εg / (ε * η * (1 - η) * ε) * (p0 * N)) * (G * α) :=
        mul_le_mul_of_nonneg_right htarget hGα
    _ = (2 * c * εg / (ε * η * (1 - η) * ε)) * (G * p0 * N * α) := by ring

end EJP.P25_EJP1465
