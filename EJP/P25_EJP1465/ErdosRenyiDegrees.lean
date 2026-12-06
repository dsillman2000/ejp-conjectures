module

public import EJP.P25_EJP1465.State
public import EJP.Lib.FinGraph.ErdosRenyi
public import Mathlib.Analysis.SpecialFunctions.Exp

public section

namespace EJP.P25_EJP1465

open EJP.Lib.Probability EJP.Lib.FinGraph

/-!
# Minimum degree of the Erdős–Rényi graph (Lemma 6.5)

For constant $p\in(0,1)$ and $\varepsilon>0$, the Erdős–Rényi graph $G(N,p)$ has minimum degree at
least $(p-\varepsilon)N$ with probability tending to $1$. The proof is a Chernoff bound for each
vertex degree (a $\mathrm{Bin}(N-1,p)$ variable) followed by a union bound over the $N$ vertices.
-/

namespace State

/-- The edges of $K_N$ incident to the vertex `v`. -/
@[expose] def incidentEdges (N : ℕ) (v : Fin N) : Finset (Sym2 (Fin N)) :=
  (completeEdges N).filter (fun e => v ∈ e)

theorem incidentEdges_subset (N : ℕ) (v : Fin N) : incidentEdges N v ⊆ completeEdges N :=
  Finset.filter_subset _ _

/-- Each vertex of $K_N$ is incident to $N-1$ edges. -/
theorem incidentEdges_card (N : ℕ) (v : Fin N) : (incidentEdges N v).card = N - 1 := by
  have h : incidentEdges N v = (Finset.univ.erase v).image (fun w => s(v, w)) := by
    ext e
    simp only [incidentEdges, completeEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨hd, hv⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact ⟨w, ⟨fun h => hd (by simp [h]), trivial⟩, rfl⟩
    · rintro ⟨w, ⟨hw, -⟩, rfl⟩
      exact ⟨by simpa using Ne.symm hw, Sym2.mem_mk_left _ _⟩
  rw [h, Finset.card_image_of_injective _ (fun a b hab => Sym2.congr_right.mp hab)]
  simp

end State

/-- The error exponent used in the minimum-degree bound: with $\delta=\min(\varepsilon,1)$,
the failure probability is at most $N e^{\delta-\delta^2N/2}$. -/
noncomputable def erDegreeError (ε : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * Real.exp (min ε 1 - (min ε 1) ^ 2 * N / 2)

/-- Quantitative form of Lemma 6.5: for every `N ≥ 1`, all vertex degrees (counted inside `K_N`)
are at least $(p-\varepsilon)N$ with probability at least `1 - erDegreeError ε N`. -/
theorem erPMF_min_degree_ge_one_sub (p ε : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) :
    ∀ᶠ N in Filter.atTop,
      1 - erDegreeError ε N ≤
        massOf (erPMF (State.completeEdges N) p hp0.le hp1.le)
          (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
            ∀ v : Fin N, (p - ε) * N ≤
              ((E.filter (· ∈ State.incidentEdges N v)).card : ℝ))) := by
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  set l := min ε 1 with hl
  have hl0 : 0 < l := lt_min hε one_pos
  have hl1 : l ≤ 1 := min_le_right _ _
  have hle : l ≤ ε := min_le_left _ _
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have key := erPMF_min_incidence_ge (State.completeEdges N) p hp0.le hp1.le
    (State.incidentEdges N) (State.incidentEdges_subset N) (N - 1)
    (State.incidentEdges_card N) ((p - ε) * N) l hl0.le
  have hcard : (Fintype.card (Fin N) : ℝ) = N := by simp
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by push_cast [Nat.cast_sub hN]; ring
  rw [hcard, hcast] at key
  have hE : l * ((p - ε) * N) - ((N : ℝ) - 1) * p * (l - l ^ 2 / 2) ≤
      l - l ^ 2 * N / 2 := by
    have h1 : l * ((p - ε) * N) ≤ l * ((p - l) * N) := by
      have : 0 ≤ l * (ε - l) * N := by
        have := sub_nonneg.2 hle
        positivity
      nlinarith
    have h2 : l * ((p - l) * N) - ((N : ℝ) - 1) * p * (l - l ^ 2 / 2) - (l - l ^ 2 * N / 2) =
        -((1 - p) * (l ^ 2 * N / 2)) - (1 - p) * l - p * l ^ 2 / 2 := by ring
    have h3 : 0 ≤ (1 - p) * (l ^ 2 * N / 2) + (1 - p) * l + p * l ^ 2 / 2 := by
      have : 0 < 1 - p := by linarith
      positivity
    linarith
  have hmul : (N : ℝ) * Real.exp (l * ((p - ε) * N) - ((N : ℝ) - 1) * p * (l - l ^ 2 / 2)) ≤
      erDegreeError ε N := by
    unfold erDegreeError
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hE) (by positivity)
  refine le_trans (sub_le_sub_left hmul 1) ?_
  convert key using 3

/-- Lemma 6.5 (Erdős–Rényi degrees): for constant `p ∈ (0,1)` and `ε > 0`, the minimum degree of
`G(N,p)` is at least $(p-\varepsilon)N$ with probability tending to $1$. -/
theorem erPMF_min_degree_ge_tendsto (p ε : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ => massOf (erPMF (State.completeEdges N) p hp0.le hp1.le)
          (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
            ∀ v : Fin N, (p - ε) * N ≤
              ((E.filter (· ∈ State.incidentEdges N v)).card : ℝ))))
      Filter.atTop (nhds 1) := by
  set l := min ε 1 with hl
  have hl0 : 0 < l := lt_min hε one_pos
  set d := l ^ 2 / 2 with hd
  have hd0 : 0 < d := by positivity
  -- the error term tends to zero
  have hx : Filter.Tendsto (fun N : ℕ => d * (N : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hd0 tendsto_natCast_atTop_atTop
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
  have h1 := h0.const_mul (Real.exp l / d)
  have herr : Filter.Tendsto (fun N : ℕ => erDegreeError ε N) Filter.atTop (nhds 0) := by
    rw [mul_zero] at h1
    refine h1.congr (fun N => ?_)
    unfold erDegreeError
    simp only [Function.comp, pow_one]
    rw [show min ε 1 - (min ε 1) ^ 2 * (N : ℝ) / 2 = l + -(d * N) by rw [hd]; ring,
      Real.exp_add]
    field_simp
  have hlow : Filter.Tendsto (fun N : ℕ => 1 - erDegreeError ε N) Filter.atTop (nhds 1) := by
    simpa using herr.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · exact erPMF_min_degree_ge_one_sub p ε hp0 hp1 hε
  · exact Filter.Eventually.of_forall (fun N => by
      have h := massOf_le_massOf (erPMF (State.completeEdges N) p hp0.le hp1.le)
        (Finset.subset_univ (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
          ∀ v : Fin N, (p - ε) * N ≤
            ((E.filter (· ∈ State.incidentEdges N v)).card : ℝ))))
      rwa [massOf_univ] at h)

end EJP.P25_EJP1465
