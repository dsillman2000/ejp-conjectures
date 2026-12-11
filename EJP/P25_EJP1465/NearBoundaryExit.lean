module

public import EJP.P25_EJP1465.EpochCut
public import EJP.P25_EJP1465.Delayed
public import EJP.P25_EJP1465.DenseConsensus
public import EJP.P25_EJP1465.EpochBootstrap

open scoped BigOperators

public section

namespace EJP.P25_EJP1465

/-!
# Near-boundary exit: deterministic deletion bridges

If `t` is obtained from a good dense graph `s` by deleting edges, the surviving graph `t`
is connected as soon as no vertex loses too many incident edges. This module isolates the
deterministic core of the Part C near-boundary exit; the probabilistic per-vertex deletion
bounds are proved elsewhere.
-/

namespace State

/-- Membership in `incidentEdges` for a complete-graph edge. -/
theorem mem_incidentEdges_iff {N : ℕ} {v : Fin N} {e : Sym2 (Fin N)}
    (he : e ∈ completeEdges N) : e ∈ incidentEdges N v ↔ v ∈ e := by
  simp [incidentEdges, he]

/-- A cut edge of `s` has exactly one endpoint in `S`, and that endpoint is joined to it
by a complete-graph edge. -/
theorem exists_endpoint_mem_cutEdges {N : ℕ} {s : State N} {S : Finset (Fin N)}
    {e : Sym2 (Fin N)} (he : e ∈ s.cutEdges S) :
    ∃ v ∈ S, e ∈ completeEdges N ∧ v ∈ e := by
  classical
  revert he
  induction e using Sym2.ind with
  | _ x y =>
    intro he
    change s(x, y) ∈ EJP.Lib.FinGraph.cutEdges s.toSimpleGraph S at he
    rw [EJP.Lib.FinGraph.mem_cutEdges] at he
    obtain ⟨hedge, hcross⟩ := he
    rw [toSimpleGraph_edgeFinset] at hedge
    rw [EJP.Lib.FinGraph.cutSet_mk] at hcross
    have hloop : ¬ s(x, y).IsDiag := s.loopless s(x, y) hedge
    rw [Sym2.mk_isDiag_iff] at hloop
    have hmemC : s(x, y) ∈ completeEdges N :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Sym2.mk_isDiag_iff] using hloop⟩
    by_cases hx : x ∈ S
    · exact ⟨x, hx, hmemC, Sym2.mem_mk_left _ _⟩
    · have hy : y ∈ S := by
        by_contra hy
        have : (decide (x ∈ S) != decide (y ∈ S)) = false := by simp [hx, hy]
        rw [this] at hcross
        exact Bool.false_ne_true hcross
      exact ⟨y, hy, hmemC, Sym2.mem_mk_right _ _⟩

/-- Every cut edge of `s` that is absent from `t` is a deleted edge crossing `S`. -/
theorem cutEdges_sdiff_subset_deleted_crossing {N : ℕ} (s t : State N) (S : Finset (Fin N))
    (hsub : t.edges ⊆ s.edges) :
    s.cutEdges S \ t.cutEdges S ⊆
      (s.edges \ t.edges).filter (fun e => ∃ v ∈ S, e ∈ incidentEdges N v) := by
  classical
  intro e he
  rw [Finset.mem_sdiff] at he
  have hcut : e ∈ s.cutEdges S := he.1
  have hlost : e ∉ t.cutEdges S := he.2
  have hcutmem := hcut
  change e ∈ EJP.Lib.FinGraph.cutEdges s.toSimpleGraph S at hcut
  rw [EJP.Lib.FinGraph.mem_cutEdges] at hcut
  obtain ⟨hedge, hcross⟩ := hcut
  rw [toSimpleGraph_edgeFinset] at hedge
  have hnotT : e ∉ t.edges := by
    intro het
    apply hlost
    change e ∈ EJP.Lib.FinGraph.cutEdges t.toSimpleGraph S
    rw [EJP.Lib.FinGraph.mem_cutEdges]
    exact ⟨by rwa [toSimpleGraph_edgeFinset], hcross⟩
  obtain ⟨v, hv, hcomp, hve⟩ := exists_endpoint_mem_cutEdges hcutmem
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hedge, hnotT⟩, ⟨v, hv, (mem_incidentEdges_iff hcomp).mpr hve⟩⟩

/-- **Per-vertex deletion bound on a cut.** If `t` is a subgraph of `s`, then the cut
across `S` loses at most the deleted edges incident to vertices of `S`. -/
theorem cutEdges_card_le_add_sum_degIn {N : ℕ} (s t : State N) (S : Finset (Fin N))
    (hsub : t.edges ⊆ s.edges) :
    (s.cutEdges S).card ≤
      (t.cutEdges S).card + ∑ v ∈ S, degIn N v (s.edges \ t.edges) := by
  classical
  have hmono : t.cutEdges S ⊆ s.cutEdges S := cutEdges_mono_of_edges_subset hsub S
  have hcard : (s.cutEdges S \ t.cutEdges S).card =
      (s.cutEdges S).card - (t.cutEdges S).card := by
    rw [Finset.card_sdiff]
    have hinter : t.cutEdges S ∩ s.cutEdges S = t.cutEdges S :=
      Finset.inter_eq_left.mpr hmono
    rw [hinter]
  have hcard' : (s.cutEdges S).card =
      (t.cutEdges S).card + (s.cutEdges S \ t.cutEdges S).card := by
    have hle : (t.cutEdges S).card ≤ (s.cutEdges S).card := Finset.card_le_card hmono
    omega
  have hmain : (s.cutEdges S \ t.cutEdges S).card ≤
      ∑ v ∈ S, degIn N v (s.edges \ t.edges) := by
    have hcover := cutEdges_sdiff_subset_deleted_crossing s t S hsub
    refine (Finset.card_le_card hcover).trans ?_
    have hunion : (s.edges \ t.edges).filter
          (fun e => ∃ v ∈ S, e ∈ State.incidentEdges N v) =
        S.biUnion (fun v =>
          (s.edges \ t.edges).filter (fun e => e ∈ State.incidentEdges N v)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨he, v, hv, hve⟩
        exact ⟨v, hv, he, hve⟩
      · rintro ⟨v, hv, he, hve⟩
        exact ⟨he, v, hv, hve⟩
    rw [hunion]
    exact Finset.card_biUnion_le
  omega

end State

end EJP.P25_EJP1465

namespace EJP.P25_EJP1465

/-! ## The entropy potential `z log(H/z)` -/

/-- The entropy-like potential `z log(H/z)`, clamped to `0` at `z = 0` and `z ≥ H`. -/
@[expose] noncomputable def logPot (H : ℕ) (z : ℕ) : ℝ :=
  if z = 0 then 0 else if H ≤ z then 0 else (z : ℝ) * Real.log ((H : ℝ) / (z : ℝ))

theorem logPot_zero (H : ℕ) : logPot H 0 = 0 := by simp [logPot]

theorem logPot_eq_mul_log {H z : ℕ} (hz0 : z ≠ 0) (hzH : z < H) :
    logPot H z = (z : ℝ) * Real.log ((H : ℝ) / (z : ℝ)) := by
  simp [logPot, hz0, Nat.not_le.mpr hzH]

/-- For `z ≤ H` (including `z = 0` and `z = H`), the potential is `z log(H/z)`. -/
theorem logPot_eq_mul_log' {H z : ℕ} (hz : z ≤ H) :
    logPot H z = (z : ℝ) * Real.log ((H : ℝ) / (z : ℝ)) := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · simp [logPot]
  · rcases Nat.eq_zero_or_pos z with rfl | hz0
    · simp [logPot]
    · rw [logPot_eq_mul_log hz0.ne' hlt]

theorem logPot_nonneg {H z : ℕ} (hzH : z ≤ H) : 0 ≤ logPot H z := by
  rw [logPot_eq_mul_log' hzH]
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp
  · have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
    have hHle : (z : ℝ) ≤ (H : ℝ) := by exact_mod_cast hzH
    have h1 : (1 : ℝ) ≤ (H : ℝ) / (z : ℝ) := by
      rw [le_div_iff₀ hzR]
      simpa using hHle
    have hlog := Real.log_nonneg h1
    positivity

/-- The elementary second-difference inequality behind the uniform drift:
`Δ(z log z) ≥ 1/(3z)` for `z ≥ 2`. -/
theorem log_second_diff_ge {z : ℕ} (hz : 2 ≤ z) :
    (1 / (3 * (z : ℝ))) ≤
      ((z : ℝ) + 1) * Real.log (1 + 1 / (z : ℝ)) +
        ((z : ℝ) - 1) * Real.log (1 - 1 / (z : ℝ)) := by
  have hz0 : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz1 : (0 : ℝ) < (z : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hlog1 : 2 / (2 * (z : ℝ) + 1) ≤ Real.log (1 + 1 / (z : ℝ)) := by
    have h := Real.le_log_one_add_of_nonneg (x := 1 / (z : ℝ)) (by positivity)
    have heq : 2 * (1 / (z : ℝ)) / (1 / (z : ℝ) + 2) = 2 / (2 * (z : ℝ) + 1) := by
      field_simp
      ring
    rwa [heq] at h
  have hlog2 : -1 / ((z : ℝ) - 1) ≤ Real.log (1 - 1 / (z : ℝ)) := by
    have h1 : (1 : ℝ) - 1 / (z : ℝ) = ((z : ℝ) - 1) / (z : ℝ) := by field_simp
    rw [h1]
    have h2 : ((z : ℝ) - 1) / (z : ℝ) = ((z : ℝ) / ((z : ℝ) - 1))⁻¹ := by
      field_simp
    rw [h2, Real.log_inv]
    have hx : (0 : ℝ) < (z : ℝ) / ((z : ℝ) - 1) := by positivity
    have h := Real.log_le_sub_one_of_pos hx
    have harg : (z : ℝ) / ((z : ℝ) - 1) - 1 = 1 / ((z : ℝ) - 1) := by
      field_simp
      ring
    rw [harg] at h
    have hgoal : -1 / ((z : ℝ) - 1) = -(1 / ((z : ℝ) - 1)) := by ring
    rw [hgoal]
    linarith
  have h1 : ((z : ℝ) + 1) * (2 / (2 * (z : ℝ) + 1)) ≤
      ((z : ℝ) + 1) * Real.log (1 + 1 / (z : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog1 (by positivity)
  have h2 : ((z : ℝ) - 1) * (-1 / ((z : ℝ) - 1)) ≤
      ((z : ℝ) - 1) * Real.log (1 - 1 / (z : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog2 (le_of_lt hz1)
  have h2' : ((z : ℝ) - 1) * (-1 / ((z : ℝ) - 1)) = -1 := by
    field_simp
  have hsum : ((z : ℝ) + 1) * (2 / (2 * (z : ℝ) + 1)) - 1 =
      1 / (2 * (z : ℝ) + 1) := by
    field_simp
    ring
  have hfin : (1 / (3 * (z : ℝ))) ≤ 1 / (2 * (z : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  linarith [h1, h2, h2', hsum, hfin]

/-- The second difference of `z log(H/z)` equals minus the `D` expression. -/
theorem log_div_second_diff (H z : ℝ) (hH : 0 < H) (hz : 1 < z) :
    (z + 1) * Real.log (H / (z + 1)) - 2 * (z * Real.log (H / z)) +
        (z - 1) * Real.log (H / (z - 1)) =
      -((z + 1) * Real.log (1 + 1 / z) + (z - 1) * Real.log (1 - 1 / z)) := by
  have hz0 : 0 < z := by linarith
  have hz1 : 0 < z - 1 := by linarith
  have hp : 0 < z + 1 := by linarith
  rw [Real.log_div hH.ne' hp.ne', Real.log_div hH.ne' hz0.ne',
    Real.log_div hH.ne' hz1.ne']
  rw [show (1 : ℝ) + 1 / z = (z + 1) / z by field_simp,
    show (1 : ℝ) - 1 / z = (z - 1) / z by field_simp]
  rw [Real.log_div hp.ne' hz0.ne', Real.log_div hz1.ne' hz0.ne']
  ring

/-- **Second-difference bound for `logPot`.** For `1 ≤ z < H`,
`logPot (z+1) - 2 logPot z + logPot (z-1) ≤ -1/(3z)`. -/
theorem logPot_second_diff_le {H z : ℕ} (hH : 2 ≤ H) (hz1 : 1 ≤ z) (hzH : z < H) :
    logPot H (z + 1) - 2 * logPot H z + logPot H (z - 1) ≤ -(1 / (3 * (z : ℝ))) := by
  rcases eq_or_lt_of_le hz1 with rfl | hz2
  · -- z = 1
    have h2 : logPot H 2 = 2 * Real.log ((H : ℝ) / 2) := by
      rw [logPot_eq_mul_log' (by omega : 2 ≤ H)]
      norm_num
    have h1 : logPot H 1 = Real.log (H : ℝ) := by
      rw [logPot_eq_mul_log' (by omega : 1 ≤ H)]
      simp
    have h0 : logPot H 0 = 0 := logPot_zero H
    have hdelta : logPot H 2 - 2 * logPot H 1 + logPot H 0 =
        -2 * Real.log 2 := by
      have hHne : (H : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
        exact this.ne'
      rw [h2, h1, h0, Real.log_div hHne (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [hdelta, show -(1 / (3 * ((1 : ℕ) : ℝ))) = -(1 / 3) by norm_num]
    have hlog2pos : (1 / 6 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    linarith
  · -- z ≥ 2
    have hzR : (1 : ℝ) < (z : ℝ) := by exact_mod_cast hz2
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    rw [logPot_eq_mul_log' (by omega : z + 1 ≤ H),
      logPot_eq_mul_log' (le_of_lt hzH), logPot_eq_mul_log' (by omega : z - 1 ≤ H)]
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hz1, Nat.cast_one]
    rw [log_div_second_diff (H : ℝ) (z : ℝ) hHpos hzR]
    have hD := log_second_diff_ge hz2
    linarith

end EJP.P25_EJP1465
