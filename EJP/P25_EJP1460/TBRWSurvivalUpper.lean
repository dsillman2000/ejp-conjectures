module

public import EJP.P25_EJP1460.TBRWTruncated

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-!
# Survival upper bound (Milestone 4B-1)

Extinction probability of the critical branching process `Z` and its factorization
over independent subtrees, following Neon's 4B-1a plan.
-/

/-- Indicator of extinction at generation `d`. -/
noncomputable def indEmpty (d : ℕ) (Z : ℕ → List ℕ) : ℝ≥0∞ :=
  if Z d = [] then 1 else 0

lemma measurable_indEmpty (d : ℕ) : Measurable (indEmpty d) := by
  have h : indEmpty d =
      (fun Z : ℕ → List ℕ => if Z d = [] then (1 : ℝ≥0∞) else 0) := rfl
  rw [h]
  exact (Measurable.of_discrete
    (f := fun L : List ℕ => if L = [] then (1 : ℝ≥0∞) else 0)).comp (measurable_pi_apply d)

/-- Extinction probability at generation `d` starting from state list `s`. -/
noncomputable def extE (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (s : List ℕ) : ℝ≥0∞ :=
  ∫⁻ Z, indEmpty d Z ∂(trajFrom (bpStepPMF ρ hρ ν) s)

lemma extE_zero (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (s : List ℕ) :
    extE ρ hρ ν 0 s = if s = [] then 1 else 0 := by
  unfold extE
  have hae : ∀ᵐ Z ∂(trajFrom (bpStepPMF ρ hρ ν) s),
      indEmpty 0 Z = (if s = [] then (1 : ℝ≥0∞) else 0) := by
    filter_upwards [trajFrom_ae_zero (bpStepPMF ρ hρ ν) s] with Z hZ
    simp [indEmpty, hZ]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

lemma extE_succ (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (s : List ℕ) :
    extE ρ hρ ν (d + 1) s =
      ∑' s' : List ℕ, bpStepPMF ρ hρ ν s s' * extE ρ hρ ν d s' := by
  unfold extE
  rw [lintegral_trajFrom (bpStepPMF ρ hρ ν) s (measurable_indEmpty (d + 1))]
  refine tsum_congr fun s' => ?_
  congr 1

lemma extE_empty (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) : ∀ d : ℕ,
    extE ρ hρ ν d [] = 1 := by
  intro d
  induction d with
  | zero => simp [extE_zero]
  | succ d ih =>
      rw [extE_succ]
      have hstep : bpStepPMF ρ hρ ν ([] : List ℕ) = PMF.pure [] := rfl
      rw [hstep, tsum_eq_single []]
      · simp [ih]
      · intro s' hs'
        simp [PMF.pure_apply, hs']

lemma extE_factor (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    ∀ (d : ℕ) (s : List ℕ),
      extE ρ hρ ν d s = (s.map fun k => extE ρ hρ ν d [k]).prod := by
  intro d
  induction d with
  | zero =>
      intro s
      cases s with
      | nil => simp [extE_zero]
      | cons a rest =>
          simp [extE_zero]
  | succ d ih =>
      intro s
      induction s with
      | nil => simp [extE_empty]
      | cons i rest ihRest =>
          rw [extE_succ]
          have hstep : bpStepPMF ρ hρ ν (i :: rest) =
              (offspringPMF ρ hρ ν i).bind (fun cs =>
                (bpStepPMF ρ hρ ν rest).map (fun rs => cs ++ rs)) := rfl
          rw [hstep, tsum_pmf_bind_mul]
          have hinner : ∀ cs : List ℕ,
              (∑' rs : List ℕ, bpStepPMF ρ hρ ν rest rs * extE ρ hρ ν d (cs ++ rs))
                = extE ρ hρ ν d cs * extE ρ hρ ν (d + 1) rest := by
            intro cs
            have hsplit : ∀ rs : List ℕ,
                bpStepPMF ρ hρ ν rest rs * extE ρ hρ ν d (cs ++ rs)
                  = bpStepPMF ρ hρ ν rest rs * (extE ρ hρ ν d cs * extE ρ hρ ν d rs) := by
              intro rs
              rw [ih (cs ++ rs), List.map_append, List.prod_append, ← ih cs, ← ih rs]
            simp_rw [hsplit]
            have hsum : (∑' rs : List ℕ, bpStepPMF ρ hρ ν rest rs *
                  (extE ρ hρ ν d cs * extE ρ hρ ν d rs))
                = extE ρ hρ ν d cs *
                  ∑' rs : List ℕ, bpStepPMF ρ hρ ν rest rs * extE ρ hρ ν d rs := by
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun rs => ?_
              ring
            rw [hsum, extE_succ]
          simp_rw [tsum_pmf_map_mul, hinner]
          have hsum2 : (∑' cs : List ℕ, offspringPMF ρ hρ ν i cs *
                (extE ρ hρ ν d cs * extE ρ hρ ν (d + 1) rest))
              = (∑' cs : List ℕ, offspringPMF ρ hρ ν i cs * extE ρ hρ ν d cs) *
                extE ρ hρ ν (d + 1) rest := by
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun cs => ?_
            ring
          rw [hsum2]
          have hsing : bpStepPMF ρ hρ ν [i] = offspringPMF ρ hρ ν i := by
            have h : bpStepPMF ρ hρ ν [i] =
                (offspringPMF ρ hρ ν i).bind (fun cs =>
                  PMF.map (fun rs => cs ++ rs) (PMF.pure [])) := rfl
            rw [h]
            simp [PMF.pure_map]
          have hsingle : (∑' cs : List ℕ, offspringPMF ρ hρ ν i cs * extE ρ hρ ν d cs)
              = extE ρ hρ ν (d + 1) [i] := by
            rw [extE_succ, hsing]
          rw [hsingle, ihRest]
          simp [List.prod_cons]

lemma bpStepPMF_singleton (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i : ℕ) :
    bpStepPMF ρ hρ ν [i] = offspringPMF ρ hρ ν i := by
  have h : bpStepPMF ρ hρ ν [i] =
      (offspringPMF ρ hρ ν i).bind (fun cs =>
        PMF.map (fun rs => cs ++ rs) (PMF.pure [])) := rfl
  rw [h]
  simp [PMF.pure_map]

lemma survFullE_add_extE (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (s : List ℕ) :
    survFullE ρ hρ ν d s + extE ρ hρ ν d s = 1 := by
  unfold survFullE extE
  rw [← lintegral_add_left (measurable_indLength d) (indEmpty d)]
  have hpoint : (fun Z : ℕ → List ℕ => indLength d Z + indEmpty d Z) = fun _ => 1 := by
    funext Z
    by_cases h : Z d = []
    · simp [indLength, indEmpty, h]
    · simp [indLength, indEmpty, h]
  rw [hpoint, lintegral_one, measure_univ]

lemma extE_le_one (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (s : List ℕ) :
    extE ρ hρ ν d s ≤ 1 := by
  rw [← survFullE_add_extE ρ hρ ν d s]
  exact le_add_self

lemma survFullE_le_one (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (s : List ℕ) :
    survFullE ρ hρ ν d s ≤ 1 := by
  rw [← survFullE_add_extE ρ hρ ν d s]
  exact le_self_add

lemma extE_ne_top (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (s : List ℕ) :
    extE ρ hρ ν d s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (extE_le_one ρ hρ ν d s)

lemma survFullE_ne_top (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (s : List ℕ) :
    survFullE ρ hρ ν d s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (survFullE_le_one ρ hρ ν d s)


noncomputable def survReal (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) : ℝ :=
  (survFullE ρ hρ ν d [i]).toReal

noncomputable def extReal (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) : ℝ :=
  (extE ρ hρ ν d [i]).toReal

lemma extE_toReal_factor (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (s : List ℕ) :
    (extE ρ hρ ν d s).toReal =
      (s.map fun k => extReal ρ hρ ν d k).prod := by
  induction s with
  | nil => simp [extE_empty]
  | cons a rest ih =>
      rw [extE_factor, List.map_cons, List.prod_cons]
      rw [show (List.map (fun k => extE ρ hρ ν d [k]) rest).prod
          = extE ρ hρ ν d rest from (extE_factor ρ hρ ν d rest).symm]
      rw [ENNReal.toReal_mul, ih, List.map_cons, List.prod_cons]
      rfl

lemma survListReal_eq (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (s : List ℕ) :
    (survFullE ρ hρ ν d s).toReal =
      1 - (s.map fun k => extReal ρ hρ ν d k).prod := by
  have h := congrArg ENNReal.toReal (survFullE_add_extE ρ hρ ν d s)
  rw [ENNReal.toReal_add (survFullE_ne_top ρ hρ ν d s) (extE_ne_top ρ hρ ν d s),
    ENNReal.toReal_one, extE_toReal_factor] at h
  linarith

lemma extReal_nonneg (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) :
    0 ≤ extReal ρ hρ ν d i := ENNReal.toReal_nonneg

lemma extReal_le_one (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) :
    extReal ρ hρ ν d i ≤ 1 := by
  unfold extReal
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (extE_le_one ρ hρ ν d [i])

theorem survReal_succ (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) :
    survReal ρ hρ ν (d + 1) i =
      ∑' L : List ℕ, (offspringPMF ρ hρ ν i L).toReal *
        (1 - (L.map fun k => extReal ρ hρ ν d k).prod) := by
  unfold survReal
  rw [survFullE_succ, bpStepPMF_singleton]
  rw [ENNReal.tsum_toReal_eq (fun L =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (survFullE_ne_top ρ hρ ν d L))]
  refine tsum_congr fun L => ?_
  rw [ENNReal.toReal_mul, survListReal_eq]


private lemma list_sum_map_nonneg' (L : List ℕ) {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) :
    0 ≤ (L.map x).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hx a) ih

private lemma ofReal_list_sum_map (L : List ℕ) {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) :
    ENNReal.ofReal ((L.map x).sum) =
      ∑' k : ℕ, (L.count k : ℝ≥0∞) * ENNReal.ofReal (x k) := by
  have hof : ENNReal.ofReal ((L.map x).sum) =
      (L.map fun k => ENNReal.ofReal (x k)).sum := by
    induction L with
    | nil => simp
    | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ENNReal.ofReal_add (hx a) (list_sum_map_nonneg' rest hx), ih]
  rw [hof]
  exact list_map_sum_eq_tsum_count L (fun k => ENNReal.ofReal (x k))

lemma offspringPMF_list_sum_enorm (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i : ℕ)
    (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k) :
    (∑' L : List ℕ, offspringPMF ρ hρ ν i L * ENNReal.ofReal ((L.map x).sum))
      = ∑' k : ℕ, urnMatrixEntry ρ hρ ν i k * ENNReal.ofReal (x k) := by
  simp_rw [ofReal_list_sum_map _ hx]
  calc (∑' L : List ℕ, offspringPMF ρ hρ ν i L *
        ∑' k : ℕ, (L.count k : ℝ≥0∞) * ENNReal.ofReal (x k))
      = ∑' L : List ℕ, ∑' k : ℕ,
          offspringPMF ρ hρ ν i L *
            ((L.count k : ℝ≥0∞) * ENNReal.ofReal (x k)) := by
        refine tsum_congr fun L => ?_
        rw [ENNReal.tsum_mul_left]
    _ = ∑' k : ℕ, ∑' L : List ℕ,
          offspringPMF ρ hρ ν i L *
            ((L.count k : ℝ≥0∞) * ENNReal.ofReal (x k)) := tsum_comm
    _ = ∑' k : ℕ,
          (∑' L : List ℕ, offspringPMF ρ hρ ν i L * (L.count k : ℝ≥0∞)) *
            ENNReal.ofReal (x k) := by
        refine tsum_congr fun k => ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun L => ?_
        ring
    _ = ∑' k : ℕ, urnMatrixEntry ρ hρ ν i k * ENNReal.ofReal (x k) := by
        simp_rw [offspringPMF_count_expectation]

lemma offspringPMF_list_sum_real {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (i : ℕ) (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k) :
    (∑' L : List ℕ, (offspringPMF ρ hρ ν i L).toReal * (L.map x).sum)
      = ∑' k : ℕ, (urnMatrixEntry ρ hρ ν i k).toReal * x k := by
  have hEN := offspringPMF_list_sum_enorm ρ hρ ν i x hx
  have hL : (∑' L : List ℕ,
        (offspringPMF ρ hρ ν i L).toReal * (L.map x).sum)
      = (∑' L : List ℕ, offspringPMF ρ hρ ν i L *
          ENNReal.ofReal ((L.map x).sum)).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun L =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top)]
    refine tsum_congr fun L => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (list_sum_map_nonneg' L hx)]
  have hR : (∑' k : ℕ, (urnMatrixEntry ρ hρ ν i k).toReal * x k)
      = (∑' k : ℕ, urnMatrixEntry ρ hρ ν i k * ENNReal.ofReal (x k)).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun k =>
      ENNReal.mul_ne_top (urnMatrixEntry_ne_top hρ hν_summ hρν i k) ENNReal.ofReal_ne_top)]
    refine tsum_congr fun k => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hx k)]
  rw [hL, hEN, hR]


noncomputable def survListReal (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (s : List ℕ) : ℝ :=
  (survFullE ρ hρ ν d s).toReal

lemma survReal_eq_one_sub_extReal (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) :
    survReal ρ hρ ν d i = 1 - extReal ρ hρ ν d i := by
  unfold survReal
  have h := survListReal_eq ρ hρ ν d [i]
  simpa using h

lemma one_sub_survReal_eq_extReal (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) :
    1 - survReal ρ hρ ν d i = extReal ρ hρ ν d i := by
  rw [survReal_eq_one_sub_extReal]; ring

lemma survReal_nonneg (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) :
    0 ≤ survReal ρ hρ ν d i := ENNReal.toReal_nonneg

lemma survReal_le_one (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) :
    survReal ρ hρ ν d i ≤ 1 := by
  unfold survReal
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (survFullE_le_one ρ hρ ν d [i])

lemma survListReal_eq' (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (s : List ℕ) :
    survListReal ρ hρ ν d s = 1 - (s.map fun k => extReal ρ hρ ν d k).prod :=
  survListReal_eq ρ hρ ν d s

lemma prod_one_sub_survReal_eq_survListReal (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (d : ℕ) (L : List ℕ) :
    1 - (L.map fun k => 1 - survReal ρ hρ ν d k).prod = survListReal ρ hρ ν d L := by
  rw [survListReal_eq']
  congr 2
  refine List.map_congr_left fun k _ => ?_
  exact one_sub_survReal_eq_extReal ρ hρ ν d k

lemma survListReal_nonneg (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (s : List ℕ) :
    0 ≤ survListReal ρ hρ ν d s := ENNReal.toReal_nonneg

lemma survListReal_le_one (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (s : List ℕ) :
    survListReal ρ hρ ν d s ≤ 1 := by
  unfold survListReal
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (survFullE_le_one ρ hρ ν d s)

lemma summable_offspringPMF_toReal (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i : ℕ) :
    Summable fun L : List ℕ => (offspringPMF ρ hρ ν i L).toReal := by
  have hsum : (∑' L : List ℕ, offspringPMF ρ hρ ν i L) ≠ ⊤ := by
    rw [PMF.tsum_coe]; exact ENNReal.one_ne_top
  exact ENNReal.summable_toReal hsum

lemma tsum_offspringPMF_toReal (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i : ℕ) :
    (∑' L : List ℕ, (offspringPMF ρ hρ ν i L).toReal) = 1 := by
  have h := ENNReal.tsum_toReal_eq (f := fun L => offspringPMF ρ hρ ν i L)
    (fun L => PMF.apply_ne_top _ _)
  rw [PMF.tsum_coe] at h
  simpa using h.symm

lemma summable_urnMatrixEntry_toReal {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) (i : ℕ) :
    Summable fun k : ℕ => (urnMatrixEntry ρ hρ ν i k).toReal := by
  have hrow : (∑' k : ℕ, urnMatrixEntry ρ hρ ν i k) ≤
      ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) := by
    have h := critical_tsum_urnMatrixPow_le (ρ := ρ) hρ hν_summ hν_pos hcrit 1 i
    simpa [urnMatrixPow_one] using h
  have hne : (∑' k : ℕ, urnMatrixEntry ρ hρ ν i k) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrow
  exact ENNReal.summable_toReal hne


lemma summable_offspringPMF_list_sum_surv {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (d i : ℕ) :
    Summable fun L : List ℕ =>
      (offspringPMF ρ hρ ν i L).toReal *
        (L.map fun k => survReal ρ hρ ν d k).sum := by
  have hx : ∀ k : ℕ, 0 ≤ survReal ρ hρ ν d k := fun k => survReal_nonneg ρ hρ ν d k
  have hEN := offspringPMF_list_sum_enorm ρ hρ ν i (fun k => survReal ρ hρ ν d k) hx
  have hrow : (∑' k : ℕ, urnMatrixEntry ρ hρ ν i k) ≠ ⊤ := by
    have h := critical_tsum_urnMatrixPow_le (ρ := ρ) hρ hν_summ hν_pos hcrit 1 i
    have h' : (∑' k : ℕ, urnMatrixEntry ρ hρ ν i k) ≤
        ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) := by
      simpa [urnMatrixPow_one] using h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h'
  have hle : (∑' k : ℕ, urnMatrixEntry ρ hρ ν i k *
        ENNReal.ofReal (survReal ρ hρ ν d k))
      ≤ ∑' k : ℕ, urnMatrixEntry ρ hρ ν i k := by
    refine tsum_le_tsum fun k => ?_
    have hterm : urnMatrixEntry ρ hρ ν i k * ENNReal.ofReal (survReal ρ hρ ν d k)
        ≤ urnMatrixEntry ρ hρ ν i k * 1 := by
      refine mul_le_mul' (le_refl _) ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (survReal_le_one ρ hρ ν d k)
    simpa using hterm
  have hfinite : (∑' L : List ℕ, offspringPMF ρ hρ ν i L *
      ENNReal.ofReal ((L.map fun k => survReal ρ hρ ν d k).sum)) ≠ ⊤ := by
    rw [hEN]
    exact ne_top_of_le_ne_top hrow hle
  have hsumm_enn := ENNReal.summable_toReal hfinite
  refine hsumm_enn.congr fun L => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (list_sum_map_nonneg' L hx)]


/-- Pointwise shortfall on an offspring list: union bound minus exact survival. -/
noncomputable def survShortfallPoint (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ)
    (L : List ℕ) : ℝ :=
  (L.map fun k => survReal ρ hρ ν d k).sum -
    (1 - (L.map fun k => 1 - survReal ρ hρ ν d k).prod)

/-- The 4B-1a shortfall `Δ d i`. -/
noncomputable def survShortfall (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) : ℝ :=
  ∑' L : List ℕ, (offspringPMF ρ hρ ν i L).toReal * survShortfallPoint ρ hρ ν d L

lemma survShortfallPoint_eq (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (L : List ℕ) :
    survShortfallPoint ρ hρ ν d L =
      (L.map fun k => survReal ρ hρ ν d k).sum - survListReal ρ hρ ν d L := by
  unfold survShortfallPoint
  rw [prod_one_sub_survReal_eq_survListReal]

lemma survReal_succ_eq_tsum_survListReal (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) :
    survReal ρ hρ ν (d + 1) i =
      ∑' L : List ℕ, (offspringPMF ρ hρ ν i L).toReal * survListReal ρ hρ ν d L := by
  rw [survReal_succ]
  refine tsum_congr fun L => ?_
  rw [survListReal_eq']

lemma summable_offspringPMF_list_sum_survListReal (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (d i : ℕ) :
    Summable fun L : List ℕ =>
      (offspringPMF ρ hρ ν i L).toReal * survListReal ρ hρ ν d L := by
  have hP := summable_offspringPMF_toReal ρ hρ ν i
  refine Summable.of_nonneg_of_le (fun L => ?_) (fun L => ?_) hP
  · exact mul_nonneg ENNReal.toReal_nonneg (survListReal_nonneg ρ hρ ν d L)
  · calc (offspringPMF ρ hρ ν i L).toReal * survListReal ρ hρ ν d L
        ≤ (offspringPMF ρ hρ ν i L).toReal * 1 := by
          refine mul_le_mul_of_nonneg_left (survListReal_le_one ρ hρ ν d L) ENNReal.toReal_nonneg
      _ = (offspringPMF ρ hρ ν i L).toReal := mul_one _

theorem survReal_succ_add_shortfall {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (d i : ℕ) :
    survReal ρ hρ ν (d + 1) i + survShortfall ρ hρ ν d i =
      ∑' k : ℕ, (urnMatrixEntry ρ hρ ν i k).toReal * survReal ρ hρ ν d k := by
  set p : List ℕ → ℝ := fun L => (offspringPMF ρ hρ ν i L).toReal with hp
  set s : ℕ → ℝ := fun k => survReal ρ hρ ν d k with hs
  set C : List ℕ → ℝ := fun L => p L * (L.map s).sum with hCdef
  set A : List ℕ → ℝ := fun L => p L * survListReal ρ hρ ν d L with hAdef
  have hCsumm : Summable C := summable_offspringPMF_list_sum_surv hρ hν_summ hν_pos hcrit d i
  have hAsumm : Summable A := summable_offspringPMF_list_sum_survListReal ρ hρ ν d i
  have hCtsum : (∑' L : List ℕ, C L) =
      ∑' k : ℕ, (urnMatrixEntry ρ hρ ν i k).toReal * s k := by
    simpa [hp, hs, hCdef] using
      offspringPMF_list_sum_real hρ hν_summ hρν i s (fun k => survReal_nonneg ρ hρ ν d k)
  have hAtsum : (∑' L : List ℕ, A L) = survReal ρ hρ ν (d + 1) i := by
    rw [survReal_succ_eq_tsum_survListReal]
  have hsub_tsum : (∑' L : List ℕ, (C L - A L)) =
      (∑' L : List ℕ, C L) - (∑' L : List ℕ, A L) :=
    hCsumm.tsum_sub hAsumm
  have hshort_eq : survShortfall ρ hρ ν d i = ∑' L : List ℕ, (C L - A L) := by
    unfold survShortfall
    refine tsum_congr fun L => ?_
    rw [survShortfallPoint_eq, hCdef, hAdef, hp]
    ring
  rw [hshort_eq, hsub_tsum, hAtsum, hCtsum]
  ring

end EJP.P25_EJP1460
