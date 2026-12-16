module

public import EJP.P25_EJP1460.TBRWTruncated
public import EJP.P25_EJP1460.TBRWCoupling
public import EJP.P25_EJP1460.PartialResults
public import EJP.P25_EJP1460.Conjectures
public import EJP.P25_EJP1460.TBRWFourier
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Algebra.Order.Group.CompleteLattice
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Indicator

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


lemma one_sub_prod_le_sum_map (L : List ℕ) {x : ℕ → ℝ}
    (h0 : ∀ k ∈ L, 0 ≤ x k) (h1 : ∀ k ∈ L, x k ≤ 1) :
    1 - (L.map fun k => 1 - x k).prod ≤ (L.map x).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have ha0 := h0 a (List.mem_cons_self ..)
      have ha1 := h1 a (List.mem_cons_self ..)
      have hrest0 : ∀ k ∈ rest, 0 ≤ x k := fun k hk => h0 k (List.mem_cons_of_mem _ hk)
      have hrest1 : ∀ k ∈ rest, x k ≤ 1 := fun k hk => h1 k (List.mem_cons_of_mem _ hk)
      have ih' := ih hrest0 hrest1
      have hrest_nonneg : 0 ≤ (rest.map x).sum := by
        refine List.sum_nonneg fun y hy => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
        exact hrest0 k hk
      have hprod_eq : 1 - (1 - x a) * (rest.map fun k => 1 - x k).prod
          = x a + (1 - x a) * (1 - (rest.map fun k => 1 - x k).prod) := by ring
      rw [hprod_eq]
      have hmul : (1 - x a) * (1 - (rest.map fun k => 1 - x k).prod)
          ≤ (1 - x a) * (rest.map x).sum :=
        mul_le_mul_of_nonneg_left ih' (by linarith)
      have hle : (1 - x a) * (rest.map x).sum ≤ (rest.map x).sum := by
        have h1xa : 1 - x a ≤ 1 := by linarith
        have h := mul_le_mul_of_nonneg_right h1xa hrest_nonneg
        simpa using h
      linarith

lemma survShortfallPoint_nonneg (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (L : List ℕ) :
    0 ≤ survShortfallPoint ρ hρ ν d L := by
  unfold survShortfallPoint
  have h := one_sub_prod_le_sum_map L
    (fun k _ => survReal_nonneg ρ hρ ν d k) (fun k _ => survReal_le_one ρ hρ ν d k)
  linarith

lemma survShortfall_nonneg (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) :
    0 ≤ survShortfall ρ hρ ν d i := by
  unfold survShortfall
  refine tsum_nonneg fun L => ?_
  exact mul_nonneg ENNReal.toReal_nonneg (survShortfallPoint_nonneg ρ hρ ν d L)

lemma piSurvE_eq_tsum {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) :
    (bpTrajectoryPi ρ hρ ν) {Z : ℕ → List ℕ | Z d ≠ []}
      = ∑' i : ℕ, ENNReal.ofReal (piInf ρ i) * ENNReal.ofReal (survReal ρ hρ ν d i) := by
  have hset : {Z : ℕ → List ℕ | Z d ≠ []} = {Z : ℕ → List ℕ | (Z d).length ≠ 0} := by
    ext Z
    simp [List.length_eq_zero_iff]
  rw [hset, measure_bpTrajectoryPi_length_ne_zero]
  refine tsum_congr fun i => ?_
  rw [show survFullE ρ hρ ν d [i] = ENNReal.ofReal (survReal ρ hρ ν d i) from
    (ENNReal.ofReal_toReal (survFullE_ne_top ρ hρ ν d [i])).symm]

lemma tsum_piInf_mul_urnMatrixEntry {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) (k : ℕ) :
    (∑' i : ℕ, ENNReal.ofReal (piInf ρ i) * urnMatrixEntry ρ hρ ν i k)
      = ENNReal.ofReal (piInf ρ k) := by
  have hr1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ1.le
  have hr0 : 0 ≤ 1 - ρ⁻¹ := by linarith
  have hop : ∀ i : ℕ, ENNReal.ofReal (piInf ρ i) =
      ENNReal.ofReal (1 - ρ⁻¹) * ENNReal.ofReal (ρ⁻¹ ^ i) := by
    intro i
    unfold piInf
    rw [ENNReal.ofReal_mul hr0]
  have hm0 : 0 ≤ ∑' j : ℕ, (j : ℝ) * (ν j).toReal :=
    tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg j) ENNReal.toReal_nonneg
  have hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ := by
    rw [hcrit]; linarith
  calc (∑' i : ℕ, ENNReal.ofReal (piInf ρ i) * urnMatrixEntry ρ hρ ν i k)
      = ∑' i : ℕ, ENNReal.ofReal (1 - ρ⁻¹) *
          (ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i k) := by
        refine tsum_congr fun i => ?_
        rw [hop i]
        ring
    _ = ENNReal.ofReal (1 - ρ⁻¹) *
          ∑' i : ℕ, ENNReal.ofReal (ρ⁻¹ ^ i) * urnMatrixEntry ρ hρ ν i k := by
        rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (1 - ρ⁻¹) * ENNReal.ofReal (ρ⁻¹ ^ k) := by
        have h := tsum_ofReal_mul_urnMatrixPow_eq hρ hν_summ hρν hν_pos hcrit 1 k
        simpa [urnMatrixPow_one] using congrArg
          (fun x => ENNReal.ofReal (1 - ρ⁻¹) * x) h
    _ = ENNReal.ofReal (piInf ρ k) := by
        rw [← ENNReal.ofReal_mul hr0]
        rfl


lemma ofReal_survReal_succ_add_shortfall {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (d i : ℕ) :
    ENNReal.ofReal (survReal ρ hρ ν (d + 1) i) +
        ENNReal.ofReal (survShortfall ρ hρ ν d i)
      = ∑' k : ℕ, urnMatrixEntry ρ hρ ν i k *
          ENNReal.ofReal (survReal ρ hρ ν d k) := by
  have hreal := survReal_succ_add_shortfall hρ hν_summ hν_pos hcrit hρν d i
  have hM := summable_urnMatrixEntry_toReal hρ hν_summ hν_pos hcrit i
  have hsumm : Summable fun k : ℕ =>
      (urnMatrixEntry ρ hρ ν i k).toReal * survReal ρ hρ ν d k := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hM
    · exact mul_nonneg ENNReal.toReal_nonneg (survReal_nonneg ρ hρ ν d k)
    · calc (urnMatrixEntry ρ hρ ν i k).toReal * survReal ρ hρ ν d k
          ≤ (urnMatrixEntry ρ hρ ν i k).toReal * 1 :=
            mul_le_mul_of_nonneg_left (survReal_le_one ρ hρ ν d k) ENNReal.toReal_nonneg
        _ = (urnMatrixEntry ρ hρ ν i k).toReal := mul_one _
  rw [← ENNReal.ofReal_add (survReal_nonneg ρ hρ ν (d + 1) i)
    (survShortfall_nonneg ρ hρ ν d i), hreal,
    ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg ENNReal.toReal_nonneg (survReal_nonneg ρ hρ ν d k)) hsumm]
  refine tsum_congr fun k => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (urnMatrixEntry_ne_top hρ hν_summ hρν i k)]

lemma piSurvE_eq_succ_add_shortfall {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (d : ℕ) :
    (bpTrajectoryPi ρ hρ ν) {Z : ℕ → List ℕ | Z d ≠ []}
      = (bpTrajectoryPi ρ hρ ν) {Z : ℕ → List ℕ | Z (d + 1) ≠ []}
        + ∑' i : ℕ, ENNReal.ofReal (piInf ρ i) *
            ENNReal.ofReal (survShortfall ρ hρ ν d i) := by
  have hswap : (∑' i : ℕ, ENNReal.ofReal (piInf ρ i) *
        ∑' k : ℕ, urnMatrixEntry ρ hρ ν i k *
          ENNReal.ofReal (survReal ρ hρ ν d k))
      = ∑' k : ℕ, ENNReal.ofReal (piInf ρ k) *
          ENNReal.ofReal (survReal ρ hρ ν d k) := by
    calc (∑' i : ℕ, ENNReal.ofReal (piInf ρ i) *
          ∑' k : ℕ, urnMatrixEntry ρ hρ ν i k *
            ENNReal.ofReal (survReal ρ hρ ν d k))
        = ∑' i : ℕ, ∑' k : ℕ, ENNReal.ofReal (piInf ρ i) *
            (urnMatrixEntry ρ hρ ν i k * ENNReal.ofReal (survReal ρ hρ ν d k)) := by
          refine tsum_congr fun i => ?_
          rw [ENNReal.tsum_mul_left]
      _ = ∑' k : ℕ, ∑' i : ℕ, ENNReal.ofReal (piInf ρ i) *
            (urnMatrixEntry ρ hρ ν i k * ENNReal.ofReal (survReal ρ hρ ν d k)) := tsum_comm
      _ = ∑' k : ℕ, (∑' i : ℕ, ENNReal.ofReal (piInf ρ i) * urnMatrixEntry ρ hρ ν i k) *
            ENNReal.ofReal (survReal ρ hρ ν d k) := by
          refine tsum_congr fun k => ?_
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun i => ?_
          ring
      _ = ∑' k : ℕ, ENNReal.ofReal (piInf ρ k) *
            ENNReal.ofReal (survReal ρ hρ ν d k) := by
          simp_rw [tsum_piInf_mul_urnMatrixEntry hρ hρ1 hν_summ hν_pos hcrit]
  rw [piSurvE_eq_tsum hρ ν d, ← hswap]
  have hper : ∀ i : ℕ, ENNReal.ofReal (piInf ρ i) *
        (ENNReal.ofReal (survReal ρ hρ ν (d + 1) i) +
          ENNReal.ofReal (survShortfall ρ hρ ν d i))
      = ENNReal.ofReal (piInf ρ i) *
        ∑' k : ℕ, urnMatrixEntry ρ hρ ν i k *
          ENNReal.ofReal (survReal ρ hρ ν d k) := by
    intro i
    rw [ofReal_survReal_succ_add_shortfall hρ hν_summ hν_pos hcrit hρν d i]
  simp_rw [← hper]
  simp_rw [mul_add]
  rw [tsum_add]
  congr 1
  rw [piSurvE_eq_tsum hρ ν (d + 1)]

lemma piSurvE_le_one {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) (ν : PMF ℕ) (d : ℕ) :
    (bpTrajectoryPi ρ hρ ν) {Z : ℕ → List ℕ | Z d ≠ []} ≤ 1 := by
  have hsub : (bpTrajectoryPi ρ hρ ν) {Z : ℕ → List ℕ | Z d ≠ []}
      ≤ (bpTrajectoryPi ρ hρ ν) Set.univ := measure_mono (Set.subset_univ _)
  rw [bpTrajectoryPi_univ hρ hρ1 ν] at hsub
  exact hsub

theorem piSurv_sub_succ_eq_shortfall {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (d : ℕ) :
    (bpTrajectoryPi ρ hρ ν).real {Z : ℕ → List ℕ | Z d ≠ []}
      - (bpTrajectoryPi ρ hρ ν).real {Z : ℕ → List ℕ | Z (d + 1) ≠ []}
      = ∑' i : ℕ, piInf ρ i * survShortfall ρ hρ ν d i := by
  set Qd := (bpTrajectoryPi ρ hρ ν) {Z : ℕ → List ℕ | Z d ≠ []}
  set Qs := (bpTrajectoryPi ρ hρ ν) {Z : ℕ → List ℕ | Z (d + 1) ≠ []}
  set D := ∑' i : ℕ, ENNReal.ofReal (piInf ρ i) *
    ENNReal.ofReal (survShortfall ρ hρ ν d i)
  have hE : Qd = Qs + D := piSurvE_eq_succ_add_shortfall hρ hρ1 hν_summ hν_pos hcrit hρν d
  have hQdne : Qd ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (piSurvE_le_one hρ hρ1 ν d)
  have hQsne : Qs ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (piSurvE_le_one hρ hρ1 ν (d + 1))
  have hDne : D ≠ ⊤ := by
    have hle : D ≤ Qd := by
      rw [hE]
      exact le_add_self
    exact ne_top_of_le_ne_top hQdne hle
  have htoReal : Qd.toReal = Qs.toReal + D.toReal := by
    rw [hE, ENNReal.toReal_add hQsne hDne]
  have hD_toReal : D.toReal = ∑' i : ℕ, piInf ρ i * survShortfall ρ hρ ν d i := by
    rw [ENNReal.tsum_toReal_eq (fun i =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine tsum_congr fun i => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (piInf_nonneg hρ1 i),
      ENNReal.toReal_ofReal (survShortfall_nonneg ρ hρ ν d i)]
  rw [measureReal_def, measureReal_def]
  change Qd.toReal - Qs.toReal = _
  rw [htoReal, hD_toReal]
  ring


lemma piInf_sq (ρ : ℝ) (m : ℕ) :
    piInf ρ m ^ 2 = (1 - ρ⁻¹) * piInf ρ (2 * m) := by
  unfold piInf
  have hpow : (ρ⁻¹ ^ m) ^ 2 = ρ⁻¹ ^ (2 * m) := by
    rw [← pow_mul, show m * 2 = 2 * m by ring]
  rw [mul_pow, hpow]
  ring

lemma cauchy_schwarz_piInf_surv_le {ρ : ℝ} (hρ1 : 1 < ρ)
    {s : ℕ → ℕ → ℝ} {Delta : ℕ → ℕ → ℝ} {d K : ℕ} (hK : 1 ≤ K)
    (hDelta_nonneg : ∀ m, 0 ≤ Delta d m)
    (hsplit : ∀ m ∈ Finset.Icc 1 K, (s (d + 1) m) ^ 2 ≤ Delta d (2 * m))
    (hsumm : Summable fun j : ℕ => piInf ρ j * Delta d j) :
    (∑ m ∈ Finset.Icc 1 K, piInf ρ m * s (d + 1) m) ^ 2
      ≤ (K : ℝ) * (1 - ρ⁻¹) * ∑' j : ℕ, piInf ρ j * Delta d j := by
  have hρpos : 0 < ρ := by linarith
  have hr_nonneg : 0 ≤ 1 - ρ⁻¹ := by
    have : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ1.le
    linarith
  have hpi_nonneg : ∀ m, 0 ≤ piInf ρ m := fun m => piInf_nonneg hρ1 m
  have hcard : (Finset.Icc 1 K).card = K := by
    rw [Nat.card_Icc]; omega
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 K)
    (f := fun m => piInf ρ m * s (d + 1) m)
  rw [hcard] at hcs
  refine hcs.trans ?_
  have hsqle : (∑ m ∈ Finset.Icc 1 K, (piInf ρ m * s (d + 1) m) ^ 2)
      ≤ (1 - ρ⁻¹) * ∑' j : ℕ, piInf ρ j * Delta d j := by
    have hterm : ∀ m ∈ Finset.Icc 1 K,
        (piInf ρ m * s (d + 1) m) ^ 2
          ≤ (1 - ρ⁻¹) * (piInf ρ (2 * m) * Delta d (2 * m)) := by
      intro m hm
      have hsq : (piInf ρ m * s (d + 1) m) ^ 2
          = piInf ρ m ^ 2 * s (d + 1) m ^ 2 := by ring
      rw [hsq, piInf_sq]
      have hle := hsplit m hm
      have h1 : piInf ρ (2 * m) * s (d + 1) m ^ 2
          ≤ piInf ρ (2 * m) * Delta d (2 * m) :=
        mul_le_mul_of_nonneg_left hle (hpi_nonneg (2 * m))
      calc (1 - ρ⁻¹) * piInf ρ (2 * m) * s (d + 1) m ^ 2
          = (1 - ρ⁻¹) * (piInf ρ (2 * m) * s (d + 1) m ^ 2) := by ring
        _ ≤ (1 - ρ⁻¹) * (piInf ρ (2 * m) * Delta d (2 * m)) :=
            mul_le_mul_of_nonneg_left h1 hr_nonneg
        _ = (1 - ρ⁻¹) * (piInf ρ (2 * m) * Delta d (2 * m)) := rfl
    have hsumle : (∑ m ∈ Finset.Icc 1 K, (piInf ρ m * s (d + 1) m) ^ 2)
        ≤ ∑ m ∈ Finset.Icc 1 K,
            (1 - ρ⁻¹) * (piInf ρ (2 * m) * Delta d (2 * m)) :=
      Finset.sum_le_sum hterm
    have hfactor : (∑ m ∈ Finset.Icc 1 K,
          (1 - ρ⁻¹) * (piInf ρ (2 * m) * Delta d (2 * m)))
        = (1 - ρ⁻¹) * ∑ m ∈ Finset.Icc 1 K,
            piInf ρ (2 * m) * Delta d (2 * m) := by
      rw [Finset.mul_sum]
    have heven : (∑ m ∈ Finset.Icc 1 K, piInf ρ (2 * m) * Delta d (2 * m))
        ≤ ∑' j : ℕ, piInf ρ j * Delta d j := by
      let g : ℕ → ℝ := fun j => piInf ρ j * Delta d j
      have hnonneg : ∀ j, 0 ≤ g j := fun j =>
        mul_nonneg (hpi_nonneg j) (hDelta_nonneg j)
      have himage : (∑ m ∈ Finset.Icc 1 K, g (2 * m))
          = ∑ j ∈ (Finset.Icc 1 K).image (fun m => 2 * m), g j := by
        have hinj : Set.InjOn (fun m : ℕ => 2 * m) ↑(Finset.Icc 1 K) := by
          intro a _ b _ hab
          change 2 * a = 2 * b at hab
          omega
        rw [Finset.sum_image hinj]
      rw [himage]
      exact Summable.sum_le_tsum _ (fun j _ => hnonneg j) hsumm
    calc (∑ m ∈ Finset.Icc 1 K, (piInf ρ m * s (d + 1) m) ^ 2)
        ≤ (1 - ρ⁻¹) * ∑ m ∈ Finset.Icc 1 K,
            piInf ρ (2 * m) * Delta d (2 * m) := by
          rw [← hfactor]; exact hsumle
      _ ≤ (1 - ρ⁻¹) * ∑' j : ℕ, piInf ρ j * Delta d j :=
          mul_le_mul_of_nonneg_left heven hr_nonneg
  calc (K : ℝ) * (∑ m ∈ Finset.Icc 1 K, (piInf ρ m * s (d + 1) m) ^ 2)
      ≤ (K : ℝ) * ((1 - ρ⁻¹) * ∑' j : ℕ, piInf ρ j * Delta d j) :=
        mul_le_mul_of_nonneg_left hsqle (Nat.cast_nonneg K)
    _ = (K : ℝ) * (1 - ρ⁻¹) * ∑' j : ℕ, piInf ρ j * Delta d j := by ring


lemma summable_piInf {ρ : ℝ} (hρ1 : 1 < ρ) : Summable fun i : ℕ => piInf ρ i := by
  have hρpos : 0 < ρ := by linarith
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρpos.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have h := (summable_geometric_of_lt_one hr0 hr1).mul_left (1 - ρ⁻¹)
  simpa [piInf] using h

lemma summable_piInf_add {ρ : ℝ} (hρ1 : 1 < ρ) (k : ℕ) :
    Summable fun j : ℕ => piInf ρ (j + k) := by
  have hρpos : 0 < ρ := by linarith
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρpos.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have h := (summable_geometric_of_lt_one hr0 hr1).mul_left
    ((1 - ρ⁻¹) * ρ⁻¹ ^ k)
  refine h.congr fun j => ?_
  unfold piInf
  rw [pow_add]
  ring

lemma tsum_piInf_add {ρ : ℝ} (hρ1 : 1 < ρ) (k : ℕ) :
    (∑' j : ℕ, piInf ρ (j + k)) = ρ⁻¹ ^ k := by
  have hρpos : 0 < ρ := by linarith
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρpos.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hne : (1 - ρ⁻¹) ≠ 0 := by linarith
  calc (∑' j : ℕ, piInf ρ (j + k))
      = ∑' j : ℕ, ((1 - ρ⁻¹) * ρ⁻¹ ^ k) * ρ⁻¹ ^ j := by
        refine tsum_congr fun j => ?_
        unfold piInf
        rw [pow_add]
        ring
    _ = ((1 - ρ⁻¹) * ρ⁻¹ ^ k) * ∑' j : ℕ, ρ⁻¹ ^ j := by
        rw [tsum_mul_left]
    _ = ((1 - ρ⁻¹) * ρ⁻¹ ^ k) * (1 - ρ⁻¹)⁻¹ := by
        rw [tsum_geometric_of_lt_one hr0 hr1]
    _ = ρ⁻¹ ^ k := by
        field_simp [hne]

lemma piInf_tail_le {ρ : ℝ} (hρ1 : 1 < ρ) {N K : ℕ} (hN : 2 ≤ N)
    (hK : 2 * Real.log (N : ℝ) / Real.log ρ ≤ (K : ℝ)) :
    ρ⁻¹ ^ (K + 1) ≤ ((N : ℝ) ^ 2)⁻¹ := by
  have hρpos : 0 < ρ := by linarith
  have hlogρpos : 0 < Real.log ρ := Real.log_pos hρ1
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρpos.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  -- show N^2 ≤ ρ^K
  have hρKge : (N : ℝ) ^ 2 ≤ ρ ^ K := by
    have hlog_le : Real.log ((N : ℝ) ^ 2) ≤ Real.log (ρ ^ K) := by
      have hxlog : (2 * Real.log (N : ℝ) / Real.log ρ) * Real.log ρ
          = 2 * Real.log (N : ℝ) := by field_simp [hlogρpos.ne']
      have hmul : (2 * Real.log (N : ℝ) / Real.log ρ) * Real.log ρ
          ≤ (K : ℝ) * Real.log ρ :=
        mul_le_mul_of_nonneg_right hK hlogρpos.le
      rw [hxlog] at hmul
      have hlogN2 : Real.log ((N : ℝ) ^ 2) = 2 * Real.log (N : ℝ) := by
        rw [Real.log_pow]; push_cast; ring
      have hlogρK : Real.log (ρ ^ K) = (K : ℝ) * Real.log ρ := Real.log_pow ρ K
      rw [hlogN2, hlogρK]
      exact hmul
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (by positivity), Real.exp_log (pow_pos hρpos K)] at hexp
  have hrpowK : ρ⁻¹ ^ K = (ρ ^ K)⁻¹ := inv_pow ρ K
  have hNK : ρ⁻¹ ^ K ≤ ((N : ℝ) ^ 2)⁻¹ := by
    rw [hrpowK]
    exact inv_anti₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2) hρKge
  calc ρ⁻¹ ^ (K + 1) = ρ⁻¹ ^ K * ρ⁻¹ := by rw [pow_succ]
    _ ≤ ρ⁻¹ ^ K * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 K)
        linarith
    _ = ρ⁻¹ ^ K := mul_one _
    _ ≤ ((N : ℝ) ^ 2)⁻¹ := hNK


/-! ### Basic properties of the `π`-weighted survival probability `q d` -/

/-- `π`-weighted survival probability at generation `d`. -/
noncomputable def piSurvReal (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) : ℝ :=
  (bpTrajectoryPi ρ hρ ν).real {Z : ℕ → List ℕ | Z d ≠ []}

lemma piSurvReal_nonneg (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) :
    0 ≤ piSurvReal ρ hρ ν d := by
  unfold piSurvReal
  exact measureReal_nonneg

lemma piSurvReal_le_one {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) (ν : PMF ℕ) (d : ℕ) :
    piSurvReal ρ hρ ν d ≤ 1 := by
  unfold piSurvReal
  rw [measureReal_def]
  calc (bpTrajectoryPi ρ hρ ν {Z : ℕ → List ℕ | Z d ≠ []}).toReal
      ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top (piSurvE_le_one hρ hρ1 ν d)
    _ = 1 := by simp

lemma survReal_zero (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i : ℕ) :
    survReal ρ hρ ν 0 i = 1 := by
  unfold survReal
  rw [survFullE_zero]
  simp

lemma survReal_succ_zero (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) :
    survReal ρ hρ ν (d + 1) 0 = 0 := by
  rw [survReal_succ, offspringPMF_zero_eq_pure, tsum_eq_single []]
  · simp
  · intro L hL
    simp [PMF.pure_apply, hL]

lemma piSurvReal_eq_tsum {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) (ν : PMF ℕ) (d : ℕ) :
    piSurvReal ρ hρ ν d = ∑' i : ℕ, piInf ρ i * survReal ρ hρ ν d i := by
  unfold piSurvReal
  rw [measureReal_def, piSurvE_eq_tsum hρ ν d,
    ENNReal.tsum_toReal_eq (fun i =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine tsum_congr fun i => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (piInf_nonneg hρ1 i),
    ENNReal.toReal_ofReal (survReal_nonneg ρ hρ ν d i)]

lemma piSurvReal_zero {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) (ν : PMF ℕ) :
    piSurvReal ρ hρ ν 0 = 1 := by
  rw [piSurvReal_eq_tsum hρ hρ1 ν 0]
  simp_rw [survReal_zero, mul_one]
  exact tsum_piInf hρ1

theorem piSurvReal_sub_succ_eq_shortfall {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (d : ℕ) :
    piSurvReal ρ hρ ν d - piSurvReal ρ hρ ν (d + 1)
      = ∑' i : ℕ, piInf ρ i * survShortfall ρ hρ ν d i :=
  piSurv_sub_succ_eq_shortfall hρ hρ1 hν_summ hν_pos hcrit hρν d

lemma piSurvReal_succ_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (d : ℕ) :
    piSurvReal ρ hρ ν (d + 1) ≤ piSurvReal ρ hρ ν d := by
  have h := piSurvReal_sub_succ_eq_shortfall hρ hρ1 hν_summ hν_pos hcrit hρν d
  have hnn : 0 ≤ ∑' i : ℕ, piInf ρ i * survShortfall ρ hρ ν d i :=
    tsum_nonneg fun i => mul_nonneg (piInf_nonneg hρ1 i) (survShortfall_nonneg ρ hρ ν d i)
  linarith

lemma piSurvReal_antitone {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) {a b : ℕ} (hab : a ≤ b) :
    piSurvReal ρ hρ ν b ≤ piSurvReal ρ hρ ν a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
      exact (piSurvReal_succ_le hρ hρ1 hν_summ hν_pos hcrit hρν n).trans ih

lemma summable_piInf_mul_survReal {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) (ν : PMF ℕ) (d : ℕ) :
    Summable fun i : ℕ => piInf ρ i * survReal ρ hρ ν d i := by
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (piInf_nonneg hρ1 i) (survReal_nonneg ρ hρ ν d i)) ?_
    (summable_piInf hρ1)
  intro i
  calc piInf ρ i * survReal ρ hρ ν d i
      ≤ piInf ρ i * 1 :=
        mul_le_mul_of_nonneg_left (survReal_le_one ρ hρ ν d i) (piInf_nonneg hρ1 i)
    _ = piInf ρ i := mul_one _

lemma summable_piInf_mul_survShortfall {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (d : ℕ) :
    Summable fun i : ℕ => piInf ρ i * survShortfall ρ hρ ν d i := by
  have hEN := piSurvE_eq_succ_add_shortfall hρ hρ1 hν_summ hν_pos hcrit hρν d
  have hDle : (∑' i : ℕ, ENNReal.ofReal (piInf ρ i) *
      ENNReal.ofReal (survShortfall ρ hρ ν d i)) ≤ 1 := by
    have hle : (∑' i : ℕ, ENNReal.ofReal (piInf ρ i) *
        ENNReal.ofReal (survShortfall ρ hρ ν d i))
        ≤ (bpTrajectoryPi ρ hρ ν) {Z : ℕ → List ℕ | Z d ≠ []} := by
      rw [hEN]
      exact le_add_self
    exact hle.trans (piSurvE_le_one hρ hρ1 ν d)
  have hDne : (∑' i : ℕ, ENNReal.ofReal (piInf ρ i) *
      ENNReal.ofReal (survShortfall ρ hρ ν d i)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hDle
  have hsum := ENNReal.summable_toReal hDne
  refine hsum.congr fun i => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (piInf_nonneg hρ1 i),
    ENNReal.toReal_ofReal (survShortfall_nonneg ρ hρ ν d i)]


/-! ### 4B-1c: reciprocal telescoping and `π`-tail -/

lemma antitone_of_succ_le {q : ℕ → ℝ} (hmono : ∀ d, q (d + 1) ≤ q d) :
    ∀ {a b : ℕ}, a ≤ b → q b ≤ q a := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (hmono n).trans ih

/-- Reciprocal telescoping: if `q` is a decreasing `[0, 1]`-valued sequence with
`q 0 = 1` and every step below `N` satisfies the quadratic drop bound
`q d - q (d+1) ≥ q (d+1)^2 / C` whenever `q (d+1) > 2/N^2`, then
`q N ≤ max (2/N^2) (2 max(C, 1) / N)`. -/
lemma real_recip_telescoping {q : ℕ → ℝ} {C : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hC : 0 < C) (hq0 : q 0 = 1) (hq_le_one : ∀ d, q d ≤ 1)
    (hmono : ∀ d, q (d + 1) ≤ q d)
    (hdrop : ∀ d < N, 2 / (N : ℝ) ^ 2 < q (d + 1) →
      q d - q (d + 1) ≥ (q (d + 1)) ^ 2 / C) :
    q N ≤ max (2 / (N : ℝ) ^ 2) (2 * max C 1 / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hthrpos : (0 : ℝ) < 2 / (N : ℝ) ^ 2 := by positivity
  by_cases hcase : ∃ d < N, q (d + 1) ≤ 2 / (N : ℝ) ^ 2
  · obtain ⟨d, hdN, hdle⟩ := hcase
    have hm := antitone_of_succ_le hmono (show d + 1 ≤ N by omega)
    exact (hm.trans hdle).trans (le_max_left _ _)
  · push Not at hcase
    have hqpos : ∀ d ≤ N, 0 < q d := by
      intro d hd
      rcases Nat.eq_zero_or_pos d with h0 | hpos
      · subst h0
        rw [hq0]
        norm_num
      · obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
        rw [hk]
        exact lt_trans hthrpos (hcase k (by omega))
    set c : ℝ := 1 / (2 * max C 1) with hc
    have hMpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hcpos : 0 < c := by
      rw [hc]
      exact one_div_pos.mpr (by positivity)
    have hstep : ∀ d < N, c ≤ 1 / q (d + 1) - 1 / q d := by
      intro d hdN
      have hq1 : 0 < q (d + 1) := hqpos (d + 1) (by omega)
      have hq0pos : 0 < q d := hqpos d (by omega)
      have hdropd := hdrop d hdN (hcase d hdN)
      have hdiff : 1 / q (d + 1) - 1 / q d
          = (q d - q (d + 1)) / (q d * q (d + 1)) := by
        field_simp [hq1.ne', hq0pos.ne']
      rw [hdiff, le_div_iff₀ (mul_pos hq0pos hq1)]
      by_cases hhalf : q (d + 1) ≤ q d / 2
      · have hc_le : c ≤ 1 / 2 := by
          rw [hc]
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          have hmax1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
          nlinarith
        calc c * (q d * q (d + 1))
            = c * q d * q (d + 1) := by ring
          _ ≤ (1 / 2 * q d) * q (d + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ hq1.le
              exact mul_le_mul_of_nonneg_right hc_le hq0pos.le
          _ ≤ (1 / 2 * q d) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact hq_le_one (d + 1)
          _ ≤ q d - q (d + 1) := by linarith
      · push Not at hhalf
        have hc_le : c ≤ 1 / (2 * C) := by
          rw [hc]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmaxC : C ≤ max C 1 := le_max_left _ _
          nlinarith
        calc c * (q d * q (d + 1))
            ≤ (1 / (2 * C)) * (q d * q (d + 1)) :=
              mul_le_mul_of_nonneg_right hc_le (by positivity)
          _ ≤ q (d + 1) ^ 2 / C := by
              rw [le_div_iff₀ hC]
              have h2 : q d < 2 * q (d + 1) := by linarith
              have hmul := mul_lt_mul_of_pos_right h2 hq1
              field_simp [hC.ne']
              nlinarith
          _ ≤ q d - q (d + 1) := hdropd
    have hsum := Finset.sum_le_sum fun d (hd : d ∈ Finset.range N) => hstep d (Finset.mem_range.mp hd)
    have hleft : ∑ d ∈ Finset.range N, c = (N : ℝ) * c := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have htel : ∑ d ∈ Finset.range N, (1 / q (d + 1) - 1 / q d)
        = 1 / q N - 1 / q 0 :=
      Finset.sum_range_sub (fun d => 1 / q d) N
    rw [hleft, htel, hq0, one_div_one] at hsum
    have hNc : 0 < (N : ℝ) * c := mul_pos hNpos hcpos
    have hinv : (N : ℝ) * c ≤ 1 / q N := by linarith
    have hqNpos : 0 < q N := hqpos N le_rfl
    have hmul : q N * ((N : ℝ) * c) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_right hinv hqNpos.le
      rw [one_div_mul_cancel hqNpos.ne'] at h2
      linarith
    have hbound : q N ≤ 2 * max C 1 / (N : ℝ) := by
      rw [hc] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ 2 * max C 1)
      have hsimp : q N * ((N : ℝ) * (1 / (2 * max C 1))) * (2 * max C 1)
          = q N * N := by
        field_simp [hMpos.ne']
      rw [hsimp, one_mul] at hmul2
      rw [le_div_iff₀ hNpos]
      linarith
    exact hbound.trans (le_max_right _ _)

lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, f m = ∑ m ∈ Finset.range K, f (m + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), ih, Finset.sum_range_succ]

lemma piSurvReal_succ_eq_sum_add_tail {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ)
    (ν : PMF ℕ) (d K : ℕ) :
    piSurvReal ρ hρ ν (d + 1) =
      (∑ m ∈ Finset.Icc 1 K, piInf ρ m * survReal ρ hρ ν (d + 1) m) +
        ∑' j : ℕ, piInf ρ (j + (K + 1)) * survReal ρ hρ ν (d + 1) (j + (K + 1)) := by
  rw [piSurvReal_eq_tsum hρ hρ1 ν (d + 1)]
  set f : ℕ → ℝ := fun i => piInf ρ i * survReal ρ hρ ν (d + 1) i with hf
  have hsumm : Summable f := summable_piInf_mul_survReal hρ hρ1 ν (d + 1)
  have hsplit := hsumm.sum_add_tsum_nat_add (K + 1)
  rw [← hsplit]
  congr 1
  rw [Finset.sum_range_succ']
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [survReal_succ_zero]
    ring
  rw [hf0, add_zero]
  exact (sum_Icc_one_eq_sum_range f K).symm

lemma piSurvReal_tail_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) (ν : PMF ℕ) (d K : ℕ) :
    (∑' j : ℕ, piInf ρ (j + (K + 1)) * survReal ρ hρ ν d (j + (K + 1)))
      ≤ ρ⁻¹ ^ (K + 1) := by
  have hsum1 : Summable fun j : ℕ => piInf ρ (j + (K + 1)) := summable_piInf_add hρ1 (K + 1)
  have hsum2 : Summable fun j : ℕ =>
      piInf ρ (j + (K + 1)) * survReal ρ hρ ν d (j + (K + 1)) := by
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg (piInf_nonneg hρ1 _) (survReal_nonneg ρ hρ ν d _)) ?_ hsum1
    intro j
    calc piInf ρ (j + (K + 1)) * survReal ρ hρ ν d (j + (K + 1))
        ≤ piInf ρ (j + (K + 1)) * 1 :=
          mul_le_mul_of_nonneg_left (survReal_le_one ρ hρ ν d _) (piInf_nonneg hρ1 _)
      _ = piInf ρ (j + (K + 1)) := mul_one _
  calc (∑' j : ℕ, piInf ρ (j + (K + 1)) * survReal ρ hρ ν d (j + (K + 1)))
      ≤ ∑' j : ℕ, piInf ρ (j + (K + 1)) := by
        refine Summable.tsum_le_tsum (fun j => ?_) hsum2 hsum1
        calc piInf ρ (j + (K + 1)) * survReal ρ hρ ν d (j + (K + 1))
            ≤ piInf ρ (j + (K + 1)) * 1 :=
              mul_le_mul_of_nonneg_left (survReal_le_one ρ hρ ν d _) (piInf_nonneg hρ1 _)
          _ = piInf ρ (j + (K + 1)) := mul_one _
    _ = ρ⁻¹ ^ (K + 1) := tsum_piInf_add hρ1 (K + 1)


/-- **Step 4B-1c (main `π`-weighted survival upper bound).** Assuming the epoch-splitting
shortfall bound `(s (d+1) m)^2 ≤ Δ d (2m)`, the `π`-weighted survival probability decays
as `O(log N / N)`. -/
theorem piSurvReal_le_log_div {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hsplit : ∀ d m : ℕ, 1 ≤ m →
      (survReal ρ hρ ν (d + 1) m) ^ 2 ≤ survShortfall ρ hρ ν d (2 * m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      piSurvReal ρ hρ ν N ≤ C * Real.log (N : ℝ) / (N : ℝ) := by
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hrpos : 0 < 1 - ρ⁻¹ := by linarith
  have hlogρpos : 0 < Real.log ρ := Real.log_pos hρ1
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := 2 / Real.log ρ + 1 / Real.log 2
  have hBpos : 0 < B := by
    dsimp [B]
    positivity
  let Cconst : ℝ := 8 * (1 - ρ⁻¹) * B + 2 / Real.log 2
  have hCpos : 0 < Cconst := by
    dsimp [Cconst]
    positivity
  refine ⟨Cconst, hCpos, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hlogNpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogNge2 : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN : (2 : ℝ) ≤ N)
  set K : ℕ := ⌈2 * Real.log (N : ℝ) / Real.log ρ⌉₊ with hKdef
  have hKpos : 0 < K := by
    rw [hKdef]
    exact Nat.ceil_pos.mpr (by positivity)
  have hK1 : 1 ≤ K := hKpos
  have hKle : (K : ℝ) ≤ B * Real.log (N : ℝ) := by
    have hlt := Nat.ceil_lt_add_one
      (a := 2 * Real.log (N : ℝ) / Real.log ρ) (by positivity)
    have hone : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2pos]
      simpa using hlogNge2
    calc (K : ℝ) ≤ 2 * Real.log (N : ℝ) / Real.log ρ + 1 := by
          rw [hKdef]
          exact hlt.le
      _ ≤ 2 * Real.log (N : ℝ) / Real.log ρ + Real.log (N : ℝ) / Real.log 2 := by
          linarith
      _ = B * Real.log (N : ℝ) := by
          dsimp [B]
          field_simp [hlogρpos.ne', hlog2pos.ne']
  have htau_rho : ρ⁻¹ ^ (K + 1) ≤ ((N : ℝ) ^ 2)⁻¹ :=
    piInf_tail_le hρ1 hN (Nat.le_ceil (2 * Real.log (N : ℝ) / Real.log ρ))
  have hdrop : ∀ d < N, 2 / (N : ℝ) ^ 2 < piSurvReal ρ hρ ν (d + 1) →
      piSurvReal ρ hρ ν d - piSurvReal ρ hρ ν (d + 1) ≥
        (piSurvReal ρ hρ ν (d + 1)) ^ 2 / (4 * (K : ℝ) * (1 - ρ⁻¹)) := by
    intro d _ hbig
    set q := piSurvReal ρ hρ ν (d + 1) with hqdef
    set A := (∑ m ∈ Finset.Icc 1 K, piInf ρ m * survReal ρ hρ ν (d + 1) m)
      with hAdef
    set tail := (∑' j : ℕ, piInf ρ (j + (K + 1)) *
      survReal ρ hρ ν (d + 1) (j + (K + 1))) with htaildef
    have hq_eq : q = A + tail :=
      piSurvReal_succ_eq_sum_add_tail hρ hρ1 ν d K
    have htail_le : tail ≤ 1 / (N : ℝ) ^ 2 := by
      have h := piSurvReal_tail_le hρ hρ1 ν (d + 1) K
      have h' : ρ⁻¹ ^ (K + 1) ≤ 1 / (N : ℝ) ^ 2 := by
        simpa [one_div] using htau_rho
      exact h.trans h'
    have hqpos : 0 < q := lt_trans (by positivity : (0 : ℝ) < 2 / (N : ℝ) ^ 2) hbig
    have hA_ge : q / 2 ≤ A := by
      have hhalf : (1 / 2) * (2 / (N : ℝ) ^ 2) < (1 / 2) * q :=
        mul_lt_mul_of_pos_left hbig (by norm_num)
      have hbig' : 1 / (N : ℝ) ^ 2 < q / 2 := by
        have e1 : (1 / 2) * (2 / (N : ℝ) ^ 2) = 1 / (N : ℝ) ^ 2 := by ring
        have e2 : (1 / 2) * q = q / 2 := by ring
        rwa [e1, e2] at hhalf
      have htail_lt : tail < q / 2 := lt_of_le_of_lt htail_le hbig'
      linarith
    have hcs := cauchy_schwarz_piInf_surv_le (ρ := ρ) hρ1
      (s := fun d i => survReal ρ hρ ν d i)
      (Delta := fun d i => survShortfall ρ hρ ν d i)
      (d := d) (K := K) hK1
      (fun m => survShortfall_nonneg ρ hρ ν d m)
      (fun m hm => hsplit d m (Finset.mem_Icc.mp hm).1)
      (summable_piInf_mul_survShortfall hρ hρ1 hν_summ hν_pos hcrit hρν d)
    have hdrop_eq := piSurvReal_sub_succ_eq_shortfall hρ hρ1 hν_summ hν_pos hcrit hρν d
    have hKrpos : 0 < (K : ℝ) * (1 - ρ⁻¹) :=
      mul_pos (by exact_mod_cast hKpos) hrpos
    have hcs' : A ^ 2 ≤ ((piSurvReal ρ hρ ν d) - piSurvReal ρ hρ ν (d + 1)) *
        ((K : ℝ) * (1 - ρ⁻¹)) := by
      have h := hcs
      change A ^ 2 ≤ (K : ℝ) * (1 - ρ⁻¹) *
        ∑' j : ℕ, piInf ρ j * survShortfall ρ hρ ν d j at h
      rw [← hdrop_eq] at h
      rw [mul_comm] at h
      exact h
    have hstep : A ^ 2 / ((K : ℝ) * (1 - ρ⁻¹)) ≤
        piSurvReal ρ hρ ν d - piSurvReal ρ hρ ν (d + 1) := by
      rw [div_le_iff₀ hKrpos]
      exact hcs'
    have hAsq : (q / 2) ^ 2 ≤ A ^ 2 := by
      have hnn : 0 ≤ q / 2 := by linarith
      exact pow_le_pow_left₀ hnn hA_ge 2
    calc (piSurvReal ρ hρ ν (d + 1)) ^ 2 / (4 * (K : ℝ) * (1 - ρ⁻¹))
        = (q / 2) ^ 2 / ((K : ℝ) * (1 - ρ⁻¹)) := by
          rw [hqdef]
          field_simp [hKrpos.ne']
          ring
      _ ≤ A ^ 2 / ((K : ℝ) * (1 - ρ⁻¹)) :=
          div_le_div_of_nonneg_right hAsq hKrpos.le
      _ ≤ piSurvReal ρ hρ ν d - piSurvReal ρ hρ ν (d + 1) := hstep
  have htel := real_recip_telescoping (q := fun d => piSurvReal ρ hρ ν d)
    (C := 4 * (K : ℝ) * (1 - ρ⁻¹)) hN (by positivity)
    (piSurvReal_zero hρ hρ1 ν) (piSurvReal_le_one hρ hρ1 ν)
    (piSurvReal_succ_le hρ hρ1 hν_summ hν_pos hcrit hρν) hdrop
  -- arithmetic bounds on `Cconst`
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := hlogNpos.le
  have h4rB_nonneg : 0 ≤ 4 * (1 - ρ⁻¹) * B := by positivity
  have hC0_le : 4 * (K : ℝ) * (1 - ρ⁻¹)
      ≤ (4 * (1 - ρ⁻¹) * B) * Real.log (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hKle (by positivity : 0 ≤ 4 * (1 - ρ⁻¹))
    calc 4 * (K : ℝ) * (1 - ρ⁻¹)
        = 4 * (1 - ρ⁻¹) * (K : ℝ) := by ring
      _ ≤ 4 * (1 - ρ⁻¹) * (B * Real.log (N : ℝ)) := h
      _ = 4 * (1 - ρ⁻¹) * B * Real.log (N : ℝ) := by ring
  have hone_le_invlog : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2pos]
    simpa using hlogNge2
  have hmax_le : max (4 * (K : ℝ) * (1 - ρ⁻¹)) 1
      ≤ 4 * (1 - ρ⁻¹) * B * Real.log (N : ℝ) + Real.log (N : ℝ) / Real.log 2 := by
    have h1 : 4 * (K : ℝ) * (1 - ρ⁻¹)
        ≤ 4 * (1 - ρ⁻¹) * B * Real.log (N : ℝ) +
            Real.log (N : ℝ) / Real.log 2 := by
      have hterm_nonneg : 0 ≤ Real.log (N : ℝ) / Real.log 2 :=
        div_nonneg hlogN_nonneg hlog2pos.le
      linarith
    have h2 : (1 : ℝ) ≤ 4 * (1 - ρ⁻¹) * B * Real.log (N : ℝ) +
        Real.log (N : ℝ) / Real.log 2 := by
      have hterm_nonneg : 0 ≤ 4 * (1 - ρ⁻¹) * B * Real.log (N : ℝ) := by positivity
      linarith
    exact max_le h1 h2
  have hmax_le' : 2 * max (4 * (K : ℝ) * (1 - ρ⁻¹)) 1 ≤ Cconst * Real.log (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hmax_le (by norm_num : (0 : ℝ) ≤ 2)
    calc 2 * max (4 * (K : ℝ) * (1 - ρ⁻¹)) 1
        ≤ 2 * (4 * (1 - ρ⁻¹) * B * Real.log (N : ℝ) +
            Real.log (N : ℝ) / Real.log 2) := h
      _ = Cconst * Real.log (N : ℝ) := by
        dsimp [Cconst]
        field_simp
        ring
  have hterm1 : 2 * max (4 * (K : ℝ) * (1 - ρ⁻¹)) 1 / (N : ℝ)
      ≤ Cconst * Real.log (N : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right hmax_le' hNpos.le
  have hlogN_ge : 2 ≤ Cconst * Real.log (N : ℝ) := by
    have hC_le : 2 / Real.log 2 ≤ Cconst := by
      dsimp [Cconst]
      have hnn : 0 ≤ 8 * (1 - ρ⁻¹) * B := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlogNge2 (by positivity : 0 ≤ 2 / Real.log 2)
    have hsimp : 2 / Real.log 2 * Real.log 2 = 2 := by field_simp [hlog2pos.ne']
    calc (2 : ℝ) = 2 / Real.log 2 * Real.log 2 := hsimp.symm
      _ ≤ 2 / Real.log 2 * Real.log (N : ℝ) := hmul
      _ ≤ Cconst * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right hC_le hlogN_nonneg
  have hterm2 : 2 / (N : ℝ) ^ 2 ≤ Cconst * Real.log (N : ℝ) / (N : ℝ) := by
    have hfrac : 2 / (N : ℝ) ^ 2 ≤ 2 / (N : ℝ) := by
      rw [div_le_div_iff₀ hN2pos hNpos]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
        rw [sq]
        simpa using mul_le_mul_of_nonneg_right hN1 hNpos.le
      linarith
    refine hfrac.trans ?_
    exact div_le_div_of_nonneg_right hlogN_ge hNpos.le
  calc piSurvReal ρ hρ ν N
      ≤ max (2 / (N : ℝ) ^ 2) (2 * max (4 * (K : ℝ) * (1 - ρ⁻¹)) 1 / (N : ℝ)) := htel
    _ ≤ Cconst * Real.log (N : ℝ) / (N : ℝ) := max_le hterm2 hterm1


/-! ### 4B-1b: pure list inequality, monotonicity of `s d` in type, and epoch domination -/

lemma prod_map_one_sub_bounds (x : ℕ → ℝ) (h0 : ∀ k, 0 ≤ x k) (h1 : ∀ k, x k ≤ 1) :
    ∀ L : List ℕ,
      0 ≤ (L.map fun k => 1 - x k).prod ∧ (L.map fun k => 1 - x k).prod ≤ 1 := by
  intro L
  induction L with
  | nil => simp
  | cons a rest ih =>
      obtain ⟨ih0, ih1⟩ := ih
      simp only [List.map_cons, List.prod_cons]
      constructor
      · exact mul_nonneg (by linarith [h1 a]) ih0
      · have hfa : 1 - x a ≤ 1 := by linarith [h0 a]
        calc (1 - x a) * (rest.map fun k => 1 - x k).prod
            ≤ 1 * 1 :=
              mul_le_mul hfa ih1 ih0 zero_le_one
          _ = 1 := one_mul 1

/-- If `A` is pointwise dominated by a prefix of `B`, then the product of `1 - x ·`
over `B` is at most the product over `A`, for monotone `x` with values in `[0, 1]`. -/
lemma prod_map_one_sub_antitone {x : ℕ → ℝ} (h0 : ∀ k, 0 ≤ x k) (h1 : ∀ k, x k ≤ 1)
    (hmono : Monotone x) :
    ∀ (A B : List ℕ), A.length ≤ B.length →
      (∀ (r : ℕ) (hrA : r < A.length) (hrB : r < B.length), A[r] ≤ B[r]) →
      (B.map fun k => 1 - x k).prod ≤ (A.map fun k => 1 - x k).prod := by
  intro A
  induction A with
  | nil =>
      intro B _ _
      simpa using (prod_map_one_sub_bounds x h0 h1 B).2
  | cons a as ih =>
      intro B hlen hle
      cases B with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons] at hlen
          have hab : a ≤ b := by
            have := hle 0 (by simp) (by simp)
            simpa using this
          have hfx : 1 - x b ≤ 1 - x a := by linarith [hmono hab]
          have hnonneg : 0 ≤ (bs.map fun k => 1 - x k).prod :=
            (prod_map_one_sub_bounds x h0 h1 bs).1
          have hrec : (bs.map fun k => 1 - x k).prod
              ≤ (as.map fun k => 1 - x k).prod := by
            refine ih bs (by omega) ?_
            intro r hrA hrB
            have := hle (r + 1) (by simp; omega) (by simp; omega)
            simpa using this
          simp only [List.map_cons, List.prod_cons]
          calc (1 - x b) * (bs.map fun k => 1 - x k).prod
              ≤ (1 - x a) * (bs.map fun k => 1 - x k).prod :=
                mul_le_mul_of_nonneg_right hfx hnonneg
            _ ≤ (1 - x a) * (as.map fun k => 1 - x k).prod :=
                mul_le_mul_of_nonneg_left hrec (by linarith [h1 a])

/-- List shortfall inequality: for two concatenated sublists `A ++ B`, the shortfall is at
least the product of the two union-bound surpluses. -/
lemma one_sub_prod_mul_le_shortfall {x : ℕ → ℝ} (h0 : ∀ k, 0 ≤ x k) (h1 : ∀ k, x k ≤ 1)
    (A B : List ℕ) :
    (1 - (A.map fun k => 1 - x k).prod) * (1 - (B.map fun k => 1 - x k).prod)
      ≤ ((A ++ B).map x).sum - (1 - ((A ++ B).map fun k => 1 - x k).prod) := by
  have hA := one_sub_prod_le_sum_map A (fun k _ => h0 k) (fun k _ => h1 k)
  have hB := one_sub_prod_le_sum_map B (fun k _ => h0 k) (fun k _ => h1 k)
  set pA := (A.map fun k => 1 - x k).prod
  set pB := (B.map fun k => 1 - x k).prod
  set a := 1 - pA
  set b := 1 - pB
  have hprod : ((A ++ B).map fun k => 1 - x k).prod = pA * pB := by
    simp [pA, pB, List.map_append, List.prod_append]
  have hsum : ((A ++ B).map x).sum = (A.map x).sum + (B.map x).sum := by
    simp [List.map_append, List.sum_append]
  have hpa : (A.map x).sum = a + ((A.map x).sum - a) := by ring
  have hpb : (B.map x).sum = b + ((B.map x).sum - b) := by ring
  have hA0 : 0 ≤ (A.map x).sum - a := by linarith
  have hB0 : 0 ≤ (B.map x).sum - b := by linarith
  rw [hprod, hsum]
  have hexpand : 1 - pA * pB = a + b - a * b := by dsimp [a, b]; ring
  rw [hexpand]
  nlinarith

/-- `urnColorCount` is monotone in the time horizon. -/
lemma urnColorCount_mono (x : ℕ → UrnState × ℕ) (i : ℕ) :
    Monotone fun n => urnColorCount x n i := by
  classical
  intro n m hnm
  unfold urnColorCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hnm))

/-- A.e. properties of `urnTrajectory` used for monotonicity of the survival probability:
the initial state, monotone colors, and finite zero times. -/
def UrnGood (x : ℕ → UrnState × ℕ) : Prop :=
  x 0 = (initialUrn, 0) ∧
  (∀ m, (x m).1.colors ≤ (x (m + 1)).1.colors ∧
    (x (m + 1)).2 < (x (m + 1)).1.colors) ∧
  (∀ k, 1 ≤ k → urnZeroTime x k ≠ ⊤)

lemma urnTrajectory_ae_good {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∀ᵐ x ∂(urnTrajectory ρ hρ ν), UrnGood x := by
  have h0 : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), x 0 = (initialUrn, 0) :=
    urnTrajectory_ae_zero ρ hρ ν
  have hstep : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ m,
      (x m).1.colors ≤ (x (m + 1)).1.colors ∧
      (x (m + 1)).2 < (x (m + 1)).1.colors :=
    urnTrajectory_ae_step ρ hρ ν
  have hzero : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ k : ℕ, 1 ≤ k → urnZeroTime x k ≠ ⊤ := by
    have hper : ∀ k : ℕ, ∀ᵐ x ∂(urnTrajectory ρ hρ ν), 1 ≤ k → urnZeroTime x k ≠ ⊤ := by
      intro k
      by_cases hk : 1 ≤ k
      · filter_upwards [urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν k initialUrn 0]
          with x hx
        exact fun _ => hx
      · exact Filter.Eventually.of_forall fun _ h => absurd h hk
    exact ae_all_iff.mpr hper
  filter_upwards [h0, hstep, hzero] with x hx0 hxs hxz
  exact ⟨hx0, hxs, hxz⟩

/-- `offspringList` is pointwise dominated (on the same prefix) by `offspringList` at a
larger type, for a good urn trajectory. -/
lemma offspringList_dominated_of_good {x : ℕ → UrnState × ℕ} (hx : UrnGood x)
    {i j : ℕ} (hij : i ≤ j) :
    (offspringList x i).length ≤ (offspringList x j).length ∧
      (∀ (r : ℕ) (hrA : r < (offspringList x i).length)
        (hrB : r < (offspringList x j).length),
        (offspringList x i)[r] ≤ (offspringList x j)[r]) := by
  obtain ⟨hx0, hstep, hzero⟩ := hx
  have hN : urnColorsAtZeroTime x i ≤ urnColorsAtZeroTime x j := by
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · subst hi0
      rw [urnColorsAtZeroTime_zero_of_init hx0]
      exact Nat.zero_le _
    · exact urnColorsAtZeroTime_mono_of_ne_top (fun m => (hstep m).1) hij le_rfl
        (hzero j (by omega))
  constructor
  · unfold offspringList
    simp only [List.length_map, List.length_range]
    exact hN
  · intro r hrA hrB
    have hrNi : r < urnColorsAtZeroTime x i := by
      simpa [offspringList] using hrA
    have hrNj : r < urnColorsAtZeroTime x j := by
      simp only [offspringList, List.length_map, List.length_range] at hrB
      exact hrB
    have hA_eq : (offspringList x i)[r] = urnDrawCountAtZeroTime x i (r + 1) := by
      simp only [offspringList, List.getElem_map, List.getElem_range]
    have hB_eq : (offspringList x j)[r] = urnDrawCountAtZeroTime x j (r + 1) := by
      simp only [offspringList, List.getElem_map, List.getElem_range]
    rw [hA_eq, hB_eq]
    have hi_pos : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        rw [urnColorsAtZeroTime_zero_of_init hx0] at hrNi
        omega
      · omega
    have hj1 : 1 ≤ j := le_trans hi_pos hij
    have ht := urnZeroTime_mono_of_ne_top x hij (hzero j hj1)
    unfold urnDrawCountAtZeroTime
    exact urnColorCount_mono x (r + 1) ht.2

lemma survListReal_offspringList_mono_of_good {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {d : ℕ} (hmono : ∀ i j : ℕ, i ≤ j → survReal ρ hρ ν d i ≤ survReal ρ hρ ν d j)
    {x : ℕ → UrnState × ℕ} (hx : UrnGood x) {i j : ℕ} (hij : i ≤ j) :
    survListReal ρ hρ ν d (offspringList x i)
      ≤ survListReal ρ hρ ν d (offspringList x j) := by
  obtain ⟨hlen, hle⟩ := offspringList_dominated_of_good hx hij
  rw [← prod_one_sub_survReal_eq_survListReal ρ hρ ν d (offspringList x i),
    ← prod_one_sub_survReal_eq_survListReal ρ hρ ν d (offspringList x j)]
  have hprod := prod_map_one_sub_antitone
    (x := fun k => survReal ρ hρ ν d k)
    (fun k => survReal_nonneg ρ hρ ν d k)
    (fun k => survReal_le_one ρ hρ ν d k) hmono
    (offspringList x i) (offspringList x j) hlen hle
  linarith

/-- Integrating any function of the offspring list against the offspring law equals
integrating against `urnTrajectory`. -/
lemma tsum_offspringPMF_mul (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (i : ℕ)
    (F : List ℕ → ℝ≥0∞) :
    (∑' L : List ℕ, offspringPMF ρ hρ ν i L * F L) =
      ∫⁻ x, F (offspringList x i) ∂(urnTrajectory ρ hρ ν) := by
  have hm_map : IsProbabilityMeasure
      ((urnTrajectory ρ hρ ν).map (fun x => offspringList x i)) :=
    ⟨by
      rw [Measure.map_apply (measurable_offspringList i) MeasurableSet.univ]
      unfold urnTrajectory urnTrajectoryFrom
      simp⟩
  have h1 : (∑' L : List ℕ, offspringPMF ρ hρ ν i L * F L) =
      ∫⁻ L, F L ∂((urnTrajectory ρ hρ ν).map (fun x => offspringList x i)) := by
    rw [lintegral_countable']
    refine tsum_congr fun L => ?_
    unfold offspringPMF
    rw [Measure.toPMF_apply _ L, mul_comm]
  rw [h1, lintegral_map (Measurable.of_discrete (f := F)) (measurable_offspringList i)]

lemma survFullE_succ_singleton_eq_lintegral (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (d i : ℕ) :
    survFullE ρ hρ ν (d + 1) [i] =
      ∫⁻ x, ENNReal.ofReal (survListReal ρ hρ ν d (offspringList x i))
        ∂(urnTrajectory ρ hρ ν) := by
  rw [survFullE_succ, bpStepPMF_singleton]
  have hF : ∀ L : List ℕ, survFullE ρ hρ ν d L = ENNReal.ofReal (survListReal ρ hρ ν d L) := by
    intro L
    unfold survListReal
    exact (ENNReal.ofReal_toReal (survFullE_ne_top ρ hρ ν d L)).symm
  simp_rw [hF]
  exact tsum_offspringPMF_mul ρ hρ ν i _

lemma ofReal_survReal_succ_eq_lintegral (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (d i : ℕ) :
    ENNReal.ofReal (survReal ρ hρ ν (d + 1) i) =
      ∫⁻ x, ENNReal.ofReal (survListReal ρ hρ ν d (offspringList x i))
        ∂(urnTrajectory ρ hρ ν) := by
  unfold survReal
  rw [ENNReal.ofReal_toReal (survFullE_ne_top ρ hρ ν (d + 1) [i])]
  exact survFullE_succ_singleton_eq_lintegral ρ hρ ν d i

/-- **Step 4B-1b (type monotonicity).** The one-particle survival probability `s d i` is
nondecreasing in the type `i`. -/
theorem survReal_mono_type {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∀ (d i j : ℕ), i ≤ j → survReal ρ hρ ν d i ≤ survReal ρ hρ ν d j := by
  intro d
  induction d with
  | zero =>
      intro i j _
      simp [survReal_zero]
  | succ d ih =>
      intro i j hij
      rw [← ENNReal.ofReal_le_ofReal_iff (survReal_nonneg ρ hρ ν (d + 1) j)]
      rw [ofReal_survReal_succ_eq_lintegral ρ hρ ν d i,
        ofReal_survReal_succ_eq_lintegral ρ hρ ν d j]
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [urnTrajectory_ae_good hρ hν_summ hρν] with x hx
      exact ENNReal.ofReal_le_ofReal
        (survListReal_offspringList_mono_of_good hρ ν ih hx hij)


/-! ### 4B-1b: pathwise epoch decomposition at the `m`-th zero draw -/

lemma urnZeroCount_add (x : ℕ → UrnState × ℕ) (τ n : ℕ) :
    urnZeroCount x (τ + n)
      = urnZeroCount x τ + urnZeroCount (fun k => x (τ + k)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show τ + (n + 1) = (τ + n) + 1 by omega, urnZeroCount_succ, ih]
      have hsucc := urnZeroCount_succ (fun k => x (τ + k)) n
      rw [hsucc]
      have hidx : x ((τ + n) + 1) = x (τ + (n + 1)) := by
        rw [Nat.add_assoc]
      rw [hidx]
      exact Nat.add_assoc _ _ _

lemma urnColorCount_add (x : ℕ → UrnState × ℕ) (τ n i : ℕ) :
    urnColorCount x (τ + n) i
      = urnColorCount x τ i + urnColorCount (fun k => x (τ + k)) n i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show τ + (n + 1) = (τ + n) + 1 by omega, urnColorCount_succ, ih]
      have hsucc := urnColorCount_succ (fun k => x (τ + k)) n i
      rw [hsucc]
      have hidx : x ((τ + n) + 1) = x (τ + (n + 1)) := by
        rw [Nat.add_assoc]
      rw [hidx]
      exact Nat.add_assoc _ _ _

lemma urnZeroCount_untopD_urnZeroTime (x : ℕ → UrnState × ℕ) {m : ℕ}
    (h : urnZeroTime x m ≠ ⊤) :
    urnZeroCount x ((urnZeroTime x m).untopD 0) = m := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
  have hspec := (urnZeroTime_eq_coe_iff x).mp ht.symm
  rw [← ht, WithTop.untopD_coe]
  exact hspec.1

lemma urnColorCount_untopD_urnZeroTime (x : ℕ → UrnState × ℕ) (k i : ℕ) :
    urnColorCount x ((urnZeroTime x k).untopD 0) i = urnDrawCountAtZeroTime x k i := rfl

/-- After the first `m` zero draws at time `τ`, the remaining zero-count is that of the
shifted trajectory. Consequently `τ_{m+r} = τ + τ'_r`. -/
lemma urnZeroTime_add_shift (x : ℕ → UrnState × ℕ) {m r : ℕ} (hr : 1 ≤ r) {τ : ℕ}
    (hτ : urnZeroTime x m = (τ : WithTop ℕ))
    (hfin : urnZeroTime (fun n => x (τ + n)) r ≠ ⊤) :
    urnZeroTime x (m + r) =
      (((τ + (urnZeroTime (fun n => x (τ + n)) r).untopD 0 : ℕ)) : WithTop ℕ) := by
  set y := fun n => x (τ + n)
  have hcntτ : urnZeroCount x τ = m := by
    have h := (urnZeroTime_eq_coe_iff x).mp hτ
    exact h.1
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hyt : urnZeroTime y r = (t : WithTop ℕ) := ht.symm
  have hspec := (urnZeroTime_eq_coe_iff y).mp hyt
  have hτ' : (urnZeroTime y r).untopD 0 = t := by rw [hyt]; exact WithTop.untopD_coe 0 t
  rw [hτ', urnZeroTime_eq_coe_iff]
  constructor
  · rw [urnZeroCount_add, hcntτ, hspec.1]
  · intro k hk hcount
    by_cases hkτ : k < τ
    · have hcnt_le : urnZeroCount x k ≤ urnZeroCount x τ := urnZeroCount_mono x hkτ.le
      have hne : urnZeroCount x k ≠ m := by
        have hspecx := (urnZeroTime_eq_coe_iff x).mp hτ
        exact hspecx.2 k hkτ
      rw [hcntτ] at hcnt_le
      omega
    · have hkge : τ ≤ k := le_of_not_gt hkτ
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hkge
      have hs_lt : s < t := by omega
      have hkcnt : urnZeroCount x k = m + urnZeroCount y s := by
        rw [hs, urnZeroCount_add, hcntτ]
      rw [hkcnt] at hcount
      have hyne : urnZeroCount y s ≠ r := hspec.2 s hs_lt
      have hyle : urnZeroCount y s ≤ urnZeroCount y t := urnZeroCount_mono y hs_lt.le
      rw [hspec.1] at hyle
      omega

lemma urnZeroTime_draw_zero {x : ℕ → UrnState × ℕ} {m t : ℕ} (hm : 1 ≤ m)
    (ht : urnZeroTime x m = (t : WithTop ℕ)) : (x t).2 = 0 := by
  have hspec := (urnZeroTime_eq_coe_iff x).mp ht
  have htpos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    subst ht0
    rw [urnZeroCount_zero] at hspec
    omega
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hprev := hspec.2 t' (by omega)
  have hle : urnZeroCount x t' ≤ urnZeroCount x (t' + 1) :=
    urnZeroCount_mono x (by omega)
  rw [hspec.1] at hle
  have hsucc := urnZeroCount_succ x t'
  rw [hspec.1] at hsucc
  by_contra hne
  have hz : (if (x (t' + 1)).2 = 0 then 1 else 0) = 0 := by simp [hne]
  rw [hz, add_zero] at hsucc
  exact hprev hsucc.symm

lemma urnColorCount_eq_zero_of_ge_colors {x : ℕ → UrnState × ℕ}
    (hstep : ∀ m, (x m).1.colors ≤ (x (m + 1)).1.colors ∧
      (x (m + 1)).2 < (x (m + 1)).1.colors)
    {n j : ℕ} (hj : (x n).1.colors ≤ j) : urnColorCount x n j = 0 := by
  classical
  unfold urnColorCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm
  simp only [Finset.mem_Icc] at hm
  obtain ⟨hm1, hmn⟩ := hm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hcol : (x (m' + 1)).1.colors ≤ (x (m' + 1 + (n - (m' + 1)))).1.colors :=
    monotone_nat_of_le_succ (fun k => (hstep k).1) (by omega)
  have hcoln : (x (m' + 1)).1.colors ≤ (x n).1.colors := by
    have hn : n = m' + 1 + (n - (m' + 1)) := by omega
    rw [hn]
    exact hcol
  have hdraw : (x (m' + 1)).2 < (x (m' + 1)).1.colors := (hstep m').2
  have : (x (m' + 1)).2 ≠ j := by omega
  exact this

lemma urnColorsAtZeroTime_mono_of_good {x : ℕ → UrnState × ℕ} (hx : UrnGood x)
    {m k : ℕ} (hmk : m ≤ k) :
    urnColorsAtZeroTime x m ≤ urnColorsAtZeroTime x k := by
  obtain ⟨hx0, hstep, hzero⟩ := hx
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    rw [urnColorsAtZeroTime_zero_of_init hx0]
    exact Nat.zero_le _
  · exact urnColorsAtZeroTime_mono_of_ne_top (fun m => (hstep m).1) hmk le_rfl
      (hzero k (le_trans hmpos hmk))

lemma offspringList_split_at {x : ℕ → UrnState × ℕ} (hx : UrnGood x) {m k : ℕ}
    (hmk : m ≤ k) :
    offspringList x k =
      ((List.range (urnColorsAtZeroTime x m)).map fun r =>
          urnColorCount x ((urnZeroTime x k).untopD 0) (r + 1)) ++
      ((List.range (urnColorsAtZeroTime x k - urnColorsAtZeroTime x m)).map fun r =>
          urnColorCount x ((urnZeroTime x k).untopD 0)
            (urnColorsAtZeroTime x m + 1 + r)) := by
  have hN := urnColorsAtZeroTime_mono_of_good hx hmk
  unfold offspringList urnDrawCountAtZeroTime
  have hNk : urnColorsAtZeroTime x k
      = urnColorsAtZeroTime x m + (urnColorsAtZeroTime x k - urnColorsAtZeroTime x m) := by
    omega
  conv_lhs => rw [hNk]
  rw [List.range_add, List.map_append]
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply]
  congr 1
  omega

lemma urnZeroTime_tail_ne_top {x : ℕ → UrnState × ℕ} (hx : UrnGood x)
    {m : ℕ} (hm : 1 ≤ m) :
    urnZeroTime (fun n => x ((urnZeroTime x m).untopD 0 + n)) m ≠ ⊤ := by
  obtain ⟨hx0, hstep, hzero⟩ := hx
  have h2m : 1 ≤ 2 * m := by omega
  have hfin2 := hzero (2 * m) h2m
  have hmfin := hzero m hm
  set τ := (urnZeroTime x m).untopD 0 with hτdef
  set T := (urnZeroTime x (2 * m)).untopD 0 with hTdef
  have hcntτ : urnZeroCount x τ = m :=
    urnZeroCount_untopD_urnZeroTime x hmfin
  have hcntT : urnZeroCount x T = 2 * m :=
    urnZeroCount_untopD_urnZeroTime x hfin2
  -- τ ≤ T by monotonicity of zero times
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hmfin
  obtain ⟨T0, hT0⟩ := WithTop.ne_top_iff_exists.mp hfin2
  have hle : τ ≤ T := by
    have hmono := (urnZeroTime_mono_of_ne_top x (show m ≤ 2 * m by omega) hfin2).2
    have hτ_eq : τ = t := by
      rw [hτdef, ← ht]
      exact WithTop.untopD_coe 0 t
    have hT_eq : T = T0 := by
      rw [hTdef, ← hT0]
      exact WithTop.untopD_coe 0 T0
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hle
  have hcntn : urnZeroCount x (τ + n) = m + urnZeroCount (fun k => x (τ + k)) n := by
    rw [urnZeroCount_add, hcntτ]
  have hne : urnZeroCount (fun k => x (τ + k)) n = m := by
    rw [hn] at hcntT
    have hEq : m + urnZeroCount (fun k => x (τ + k)) n = 2 * m := by
      rw [← hcntn]
      exact hcntT
    omega
  -- wait hcntT is about T, hn : T = τ + n? exists_eq_add_of_le hle gives T = τ + n maybe
  -- derive tail zeroTime ≤ n
  have hleTail : urnZeroTime (fun k => x (τ + k)) m ≤ (n : WithTop ℕ) :=
    (urnZeroTime_le_coe_iff _ hm).mpr ⟨n, le_rfl, hne⟩
  exact ne_top_of_le_ne_top WithTop.coe_ne_top hleTail


/-- Product of extinction probabilities `e(k) = extReal d k` over the colors born after time
`0` up to the `m`-th zero draw of trajectory `y`. New colors are those with index at least
`(y 0).1.colors`. -/
@[expose] noncomputable def newColorProd (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d m : ℕ)
    (y : ℕ → UrnState × ℕ) : ℝ :=
  ((List.range ((y ((urnZeroTime y m).untopD 0)).1.colors - (y 0).1.colors)).map fun r =>
    extReal ρ hρ ν d
      (urnColorCount y ((urnZeroTime y m).untopD 0) ((y 0).1.colors + r))).prod

/-- Survival of the new colors present at the `m`-th zero draw of `y`. -/
@[expose] noncomputable def newColorSurv (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d m : ℕ)
    (y : ℕ → UrnState × ℕ) : ℝ :=
  1 - newColorProd ρ hρ ν d m y

lemma newColorProd_bounds (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d m : ℕ)
    (y : ℕ → UrnState × ℕ) :
    0 ≤ newColorProd ρ hρ ν d m y ∧ newColorProd ρ hρ ν d m y ≤ 1 := by
  have hmap : ((List.range ((y ((urnZeroTime y m).untopD 0)).1.colors - (y 0).1.colors)).map
      fun r => extReal ρ hρ ν d
        (urnColorCount y ((urnZeroTime y m).untopD 0) ((y 0).1.colors + r)))
      = ((List.range ((y ((urnZeroTime y m).untopD 0)).1.colors - (y 0).1.colors)).map
        fun r => 1 - survReal ρ hρ ν d
          (urnColorCount y ((urnZeroTime y m).untopD 0) ((y 0).1.colors + r))) := by
    refine List.map_congr_left fun r _ => ?_
    exact (one_sub_survReal_eq_extReal ρ hρ ν d _).symm
  unfold newColorProd
  rw [List.map_congr_left (l := List.range
    ((y ((urnZeroTime y m).untopD 0)).1.colors - (y 0).1.colors)) (f := fun r => extReal ρ hρ ν d
      (urnColorCount y ((urnZeroTime y m).untopD 0) ((y 0).1.colors + r)))
    (g := fun r => 1 - survReal ρ hρ ν d
      (urnColorCount y ((urnZeroTime y m).untopD 0) ((y 0).1.colors + r)))
    (fun r _ => (one_sub_survReal_eq_extReal ρ hρ ν d _).symm)]
  exact prod_map_one_sub_bounds
    (x := fun r => survReal ρ hρ ν d
      (urnColorCount y ((urnZeroTime y m).untopD 0) ((y 0).1.colors + r)))
    (fun r => survReal_nonneg ρ hρ ν d _) (fun r => survReal_le_one ρ hρ ν d _)
    (List.range ((y ((urnZeroTime y m).untopD 0)).1.colors - (y 0).1.colors))

lemma newColorSurv_nonneg (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d m : ℕ)
    (y : ℕ → UrnState × ℕ) : 0 ≤ newColorSurv ρ hρ ν d m y := by
  unfold newColorSurv
  linarith [(newColorProd_bounds ρ hρ ν d m y).2]

lemma newColorProd_eq_offspringList_of_init {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (d m : ℕ)
    {y : ℕ → UrnState × ℕ} (hy0 : y 0 = (initialUrn, 0)) :
    newColorProd ρ hρ ν d m y =
      ((offspringList y m).map fun k => extReal ρ hρ ν d k).prod := by
  unfold newColorProd
  have hrange : (List.range ((y ((urnZeroTime y m).untopD 0)).1.colors - (y 0).1.colors))
      = List.range (urnColorsAtZeroTime y m) := by
    rw [hy0]
    rfl
  rw [hrange, hy0]
  unfold offspringList urnDrawCountAtZeroTime
  rw [List.map_map]
  refine congrArg List.prod ?_
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply]
  congr 1
  congr 1
  change 1 + r = r + 1
  omega

lemma newColorProd_tail_eq {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ)
    {x : ℕ → UrnState × ℕ} (hx : UrnGood x) {m : ℕ} (hm : 1 ≤ m) :
    newColorProd ρ hρ ν d m
        (fun n => x ((urnZeroTime x m).untopD 0 + n)) =
      ((List.range (urnColorsAtZeroTime x (2 * m) - urnColorsAtZeroTime x m)).map
        fun r => extReal ρ hρ ν d
          (urnColorCount x ((urnZeroTime x (2 * m)).untopD 0)
            (urnColorsAtZeroTime x m + 1 + r))).prod := by
  have htailfin0 : urnZeroTime (fun n => x ((urnZeroTime x m).untopD 0 + n)) m ≠ ⊤ :=
    urnZeroTime_tail_ne_top hx hm
  obtain ⟨hx0, hstep, hzero⟩ := hx
  set τ := (urnZeroTime x m).untopD 0 with hτdef
  set y := fun n => x (τ + n) with hydef
  have htailfin : urnZeroTime y m ≠ ⊤ := htailfin0
  set τ' := (urnZeroTime y m).untopD 0 with hτ'def
  have hτm : urnZeroTime x m = (τ : WithTop ℕ) := by
    have hne := hzero m hm
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
    have hτt : τ = t := by
      rw [hτdef, ← ht]
      exact WithTop.untopD_coe 0 t
    rw [hτt]
    exact ht.symm
  have hshift := urnZeroTime_add_shift x hm hτm htailfin
  have h2m : urnZeroTime x (2 * m) = ((τ + τ' : ℕ) : WithTop ℕ) := by
    have h := hshift
    rw [show m + m = 2 * m by omega] at h
    simpa [hτ'def, y] using h
  have hT : (urnZeroTime x (2 * m)).untopD 0 = τ + τ' := by
    rw [h2m]
    exact WithTop.untopD_coe 0 (τ + τ')
  have hy0 : (y 0).1.colors = (x τ).1.colors := rfl
  have hyT : (y τ').1.colors = (x ((urnZeroTime x (2 * m)).untopD 0)).1.colors := by
    show (x (τ + τ')).1.colors = (x ((urnZeroTime x (2 * m)).untopD 0)).1.colors
    rw [hT]
  have hNm : urnColorsAtZeroTime x m = (x τ).1.colors - 1 := rfl
  have hN2 : urnColorsAtZeroTime x (2 * m)
      = (x ((urnZeroTime x (2 * m)).untopD 0)).1.colors - 1 := rfl
  have hrange : (y τ').1.colors - (y 0).1.colors
      = urnColorsAtZeroTime x (2 * m) - urnColorsAtZeroTime x m := by
    rw [hyT, hy0, hNm, hN2]
    have hc1 : 1 ≤ (x τ).1.colors := (x τ).1.one_le
    have hc2 : (x τ).1.colors ≤ (x ((urnZeroTime x (2 * m)).untopD 0)).1.colors := by
      have hcol := monotone_nat_of_le_succ (fun k => (hstep k).1)
      have hle : τ ≤ (urnZeroTime x (2 * m)).untopD 0 := by
        rw [hT]
        omega
      exact hcol hle
    omega
  unfold newColorProd
  rw [hrange]
  refine congrArg List.prod (List.map_congr_left fun r _ => ?_)
  congr 1
  set j := urnColorsAtZeroTime x m + 1 + r with hjdef
  have hcolτ : (x τ).1.colors = urnColorsAtZeroTime x m + 1 := by
    rw [hNm]
    have hc1 : 1 ≤ (x τ).1.colors := (x τ).1.one_le
    omega
  have hzerobase : urnColorCount x τ j = 0 :=
    urnColorCount_eq_zero_of_ge_colors hstep (by rw [hcolτ]; omega)
  have hidx : (y 0).1.colors + r = j := by
    rw [hy0, hcolτ]
  rw [hidx]
  dsimp only [y]
  rw [hT]
  rw [urnColorCount_add x τ τ' j, hzerobase, zero_add]


lemma prod_newColors_tail_eq {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ)
    {x : ℕ → UrnState × ℕ} (hx : UrnGood x) {m : ℕ} (hm : 1 ≤ m) :
    ((List.range (urnColorsAtZeroTime x (2 * m) - urnColorsAtZeroTime x m)).map
        fun r => 1 - survReal ρ hρ ν d
          (urnColorCount x ((urnZeroTime x (2 * m)).untopD 0)
            (urnColorsAtZeroTime x m + 1 + r))).prod
      = newColorProd ρ hρ ν d m
          (fun n => x ((urnZeroTime x m).untopD 0 + n)) := by
  rw [newColorProd_tail_eq hρ ν d hx hm]
  refine congrArg List.prod ?_
  refine List.map_congr_left fun r _ => ?_
  exact one_sub_survReal_eq_extReal ρ hρ ν d _

lemma prod_oldColors_ge_offspring {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ)
    (hmono_s : ∀ i j : ℕ, i ≤ j → survReal ρ hρ ν d i ≤ survReal ρ hρ ν d j)
    {x : ℕ → UrnState × ℕ} (hx : UrnGood x) {m : ℕ} (hm : 1 ≤ m) :
    ((List.range (urnColorsAtZeroTime x m)).map fun r =>
        1 - survReal ρ hρ ν d
          (urnColorCount x ((urnZeroTime x (2 * m)).untopD 0) (r + 1))).prod
      ≤ ((offspringList x m).map fun k => 1 - survReal ρ hρ ν d k).prod := by
  set C : List ℕ := (List.range (urnColorsAtZeroTime x m)).map fun r =>
    urnColorCount x ((urnZeroTime x (2 * m)).untopD 0) (r + 1) with hC
  have hlenC : (offspringList x m).length ≤ C.length := by
    simp [C, offspringList]
  have hleC : ∀ (r : ℕ) (hrA : r < (offspringList x m).length) (hrB : r < C.length),
      (offspringList x m)[r] ≤ C[r] := by
    intro r hrA hrB
    have hA : (offspringList x m)[r]
        = urnColorCount x ((urnZeroTime x m).untopD 0) (r + 1) := by
      simp only [offspringList, urnDrawCountAtZeroTime, List.getElem_map, List.getElem_range]
    have hCget : C[r] = urnColorCount x ((urnZeroTime x (2 * m)).untopD 0) (r + 1) := by
      simp only [C, List.getElem_map, List.getElem_range]
    rw [hA, hCget]
    have h2mfin := hx.2.2 (2 * m) (by omega)
    have hτle := (urnZeroTime_mono_of_ne_top x (show m ≤ 2 * m by omega) h2mfin).2
    exact urnColorCount_mono x (r + 1) hτle
  have h := prod_map_one_sub_antitone (x := fun k => survReal ρ hρ ν d k)
    (fun k => survReal_nonneg ρ hρ ν d k) (fun k => survReal_le_one ρ hρ ν d k)
    hmono_s (offspringList x m) C hlenC hleC
  simpa [C, List.map_map, Function.comp_def] using h

lemma shortfallPoint_offspringList_2m_ge {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ)
    (hmono_s : ∀ i j : ℕ, i ≤ j → survReal ρ hρ ν d i ≤ survReal ρ hρ ν d j)
    {x : ℕ → UrnState × ℕ} (hx : UrnGood x) {m : ℕ} (hm : 1 ≤ m) :
    survListReal ρ hρ ν d (offspringList x m) *
      newColorSurv ρ hρ ν d m
        (fun n => x ((urnZeroTime x m).untopD 0 + n))
      ≤ survShortfallPoint ρ hρ ν d (offspringList x (2 * m)) := by
  have hsplit := offspringList_split_at hx (m := m) (k := 2 * m) (by omega)
  set Nm := urnColorsAtZeroTime x m with hNm
  set A := (List.range Nm).map fun r =>
    urnColorCount x ((urnZeroTime x (2 * m)).untopD 0) (r + 1) with hAdef
  set B := (List.range (urnColorsAtZeroTime x (2 * m) - Nm)).map fun r =>
    urnColorCount x ((urnZeroTime x (2 * m)).untopD 0) (Nm + 1 + r) with hBdef
  have hL : offspringList x (2 * m) = A ++ B := hsplit
  have h0 : ∀ k, 0 ≤ survReal ρ hρ ν d k := fun k => survReal_nonneg ρ hρ ν d k
  have h1 : ∀ k, survReal ρ hρ ν d k ≤ 1 := fun k => survReal_le_one ρ hρ ν d k
  have hshort := one_sub_prod_mul_le_shortfall (x := fun k => survReal ρ hρ ν d k) h0 h1 A B
  have hA_map : (A.map fun k => 1 - survReal ρ hρ ν d k).prod
      = ((List.range (urnColorsAtZeroTime x m)).map fun r =>
          1 - survReal ρ hρ ν d
            (urnColorCount x ((urnZeroTime x (2 * m)).untopD 0) (r + 1))).prod := by
    rw [hAdef]
    simp only [List.map_map]
    rw [hNm]
    rfl
  have hB_map : (B.map fun k => 1 - survReal ρ hρ ν d k).prod
      = ((List.range (urnColorsAtZeroTime x (2 * m) - urnColorsAtZeroTime x m)).map fun r =>
          1 - survReal ρ hρ ν d
            (urnColorCount x ((urnZeroTime x (2 * m)).untopD 0)
              (urnColorsAtZeroTime x m + 1 + r))).prod := by
    rw [hBdef]
    simp only [List.map_map]
    rw [hNm]
    rfl
  have hA_ge : survListReal ρ hρ ν d (offspringList x m)
      ≤ 1 - (A.map fun k => 1 - survReal ρ hρ ν d k).prod := by
    have hp := prod_oldColors_ge_offspring hρ ν d hmono_s hx hm
    rw [hA_map, ← prod_one_sub_survReal_eq_survListReal ρ hρ ν d (offspringList x m)]
    linarith
  have hB_eq : 1 - (B.map fun k => 1 - survReal ρ hρ ν d k).prod
      = newColorSurv ρ hρ ν d m (fun n => x ((urnZeroTime x m).untopD 0 + n)) := by
    unfold newColorSurv
    rw [hB_map, ← prod_newColors_tail_eq hρ ν d hx hm]
  have hA0 : 0 ≤ 1 - (A.map fun k => 1 - survReal ρ hρ ν d k).prod := by
    have hbounds := prod_map_one_sub_bounds (x := fun k => survReal ρ hρ ν d k) h0 h1 A
    linarith [hbounds.2]
  have hB0 : 0 ≤ 1 - (B.map fun k => 1 - survReal ρ hρ ν d k).prod := by
    have hbounds := prod_map_one_sub_bounds (x := fun k => survReal ρ hρ ν d k) h0 h1 B
    linarith [hbounds.2]
  have hbase : survListReal ρ hρ ν d (offspringList x m) *
      (1 - (B.map fun k => 1 - survReal ρ hρ ν d k).prod)
      ≤ (1 - (A.map fun k => 1 - survReal ρ hρ ν d k).prod) *
        (1 - (B.map fun k => 1 - survReal ρ hρ ν d k).prod) := by
    exact mul_le_mul_of_nonneg_right hA_ge hB0
  have hrhs : ((A ++ B).map fun k => survReal ρ hρ ν d k).sum -
      (1 - ((A ++ B).map fun k => 1 - survReal ρ hρ ν d k).prod)
      = survShortfallPoint ρ hρ ν d (offspringList x (2 * m)) := by
    rw [← hL]
    unfold survShortfallPoint
    rw [prod_one_sub_survReal_eq_survListReal ρ hρ ν d]
  rw [hB_eq] at hbase hshort
  rw [← hrhs]
  exact hbase.trans hshort


/-! ### 4B-1b: finite-horizon domination recursion `A T / H T` -/

lemma tsum_pmf_toReal_eq_one (ν : PMF ℕ) : (∑' j : ℕ, (ν j).toReal) = 1 := by
  have h := ENNReal.tsum_toReal_eq (f := fun j : ℕ => ν j)
    (fun j => PMF.apply_ne_top _ _)
  rw [PMF.tsum_coe] at h
  simpa using h.symm

lemma prodE_bounds {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1)
    (v : List ℕ) : 0 ≤ (v.map e).prod ∧ (v.map e).prod ≤ 1 := by
  induction v with
  | nil => simp
  | cons a rest ih =>
      obtain ⟨ih0, ih1⟩ := ih
      simp only [List.map_cons, List.prod_cons]
      constructor
      · exact mul_nonneg (he0 a) ih0
      · calc e a * (rest.map e).prod ≤ 1 * 1 :=
              mul_le_mul (he1 a) ih1 ih0 zero_le_one
          _ = 1 := one_mul 1

@[expose] noncomputable def ahStep (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ)
    (prev : (ℕ → List ℕ → ℝ) × (ℕ → List ℕ → ℝ)) :
    (ℕ → List ℕ → ℝ) × (ℕ → List ℕ → ℝ) :=
  let Hprev := prev.2
  let Anew : ℕ → List ℕ → ℝ := fun m v =>
    match m with
    | 0 => (v.map e).prod
    | m + 1 =>
        (ρ / (ρ + v.length)) * Hprev m v +
          (1 / (ρ + v.length)) *
            ∑ r ∈ Finset.range v.length,
              Hprev (m + 1) (v.set r (v.getD r 0 + 1))
  let Hnew : ℕ → List ℕ → ℝ := fun m v =>
    match m with
    | 0 => (v.map e).prod
    | m + 1 =>
        ∑' j : ℕ, (ν j).toReal * Anew (m + 1) (v ++ List.replicate j 0)
  (Anew, Hnew)

@[expose] noncomputable def ahBase (e : ℕ → ℝ) :
    (ℕ → List ℕ → ℝ) × (ℕ → List ℕ → ℝ) :=
  (fun m v => match m with | 0 => (v.map e).prod | _ + 1 => 0,
   fun m v => match m with | 0 => (v.map e).prod | _ + 1 => 0)

@[expose] noncomputable def AH (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) :
    ℕ → (ℕ → List ℕ → ℝ) × (ℕ → List ℕ → ℝ)
  | 0 => ahBase e
  | T + 1 => ahStep ρ ν e (AH ρ ν e T)

@[expose] noncomputable def Afun (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) (T m : ℕ) (v : List ℕ) : ℝ :=
  (AH ρ ν e T).1 m v

@[expose] noncomputable def Hfun (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) (T m : ℕ) (v : List ℕ) : ℝ :=
  (AH ρ ν e T).2 m v

@[simp] lemma Afun_zero_zero (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) (v : List ℕ) :
    Afun ρ ν e 0 0 v = (v.map e).prod := rfl

@[simp] lemma Hfun_zero_zero (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) (v : List ℕ) :
    Hfun ρ ν e 0 0 v = (v.map e).prod := rfl

@[simp] lemma Afun_zero_succ (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) (m : ℕ) (v : List ℕ) :
    Afun ρ ν e 0 (m + 1) v = 0 := rfl

@[simp] lemma Hfun_zero_succ (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) (m : ℕ) (v : List ℕ) :
    Hfun ρ ν e 0 (m + 1) v = 0 := rfl

@[simp] lemma Afun_succ_zero (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) (T : ℕ) (v : List ℕ) :
    Afun ρ ν e (T + 1) 0 v = (v.map e).prod := rfl

@[simp] lemma Hfun_succ_zero (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) (T : ℕ) (v : List ℕ) :
    Hfun ρ ν e (T + 1) 0 v = (v.map e).prod := rfl

lemma Afun_succ_succ (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) (T m : ℕ) (v : List ℕ) :
    Afun ρ ν e (T + 1) (m + 1) v =
      (ρ / (ρ + v.length)) * Hfun ρ ν e T m v +
        (1 / (ρ + v.length)) *
          ∑ r ∈ Finset.range v.length,
            Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1)) := rfl

lemma Hfun_succ_succ (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) (T m : ℕ) (v : List ℕ) :
    Hfun ρ ν e (T + 1) (m + 1) v =
      ∑' j : ℕ, (ν j).toReal *
        Afun ρ ν e (T + 1) (m + 1) (v ++ List.replicate j 0) := rfl


lemma Afun_Hfun_bounds {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) :
    ∀ T m v,
      (0 ≤ Afun ρ ν e T m v ∧ Afun ρ ν e T m v ≤ 1) ∧
      (0 ≤ Hfun ρ ν e T m v ∧ Hfun ρ ν e T m v ≤ 1) := by
  intro T
  induction T with
  | zero =>
      intro m v
      cases m with
      | zero =>
          constructor <;> simp [prodE_bounds he0 he1 v]
      | succ m =>
          constructor <;> simp
  | succ T ih =>
      have hAb : ∀ m v, 0 ≤ Afun ρ ν e (T + 1) m v ∧ Afun ρ ν e (T + 1) m v ≤ 1 := by
        intro m v
        cases m with
        | zero => exact prodE_bounds he0 he1 v
        | succ m =>
            set D : ℝ := ρ + (v.length : ℝ) with hDdef
            have hDpos : 0 < D := by
              rw [hDdef]
              have : (0 : ℝ) ≤ (v.length : ℝ) := Nat.cast_nonneg _
              linarith
            have hDne : D ≠ 0 := hDpos.ne'
            have hDval : D = ρ + (v.length : ℝ) := rfl
            set S : ℝ := ∑ r ∈ Finset.range v.length,
              Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1)) with hSdef
            have hS0 : 0 ≤ S :=
              Finset.sum_nonneg fun r _ => (ih (m + 1) _).2.1
            have hSle : S ≤ (v.length : ℝ) := by
              calc S ≤ ∑ _r ∈ Finset.range v.length, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun r _ => (ih (m + 1) _).2.2
                _ = ((Finset.range v.length).card : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                _ = (v.length : ℝ) := by simp
            constructor
            · rw [Afun_succ_succ]
              have hc1 : 0 ≤ ρ / D := div_nonneg hρ.le hDpos.le
              have hc2 : 0 ≤ 1 / D := one_div_nonneg.mpr hDpos.le
              exact add_nonneg (mul_nonneg hc1 (ih m v).2.1) (mul_nonneg hc2 hS0)
            · rw [Afun_succ_succ]
              have heq : (ρ / D) * Hfun ρ ν e T m v + (1 / D) * S
                  = (ρ * Hfun ρ ν e T m v + S) / D := by
                field_simp [hDne]
              rw [heq, div_le_one hDpos]
              have hHle : Hfun ρ ν e T m v ≤ 1 := (ih m v).2.2
              have hH0 : 0 ≤ Hfun ρ ν e T m v := (ih m v).2.1
              have hmul : ρ * Hfun ρ ν e T m v ≤ ρ * 1 :=
                mul_le_mul_of_nonneg_left hHle hρ.le
              rw [hDval]
              linarith
      have hHb : ∀ m v, 0 ≤ Hfun ρ ν e (T + 1) m v ∧ Hfun ρ ν e (T + 1) m v ≤ 1 := by
        intro m v
        cases m with
        | zero => exact prodE_bounds he0 he1 v
        | succ m =>
            rw [Hfun_succ_succ]
            set f : ℕ → ℝ := fun j =>
              (ν j).toReal * Afun ρ ν e (T + 1) (m + 1) (v ++ List.replicate j 0)
              with hf
            have hf0 : ∀ j, 0 ≤ f j := fun j =>
              mul_nonneg ENNReal.toReal_nonneg (hAb (m + 1) _).1
            have hfle : ∀ j, f j ≤ (ν j).toReal := fun j => by
              dsimp only [f]
              calc (ν j).toReal * Afun ρ ν e (T + 1) (m + 1) (v ++ List.replicate j 0)
                  ≤ (ν j).toReal * 1 :=
                    mul_le_mul_of_nonneg_left (hAb (m + 1) _).2 ENNReal.toReal_nonneg
                _ = (ν j).toReal := mul_one _
            have hsumm : Summable f :=
              Summable.of_nonneg_of_le hf0 hfle (summable_pmf_toReal ν)
            constructor
            · exact tsum_nonneg hf0
            · calc (∑' j : ℕ, f j) ≤ ∑' j : ℕ, (ν j).toReal :=
                    Summable.tsum_le_tsum hfle hsumm (summable_pmf_toReal ν)
                _ = 1 := tsum_pmf_toReal_eq_one ν
      intro m v
      exact ⟨hAb m v, hHb m v⟩


@[expose] def ListLE (v w : List ℕ) : Prop :=
  v.length = w.length ∧
    ∀ (r : ℕ) (hrv : r < v.length) (hrw : r < w.length), v[r] ≤ w[r]

lemma ListLE.refl (v : List ℕ) : ListLE v v :=
  ⟨rfl, fun _ _ _ => le_rfl⟩

lemma ListLE.trans {u v w : List ℕ} (huv : ListLE u v) (hvw : ListLE v w) : ListLE u w := by
  refine ⟨huv.1.trans hvw.1, fun r hru hrw => ?_⟩
  have hlen := huv.1
  have hrv : r < v.length := by omega
  exact (huv.2 r hru hrv).trans (hvw.2 r hrv hrw)

lemma List.getD_eq_getElem_of_lt {v : List ℕ} {r : ℕ} (h : r < v.length) :
    v.getD r 0 = v[r] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

lemma ListLE.getD_le {v w : List ℕ} (h : ListLE v w) {r : ℕ}
    (hrv : r < v.length) (hrw : r < w.length) :
    v.getD r 0 ≤ w.getD r 0 := by
  rw [List.getD_eq_getElem_of_lt hrv, List.getD_eq_getElem_of_lt hrw]
  exact h.2 r hrv hrw

lemma ListLE.set_both {v w : List ℕ} (h : ListLE v w) {i : ℕ} (hi : i < v.length) :
    ListLE (v.set i (v.getD i 0 + 1)) (w.set i (w.getD i 0 + 1)) := by
  have hlen := h.1
  have hw : i < w.length := by omega
  constructor
  · simp [List.length_set, h.1]
  · intro r hr1 hr2
    simp only [List.length_set] at hr1 hr2
    rw [List.getElem_set, List.getElem_set]
    by_cases hri : i = r
    · subst hri
      simp only [↓reduceIte]
      have := h.getD_le hi hw
      linarith
    · simp only [hri, ↓reduceIte]
      exact h.2 r hr1 hr2

lemma prodE_antitone {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k)
    (heanti : Antitone e) :
    ∀ {v w : List ℕ}, v.length = w.length →
      (∀ (r : ℕ) (hrv : r < v.length) (hrw : r < w.length), v[r] ≤ w[r]) →
      (w.map e).prod ≤ (v.map e).prod := by
  intro v
  induction v with
  | nil =>
      intro w hlen _
      cases w with
      | nil => simp
      | cons b bs => simp at hlen
  | cons a as ih =>
      intro w hlen hle
      cases w with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons] at hlen
          have hab : a ≤ b := by
            have := hle 0 (by simp) (by simp)
            simpa using this
          have hreb : e b ≤ e a := heanti hab
          have hrec : (bs.map e).prod ≤ (as.map e).prod := by
            refine ih (by omega) ?_
            intro r hrA hrB
            have := hle (r + 1) (by simp; omega) (by simp; omega)
            simpa using this
          simp only [List.map_cons, List.prod_cons]
          calc e b * (bs.map e).prod
              ≤ e a * (bs.map e).prod :=
                mul_le_mul_of_nonneg_right hreb (List.prod_nonneg fun y hy => by
                  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
                  exact he0 k)
            _ ≤ e a * (as.map e).prod :=
                mul_le_mul_of_nonneg_left hrec (he0 a)

lemma prodE_append_zero_le {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1)
    (v : List ℕ) :
    ((v ++ [0]).map e).prod ≤ (v.map e).prod := by
  have hp := prodE_bounds he0 he1 v
  rw [List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  calc (v.map e).prod * e 0 ≤ (v.map e).prod * 1 :=
        mul_le_mul_of_nonneg_left (he1 0) hp.1
    _ = (v.map e).prod := mul_one _

lemma ListLE_append_zero_append_one (v : List ℕ) :
    ListLE (v ++ [0]) (v ++ [1]) := by
  constructor
  · simp
  · intro r hr0 hr1
    simp only [List.length_append, List.length_singleton] at hr0 hr1
    rw [List.getElem_append, List.getElem_append]
    by_cases h : r < v.length
    · simp [h]
    · have hr : r = v.length := by omega
      subst hr
      simp

lemma set_append_zero_getD (v : List ℕ) {r : ℕ} (hr : r < v.length) :
    (v ++ [0]).set r ((v ++ [0]).getD r 0 + 1)
      = (v.set r (v.getD r 0 + 1)) ++ [0] := by
  have hget : (v ++ [0]).getD r 0 = v.getD r 0 := by
    have hlen : r < (v ++ [0]).length := by simp; omega
    rw [List.getD_eq_getElem_of_lt hlen, List.getD_eq_getElem_of_lt hr,
      List.getElem_append]
    simp [hr]
  rw [hget, List.set_append]
  simp [hr]

lemma set_append_zero_last (v : List ℕ) :
    (v ++ [0]).set v.length ((v ++ [0]).getD v.length 0 + 1) = v ++ [1] := by
  have hlen : v.length < (v ++ [0]).length := by simp
  have hget : (v ++ [0]).getD v.length 0 = 0 := by
    rw [List.getD_eq_getElem_of_lt hlen, List.getElem_append]
    simp
  rw [hget]
  rw [List.set_append]
  simp

lemma append_replicate_zero_le_of_append_zero {f : ℕ → List ℕ → ℝ}
    (h3 : ∀ m v, f m (v ++ [0]) ≤ f m v) :
    ∀ (m : ℕ) (v : List ℕ) (j : ℕ), f m (v ++ List.replicate j 0) ≤ f m v := by
  intro m v j
  induction j with
  | zero => simp
  | succ j ih =>
      have hrew : v ++ List.replicate (j + 1) 0
          = (v ++ List.replicate j 0) ++ [0] := by
        rw [List.replicate_succ', List.append_assoc]
      rw [hrew]
      exact (h3 m (v ++ List.replicate j 0)).trans ih


lemma tsum_pmf_mul_le {ν : PMF ℕ} {F G : ℕ → ℝ}
    (hF0 : ∀ j, 0 ≤ F j) (hFG : ∀ j, F j ≤ G j)
    (hFb : ∀ j, F j ≤ 1) (hGb : ∀ j, G j ≤ 1) :
    (∑' j : ℕ, (ν j).toReal * F j) ≤ (∑' j : ℕ, (ν j).toReal * G j) := by
  have hG0 : ∀ j, 0 ≤ G j := fun j => (hF0 j).trans (hFG j)
  have hsummF : Summable fun j : ℕ => (ν j).toReal * F j :=
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg ENNReal.toReal_nonneg (hF0 j))
      (fun j => by
        calc (ν j).toReal * F j ≤ (ν j).toReal * 1 :=
              mul_le_mul_of_nonneg_left (hFb j) ENNReal.toReal_nonneg
          _ = (ν j).toReal := mul_one _)
      (summable_pmf_toReal ν)
  have hsummG : Summable fun j : ℕ => (ν j).toReal * G j :=
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg ENNReal.toReal_nonneg (hG0 j))
      (fun j => by
        calc (ν j).toReal * G j ≤ (ν j).toReal * 1 :=
              mul_le_mul_of_nonneg_left (hGb j) ENNReal.toReal_nonneg
          _ = (ν j).toReal := mul_one _)
      (summable_pmf_toReal ν)
  exact Summable.tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (hFG j) ENNReal.toReal_nonneg) hsummF hsummG

lemma tsum_pmf_mul_const (ν : PMF ℕ) (c : ℝ) :
    (∑' j : ℕ, (ν j).toReal * c) = c := by
  rw [tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]

lemma ListLE.append_replicate_zero {v w : List ℕ} (h : ListLE v w) (j : ℕ) :
    ListLE (v ++ List.replicate j 0) (w ++ List.replicate j 0) := by
  constructor
  · simp [h.1]
  · intro r hr1 hr2
    simp only [List.length_append, List.length_replicate] at hr1 hr2
    rw [List.getElem_append, List.getElem_append]
    have hlen := h.1
    by_cases hv : r < v.length
    · have hw : r < w.length := by omega
      simp only [hv, hw, ↓reduceDIte]
      exact h.2 r hv hw
    · have hrv : v.length ≤ r := le_of_not_gt hv
      have hrw : w.length ≤ r := by omega
      have hnotw : ¬ r < w.length := by omega
      simp only [hv, hnotw, ↓reduceDIte]
      simp [List.getElem_replicate]

lemma Hfun_le_Afun_succ {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) {T m : ℕ} {v : List ℕ}
    (h3a : ∀ m v, Afun ρ ν e T m (v ++ [0]) ≤ Afun ρ ν e T m v)
    (h1a : ∀ m v, Afun ρ ν e T m v ≤ Afun ρ ν e (T + 1) m v) :
    Hfun ρ ν e T (m + 1) v ≤ Afun ρ ν e (T + 1) (m + 1) v := by
  cases T with
  | zero =>
      rw [Hfun_zero_succ]
      exact (Afun_Hfun_bounds hρ he0 he1 1 (m + 1) v).1.1
  | succ T' =>
      rw [Hfun_succ_succ]
      have hrep := append_replicate_zero_le_of_append_zero
        (f := Afun ρ ν e (T' + 1)) h3a (m + 1) v
      have hstep : (∑' j : ℕ, (ν j).toReal *
            Afun ρ ν e (T' + 1) (m + 1) (v ++ List.replicate j 0))
          ≤ ∑' j : ℕ, (ν j).toReal * Afun ρ ν e (T' + 1) (m + 1) v := by
        refine tsum_pmf_mul_le
          (fun j => (Afun_Hfun_bounds hρ he0 he1 (T' + 1) (m + 1) _).1.1)
          (fun j => hrep j)
          (fun j => (Afun_Hfun_bounds hρ he0 he1 (T' + 1) (m + 1) _).1.2)
          (fun _ => (Afun_Hfun_bounds hρ he0 he1 (T' + 1) (m + 1) v).1.2)
      calc (∑' j : ℕ, (ν j).toReal *
              Afun ρ ν e (T' + 1) (m + 1) (v ++ List.replicate j 0))
          ≤ ∑' j : ℕ, (ν j).toReal * Afun ρ ν e (T' + 1) (m + 1) v := hstep
        _ = Afun ρ ν e (T' + 1) (m + 1) v := tsum_pmf_mul_const ν _
        _ ≤ Afun ρ ν e ((T' + 1) + 1) (m + 1) v := h1a (m + 1) v


lemma Afun_append_zero_step {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    {T m : ℕ} {v : List ℕ}
    (h3h : ∀ m v, Hfun ρ ν e T m (v ++ [0]) ≤ Hfun ρ ν e T m v)
    (h2h : ∀ m v w, ListLE v w → Hfun ρ ν e T m w ≤ Hfun ρ ν e T m v)
    (hHle : Hfun ρ ν e T (m + 1) v ≤ Afun ρ ν e (T + 1) (m + 1) v) :
    Afun ρ ν e (T + 1) (m + 1) (v ++ [0]) ≤
      Afun ρ ν e (T + 1) (m + 1) v := by
  have hlen1 : (v ++ [0]).length = v.length + 1 := by simp
  have hD1pos : 0 < ρ + ((v ++ [0]).length : ℝ) := by
    have : (0 : ℝ) ≤ ((v ++ [0]).length : ℝ) := Nat.cast_nonneg _
    linarith
  have hD0pos : 0 < ρ + (v.length : ℝ) := by
    have : (0 : ℝ) ≤ (v.length : ℝ) := Nat.cast_nonneg _
    linarith
  have hSnew_le : (∑ r ∈ Finset.range (v ++ [0]).length,
        Hfun ρ ν e T (m + 1) ((v ++ [0]).set r ((v ++ [0]).getD r 0 + 1)))
      ≤ (∑ r ∈ Finset.range v.length,
          Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1)))
        + Hfun ρ ν e T (m + 1) v := by
    rw [hlen1, Finset.sum_range_succ]
    have h1 : (∑ r ∈ Finset.range v.length,
          Hfun ρ ν e T (m + 1) ((v ++ [0]).set r ((v ++ [0]).getD r 0 + 1)))
        ≤ ∑ r ∈ Finset.range v.length,
          Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1)) := by
      refine Finset.sum_le_sum fun r hr => ?_
      rw [set_append_zero_getD v (Finset.mem_range.mp hr)]
      exact h3h (m + 1) _
    have hlast1 : Hfun ρ ν e T (m + 1)
          ((v ++ [0]).set v.length ((v ++ [0]).getD v.length 0 + 1))
        ≤ Hfun ρ ν e T (m + 1) v := by
      rw [set_append_zero_last v]
      have h2 := h2h (m + 1) (v ++ [0]) (v ++ [1]) (ListLE_append_zero_append_one v)
      exact h2.trans (h3h (m + 1) v)
    exact add_le_add h1 hlast1
  rw [Afun_succ_succ (T := T) (m := m) (v := v ++ [0]),
      Afun_succ_succ (T := T) (m := m) (v := v)]
  have hDlen : ((v ++ [0]).length : ℝ) = (v.length : ℝ) + 1 := by
    rw [hlen1]
    push_cast
    ring
  have hD1eq : ρ + ((v ++ [0]).length : ℝ) = (ρ + (v.length : ℝ)) + 1 := by
    rw [hDlen]
    ring
  have hleft_id : (ρ + ((v ++ [0]).length : ℝ)) *
      ((ρ / (ρ + ((v ++ [0]).length : ℝ))) * Hfun ρ ν e T m (v ++ [0]) +
        (1 / (ρ + ((v ++ [0]).length : ℝ))) *
          ∑ r ∈ Finset.range (v ++ [0]).length,
            Hfun ρ ν e T (m + 1) ((v ++ [0]).set r ((v ++ [0]).getD r 0 + 1)))
      = ρ * Hfun ρ ν e T m (v ++ [0]) +
          ∑ r ∈ Finset.range (v ++ [0]).length,
            Hfun ρ ν e T (m + 1) ((v ++ [0]).set r ((v ++ [0]).getD r 0 + 1)) := by
    field_simp [hD1pos.ne']
  have hright_id : (ρ + ((v ++ [0]).length : ℝ)) *
      ((ρ / (ρ + (v.length : ℝ))) * Hfun ρ ν e T m v +
        (1 / (ρ + (v.length : ℝ))) *
          ∑ r ∈ Finset.range v.length,
            Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1)))
      = ρ * Hfun ρ ν e T m v +
          (∑ r ∈ Finset.range v.length,
            Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1))) +
          Afun ρ ν e (T + 1) (m + 1) v := by
    rw [hD1eq, Afun_succ_succ (T := T) (m := m) (v := v)]
    field_simp [hD0pos.ne']
  have hmul : (ρ + ((v ++ [0]).length : ℝ)) *
      ((ρ / (ρ + ((v ++ [0]).length : ℝ))) * Hfun ρ ν e T m (v ++ [0]) +
        (1 / (ρ + ((v ++ [0]).length : ℝ))) *
          ∑ r ∈ Finset.range (v ++ [0]).length,
            Hfun ρ ν e T (m + 1) ((v ++ [0]).set r ((v ++ [0]).getD r 0 + 1)))
      ≤ (ρ + ((v ++ [0]).length : ℝ)) *
      ((ρ / (ρ + (v.length : ℝ))) * Hfun ρ ν e T m v +
        (1 / (ρ + (v.length : ℝ))) *
          ∑ r ∈ Finset.range v.length,
            Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1))) := by
    rw [hleft_id, hright_id]
    have h0 : Hfun ρ ν e T m (v ++ [0]) ≤ Hfun ρ ν e T m v := h3h m v
    have h1 : ρ * Hfun ρ ν e T m (v ++ [0]) ≤ ρ * Hfun ρ ν e T m v :=
      mul_le_mul_of_nonneg_left h0 hρ.le
    linarith
  exact le_of_mul_le_mul_left hmul hD1pos


lemma append_zero_append_replicate (v : List ℕ) (j : ℕ) :
    (v ++ [0]) ++ List.replicate j 0 = (v ++ List.replicate j 0) ++ [0] := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [List.replicate_succ']
      conv_lhs => rw [← List.append_assoc (v ++ [0]) (List.replicate j 0) [0]]
      conv_rhs => rw [← List.append_assoc v (List.replicate j 0) [0]]
      rw [ih]

@[expose] def GoodT (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) (T : ℕ) : Prop :=
  (∀ m v, Afun ρ ν e T m v ≤ Afun ρ ν e (T + 1) m v) ∧
  (∀ m v, Hfun ρ ν e T m v ≤ Hfun ρ ν e (T + 1) m v) ∧
  (∀ m v w, ListLE v w → Afun ρ ν e T m w ≤ Afun ρ ν e T m v) ∧
  (∀ m v w, ListLE v w → Hfun ρ ν e T m w ≤ Hfun ρ ν e T m v) ∧
  (∀ m v, Afun ρ ν e T m (v ++ [0]) ≤ Afun ρ ν e T m v) ∧
  (∀ m v, Hfun ρ ν e T m (v ++ [0]) ≤ Hfun ρ ν e T m v)

theorem goodT_all {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (heanti : Antitone e) :
    ∀ T : ℕ, GoodT ρ ν e T := by
  intro T
  induction T with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro m v
        cases m with
        | zero => simp
        | succ m =>
            rw [Afun_zero_succ]
            exact (Afun_Hfun_bounds hρ he0 he1 1 (m + 1) v).1.1
      · intro m v
        cases m with
        | zero => simp
        | succ m =>
            rw [Hfun_zero_succ]
            exact (Afun_Hfun_bounds hρ he0 he1 1 (m + 1) v).2.1
      · intro m v w hle
        cases m with
        | zero =>
            simp only [Afun_zero_zero]
            exact prodE_antitone he0 heanti hle.1 hle.2
        | succ m => simp [Afun_zero_succ]
      · intro m v w hle
        cases m with
        | zero =>
            simp only [Hfun_zero_zero]
            exact prodE_antitone he0 heanti hle.1 hle.2
        | succ m => simp [Hfun_zero_succ]
      · intro m v
        cases m with
        | zero =>
            simp only [Afun_zero_zero]
            exact prodE_append_zero_le he0 he1 v
        | succ m => simp [Afun_zero_succ]
      · intro m v
        cases m with
        | zero =>
            simp only [Hfun_zero_zero]
            exact prodE_append_zero_le he0 he1 v
        | succ m => simp [Hfun_zero_succ]
  | succ T ih =>
      obtain ⟨h1a, h1h, h2a, h2h, h3a, h3h⟩ := ih
      have hDpos_of : ∀ (L : List ℕ), 0 < ρ + (L.length : ℝ) := by
        intro L
        have : (0 : ℝ) ≤ (L.length : ℝ) := Nat.cast_nonneg _
        linarith
      -- (1a) A monotone in T
      have h1a' : ∀ m v, Afun ρ ν e (T + 1) m v ≤ Afun ρ ν e ((T + 1) + 1) m v := by
        intro m v
        cases m with
        | zero => simp
        | succ m =>
            rw [Afun_succ_succ (T := T) (m := m) (v := v),
              Afun_succ_succ (T := T + 1) (m := m) (v := v)]
            have hDpos := hDpos_of v
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left (h1h m v) (div_nonneg hρ.le hDpos.le)
            · refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hDpos.le)
              exact Finset.sum_le_sum fun r _ => h1h (m + 1) _
      -- (1h) H monotone in T
      have h1h' : ∀ m v, Hfun ρ ν e (T + 1) m v ≤ Hfun ρ ν e ((T + 1) + 1) m v := by
        intro m v
        cases m with
        | zero => simp
        | succ m =>
            rw [Hfun_succ_succ (T := T) (m := m) (v := v),
              Hfun_succ_succ (T := T + 1) (m := m) (v := v)]
            refine tsum_pmf_mul_le
              (fun j => (Afun_Hfun_bounds hρ he0 he1 (T + 1) (m + 1) _).1.1)
              (fun j => h1a' (m + 1) (v ++ List.replicate j 0))
              (fun j => (Afun_Hfun_bounds hρ he0 he1 (T + 1) (m + 1) _).1.2)
              (fun j => (Afun_Hfun_bounds hρ he0 he1 ((T + 1) + 1) (m + 1) _).1.2)
      -- (2a) A antitone in entries
      have h2a' : ∀ m v w, ListLE v w →
          Afun ρ ν e (T + 1) m w ≤ Afun ρ ν e (T + 1) m v := by
        intro m v w hle
        cases m with
        | zero =>
            simp only [Afun_succ_zero]
            exact prodE_antitone he0 heanti hle.1 hle.2
        | succ m =>
            rw [Afun_succ_succ (T := T) (m := m) (v := w),
              Afun_succ_succ (T := T) (m := m) (v := v)]
            have hwlen : w.length = v.length := hle.1.symm
            rw [hwlen]
            have hDpos := hDpos_of v
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left (h2h m v w hle) (div_nonneg hρ.le hDpos.le)
            · refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hDpos.le)
              refine Finset.sum_le_sum fun r hr => ?_
              have hmem : r < v.length := Finset.mem_range.mp hr
              exact h2h (m + 1) _ _ (hle.set_both hmem)
      -- (2h) H antitone in entries
      have h2h' : ∀ m v w, ListLE v w →
          Hfun ρ ν e (T + 1) m w ≤ Hfun ρ ν e (T + 1) m v := by
        intro m v w hle
        cases m with
        | zero =>
            simp only [Hfun_succ_zero]
            exact prodE_antitone he0 heanti hle.1 hle.2
        | succ m =>
            rw [Hfun_succ_succ (T := T) (m := m) (v := w),
              Hfun_succ_succ (T := T) (m := m) (v := v)]
            refine tsum_pmf_mul_le
              (fun j => (Afun_Hfun_bounds hρ he0 he1 (T + 1) (m + 1) _).1.1)
              (fun j => h2a' (m + 1) _ _ (hle.append_replicate_zero j))
              (fun j => (Afun_Hfun_bounds hρ he0 he1 (T + 1) (m + 1) _).1.2)
              (fun j => (Afun_Hfun_bounds hρ he0 he1 (T + 1) (m + 1) _).1.2)
      -- (3a) A antitone under appending 0
      have h3a' : ∀ m v, Afun ρ ν e (T + 1) m (v ++ [0]) ≤ Afun ρ ν e (T + 1) m v := by
        intro m v
        cases m with
        | zero =>
            simp only [Afun_succ_zero]
            exact prodE_append_zero_le he0 he1 v
        | succ m =>
            have hHle : Hfun ρ ν e T (m + 1) v ≤ Afun ρ ν e (T + 1) (m + 1) v :=
              Hfun_le_Afun_succ hρ he0 he1 (T := T) (m := m) (v := v) h3a h1a
            exact Afun_append_zero_step hρ (T := T) (m := m) (v := v) h3h h2h hHle
      -- (3h) H antitone under appending 0
      have h3h' : ∀ m v, Hfun ρ ν e (T + 1) m (v ++ [0]) ≤ Hfun ρ ν e (T + 1) m v := by
        intro m v
        cases m with
        | zero =>
            simp only [Hfun_succ_zero]
            exact prodE_append_zero_le he0 he1 v
        | succ m =>
            rw [Hfun_succ_succ (T := T) (m := m) (v := v ++ [0]),
              Hfun_succ_succ (T := T) (m := m) (v := v)]
            refine tsum_pmf_mul_le
              (fun j => (Afun_Hfun_bounds hρ he0 he1 (T + 1) (m + 1) _).1.1)
              (fun j => ?_)
              (fun j => (Afun_Hfun_bounds hρ he0 he1 (T + 1) (m + 1) _).1.2)
              (fun j => (Afun_Hfun_bounds hρ he0 he1 (T + 1) (m + 1) _).1.2)
            rw [append_zero_append_replicate v j]
            exact h3a' (m + 1) (v ++ List.replicate j 0)
      exact ⟨h1a', h1h', h2a', h2h', h3a', h3h'⟩


lemma bddAbove_range_of_forall_le {f : ℕ → ℝ} {C : ℝ} (h : ∀ T, f T ≤ C) :
    BddAbove (Set.range f) :=
  ⟨C, by rintro _ ⟨T, rfl⟩; exact h T⟩

lemma mul_ciSup_nonneg {c : ℝ} (hc : 0 ≤ c) {f : ℕ → ℝ}
    (hfb : BddAbove (Set.range f)) :
    c * (⨆ T : ℕ, f T) = ⨆ T : ℕ, c * f T := by
  rcases hc.eq_or_lt with h0 | hpos
  · subst h0
    simp
  · have hcfb : BddAbove (Set.range fun T : ℕ => c * f T) := by
      rcases hfb with ⟨M, hM⟩
      refine ⟨c * M, ?_⟩
      rintro _ ⟨T, rfl⟩
      exact mul_le_mul_of_nonneg_left (hM ⟨T, rfl⟩) hpos.le
    refine le_antisymm ?_ ?_
    · refine le_of_forall_lt fun w hw => ?_
      have hw' : w < c * (⨆ T : ℕ, f T) := hw
      have hdiv : w / c < ⨆ T : ℕ, f T := by
        rw [div_lt_iff₀ hpos]
        simpa [mul_comm] using hw'
      obtain ⟨T, hT⟩ := (lt_ciSup_iff hfb).mp hdiv
      have hwT : w < c * f T := by
        rw [div_lt_iff₀ hpos] at hT
        simpa [mul_comm] using hT
      exact lt_of_lt_of_le hwT (le_ciSup hcfb T)
    · refine ciSup_le fun T => ?_
      exact mul_le_mul_of_nonneg_left (le_ciSup hfb T) hpos.le

lemma ciSup_add_monotone {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfb : BddAbove (Set.range f)) (hgb : BddAbove (Set.range g)) :
    (⨆ T : ℕ, f T) + (⨆ T : ℕ, g T) = ⨆ T : ℕ, f T + g T := by
  have hfgb : BddAbove (Set.range fun T : ℕ => f T + g T) := by
    rcases hfb with ⟨M1, hM1⟩
    rcases hgb with ⟨M2, hM2⟩
    refine ⟨M1 + M2, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact add_le_add (hM1 ⟨T, rfl⟩) (hM2 ⟨T, rfl⟩)
  refine le_antisymm ?_ ?_
  · set A := (⨆ T : ℕ, f T) + (⨆ T : ℕ, g T) with hA
    refine le_of_forall_lt fun w hw => ?_
    set ε : ℝ := (A - w) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    have h1 : (⨆ T : ℕ, f T) - ε < ⨆ T : ℕ, f T := by linarith
    obtain ⟨T1, hT1⟩ := (lt_ciSup_iff hfb).mp h1
    have h2 : (⨆ T : ℕ, g T) - ε < ⨆ T : ℕ, g T := by linarith
    obtain ⟨T2, hT2⟩ := (lt_ciSup_iff hgb).mp h2
    let T := max T1 T2
    have hfT : (⨆ T : ℕ, f T) - ε < f T :=
      lt_of_lt_of_le hT1 (hf (le_max_left T1 T2))
    have hgT : (⨆ T : ℕ, g T) - ε < g T :=
      lt_of_lt_of_le hT2 (hg (le_max_right T1 T2))
    have hgt : w < f T + g T := by
      have hwA : w = A - 2 * ε := by rw [hε]; ring
      rw [hwA, hA]
      linarith
    exact lt_of_lt_of_le hgt (le_ciSup hfgb T)
  · refine ciSup_le fun T => ?_
    exact add_le_add (le_ciSup hfb T) (le_ciSup hgb T)

lemma ciSup_finset_sum_monotone {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {C : ι → ℝ}
    (hmono : ∀ i ∈ s, Monotone (f i))
    (hbdd : ∀ i ∈ s, ∀ T, f i T ≤ C i) :
    (∑ i ∈ s, ⨆ T : ℕ, f i T) = ⨆ T : ℕ, ∑ i ∈ s, f i T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hfa := hmono a (Finset.mem_insert_self a s)
      have hfb : BddAbove (Set.range (f a)) :=
        bddAbove_range_of_forall_le (hbdd a (Finset.mem_insert_self a s))
      have hsm : ∀ i ∈ s, Monotone (f i) :=
        fun i hi => hmono i (Finset.mem_insert_of_mem hi)
      have hsb : ∀ i ∈ s, ∀ T, f i T ≤ C i :=
        fun i hi => hbdd i (Finset.mem_insert_of_mem hi)
      have ih' := ih hsm hsb
      rw [ih']
      have hsum_mono : Monotone fun T : ℕ => ∑ i ∈ s, f i T :=
        fun T U hTU => Finset.sum_le_sum fun i hi => hsm i hi hTU
      have hsum_bdd : BddAbove (Set.range fun T : ℕ => ∑ i ∈ s, f i T) :=
        bddAbove_range_of_forall_le
          (C := ∑ i ∈ s, C i)
          (fun T => Finset.sum_le_sum fun i hi => hsb i hi T)
      exact ciSup_add_monotone hfa hsum_mono hfb hsum_bdd


@[expose] noncomputable def Ainf (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) (m : ℕ) (v : List ℕ) : ℝ :=
  ⨆ T : ℕ, Afun ρ ν e T m v

@[expose] noncomputable def Hinf (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) (m : ℕ) (v : List ℕ) : ℝ :=
  ⨆ T : ℕ, Hfun ρ ν e T m v

lemma Afun_bddAbove {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (m : ℕ) (v : List ℕ) :
    BddAbove (Set.range fun T : ℕ => Afun ρ ν e T m v) :=
  bddAbove_range_of_forall_le fun T => (Afun_Hfun_bounds hρ he0 he1 T m v).1.2

lemma Hfun_bddAbove {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (m : ℕ) (v : List ℕ) :
    BddAbove (Set.range fun T : ℕ => Hfun ρ ν e T m v) :=
  bddAbove_range_of_forall_le fun T => (Afun_Hfun_bounds hρ he0 he1 T m v).2.2

lemma Afun_le_Ainf {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (T m : ℕ) (v : List ℕ) :
    Afun ρ ν e T m v ≤ Ainf ρ ν e m v :=
  le_ciSup (Afun_bddAbove hρ he0 he1 m v) T

lemma Hfun_le_Hinf {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (T m : ℕ) (v : List ℕ) :
    Hfun ρ ν e T m v ≤ Hinf ρ ν e m v :=
  le_ciSup (Hfun_bddAbove hρ he0 he1 m v) T

lemma Ainf_nonneg {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (m : ℕ) (v : List ℕ) :
    0 ≤ Ainf ρ ν e m v :=
  le_trans (Afun_Hfun_bounds hρ he0 he1 0 m v).1.1 (Afun_le_Ainf hρ he0 he1 0 m v)

lemma Hinf_nonneg {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (m : ℕ) (v : List ℕ) :
    0 ≤ Hinf ρ ν e m v :=
  le_trans (Afun_Hfun_bounds hρ he0 he1 0 m v).2.1 (Hfun_le_Hinf hρ he0 he1 0 m v)

lemma Ainf_le_one {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (m : ℕ) (v : List ℕ) :
    Ainf ρ ν e m v ≤ 1 :=
  ciSup_le fun T => (Afun_Hfun_bounds hρ he0 he1 T m v).1.2

lemma Hinf_le_one {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (m : ℕ) (v : List ℕ) :
    Hinf ρ ν e m v ≤ 1 :=
  ciSup_le fun T => (Afun_Hfun_bounds hρ he0 he1 T m v).2.2

lemma Ainf_zero {ρ : ℝ} (ν : PMF ℕ) {e : ℕ → ℝ} (v : List ℕ) :
    Ainf ρ ν e 0 v = (v.map e).prod := by
  have h : (fun T : ℕ => Afun ρ ν e T 0 v) = fun _ : ℕ => (v.map e).prod := by
    funext T
    cases T with
    | zero => simp
    | succ T => simp
  unfold Ainf
  rw [h]
  exact ciSup_const

lemma Hinf_zero {ρ : ℝ} (ν : PMF ℕ) {e : ℕ → ℝ} (v : List ℕ) :
    Hinf ρ ν e 0 v = (v.map e).prod := by
  have h : (fun T : ℕ => Hfun ρ ν e T 0 v) = fun _ : ℕ => (v.map e).prod := by
    funext T
    cases T with
    | zero => simp
    | succ T => simp
  unfold Hinf
  rw [h]
  exact ciSup_const


lemma Afun_monotone_T {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (heanti : Antitone e) (m : ℕ) (v : List ℕ) :
    Monotone fun T : ℕ => Afun ρ ν e T m v :=
  monotone_nat_of_le_succ fun T => (goodT_all hρ he0 he1 heanti T).1 m v

lemma Hfun_monotone_T {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (heanti : Antitone e) (m : ℕ) (v : List ℕ) :
    Monotone fun T : ℕ => Hfun ρ ν e T m v :=
  monotone_nat_of_le_succ fun T => (goodT_all hρ he0 he1 heanti T).2.1 m v

lemma tsum_le_of_forall_finset_sum_le {f : ℕ → ℝ} {C : ℝ}
    (hf0 : ∀ j, 0 ≤ f j) (h : ∀ s : Finset ℕ, ∑ j ∈ s, f j ≤ C) :
    (∑' j : ℕ, f j) ≤ C := by
  have hsumm : Summable f := summable_of_sum_le hf0 h
  refine le_of_tendsto' hsumm.hasSum.tendsto_sum_nat (fun n => ?_)
  exact h (Finset.range n)

lemma Ainf_succ {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (heanti : Antitone e)
    (m : ℕ) (v : List ℕ) :
    Ainf ρ ν e (m + 1) v =
      (ρ / (ρ + (v.length : ℝ))) * Hinf ρ ν e m v +
        (1 / (ρ + (v.length : ℝ))) *
          ∑ r ∈ Finset.range v.length,
            Hinf ρ ν e (m + 1) (v.set r (v.getD r 0 + 1)) := by
  have hDpos : 0 < ρ + (v.length : ℝ) := by
    have : (0 : ℝ) ≤ (v.length : ℝ) := Nat.cast_nonneg _
    linarith
  have hc0 : 0 ≤ ρ / (ρ + (v.length : ℝ)) := div_nonneg hρ.le hDpos.le
  have hc1 : 0 ≤ 1 / (ρ + (v.length : ℝ)) := one_div_nonneg.mpr hDpos.le
  refine le_antisymm ?_ ?_
  · unfold Ainf
    refine ciSup_le fun T => ?_
    cases T with
    | zero =>
        rw [Afun_zero_succ]
        have h1 := Hinf_nonneg hρ (ν := ν) he0 he1 m v
        have h2 : 0 ≤ ∑ r ∈ Finset.range v.length,
            Hinf ρ ν e (m + 1) (v.set r (v.getD r 0 + 1)) :=
          Finset.sum_nonneg fun r _ => Hinf_nonneg hρ he0 he1 (m + 1) _
        exact add_nonneg (mul_nonneg hc0 h1) (mul_nonneg hc1 h2)
    | succ S =>
        rw [Afun_succ_succ (T := S) (m := m) (v := v)]
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left (Hfun_le_Hinf hρ he0 he1 S m v) hc0
        · refine mul_le_mul_of_nonneg_left ?_ hc1
          exact Finset.sum_le_sum fun r _ => Hfun_le_Hinf hρ he0 he1 S (m + 1) _
  · have hsum_sup :
        (∑ r ∈ Finset.range v.length,
          Hinf ρ ν e (m + 1) (v.set r (v.getD r 0 + 1)))
          = ⨆ T : ℕ, ∑ r ∈ Finset.range v.length,
              Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1)) := by
      have h := ciSup_finset_sum_monotone (Finset.range v.length)
        (f := fun r T => Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1)))
        (C := fun _ => (1 : ℝ))
        (fun r _ => Hfun_monotone_T hρ he0 he1 heanti (m + 1) _)
        (fun r _ T => (Afun_Hfun_bounds hρ he0 he1 T (m + 1) _).2.2)
      simpa [Hinf] using h
    have hsup1 : (ρ / (ρ + (v.length : ℝ))) * Hinf ρ ν e m v
        = ⨆ T : ℕ, (ρ / (ρ + (v.length : ℝ))) * Hfun ρ ν e T m v := by
      have h := mul_ciSup_nonneg (f := fun T : ℕ => Hfun ρ ν e T m v) hc0
        (Hfun_bddAbove hρ (ν := ν) he0 he1 m v)
      simpa [Hinf] using h
    have hsum_bdd : BddAbove (Set.range fun T : ℕ =>
        ∑ r ∈ Finset.range v.length,
          Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1))) := by
      refine bddAbove_range_of_forall_le (C := (v.length : ℝ)) ?_
      intro T
      calc (∑ r ∈ Finset.range v.length,
            Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1)))
          ≤ ∑ _r ∈ Finset.range v.length, (1 : ℝ) :=
            Finset.sum_le_sum fun r _ => (Afun_Hfun_bounds hρ he0 he1 T (m + 1) _).2.2
        _ = (v.length : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hsup2 : (1 / (ρ + (v.length : ℝ))) *
        (∑ r ∈ Finset.range v.length,
          Hinf ρ ν e (m + 1) (v.set r (v.getD r 0 + 1)))
        = ⨆ T : ℕ, (1 / (ρ + (v.length : ℝ))) *
            ∑ r ∈ Finset.range v.length,
              Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1)) := by
      rw [hsum_sup]
      exact mul_ciSup_nonneg hc1 hsum_bdd
    have hicoeff : ∀ T : ℕ,
        (ρ / (ρ + (v.length : ℝ))) * Hfun ρ ν e T m v +
          (1 / (ρ + (v.length : ℝ))) *
            ∑ r ∈ Finset.range v.length,
              Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1))
        = Afun ρ ν e (T + 1) (m + 1) v := by
      intro T
      rw [Afun_succ_succ (T := T) (m := m) (v := v)]
    have hseq1_mono : Monotone fun T : ℕ =>
        (ρ / (ρ + (v.length : ℝ))) * Hfun ρ ν e T m v :=
      fun T U hTU => mul_le_mul_of_nonneg_left
        (Hfun_monotone_T hρ he0 he1 heanti m v hTU) hc0
    have hseq2_mono : Monotone fun T : ℕ =>
        (1 / (ρ + (v.length : ℝ))) *
          ∑ r ∈ Finset.range v.length,
            Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1)) :=
      fun T U hTU => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun r _ =>
          Hfun_monotone_T hρ he0 he1 heanti (m + 1) _ hTU) hc1
    have hfb1 : BddAbove (Set.range fun T : ℕ =>
        (ρ / (ρ + (v.length : ℝ))) * Hfun ρ ν e T m v) := by
      rcases Hfun_bddAbove hρ he0 he1 m v with ⟨M, hM⟩
      refine ⟨(ρ / (ρ + (v.length : ℝ))) * M, ?_⟩
      rintro _ ⟨T, rfl⟩
      exact mul_le_mul_of_nonneg_left (hM ⟨T, rfl⟩) hc0
    have hgb2 : BddAbove (Set.range fun T : ℕ =>
        (1 / (ρ + (v.length : ℝ))) *
          ∑ r ∈ Finset.range v.length,
            Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1))) := by
      rcases hsum_bdd with ⟨M, hM⟩
      refine ⟨(1 / (ρ + (v.length : ℝ))) * M, ?_⟩
      rintro _ ⟨T, rfl⟩
      exact mul_le_mul_of_nonneg_left (hM ⟨T, rfl⟩) hc1
    calc (ρ / (ρ + (v.length : ℝ))) * Hinf ρ ν e m v +
          (1 / (ρ + (v.length : ℝ))) *
            ∑ r ∈ Finset.range v.length,
              Hinf ρ ν e (m + 1) (v.set r (v.getD r 0 + 1))
        = (⨆ T : ℕ, (ρ / (ρ + (v.length : ℝ))) * Hfun ρ ν e T m v) +
            ⨆ T : ℕ, (1 / (ρ + (v.length : ℝ))) *
              ∑ r ∈ Finset.range v.length,
                Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1)) := by
          rw [hsup1, hsup2]
      _ = ⨆ T : ℕ, ((ρ / (ρ + (v.length : ℝ))) * Hfun ρ ν e T m v +
            (1 / (ρ + (v.length : ℝ))) *
              ∑ r ∈ Finset.range v.length,
                Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1))) :=
          ciSup_add_monotone hseq1_mono hseq2_mono hfb1 hgb2
      _ = ⨆ T : ℕ, Afun ρ ν e (T + 1) (m + 1) v := by
          congr 1
      _ ≤ Ainf ρ ν e (m + 1) v :=
          ciSup_le fun T => Afun_le_Ainf hρ he0 he1 (T + 1) (m + 1) v

lemma Hinf_succ {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (heanti : Antitone e)
    (m : ℕ) (v : List ℕ) :
    Hinf ρ ν e (m + 1) v =
      ∑' j : ℕ, (ν j).toReal * Ainf ρ ν e (m + 1) (v ++ List.replicate j 0) := by
  refine le_antisymm ?_ ?_
  · unfold Hinf
    refine ciSup_le fun T => ?_
    cases T with
    | zero =>
        rw [Hfun_zero_succ]
        exact tsum_nonneg fun j =>
          mul_nonneg ENNReal.toReal_nonneg (Ainf_nonneg hρ he0 he1 _ _)
    | succ S =>
        rw [Hfun_succ_succ (T := S) (m := m) (v := v)]
        refine tsum_pmf_mul_le
          (fun j => (Afun_Hfun_bounds hρ he0 he1 (S + 1) (m + 1) _).1.1)
          (fun j => Afun_le_Ainf hρ he0 he1 (S + 1) (m + 1) _)
          (fun j => (Afun_Hfun_bounds hρ he0 he1 (S + 1) (m + 1) _).1.2)
          (fun j => Ainf_le_one hρ he0 he1 (m + 1) _)
  · have hf0 : ∀ j : ℕ, 0 ≤ (ν j).toReal *
        Ainf ρ ν e (m + 1) (v ++ List.replicate j 0) := fun j =>
      mul_nonneg ENNReal.toReal_nonneg (Ainf_nonneg hρ he0 he1 _ _)
    refine tsum_le_of_forall_finset_sum_le hf0 fun s => ?_
    have hsum_eq : (∑ j ∈ s, (ν j).toReal *
          Ainf ρ ν e (m + 1) (v ++ List.replicate j 0))
        = ∑ j ∈ s, ⨆ T : ℕ, (ν j).toReal *
            Afun ρ ν e T (m + 1) (v ++ List.replicate j 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold Ainf
      exact mul_ciSup_nonneg ENNReal.toReal_nonneg
        (Afun_bddAbove hρ he0 he1 (m + 1) _)
    rw [hsum_eq]
    have hsup := ciSup_finset_sum_monotone s
      (f := fun j T => (ν j).toReal *
        Afun ρ ν e T (m + 1) (v ++ List.replicate j 0))
      (C := fun j => (ν j).toReal)
      (fun j _ => fun T U hTU => mul_le_mul_of_nonneg_left
        (Afun_monotone_T hρ he0 he1 heanti (m + 1) _ hTU) ENNReal.toReal_nonneg)
      (fun j _ T => by
        calc (ν j).toReal * Afun ρ ν e T (m + 1) (v ++ List.replicate j 0)
            ≤ (ν j).toReal * 1 :=
              mul_le_mul_of_nonneg_left (Afun_Hfun_bounds hρ he0 he1 T (m + 1) _).1.2
                ENNReal.toReal_nonneg
          _ = (ν j).toReal := mul_one _)
    rw [hsup]
    refine ciSup_le fun T => ?_
    cases T with
    | zero =>
        simp only [Afun_zero_succ, mul_zero, Finset.sum_const_zero]
        exact Hinf_nonneg hρ (ν := ν) he0 he1 (m + 1) v
    | succ S =>
        have hsumm : Summable fun j : ℕ =>
            (ν j).toReal * Afun ρ ν e (S + 1) (m + 1) (v ++ List.replicate j 0) := by
          refine Summable.of_nonneg_of_le
            (fun j => mul_nonneg ENNReal.toReal_nonneg
              (Afun_Hfun_bounds hρ he0 he1 (S + 1) (m + 1) _).1.1) ?_
            (summable_pmf_toReal ν)
          intro j
          calc (ν j).toReal * Afun ρ ν e (S + 1) (m + 1) (v ++ List.replicate j 0)
              ≤ (ν j).toReal * 1 :=
                mul_le_mul_of_nonneg_left
                  (Afun_Hfun_bounds hρ he0 he1 (S + 1) (m + 1) _).1.2 ENNReal.toReal_nonneg
            _ = (ν j).toReal := mul_one _
        have hfinle := Summable.sum_le_tsum s
          (fun j _ => mul_nonneg ENNReal.toReal_nonneg
            (Afun_Hfun_bounds hρ he0 he1 (S + 1) (m + 1) _).1.1) hsumm
        rw [← Hfun_succ_succ (T := S) (m := m) (v := v)] at hfinle
        exact hfinle.trans (Hfun_le_Hinf hρ (ν := ν) he0 he1 (S + 1) (m + 1) v)


lemma Hinf_append_zero_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (heanti : Antitone e) (m : ℕ) (v : List ℕ) :
    Hinf ρ ν e m (v ++ [0]) ≤ Hinf ρ ν e m v := by
  unfold Hinf
  refine ciSup_le fun T => ?_
  have h3h := (goodT_all (ν := ν) hρ he0 he1 heanti T).2.2.2.2.2
  exact le_trans (h3h m v) (Hfun_le_Hinf hρ (ν := ν) he0 he1 T m v)

lemma Ainf_append_zero_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (heanti : Antitone e) (m : ℕ) (v : List ℕ) :
    Ainf ρ ν e m (v ++ [0]) ≤ Ainf ρ ν e m v := by
  unfold Ainf
  refine ciSup_le fun T => ?_
  have h3a := (goodT_all (ν := ν) hρ he0 he1 heanti T).2.2.2.2.1
  exact le_trans (h3a m v) (Afun_le_Ainf hρ (ν := ν) he0 he1 T m v)

lemma Hinf_append_replicate_zero_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (heanti : Antitone e) (m : ℕ) (v : List ℕ)
    (j : ℕ) :
    Hinf ρ ν e m (v ++ List.replicate j 0) ≤ Hinf ρ ν e m v := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hrew : v ++ List.replicate (j + 1) 0 = (v ++ List.replicate j 0) ++ [0] := by
        rw [List.replicate_succ', List.append_assoc]
      rw [hrew]
      exact (Hinf_append_zero_le hρ he0 he1 heanti m (v ++ List.replicate j 0)).trans ih

lemma Ainf_append_replicate_zero_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (heanti : Antitone e) (m : ℕ) (v : List ℕ)
    (j : ℕ) :
    Ainf ρ ν e m (v ++ List.replicate j 0) ≤ Ainf ρ ν e m v := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hrew : v ++ List.replicate (j + 1) 0 = (v ++ List.replicate j 0) ++ [0] := by
        rw [List.replicate_succ', List.append_assoc]
      rw [hrew]
      exact (Ainf_append_zero_le hρ he0 he1 heanti m (v ++ List.replicate j 0)).trans ih

lemma Ainf_replicate_zero_antitone {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (heanti : Antitone e) (m : ℕ) (v : List ℕ) :
    Antitone fun j : ℕ => Ainf ρ ν e m (v ++ List.replicate j 0) := by
  refine antitone_nat_of_succ_le fun j => ?_
  have hrew : v ++ List.replicate (j + 1) 0 = (v ++ List.replicate j 0) ++ [0] := by
    rw [List.replicate_succ', List.append_assoc]
  rw [hrew]
  exact Ainf_append_zero_le hρ he0 he1 heanti m (v ++ List.replicate j 0)

@[expose] noncomputable def ahStepOld (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ)
    (prev : (ℕ → ℕ → List ℕ → ℝ) × (ℕ → ℕ → List ℕ → ℝ)) :
    (ℕ → ℕ → List ℕ → ℝ) × (ℕ → ℕ → List ℕ → ℝ) :=
  let Hprev := prev.2
  let Anew : ℕ → ℕ → List ℕ → ℝ := fun m n v =>
    match m with
    | 0 => (v.map e).prod
    | m + 1 =>
        (ρ / (ρ + (n : ℝ) + (v.length : ℝ))) * Hprev m n v +
          (1 / (ρ + (n : ℝ) + (v.length : ℝ))) *
            ((∑ r ∈ Finset.range v.length,
                Hprev (m + 1) n (v.set r (v.getD r 0 + 1))) +
              (n : ℝ) * Hprev (m + 1) n v)
  let Hnew : ℕ → ℕ → List ℕ → ℝ := fun m n v =>
    match m with
    | 0 => (v.map e).prod
    | m + 1 =>
        ∑' j : ℕ, (ν j).toReal * Anew (m + 1) n (v ++ List.replicate j 0)
  (Anew, Hnew)

@[expose] noncomputable def ahBaseOld (e : ℕ → ℝ) :
    (ℕ → ℕ → List ℕ → ℝ) × (ℕ → ℕ → List ℕ → ℝ) :=
  (fun m _ v => match m with | 0 => (v.map e).prod | _ + 1 => 0,
   fun m _ v => match m with | 0 => (v.map e).prod | _ + 1 => 0)

@[expose] noncomputable def AHOld (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) :
    ℕ → (ℕ → ℕ → List ℕ → ℝ) × (ℕ → ℕ → List ℕ → ℝ)
  | 0 => ahBaseOld e
  | T + 1 => ahStepOld ρ ν e (AHOld ρ ν e T)

@[expose] noncomputable def Aold (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ)
    (T m n : ℕ) (v : List ℕ) : ℝ :=
  (AHOld ρ ν e T).1 m n v

@[expose] noncomputable def Hold (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ)
    (T m n : ℕ) (v : List ℕ) : ℝ :=
  (AHOld ρ ν e T).2 m n v

@[simp] lemma Aold_zero_zero (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ)
    (n : ℕ) (v : List ℕ) : Aold ρ ν e 0 0 n v = (v.map e).prod := rfl

@[simp] lemma Hold_zero_zero (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ)
    (n : ℕ) (v : List ℕ) : Hold ρ ν e 0 0 n v = (v.map e).prod := rfl

@[simp] lemma Aold_zero_succ (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ)
    (m n : ℕ) (v : List ℕ) : Aold ρ ν e 0 (m + 1) n v = 0 := rfl

@[simp] lemma Hold_zero_succ (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ)
    (m n : ℕ) (v : List ℕ) : Hold ρ ν e 0 (m + 1) n v = 0 := rfl

@[simp] lemma Aold_succ_zero (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ)
    (T n : ℕ) (v : List ℕ) : Aold ρ ν e (T + 1) 0 n v = (v.map e).prod := rfl

@[simp] lemma Hold_succ_zero (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ)
    (T n : ℕ) (v : List ℕ) : Hold ρ ν e (T + 1) 0 n v = (v.map e).prod := rfl

lemma Aold_succ_succ (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ)
    (T m n : ℕ) (v : List ℕ) :
    Aold ρ ν e (T + 1) (m + 1) n v =
      (ρ / (ρ + (n : ℝ) + (v.length : ℝ))) * Hold ρ ν e T m n v +
        (1 / (ρ + (n : ℝ) + (v.length : ℝ))) *
          ((∑ r ∈ Finset.range v.length,
              Hold ρ ν e T (m + 1) n (v.set r (v.getD r 0 + 1))) +
            (n : ℝ) * Hold ρ ν e T (m + 1) n v) := rfl

lemma Hold_succ_succ (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ)
    (T m n : ℕ) (v : List ℕ) :
    Hold ρ ν e (T + 1) (m + 1) n v =
      ∑' j : ℕ, (ν j).toReal *
        Aold ρ ν e (T + 1) (m + 1) n (v ++ List.replicate j 0) := rfl


lemma finite_weighted_chebyshev_le (s : Finset ℕ) {a w A : ℕ → ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (hwmono : Monotone w) (hAanti : Antitone A) :
    (∑ j ∈ s, a j) * (∑ j ∈ s, a j * w j * A j)
      ≤ (∑ j ∈ s, a j * w j) * (∑ j ∈ s, a j * A j) := by
  have hDle : (∑ j ∈ s, ∑ k ∈ s, a j * a k * (w j - w k) * (A j - A k)) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun k _ => ?_
    have hprod : (w j - w k) * (A j - A k) ≤ 0 := by
      rcases le_total j k with hjk | hkj
      · exact mul_nonpos_of_nonpos_of_nonneg
          (by linarith [hwmono hjk]) (by linarith [hAanti hjk])
      · exact mul_nonpos_of_nonneg_of_nonpos
          (by linarith [hwmono hkj]) (by linarith [hAanti hkj])
    have hajk : 0 ≤ a j * a k := mul_nonneg (ha0 j) (ha0 k)
    calc a j * a k * (w j - w k) * (A j - A k)
        = (a j * a k) * ((w j - w k) * (A j - A k)) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hajk hprod
  have hT1 : (∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A j)
      = (∑ j ∈ s, a j) * (∑ j ∈ s, a j * w j * A j) := by
    rw [mul_comm (∑ j ∈ s, a j) (∑ j ∈ s, a j * w j * A j),
      Finset.sum_mul_sum s s (fun j => a j * w j * A j) (fun k => a k)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hT4 : (∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A k)
      = (∑ j ∈ s, a j) * (∑ j ∈ s, a j * w j * A j) := by
    rw [Finset.sum_mul_sum s s (fun j => a j) (fun k => a k * w k * A k)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hT2 : (∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A k)
      = (∑ j ∈ s, a j * w j) * (∑ j ∈ s, a j * A j) := by
    rw [Finset.sum_mul_sum s s (fun j => a j * w j) (fun k => a k * A k)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hT3 : (∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A j)
      = (∑ j ∈ s, a j * w j) * (∑ j ∈ s, a j * A j) := by
    rw [mul_comm (∑ j ∈ s, a j * w j) (∑ j ∈ s, a j * A j),
      Finset.sum_mul_sum s s (fun j => a j * A j) (fun k => a k * w k)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hsum_sub : ∀ (f g : ℕ → ℕ → ℝ),
      (∑ j ∈ s, ∑ k ∈ s, f j k) - (∑ j ∈ s, ∑ k ∈ s, g j k)
        = ∑ j ∈ s, ∑ k ∈ s, (f j k - g j k) := by
    intro f g
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
  have hDexpand : (∑ j ∈ s, ∑ k ∈ s, a j * a k * (w j - w k) * (A j - A k))
      = (∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A j)
        - (∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A k)
        - (∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A j)
        + (∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A k) := by
    symm
    rw [show (∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A j)
          - (∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A k)
          - (∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A j)
          + (∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A k)
        = ((∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A j)
            - (∑ j ∈ s, ∑ k ∈ s, a j * a k * w j * A k))
          - ((∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A j)
            - (∑ j ∈ s, ∑ k ∈ s, a j * a k * w k * A k)) by ring]
    rw [hsum_sub (fun j k => a j * a k * w j * A j)
          (fun j k => a j * a k * w j * A k),
        hsum_sub (fun j k => a j * a k * w k * A j)
          (fun j k => a j * a k * w k * A k),
        hsum_sub (fun j k => a j * a k * w j * A j - a j * a k * w j * A k)
          (fun j k => a j * a k * w k * A j - a j * a k * w k * A k)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hDeq : (∑ j ∈ s, ∑ k ∈ s, a j * a k * (w j - w k) * (A j - A k))
      = 2 * ((∑ j ∈ s, a j) * (∑ j ∈ s, a j * w j * A j)
          - (∑ j ∈ s, a j * w j) * (∑ j ∈ s, a j * A j)) := by
    rw [hDexpand, hT1, hT2, hT3, hT4]
    ring
  linarith

lemma weighted_chebyshev_le {a w A : ℕ → ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (ha_summ : Summable a) (ha_one : (∑' j : ℕ, a j) = 1)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (hwmono : Monotone w)
    (hA0 : ∀ j, 0 ≤ A j) (hA1 : ∀ j, A j ≤ 1) (hAanti : Antitone A) :
    (∑' j : ℕ, a j * w j * A j) ≤
      (∑' j : ℕ, a j * w j) * (∑' j : ℕ, a j * A j) := by
  have haw_summ : Summable fun j : ℕ => a j * w j := by
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg (ha0 j) (hw0 j)) (fun j => ?_) ha_summ
    calc a j * w j ≤ a j * 1 := mul_le_mul_of_nonneg_left (hw1 j) (ha0 j)
      _ = a j := mul_one _
  have hA_summ : Summable fun j : ℕ => a j * A j := by
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg (ha0 j) (hA0 j)) (fun j => ?_) ha_summ
    calc a j * A j ≤ a j * 1 := mul_le_mul_of_nonneg_left (hA1 j) (ha0 j)
      _ = a j := mul_one _
  have hwA_summ : Summable fun j : ℕ => a j * w j * A j := by
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg (mul_nonneg (ha0 j) (hw0 j)) (hA0 j)) (fun j => ?_) ha_summ
    have hwA_le : w j * A j ≤ 1 := by
      have h1 : w j * A j ≤ 1 * 1 :=
        mul_le_mul (hw1 j) (hA1 j) (hA0 j) zero_le_one
      simpa using h1
    calc a j * w j * A j = a j * (w j * A j) := by ring
      _ ≤ a j * 1 := mul_le_mul_of_nonneg_left hwA_le (ha0 j)
      _ = a j := mul_one _
  have htend1 : Filter.Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range n, a j) * (∑ j ∈ Finset.range n, a j * w j * A j))
      Filter.atTop (nhds ((∑' j : ℕ, a j) * (∑' j : ℕ, a j * w j * A j))) :=
    ha_summ.hasSum.tendsto_sum_nat.mul hwA_summ.hasSum.tendsto_sum_nat
  have htend2 : Filter.Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range n, a j * w j) * (∑ j ∈ Finset.range n, a j * A j))
      Filter.atTop (nhds ((∑' j : ℕ, a j * w j) * (∑' j : ℕ, a j * A j))) :=
    haw_summ.hasSum.tendsto_sum_nat.mul hA_summ.hasSum.tendsto_sum_nat
  have hlim := le_of_tendsto_of_tendsto htend1 htend2
    (Filter.Eventually.of_forall fun n =>
      finite_weighted_chebyshev_le (Finset.range n) ha0 hwmono hAanti)
  simpa [ha_one] using hlim


lemma Aold_Hold_bounds {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) :
    ∀ T m n v,
      (0 ≤ Aold ρ ν e T m n v ∧ Aold ρ ν e T m n v ≤ 1) ∧
      (0 ≤ Hold ρ ν e T m n v ∧ Hold ρ ν e T m n v ≤ 1) := by
  intro T
  induction T with
  | zero =>
      intro m n v
      cases m with
      | zero => constructor <;> simp [prodE_bounds he0 he1 v]
      | succ m => constructor <;> simp
  | succ T ih =>
      have hAb : ∀ m n v,
          0 ≤ Aold ρ ν e (T + 1) m n v ∧ Aold ρ ν e (T + 1) m n v ≤ 1 := by
        intro m n v
        cases m with
        | zero => exact prodE_bounds he0 he1 v
        | succ m =>
            set D : ℝ := ρ + (n : ℝ) + (v.length : ℝ) with hDdef
            have hDpos : 0 < D := by
              rw [hDdef]
              have h1 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
              have h2 : (0 : ℝ) ≤ (v.length : ℝ) := Nat.cast_nonneg _
              linarith
            have hDne : D ≠ 0 := hDpos.ne'
            have hDval : D = ρ + (n : ℝ) + (v.length : ℝ) := rfl
            set S : ℝ := (∑ r ∈ Finset.range v.length,
              Hold ρ ν e T (m + 1) n (v.set r (v.getD r 0 + 1))) +
              (n : ℝ) * Hold ρ ν e T (m + 1) n v with hSdef
            have hS0 : 0 ≤ S := by
              rw [hSdef]
              refine add_nonneg (Finset.sum_nonneg fun r _ => (ih (m + 1) n _).2.1) ?_
              exact mul_nonneg (Nat.cast_nonneg _) (ih (m + 1) n v).2.1
            have hSle : S ≤ (n : ℝ) + (v.length : ℝ) := by
              rw [hSdef]
              have hsum : (∑ r ∈ Finset.range v.length,
                    Hold ρ ν e T (m + 1) n (v.set r (v.getD r 0 + 1)))
                  ≤ (v.length : ℝ) := by
                calc (∑ r ∈ Finset.range v.length,
                      Hold ρ ν e T (m + 1) n (v.set r (v.getD r 0 + 1)))
                    ≤ ∑ _r ∈ Finset.range v.length, (1 : ℝ) :=
                      Finset.sum_le_sum fun r _ => (ih (m + 1) n _).2.2
                  _ = (v.length : ℝ) := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
              have hlast : (n : ℝ) * Hold ρ ν e T (m + 1) n v ≤ (n : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left (ih (m + 1) n v).2.2 (Nat.cast_nonneg _)
              linarith
            constructor
            · rw [Aold_succ_succ]
              have hc1 : 0 ≤ ρ / D := div_nonneg hρ.le hDpos.le
              have hc2 : 0 ≤ 1 / D := one_div_nonneg.mpr hDpos.le
              exact add_nonneg (mul_nonneg hc1 (ih m n v).2.1) (mul_nonneg hc2 hS0)
            · rw [Aold_succ_succ]
              have heq : (ρ / D) * Hold ρ ν e T m n v + (1 / D) * S
                  = (ρ * Hold ρ ν e T m n v + S) / D := by
                field_simp [hDne]
              rw [heq, div_le_one hDpos]
              have hHle : Hold ρ ν e T m n v ≤ 1 := (ih m n v).2.2
              have hH0 : 0 ≤ Hold ρ ν e T m n v := (ih m n v).2.1
              have hmul : ρ * Hold ρ ν e T m n v ≤ ρ * 1 :=
                mul_le_mul_of_nonneg_left hHle hρ.le
              have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
              have hlen0 : (0 : ℝ) ≤ (v.length : ℝ) := Nat.cast_nonneg _
              rw [hDval]
              linarith
      have hHb : ∀ m n v,
          0 ≤ Hold ρ ν e (T + 1) m n v ∧ Hold ρ ν e (T + 1) m n v ≤ 1 := by
        intro m n v
        cases m with
        | zero => exact prodE_bounds he0 he1 v
        | succ m =>
            rw [Hold_succ_succ]
            set f : ℕ → ℝ := fun j =>
              (ν j).toReal *
                Aold ρ ν e (T + 1) (m + 1) n (v ++ List.replicate j 0) with hf
            have hf0 : ∀ j, 0 ≤ f j := fun j =>
              mul_nonneg ENNReal.toReal_nonneg (hAb (m + 1) n _).1
            have hfle : ∀ j, f j ≤ (ν j).toReal := fun j => by
              dsimp only [f]
              calc (ν j).toReal *
                    Aold ρ ν e (T + 1) (m + 1) n (v ++ List.replicate j 0)
                  ≤ (ν j).toReal * 1 :=
                    mul_le_mul_of_nonneg_left (hAb (m + 1) n _).2 ENNReal.toReal_nonneg
                _ = (ν j).toReal := mul_one _
            have hsumm : Summable f :=
              Summable.of_nonneg_of_le hf0 hfle (summable_pmf_toReal ν)
            constructor
            · exact tsum_nonneg hf0
            · calc (∑' j : ℕ, f j) ≤ ∑' j : ℕ, (ν j).toReal :=
                    Summable.tsum_le_tsum hfle hsumm (summable_pmf_toReal ν)
                _ = 1 := tsum_pmf_toReal_eq_one ν
      intro m n v
      exact ⟨hAb m n v, hHb m n v⟩


theorem Hold_Aold_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (heanti : Antitone e) :
    ∀ T : ℕ,
      (∀ m n v, Hold ρ ν e T m n v ≤ Hinf ρ ν e m v) ∧
      (∀ m n v,
        Aold ρ ν e T (m + 1) n v ≤
          ((ρ + (v.length : ℝ)) / (ρ + (n : ℝ) + (v.length : ℝ))) *
              Ainf ρ ν e (m + 1) v +
            ((n : ℝ) / (ρ + (n : ℝ) + (v.length : ℝ))) *
              Hinf ρ ν e (m + 1) v) := by
  intro T
  induction T with
  | zero =>
      constructor
      · intro m n v
        cases m with
        | zero =>
            rw [Hold_zero_zero, Hinf_zero (ρ := ρ) ν (e := e) v]
        | succ m =>
            rw [Hold_zero_succ]
            exact Hinf_nonneg hρ (ν := ν) he0 he1 (m + 1) v
      · intro m n v
        rw [Aold_zero_succ]
        have hlen0 : (0 : ℝ) ≤ (v.length : ℝ) := Nat.cast_nonneg _
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        have hDpos : 0 < ρ + (n : ℝ) + (v.length : ℝ) := by linarith
        have h1 : 0 ≤ (ρ + (v.length : ℝ)) / (ρ + (n : ℝ) + (v.length : ℝ)) :=
          div_nonneg (by linarith) hDpos.le
        have h2 : 0 ≤ (n : ℝ) / (ρ + (n : ℝ) + (v.length : ℝ)) :=
          div_nonneg hn0 hDpos.le
        exact add_nonneg
          (mul_nonneg h1 (Ainf_nonneg hρ (ν := ν) he0 he1 (m + 1) v))
          (mul_nonneg h2 (Hinf_nonneg hρ (ν := ν) he0 he1 (m + 1) v))
  | succ T ih =>
      obtain ⟨ihA, ihB⟩ := ih
      have hBnew : ∀ m n v,
          Aold ρ ν e (T + 1) (m + 1) n v ≤
            ((ρ + (v.length : ℝ)) / (ρ + (n : ℝ) + (v.length : ℝ))) *
                Ainf ρ ν e (m + 1) v +
              ((n : ℝ) / (ρ + (n : ℝ) + (v.length : ℝ))) *
                Hinf ρ ν e (m + 1) v := by
        intro m n v
        have hlen0 : (0 : ℝ) ≤ (v.length : ℝ) := Nat.cast_nonneg _
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        have hDpos : 0 < ρ + (n : ℝ) + (v.length : ℝ) := by linarith
        have hD0pos : 0 < ρ + (v.length : ℝ) := by linarith
        have hraw :
            (ρ / (ρ + (n : ℝ) + (v.length : ℝ))) * Hold ρ ν e T m n v +
              (1 / (ρ + (n : ℝ) + (v.length : ℝ))) *
                ((∑ r ∈ Finset.range v.length,
                    Hold ρ ν e T (m + 1) n (v.set r (v.getD r 0 + 1))) +
                  (n : ℝ) * Hold ρ ν e T (m + 1) n v)
            ≤ (ρ / (ρ + (n : ℝ) + (v.length : ℝ))) * Hinf ρ ν e m v +
              (1 / (ρ + (n : ℝ) + (v.length : ℝ))) *
                ((∑ r ∈ Finset.range v.length,
                    Hinf ρ ν e (m + 1) (v.set r (v.getD r 0 + 1))) +
                  (n : ℝ) * Hinf ρ ν e (m + 1) v) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left (ihA m n v) (div_nonneg hρ.le hDpos.le)
          · refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hDpos.le)
            refine add_le_add ?_ ?_
            · exact Finset.sum_le_sum fun r _ => ihA (m + 1) n _
            · exact mul_le_mul_of_nonneg_left (ihA (m + 1) n v) hn0
        rw [Aold_succ_succ]
        refine hraw.trans (le_of_eq ?_)
        rw [Ainf_succ hρ he0 he1 heanti m v]
        field_simp [hDpos.ne', hD0pos.ne']
        ring
      have hAnew : ∀ m n v, Hold ρ ν e (T + 1) m n v ≤ Hinf ρ ν e m v := by
        intro m n v
        cases m with
        | zero =>
            rw [Hold_succ_zero, Hinf_zero (ρ := ρ) ν (e := e) v]
        | succ m =>
            rw [Hold_succ_succ]
            have hlen0 : (0 : ℝ) ≤ (v.length : ℝ) := Nat.cast_nonneg _
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
            have hBpos : 0 < ρ + (v.length : ℝ) := by linarith
            set B0 : ℝ := ρ + (v.length : ℝ) with hB0def
            have hB0pos : 0 < B0 := by rw [hB0def]; linarith
            set w : ℕ → ℝ := fun j =>
              (ρ + ((v.length : ℝ) + (j : ℝ))) /
                (ρ + (n : ℝ) + ((v.length : ℝ) + (j : ℝ))) with hwdef
            set D : ℕ → ℝ := fun j =>
              ρ + (n : ℝ) + ((v.length : ℝ) + (j : ℝ)) with hDdef
            have hDpos : ∀ j, 0 < D j := by
              intro j
              rw [hDdef]
              have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
              linarith
            have hwD : ∀ j, w j = (ρ + ((v.length : ℝ) + (j : ℝ))) / D j := by
              intro j; rw [hwdef, hDdef]
            have hw0 : ∀ j, 0 ≤ w j := by
              intro j
              rw [hwD j]
              refine div_nonneg ?_ (hDpos j).le
              have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
              linarith
            have hw1 : ∀ j, w j ≤ 1 := by
              intro j
              rw [hwD j, div_le_one (hDpos j)]
              have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
              rw [hDdef]
              linarith
            have h1mw : ∀ j, 1 - w j = (n : ℝ) / D j := by
              intro j
              rw [hwD j, hDdef]
              have hne : ρ + (n : ℝ) + ((v.length : ℝ) + (j : ℝ)) ≠ 0 := (hDpos j).ne'
              field_simp [hne]
              ring
            have hwmono : Monotone w := by
              intro j k hjk
              have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
              have hjk' : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
              rw [hwD j, hwD k, div_le_div_iff₀ (hDpos j) (hDpos k)]
              rw [hDdef]
              nlinarith [mul_nonneg (sub_nonneg.mpr hjk') hn0, hBpos, hlen0, hj0, hk0]
            -- pointwise bound after b_new and append-replicate inequality
            set Aseq : ℕ → ℝ := fun j =>
              Ainf ρ ν e (m + 1) (v ++ List.replicate j 0) with hAseq
            set Hv : ℝ := Hinf ρ ν e (m + 1) v with hHv
            have hpoint : ∀ j : ℕ,
                Aold ρ ν e (T + 1) (m + 1) n (v ++ List.replicate j 0)
                  ≤ w j * Aseq j + (1 - w j) * Hv := by
              intro j
              have hb := hBnew m n (v ++ List.replicate j 0)
              have hlenj : (((v ++ List.replicate j 0).length : ℕ) : ℝ)
                  = (v.length : ℝ) + (j : ℝ) := by
                simp [List.length_append, Nat.cast_add]
              rw [hlenj] at hb
              have hHj : Hinf ρ ν e (m + 1) (v ++ List.replicate j 0) ≤ Hv :=
                Hinf_append_replicate_zero_le hρ he0 he1 heanti (m + 1) v j
              have hcoef : 0 ≤ (n : ℝ) / D j := div_nonneg hn0 (hDpos j).le
              have hstep : w j * Aseq j +
                    ((n : ℝ) / D j) * Hinf ρ ν e (m + 1) (v ++ List.replicate j 0)
                  ≤ w j * Aseq j + ((n : ℝ) / D j) * Hv :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hHj hcoef)
              have hw_eq : w j = (ρ + ((v.length : ℝ) + (j : ℝ))) / D j := hwD j
              calc Aold ρ ν e (T + 1) (m + 1) n (v ++ List.replicate j 0)
                  ≤ w j * Aseq j + ((n : ℝ) / D j) *
                      Hinf ρ ν e (m + 1) (v ++ List.replicate j 0) := by
                    rw [hw_eq, hDdef]
                    exact hb
                _ ≤ w j * Aseq j + ((n : ℝ) / D j) * Hv := hstep
                _ = w j * Aseq j + (1 - w j) * Hv := by rw [h1mw j]
            -- summability and tsum comparison
            have hsumm_left : Summable fun j : ℕ =>
                (ν j).toReal * Aold ρ ν e (T + 1) (m + 1) n
                  (v ++ List.replicate j 0) := by
              refine Summable.of_nonneg_of_le
                (fun j => mul_nonneg ENNReal.toReal_nonneg
                  (Aold_Hold_bounds hρ he0 he1 (T + 1) (m + 1) n _).1.1) ?_
                (summable_pmf_toReal ν)
              intro j
              calc (ν j).toReal * Aold ρ ν e (T + 1) (m + 1) n
                    (v ++ List.replicate j 0)
                  ≤ (ν j).toReal * 1 :=
                    mul_le_mul_of_nonneg_left
                      (Aold_Hold_bounds hρ he0 he1 (T + 1) (m + 1) n _).1.2
                      ENNReal.toReal_nonneg
                _ = (ν j).toReal := mul_one _
            have hAseq_bounds : ∀ j, 0 ≤ Aseq j ∧ Aseq j ≤ 1 := fun j =>
              ⟨Ainf_nonneg hρ (ν := ν) he0 he1 (m + 1) _, Ainf_le_one hρ (ν := ν) he0 he1 (m + 1) _⟩
            have hHv_bounds : 0 ≤ Hv ∧ Hv ≤ 1 :=
              ⟨Hinf_nonneg hρ (ν := ν) he0 he1 (m + 1) v,
                Hinf_le_one hρ (ν := ν) he0 he1 (m + 1) v⟩
            have hsumm_right : Summable fun j : ℕ =>
                (ν j).toReal * (w j * Aseq j + (1 - w j) * Hv) := by
              refine Summable.of_nonneg_of_le
                (fun j => mul_nonneg ENNReal.toReal_nonneg ?_) ?_
                (summable_pmf_toReal ν)
              · have h1mw0 : 0 ≤ 1 - w j := by
                  rw [h1mw j]; exact div_nonneg hn0 (hDpos j).le
                exact add_nonneg (mul_nonneg (hw0 j) (hAseq_bounds j).1)
                  (mul_nonneg h1mw0 hHv_bounds.1)
              · intro j
                have h1mw0 : 0 ≤ 1 - w j := by
                  rw [h1mw j]; exact div_nonneg hn0 (hDpos j).le
                have h1mw_le : 1 - w j ≤ 1 := by linarith [hw0 j]
                have hb : w j * Aseq j + (1 - w j) * Hv ≤ 1 := by
                  have hterm1 : w j * Aseq j ≤ w j := by
                    calc w j * Aseq j ≤ w j * 1 :=
                          mul_le_mul_of_nonneg_left (hAseq_bounds j).2 (hw0 j)
                      _ = w j := mul_one _
                  have hterm2 : (1 - w j) * Hv ≤ 1 - w j := by
                    calc (1 - w j) * Hv ≤ (1 - w j) * 1 :=
                          mul_le_mul_of_nonneg_left hHv_bounds.2 h1mw0
                      _ = 1 - w j := mul_one _
                  linarith
                calc (ν j).toReal * (w j * Aseq j + (1 - w j) * Hv)
                    ≤ (ν j).toReal * 1 :=
                      mul_le_mul_of_nonneg_left hb ENNReal.toReal_nonneg
                  _ = (ν j).toReal := mul_one _
            have hle_tsum : (∑' j : ℕ, (ν j).toReal *
                  Aold ρ ν e (T + 1) (m + 1) n (v ++ List.replicate j 0))
                ≤ ∑' j : ℕ, (ν j).toReal * (w j * Aseq j + (1 - w j) * Hv) := by
              refine Summable.tsum_le_tsum (fun j => ?_) hsumm_left hsumm_right
              exact mul_le_mul_of_nonneg_left (hpoint j) ENNReal.toReal_nonneg
            -- show the RHS tsum is <= Hv
            have hTsum_le : (∑' j : ℕ, (ν j).toReal * (w j * Aseq j + (1 - w j) * Hv))
                ≤ Hv := by
              have hsumm1 : Summable fun j : ℕ => (ν j).toReal * w j * Aseq j := by
                refine Summable.of_nonneg_of_le
                  (fun j => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hw0 j))
                    (hAseq_bounds j).1) ?_ (summable_pmf_toReal ν)
                intro j
                have := mul_le_mul (hw1 j) (hAseq_bounds j).2 (hAseq_bounds j).1 zero_le_one
                have hb : w j * Aseq j ≤ 1 := by simpa using this
                calc (ν j).toReal * w j * Aseq j = (ν j).toReal * (w j * Aseq j) := by ring
                  _ ≤ (ν j).toReal * 1 := mul_le_mul_of_nonneg_left hb ENNReal.toReal_nonneg
                  _ = (ν j).toReal := mul_one _
              have hsumm1mw : Summable fun j : ℕ => (ν j).toReal * (1 - w j) := by
                refine Summable.of_nonneg_of_le
                  (fun j => mul_nonneg ENNReal.toReal_nonneg (by
                    rw [h1mw j]; exact div_nonneg hn0 (hDpos j).le)) ?_
                  (summable_pmf_toReal ν)
                intro j
                have h1mw_le : 1 - w j ≤ 1 := by linarith [hw0 j]
                calc (ν j).toReal * (1 - w j) ≤ (ν j).toReal * 1 :=
                      mul_le_mul_of_nonneg_left h1mw_le ENNReal.toReal_nonneg
                  _ = (ν j).toReal := mul_one _
              have hsumm_aw : Summable fun j : ℕ => (ν j).toReal * w j := by
                refine Summable.of_nonneg_of_le
                  (fun j => mul_nonneg ENNReal.toReal_nonneg (hw0 j)) ?_
                  (summable_pmf_toReal ν)
                intro j
                calc (ν j).toReal * w j ≤ (ν j).toReal * 1 :=
                      mul_le_mul_of_nonneg_left (hw1 j) ENNReal.toReal_nonneg
                  _ = (ν j).toReal := mul_one _
              have hsplit : ∀ j : ℕ,
                  (ν j).toReal * (w j * Aseq j + (1 - w j) * Hv)
                    = (ν j).toReal * w j * Aseq j +
                      ((ν j).toReal * (1 - w j)) * Hv := fun j => by ring
              simp_rw [hsplit]
              rw [hsumm1.tsum_add (hsumm1mw.mul_right Hv)]
              have htsum2 : (∑' j : ℕ, (ν j).toReal * (1 - w j) * Hv)
                  = (1 - ∑' j : ℕ, (ν j).toReal * w j) * Hv := by
                rw [tsum_mul_right]
                congr 1
                have hsplit2 : (fun j : ℕ => (ν j).toReal * (1 - w j))
                    = fun j : ℕ => (ν j).toReal - (ν j).toReal * w j := by
                  funext j; ring
                rw [hsplit2]
                rw [summable_pmf_toReal ν |>.tsum_sub hsumm_aw, tsum_pmf_toReal_eq_one ν]
              rw [htsum2]
              have hHv_eq : Hv = ∑' j : ℕ, (ν j).toReal * Aseq j := by
                rw [hHv, Hinf_succ hρ he0 he1 heanti m v]
              have hCheb := weighted_chebyshev_le
                (a := fun j => (ν j).toReal) (w := w) (A := Aseq)
                (fun j => ENNReal.toReal_nonneg)
                (summable_pmf_toReal ν) (tsum_pmf_toReal_eq_one ν)
                hw0 hw1 hwmono
                (fun j => (hAseq_bounds j).1) (fun j => (hAseq_bounds j).2)
                (Ainf_replicate_zero_antitone hρ he0 he1 heanti (m + 1) v)
              rw [← hHv_eq] at hCheb
              nlinarith [hCheb]
            exact hle_tsum.trans hTsum_le
      exact ⟨hAnew, hBnew⟩


@[expose] noncomputable def trackedVec (n : ℕ) (v : List ℕ) (y : ℕ → UrnState × ℕ)
    (t : ℕ) : List ℕ :=
  (List.range ((y t).1.colors - (n + 1))).map fun r =>
    v.getD r 0 + urnColorCount y t (n + 1 + r)

@[expose] noncomputable def truncPayoff (e : ℕ → ℝ) (T m n : ℕ) (v : List ℕ)
    (y : ℕ → UrnState × ℕ) : ℝ :=
  if urnZeroTime y m ≤ (T : WithTop ℕ) then
    ((trackedVec n v y ((urnZeroTime y m).untopD 0)).map e).prod
  else 0

lemma trackedVec_length (n : ℕ) (v : List ℕ) (y : ℕ → UrnState × ℕ) (t : ℕ) :
    (trackedVec n v y t).length = (y t).1.colors - (n + 1) := by
  unfold trackedVec
  simp only [List.length_map, List.length_range]

lemma trackedVec_getElem (n : ℕ) (v : List ℕ) (y : ℕ → UrnState × ℕ) (t r : ℕ)
    (hr : r < (trackedVec n v y t).length) :
    (trackedVec n v y t)[r] = v.getD r 0 + urnColorCount y t (n + 1 + r) := by
  unfold trackedVec at hr ⊢
  simp only [List.length_map, List.length_range] at hr
  simp only [List.getElem_map, List.getElem_range]

lemma trackedVec_zero_of_init {n : ℕ} {v : List ℕ} {y : ℕ → UrnState × ℕ} {u : UrnState}
    (hy0 : (y 0).1 = u) (hcolors : u.colors = n + 1 + v.length) :
    trackedVec n v y 0 = v := by
  have hcol : (y 0).1.colors = n + 1 + v.length := by rw [hy0]; exact hcolors
  refine List.ext_getElem ?_ ?_
  · rw [trackedVec_length, hcol]
    omega
  · intro r hr1 hr2
    rw [trackedVec_getElem n v y 0 r hr1]
    have hr : r < v.length := by
      rw [trackedVec_length, hcol] at hr1
      omega
    have hcnt : urnColorCount y 0 (n + 1 + r) = 0 := by
      unfold urnColorCount
      simp
    rw [hcnt, add_zero, List.getD_eq_getElem_of_lt hr]

lemma List.getD_append_replicate_zero {v : List ℕ} (j r : ℕ) :
    (v ++ List.replicate j 0).getD r 0 = v.getD r 0 := by
  by_cases hr : r < v.length
  · have hr' : r < (v ++ List.replicate j 0).length := by
      have : (v ++ List.replicate j 0).length = v.length + j := by simp
      omega
    rw [List.getD_eq_getElem_of_lt hr, List.getD_eq_getElem_of_lt hr',
      List.getElem_append]
    simp [hr]
  · have hle : v.length ≤ r := le_of_not_gt hr
    have hv0 : v.getD r 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
      rfl
    have hw0 : (v ++ List.replicate j 0).getD r 0 = 0 := by
      by_cases hr' : r < (v ++ List.replicate j 0).length
      · rw [List.getD_eq_getElem_of_lt hr', List.getElem_append]
        simp only [hr, ↓reduceDIte]
        rw [List.getElem_replicate]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt hr')]
        rfl
    rw [hw0, hv0]


lemma List.getD_set_eq (w : List ℕ) {r0 : ℕ} (hr0 : r0 < w.length) (a r : ℕ) :
    (w.set r0 a).getD r 0 = if r = r0 then a else w.getD r 0 := by
  by_cases hr : r < w.length
  · have hlt : r < (w.set r0 a).length := by simpa [List.length_set] using hr
    rw [List.getD_eq_getElem_of_lt hlt, List.getD_eq_getElem_of_lt hr, List.getElem_set]
    by_cases h : r0 = r
    · subst h; simp
    · have h' : ¬ r = r0 := fun hh => h hh.symm
      simp [h, h']
  · have hne : r ≠ r0 := by omega
    have hge : w.length ≤ r := le_of_not_gt hr
    have h1 : (w.set r0 a).getD r 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [List.length_set] using hge)]
      rfl
    have h2 : w.getD r 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rfl
    rw [h1, h2]
    simp [hne]

lemma trackedVec_cons_old {n j : ℕ} {v : List ℕ} {s₀ : UrnState × ℕ}
    {z : ℕ → UrnState × ℕ} {t : ℕ} (hdraw : (z 0).2 ≤ n) :
    trackedVec n v (urnCons s₀ z) (t + 1)
      = trackedVec n (v ++ List.replicate j 0) z t := by
  refine List.ext_getElem ?_ ?_
  · unfold trackedVec
    simp only [List.length_map, List.length_range]
    rfl
  · intro r hr1 hr2
    rw [trackedVec_getElem n v (urnCons s₀ z) (t + 1) r hr1]
    rw [trackedVec_getElem n (v ++ List.replicate j 0) z t r hr2]
    rw [urnColorCount_urnCons]
    have hzero : (if (z 0).2 = n + 1 + r then (1 : ℕ) else 0) = 0 := by
      have hne : (z 0).2 ≠ n + 1 + r := by omega
      simp [hne]
    rw [hzero, zero_add, List.getD_append_replicate_zero]

lemma trackedVec_cons_tracked {n j : ℕ} {v : List ℕ} {s₀ : UrnState × ℕ}
    {z : ℕ → UrnState × ℕ} {t : ℕ}
    (hcol : (z 0).1.colors = n + 1 + (v ++ List.replicate j 0).length)
    (hclt : (z 0).2 < (z 0).1.colors) (hc : n + 1 ≤ (z 0).2) :
    trackedVec n v (urnCons s₀ z) (t + 1)
      = trackedVec n
          ((v ++ List.replicate j 0).set ((z 0).2 - (n + 1))
            (((v ++ List.replicate j 0).getD ((z 0).2 - (n + 1)) 0) + 1)) z t := by
  set w : List ℕ := v ++ List.replicate j 0 with hw
  set r0 : ℕ := (z 0).2 - (n + 1) with hr0def
  have hr0lt : r0 < w.length := by
    have hc' : (z 0).2 = n + 1 + r0 := by
      rw [hr0def]
      omega
    have h1 : (z 0).2 < n + 1 + w.length := by
      calc (z 0).2 < (z 0).1.colors := hclt
        _ = n + 1 + w.length := hcol
    omega
  refine List.ext_getElem ?_ ?_
  · unfold trackedVec
    simp only [List.length_map, List.length_range]
    rfl
  · intro r hr1 hr2
    rw [trackedVec_getElem n v (urnCons s₀ z) (t + 1) r hr1]
    rw [trackedVec_getElem n (w.set r0 (w.getD r0 0 + 1)) z t r hr2]
    rw [urnColorCount_urnCons]
    have hwv : w.getD r 0 = v.getD r 0 := by
      rw [hw]
      exact List.getD_append_replicate_zero j r
    have hset : (w.set r0 (w.getD r0 0 + 1)).getD r 0
        = if r = r0 then w.getD r0 0 + 1 else w.getD r 0 :=
      List.getD_set_eq w hr0lt (w.getD r0 0 + 1) r
    rw [hset]
    by_cases hreq : r = r0
    · subst r
      have hc_eq : (z 0).2 = n + 1 + r0 := by
        rw [hr0def]
        omega
      have hind : (if (z 0).2 = n + 1 + r0 then (1 : ℕ) else 0) = 1 := by
        simp [hc_eq]
      rw [hind, hwv]
      simp
      omega
    · have hne : (z 0).2 ≠ n + 1 + r := by
        intro hEq
        apply hreq
        rw [hr0def, hEq]
        omega
      have hind : (if (z 0).2 = n + 1 + r then (1 : ℕ) else 0) = 0 := by
        simp [hne]
      rw [hind, zero_add, hwv]
      simp [hreq]


lemma truncPayoff_zero_of_init {e : ℕ → ℝ} {T n : ℕ} {v : List ℕ}
    {y : ℕ → UrnState × ℕ} {u : UrnState}
    (hy0 : (y 0).1 = u) (hcolors : u.colors = n + 1 + v.length) :
    truncPayoff e T 0 n v y = (v.map e).prod := by
  unfold truncPayoff
  have hle : urnZeroTime y 0 ≤ (T : WithTop ℕ) := by
    rw [urnZeroTime_zero]
    exact WithTop.coe_le_coe.mpr (Nat.zero_le T)
  rw [ite_eq_left hle]
  have hτ : (urnZeroTime y 0).untopD 0 = 0 := by
    rw [urnZeroTime_zero]
    rfl
  rw [hτ, trackedVec_zero_of_init hy0 hcolors]

lemma truncPayoff_T_zero_succ {e : ℕ → ℝ} {m n : ℕ} {v : List ℕ}
    {y : ℕ → UrnState × ℕ} : truncPayoff e 0 (m + 1) n v y = 0 := by
  unfold truncPayoff
  rw [ite_eq_right]
  intro hle
  obtain ⟨k, hk, hcnt⟩ := (urnZeroTime_le_coe_iff y (by omega : 1 ≤ m + 1)).mp hle
  have hk0 : k = 0 := by omega
  subst hk0
  rw [urnZeroCount_zero] at hcnt
  omega

lemma truncPayoff_cons_zero {e : ℕ → ℝ} {T m n j : ℕ} {v : List ℕ}
    {s₀ : UrnState × ℕ} {z : ℕ → UrnState × ℕ} (hz : (z 0).2 = 0) :
    truncPayoff e (T + 1) (m + 1) n v (urnCons s₀ z)
      = truncPayoff e T m n (v ++ List.replicate j 0) z := by
  by_cases hm : m = 0
  · subst hm
    have hτ : urnZeroTime (urnCons s₀ z) 1 = ((1 : ℕ) : WithTop ℕ) :=
      urnZeroTime_urnCons_one_of_zero (s₀ := s₀) (y := z) hz
    have hcons :
        trackedVec n v (urnCons s₀ z) 1
          = trackedVec n (v ++ List.replicate j 0) z 0 := by
      have h0 : (z 0).2 ≤ n := by omega
      exact trackedVec_cons_old (j := j) h0
    unfold truncPayoff
    have hhead : urnZeroTime (urnCons s₀ z) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) := by
      rw [hτ]
      exact WithTop.coe_le_coe.mpr (show (1 : ℕ) ≤ T + 1 by omega)
    have htail0 : urnZeroTime z 0 ≤ (T : WithTop ℕ) := by
      rw [urnZeroTime_zero]
      exact WithTop.coe_le_coe.mpr (Nat.zero_le T)
    rw [ite_eq_left hhead, ite_eq_left htail0]
    rw [hτ]
    have h1 : (WithTop.untopD 0 (((1 : ℕ) : WithTop ℕ))) = (1 : ℕ) :=
      WithTop.untopD_coe 0 1
    rw [h1, hcons]
    have hzero : (urnZeroTime z 0).untopD 0 = 0 := by
      rw [urnZeroTime_zero]
      exact WithTop.untopD_coe 0 0
    rw [hzero]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hiff : urnZeroTime (urnCons s₀ z) (m + 1) ≤ ((T + 1 : ℕ) : WithTop ℕ)
        ↔ urnZeroTime z m ≤ (T : WithTop ℕ) :=
      urnZeroTime_urnCons_of_zero (s₀ := s₀) (y := z) hz hm1 T
    by_cases htail : urnZeroTime z m ≤ (T : WithTop ℕ)
    · have hhead : urnZeroTime (urnCons s₀ z) (m + 1) ≤ ((T + 1 : ℕ) : WithTop ℕ) :=
        hiff.mpr htail
      have hfin : urnZeroTime z m ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top htail
      have hspec := urnZeroTime_untopD_urnCons_of_zero
        (s₀ := s₀) (y := z) hz hm1 hfin
      unfold truncPayoff
      rw [ite_eq_left hhead, ite_eq_left htail, hspec]
      have hdraw : (z 0).2 ≤ n := by omega
      rw [show (urnZeroTime z m).untopD 0 + 1 = (fun t => t + 1) ((urnZeroTime z m).untopD 0) from rfl]
      rw [trackedVec_cons_old (j := j) hdraw]
    · have hhead : ¬ urnZeroTime (urnCons s₀ z) (m + 1) ≤ ((T + 1 : ℕ) : WithTop ℕ) :=
        fun h => htail (hiff.mp h)
      unfold truncPayoff
      rw [ite_eq_right hhead, ite_eq_right htail]

lemma truncPayoff_cons_old {e : ℕ → ℝ} {T m n j : ℕ} {v : List ℕ}
    {s₀ : UrnState × ℕ} {z : ℕ → UrnState × ℕ}
    (hne : (z 0).2 ≠ 0) (hle : (z 0).2 ≤ n) :
    truncPayoff e (T + 1) (m + 1) n v (urnCons s₀ z)
      = truncPayoff e T (m + 1) n (v ++ List.replicate j 0) z := by
  have hr : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  have hiff : urnZeroTime (urnCons s₀ z) (m + 1) ≤ ((T + 1 : ℕ) : WithTop ℕ)
      ↔ urnZeroTime z (m + 1) ≤ (T : WithTop ℕ) :=
    urnZeroTime_urnCons_of_ne_zero (s₀ := s₀) (y := z) hne hr T
  by_cases htail : urnZeroTime z (m + 1) ≤ (T : WithTop ℕ)
  · have hhead : urnZeroTime (urnCons s₀ z) (m + 1) ≤ ((T + 1 : ℕ) : WithTop ℕ) :=
      hiff.mpr htail
    have hfin : urnZeroTime z (m + 1) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top htail
    have hspec := urnZeroTime_untopD_urnCons_of_ne_zero
      (s₀ := s₀) (y := z) hne hr hfin
    unfold truncPayoff
    rw [ite_eq_left hhead, ite_eq_left htail, hspec]
    have hdraw : (z 0).2 ≤ n := hle
    rw [show (urnZeroTime z (m + 1)).untopD 0 + 1
        = (fun t => t + 1) ((urnZeroTime z (m + 1)).untopD 0) from rfl]
    rw [trackedVec_cons_old (j := j) hdraw]
  · have hhead : ¬ urnZeroTime (urnCons s₀ z) (m + 1) ≤ ((T + 1 : ℕ) : WithTop ℕ) :=
      fun h => htail (hiff.mp h)
    unfold truncPayoff
    rw [ite_eq_right hhead, ite_eq_right htail]

lemma truncPayoff_cons_tracked {e : ℕ → ℝ} {T m n j : ℕ} {v : List ℕ}
    {s₀ : UrnState × ℕ} {z : ℕ → UrnState × ℕ}
    (hcol : (z 0).1.colors = n + 1 + (v ++ List.replicate j 0).length)
    (hclt : (z 0).2 < (z 0).1.colors) (hc : n + 1 ≤ (z 0).2) :
    truncPayoff e (T + 1) (m + 1) n v (urnCons s₀ z)
      = truncPayoff e T (m + 1) n
          ((v ++ List.replicate j 0).set ((z 0).2 - (n + 1))
            (((v ++ List.replicate j 0).getD ((z 0).2 - (n + 1)) 0) + 1)) z := by
  have hne : (z 0).2 ≠ 0 := by omega
  have hr : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  have hiff : urnZeroTime (urnCons s₀ z) (m + 1) ≤ ((T + 1 : ℕ) : WithTop ℕ)
      ↔ urnZeroTime z (m + 1) ≤ (T : WithTop ℕ) :=
    urnZeroTime_urnCons_of_ne_zero (s₀ := s₀) (y := z) hne hr T
  by_cases htail : urnZeroTime z (m + 1) ≤ (T : WithTop ℕ)
  · have hhead : urnZeroTime (urnCons s₀ z) (m + 1) ≤ ((T + 1 : ℕ) : WithTop ℕ) :=
      hiff.mpr htail
    have hfin : urnZeroTime z (m + 1) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top htail
    have hspec := urnZeroTime_untopD_urnCons_of_ne_zero
      (s₀ := s₀) (y := z) hne hr hfin
    unfold truncPayoff
    rw [ite_eq_left hhead, ite_eq_left htail, hspec]
    rw [show (urnZeroTime z (m + 1)).untopD 0 + 1
        = (fun t => t + 1) ((urnZeroTime z (m + 1)).untopD 0) from rfl]
    rw [trackedVec_cons_tracked (n := n) (j := j) (v := v) hcol hclt hc]
  · have hhead : ¬ urnZeroTime (urnCons s₀ z) (m + 1) ≤ ((T + 1 : ℕ) : WithTop ℕ) :=
      fun h => htail (hiff.mp h)
    unfold truncPayoff
    rw [ite_eq_right hhead, ite_eq_right htail]


lemma urnZeroCount_eq_of_agree {x y : ℕ → UrnState × ℕ} {N : ℕ}
    (h : ∀ n ≤ N, x n = y n) {n : ℕ} (hn : n ≤ N) :
    urnZeroCount x n = urnZeroCount y n := by
  classical
  unfold urnZeroCount
  congr 1
  ext m
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hm, hz⟩
    refine ⟨hm, ?_⟩
    have hmN : m ≤ N := le_trans (Finset.mem_Icc.mp hm).2 hn
    rw [← h m hmN]
    exact hz
  · rintro ⟨hm, hz⟩
    refine ⟨hm, ?_⟩
    have hmN : m ≤ N := le_trans (Finset.mem_Icc.mp hm).2 hn
    rw [h m hmN]
    exact hz

lemma urnColorCount_eq_of_agree {x y : ℕ → UrnState × ℕ} {N : ℕ}
    (h : ∀ n ≤ N, x n = y n) {n i : ℕ} (hn : n ≤ N) :
    urnColorCount x n i = urnColorCount y n i := by
  classical
  unfold urnColorCount
  congr 1
  ext m
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hm, hd⟩
    refine ⟨hm, ?_⟩
    have hmN : m ≤ N := le_trans (Finset.mem_Icc.mp hm).2 hn
    rw [← h m hmN]
    exact hd
  · rintro ⟨hm, hd⟩
    refine ⟨hm, ?_⟩
    have hmN : m ≤ N := le_trans (Finset.mem_Icc.mp hm).2 hn
    rw [h m hmN]
    exact hd

lemma urnZeroTime_eq_of_agree_of_le {x y : ℕ → UrnState × ℕ} {T m : ℕ}
    (h : ∀ n ≤ T, x n = y n)
    (hx : urnZeroTime x m ≤ (T : WithTop ℕ)) :
    urnZeroTime x m = urnZeroTime y m := by
  by_cases hm : m = 0
  · subst hm
    rw [urnZeroTime_zero, urnZeroTime_zero]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hne : urnZeroTime x m ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hx
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
    have htx : urnZeroTime x m = (t : WithTop ℕ) := ht.symm
    have htxle : t ≤ T := by
      have := WithTop.coe_le_coe.mp (htx ▸ hx)
      exact this
    have hspecx := (urnZeroTime_eq_coe_iff x).mp htx
    have hcounty : urnZeroCount y t = m := by
      rw [← urnZeroCount_eq_of_agree h htxle]
      exact hspecx.1
    have hminy : ∀ k < t, urnZeroCount y k ≠ m := by
      intro k hk hc
      have hcountx : urnZeroCount x k = m := by
        rw [urnZeroCount_eq_of_agree h (le_trans (le_of_lt hk) htxle)]
        exact hc
      exact hspecx.2 k hk hcountx
    exact htx.trans ((urnZeroTime_eq_coe_iff y).mpr ⟨hcounty, hminy⟩).symm

lemma trackedVec_eq_of_agree {x y : ℕ → UrnState × ℕ} {T : ℕ}
    (h : ∀ n ≤ T, x n = y n) {t : ℕ} (ht : t ≤ T) (n : ℕ) (v : List ℕ) :
    trackedVec n v x t = trackedVec n v y t := by
  unfold trackedVec
  rw [h t ht]
  refine List.map_congr_left fun r _ => ?_
  congr 1
  exact urnColorCount_eq_of_agree h ht

lemma truncPayoff_eq_of_agree {e : ℕ → ℝ} {T m n : ℕ} {v : List ℕ}
    {x y : ℕ → UrnState × ℕ} (h : ∀ k ≤ T, x k = y k) :
    truncPayoff e T m n v x = truncPayoff e T m n v y := by
  unfold truncPayoff
  by_cases hm : m = 0
  · subst hm
    have hx : urnZeroTime x 0 ≤ (T : WithTop ℕ) := by
      rw [urnZeroTime_zero]
      exact WithTop.coe_le_coe.mpr (Nat.zero_le T)
    have hy : urnZeroTime y 0 ≤ (T : WithTop ℕ) := by
      rw [urnZeroTime_zero]
      exact WithTop.coe_le_coe.mpr (Nat.zero_le T)
    rw [ite_eq_left hx, ite_eq_left hy]
    have hx0 : (urnZeroTime x 0).untopD 0 = 0 := by
      rw [urnZeroTime_zero]
      exact WithTop.untopD_coe 0 0
    have hy0 : (urnZeroTime y 0).untopD 0 = 0 := by
      rw [urnZeroTime_zero]
      exact WithTop.untopD_coe 0 0
    rw [hx0, hy0]
    exact congrArg (fun L => (L.map e).prod) (trackedVec_eq_of_agree h (Nat.zero_le T) n v)
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    by_cases hx : urnZeroTime x m ≤ (T : WithTop ℕ)
    · have hτ := urnZeroTime_eq_of_agree_of_le h hx
      have hy : urnZeroTime y m ≤ (T : WithTop ℕ) := hτ ▸ hx
      rw [ite_eq_left hx, ite_eq_left hy]
      have htx : (urnZeroTime x m).untopD 0 = (urnZeroTime y m).untopD 0 := by rw [hτ]
      have hle : (urnZeroTime y m).untopD 0 ≤ T := by
        have hne := ne_top_of_le_ne_top WithTop.coe_ne_top hy
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
        have hsy : urnZeroTime y m = (s : WithTop ℕ) := hs.symm
        have hsle : s ≤ T := by
          have h' := hy
          rw [hsy] at h'
          exact WithTop.coe_le_coe.mp h'
        have hun : (urnZeroTime y m).untopD 0 = s := by
          rw [hsy]
          exact WithTop.untopD_coe 0 s
        omega
      rw [htx]
      exact congrArg (fun L => (L.map e).prod)
        (trackedVec_eq_of_agree h hle n v)
    · have hy : ¬ urnZeroTime y m ≤ (T : WithTop ℕ) := by
        intro hy
        have hτ := urnZeroTime_eq_of_agree_of_le (fun k hk => (h k hk).symm) hy
        exact hx (hτ ▸ hy)
      rw [ite_eq_right hx, ite_eq_right hy]

noncomputable def extendPrefix {T : ℕ}
    (f : (Π _ : Finset.Iic T, UrnState × ℕ)) : ℕ → UrnState × ℕ :=
  fun n => if h : n ≤ T then f ⟨n, Finset.mem_Iic.mpr h⟩ else (initialUrn, 0)

lemma extendPrefix_frestrictLe_agree (T : ℕ) (y : ℕ → UrnState × ℕ) {n : ℕ} (hn : n ≤ T) :
    extendPrefix (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) T y) n = y n := by
  unfold extendPrefix
  simp [hn]

lemma measurable_ofReal_truncPayoff (e : ℕ → ℝ) (T m n : ℕ) (v : List ℕ) :
    Measurable fun y : ℕ → UrnState × ℕ => ENNReal.ofReal (truncPayoff e T m n v y) := by
  let g : (Π _ : Finset.Iic T, UrnState × ℕ) → ℝ≥0∞ := fun f =>
    ENNReal.ofReal (truncPayoff e T m n v (extendPrefix f))
  have hg : Measurable g := Measurable.of_discrete
  have hcomp : (fun y : ℕ → UrnState × ℕ =>
      ENNReal.ofReal (truncPayoff e T m n v y))
      = g ∘ Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) T := by
    funext y
    dsimp only [g, Function.comp_apply]
    congr 1
    symm
    refine truncPayoff_eq_of_agree (e := e) (T := T) (m := m) (n := n) (v := v) ?_
    intro k hk
    exact extendPrefix_frestrictLe_agree T y hk
  rw [hcomp]
  exact hg.comp (Preorder.measurable_frestrictLe T)


lemma Hold_zero (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) (T n : ℕ) (v : List ℕ) :
    Hold ρ ν e T 0 n v = (v.map e).prod := by
  cases T with
  | zero => simp
  | succ T => simp

lemma color_sum_integral_eq {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1)
    {T m n : ℕ} {v : List ℕ} {u : UrnState} {d : ℕ}
    (hcolors : u.colors = n + 1 + v.length) (j : ℕ)
    (ih : ∀ (m' n' : ℕ) (v' : List ℕ) (u' : UrnState) (d' : ℕ),
      u'.colors = n' + 1 + v'.length →
      ∫⁻ y, ENNReal.ofReal (truncPayoff e T m' n' v' y)
          ∂(urnTrajectoryFrom ρ hρ ν (u', d'))
        = ENNReal.ofReal (Hold ρ ν e T m' n' v')) :
    (∑ c : Fin (addColors j u).colors,
      urnDraw ρ hρ (addColors j u) c *
        (∫⁻ y, ENNReal.ofReal
            (truncPayoff e (T + 1) (m + 1) n v (urnCons (u, d) y))
          ∂(urnTrajectoryFrom ρ hρ ν (addColors j u, c.val))))
      = ENNReal.ofReal
          (Aold ρ ν e (T + 1) (m + 1) n (v ++ List.replicate j 0)) := by
  set w : List ℕ := v ++ List.replicate j 0 with hwdef
  set uj : UrnState := addColors j u with hujdef
  have hwlen : w.length = v.length + j := by rw [hwdef]; simp
  have hujcol : uj.colors = n + 1 + w.length := by
    rw [hujdef, addColors_colors, hcolors, hwlen]
    omega
  set D : ℝ := ρ + (n : ℝ) + (w.length : ℝ) with hDdef
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hwl0 : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
  have hDpos : 0 < D := by rw [hDdef]; linarith
  have hDne : D ≠ 0 := hDpos.ne'
  have hDval : ρ + ((uj.colors - 1 : ℕ) : ℝ) = D := by
    have hsub : uj.colors - 1 = n + w.length := by omega
    rw [hsub, hDdef]
    push_cast
    ring
  -- inner integrals for zero, old, tracked draws
  have Iz : (∫⁻ y, ENNReal.ofReal
        (truncPayoff e (T + 1) (m + 1) n v (urnCons (u, d) y))
        ∂(urnTrajectoryFrom ρ hρ ν (uj, 0)))
      = ENNReal.ofReal (Hold ρ ν e T m n w) := by
    have hae : ∀ᵐ y ∂(urnTrajectoryFrom ρ hρ ν (uj, 0)),
        ENNReal.ofReal (truncPayoff e (T + 1) (m + 1) n v (urnCons (u, d) y))
          = ENNReal.ofReal (truncPayoff e T m n w y) := by
      filter_upwards [urnTrajectoryFrom_ae_zero ρ hρ ν (uj, 0)] with y hy
      have hz : (y 0).2 = 0 := by rw [hy]
      rw [truncPayoff_cons_zero (e := e) (T := T) (m := m) (n := n) (j := j)
        (v := v) (s₀ := (u, d)) (z := y) hz]
    rw [lintegral_congr_ae hae]
    exact ih m n w uj 0 hujcol
  have Iold : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (∫⁻ y, ENNReal.ofReal
          (truncPayoff e (T + 1) (m + 1) n v (urnCons (u, d) y))
          ∂(urnTrajectoryFrom ρ hρ ν (uj, k)))
        = ENNReal.ofReal (Hold ρ ν e T (m + 1) n w) := by
    intro k hk1 hkn
    have hae : ∀ᵐ y ∂(urnTrajectoryFrom ρ hρ ν (uj, k)),
        ENNReal.ofReal (truncPayoff e (T + 1) (m + 1) n v (urnCons (u, d) y))
          = ENNReal.ofReal (truncPayoff e T (m + 1) n w y) := by
      filter_upwards [urnTrajectoryFrom_ae_zero ρ hρ ν (uj, k)] with y hy
      have hne : (y 0).2 ≠ 0 := by rw [hy]; omega
      have hle : (y 0).2 ≤ n := by rw [hy]; exact hkn
      rw [truncPayoff_cons_old (e := e) (T := T) (m := m) (n := n) (j := j)
        (v := v) (s₀ := (u, d)) (z := y) hne hle]
    rw [lintegral_congr_ae hae]
    exact ih (m + 1) n w uj k hujcol
  have Itracked : ∀ x : ℕ, x < w.length →
      (∫⁻ y, ENNReal.ofReal
          (truncPayoff e (T + 1) (m + 1) n v (urnCons (u, d) y))
          ∂(urnTrajectoryFrom ρ hρ ν (uj, n + 1 + x)))
        = ENNReal.ofReal
            (Hold ρ ν e T (m + 1) n (w.set x (w.getD x 0 + 1))) := by
    intro x hx
    have hae : ∀ᵐ y ∂(urnTrajectoryFrom ρ hρ ν (uj, n + 1 + x)),
        ENNReal.ofReal (truncPayoff e (T + 1) (m + 1) n v (urnCons (u, d) y))
          = ENNReal.ofReal
              (truncPayoff e T (m + 1) n (w.set x (w.getD x 0 + 1)) y) := by
      filter_upwards [urnTrajectoryFrom_ae_zero ρ hρ ν (uj, n + 1 + x)] with y hy
      have hcolz : (y 0).1.colors = n + 1 + w.length := by
        have hc := congrArg (fun p : UrnState × ℕ => p.1.colors) hy
        simpa [hujcol] using hc
      have hclt : (y 0).2 < (y 0).1.colors := by
        rw [hy]
        have : n + 1 + x < uj.colors := by rw [hujcol]; omega
        simpa using this
      have hc : n + 1 ≤ (y 0).2 := by
        rw [hy]
        omega
      have hcons := truncPayoff_cons_tracked (e := e) (T := T) (m := m) (n := n)
        (j := j) (v := v) (s₀ := (u, d)) (z := y) hcolz hclt hc
      rw [hcons]
      have hyc : (y 0).2 = n + 1 + x := by rw [hy]
      have hsub : (y 0).2 - (n + 1) = x := by omega
      rw [hsub]
    rw [lintegral_congr_ae hae]
    have hcolset : uj.colors = n + 1 + (w.set x (w.getD x 0 + 1)).length := by
      rw [List.length_set]
      exact hujcol
    exact ih (m + 1) n (w.set x (w.getD x 0 + 1)) uj (n + 1 + x) hcolset

  let g : ℕ → ℝ≥0∞ := fun i =>
    if hi : i < uj.colors then
      urnDraw ρ hρ uj ⟨i, hi⟩ *
        (∫⁻ y, ENNReal.ofReal
          (truncPayoff e (T + 1) (m + 1) n v (urnCons (u, d) y))
          ∂(urnTrajectoryFrom ρ hρ ν (uj, i)))
    else 0
  have hFinsum :
      (∑ c : Fin (addColors j u).colors,
        urnDraw ρ hρ (addColors j u) c *
          (∫⁻ y, ENNReal.ofReal
              (truncPayoff e (T + 1) (m + 1) n v (urnCons (u, d) y))
            ∂(urnTrajectoryFrom ρ hρ ν (addColors j u, c.val))))
      = ∑ i ∈ Finset.range uj.colors, g i := by
    rw [← hujdef]
    have h1 : (∑ c : Fin uj.colors,
        urnDraw ρ hρ uj c *
          (∫⁻ y, ENNReal.ofReal
              (truncPayoff e (T + 1) (m + 1) n v (urnCons (u, d) y))
            ∂(urnTrajectoryFrom ρ hρ ν (uj, c.val))))
        = ∑ c : Fin uj.colors, g c.val := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [g, c.isLt, ↓reduceDIte]
    rw [h1, Fin.sum_univ_eq_sum_range g uj.colors]
  rw [hFinsum]
  have hdraw_toENN : ∀ c : Fin uj.colors,
      urnDraw ρ hρ uj c =
        if c.val = 0 then ENNReal.ofReal (ρ / D) else ENNReal.ofReal (1 / D) := by
    intro c
    by_cases hc0 : c.val = 0
    · have hc : c = ⟨0, by have := uj.one_le; omega⟩ := Fin.ext hc0
      rw [hc]
      simp only [↓reduceIte]
      have ha := ENNReal.ofReal_toReal
        (PMF.apply_ne_top (urnDraw ρ hρ uj) ⟨0, by have := uj.one_le; omega⟩)
      rw [← ha, urnDraw_zero_toReal ρ hρ uj, hDval]
    · simp only [hc0, ↓reduceIte]
      have ha := ENNReal.ofReal_toReal (PMF.apply_ne_top (urnDraw ρ hρ uj) c)
      rw [← ha, urnDraw_nonroot_toReal ρ hρ uj c hc0, hDval]
  have hg0 : g 0 = ENNReal.ofReal (ρ / D) * ENNReal.ofReal (Hold ρ ν e T m n w) := by
    have hlt : 0 < uj.colors := by have := uj.one_le; omega
    simp only [g, hlt, ↓reduceDIte]
    have hprob := hdraw_toENN ⟨0, hlt⟩
    have hprob' : urnDraw ρ hρ uj ⟨0, hlt⟩ = ENNReal.ofReal (ρ / D) := by
      simpa using hprob
    rw [hprob', Iz]
  have hgold : ∀ k ∈ Finset.range n,
      g (k + 1) = ENNReal.ofReal (1 / D) *
        ENNReal.ofReal (Hold ρ ν e T (m + 1) n w) := by
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    have hclt : k + 1 < uj.colors := by rw [hujcol]; omega
    have hc0 : (k + 1) ≠ 0 := by omega
    have hprob : urnDraw ρ hρ uj ⟨k + 1, hclt⟩ = ENNReal.ofReal (1 / D) := by
      have h := hdraw_toENN ⟨k + 1, hclt⟩
      simpa [hc0] using h
    simp only [g, hclt, ↓reduceDIte]
    rw [hprob, Iold (k + 1) (by omega) (by omega)]
  have hgtrack : ∀ x ∈ Finset.range w.length,
      g (n + 1 + x) = ENNReal.ofReal (1 / D) *
        ENNReal.ofReal
          (Hold ρ ν e T (m + 1) n (w.set x (w.getD x 0 + 1))) := by
    intro x hx
    have hxlt : x < w.length := Finset.mem_range.mp hx
    have hclt : n + 1 + x < uj.colors := by rw [hujcol]; omega
    have hc0 : (n + 1 + x) ≠ 0 := by omega
    have hprob : urnDraw ρ hρ uj ⟨n + 1 + x, hclt⟩ = ENNReal.ofReal (1 / D) := by
      have h := hdraw_toENN ⟨n + 1 + x, hclt⟩
      simpa [hc0] using h
    simp only [g, hclt, ↓reduceDIte]
    rw [hprob, Itracked x hxlt]
  rw [hujcol, Finset.sum_range_add g (n + 1) w.length]
  rw [Finset.sum_range_succ' g n]
  have hHold_nonneg : ∀ m' v', 0 ≤ Hold ρ ν e T m' n v' := fun m' v' =>
    (Aold_Hold_bounds hρ he0 he1 T m' n v').2.1
  have hsum_old : (∑ k ∈ Finset.range n, g (k + 1))
      = (n : ℝ≥0∞) * (ENNReal.ofReal (1 / D) *
          ENNReal.ofReal (Hold ρ ν e T (m + 1) n w)) := by
    rw [Finset.sum_congr rfl hgold, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_tracked : (∑ x ∈ Finset.range w.length, g (n + 1 + x))
      = ENNReal.ofReal (1 / D) *
          ENNReal.ofReal (∑ x ∈ Finset.range w.length,
            Hold ρ ν e T (m + 1) n (w.set x (w.getD x 0 + 1))) := by
    rw [Finset.sum_congr rfl hgtrack, ← Finset.mul_sum]
    congr 1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hHold_nonneg (m + 1) _)]
  rw [hg0, hsum_old, hsum_tracked, Aold_succ_succ]
  set Hz : ℝ := Hold ρ ν e T m n w with hHzdef
  set Ho : ℝ := Hold ρ ν e T (m + 1) n w with hHodef
  set Hs : ℝ := ∑ x ∈ Finset.range w.length,
    Hold ρ ν e T (m + 1) n (w.set x (w.getD x 0 + 1)) with hHsdef
  have hHz0 : 0 ≤ Hz := hHold_nonneg m w
  have hHs0 : 0 ≤ Hs := Finset.sum_nonneg fun x _ => hHold_nonneg (m + 1) _
  have hHo0 : 0 ≤ Ho := hHold_nonneg (m + 1) w
  have hcR0 : 0 ≤ ρ / D := div_nonneg hρ.le hDpos.le
  have hc10 : 0 ≤ 1 / D := div_nonneg zero_le_one hDpos.le
  have hnat : ENNReal.ofReal (n : ℝ) = (n : ℝ≥0∞) := by simp
  have hLHS_ofReal :
      (n : ℝ≥0∞) * (ENNReal.ofReal (1 / D) * ENNReal.ofReal Ho) +
          ENNReal.ofReal (ρ / D) * ENNReal.ofReal Hz +
          ENNReal.ofReal (1 / D) * ENNReal.ofReal Hs
        = ENNReal.ofReal
            ((n : ℝ) * ((1 / D) * Ho) + (ρ / D) * Hz + (1 / D) * Hs) := by
    symm
    have h1 : (n : ℝ) * ((1 / D) * Ho) + (ρ / D) * Hz + (1 / D) * Hs
        = ((ρ / D) * Hz) + ((1 / D) * Hs) + ((n : ℝ) * ((1 / D) * Ho)) := by ring
    rw [h1]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hcR0, ENNReal.ofReal_mul hc10,
      ENNReal.ofReal_mul (Nat.cast_nonneg (n : ℕ)),
      ENNReal.ofReal_mul hc10, hnat]
    ac_rfl
  have hRHS_ofReal :
      ENNReal.ofReal ((ρ / D) * Hz + (1 / D) * (Hs + (n : ℝ) * Ho))
        = ENNReal.ofReal ((n : ℝ) * ((1 / D) * Ho) + (ρ / D) * Hz + (1 / D) * Hs) := by
    congr 1
    ring
  rw [hLHS_ofReal, hRHS_ofReal]


theorem lintegral_truncPayoff_eq_Hold {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {e : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) :
    ∀ T m n v u d, u.colors = n + 1 + v.length →
      (∫⁻ y, ENNReal.ofReal (truncPayoff e T m n v y)
          ∂(urnTrajectoryFrom ρ hρ ν (u, d)))
        = ENNReal.ofReal (Hold ρ ν e T m n v) := by
  intro T
  induction T with
  | zero =>
      intro m n v u d hcolors
      cases m with
      | zero =>
          have : IsProbabilityMeasure (urnTrajectoryFrom ρ hρ ν (u, d)) := by
            unfold urnTrajectoryFrom
            infer_instance
          have hae : ∀ᵐ y ∂(urnTrajectoryFrom ρ hρ ν (u, d)),
              ENNReal.ofReal (truncPayoff e 0 0 n v y)
                = ENNReal.ofReal ((v.map e).prod) := by
            filter_upwards [urnTrajectoryFrom_ae_zero ρ hρ ν (u, d)] with y hy
            have hfst : (y 0).1 = u := by rw [hy]
            rw [truncPayoff_zero_of_init (e := e) (T := 0) hfst hcolors]
          rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one,
            Hold_zero_zero]
      | succ m =>
          have hint : (∫⁻ y, ENNReal.ofReal (truncPayoff e 0 (m + 1) n v y)
              ∂(urnTrajectoryFrom ρ hρ ν (u, d))) = 0 := by
            simp [truncPayoff_T_zero_succ]
          rw [hint, Hold_zero_succ]
          simp
  | succ T ih =>
      intro m n v u d hcolors
      cases m with
      | zero =>
          have : IsProbabilityMeasure (urnTrajectoryFrom ρ hρ ν (u, d)) := by
            unfold urnTrajectoryFrom
            infer_instance
          have hae : ∀ᵐ y ∂(urnTrajectoryFrom ρ hρ ν (u, d)),
              ENNReal.ofReal (truncPayoff e (T + 1) 0 n v y)
                = ENNReal.ofReal ((v.map e).prod) := by
            filter_upwards [urnTrajectoryFrom_ae_zero ρ hρ ν (u, d)] with y hy
            have hfst : (y 0).1 = u := by rw [hy]
            rw [truncPayoff_zero_of_init (e := e) (T := T + 1) hfst hcolors]
          rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one,
            Hold_succ_zero]
      | succ m =>
          have hg := measurable_ofReal_truncPayoff e (T + 1) (m + 1) n v
          rw [lintegral_urnTrajectoryFrom ρ hρ ν (u, d) hg]
          rw [tsum_urnStepPMF_mul ρ hρ ν u
            (fun s₁ : UrnState × ℕ =>
              ∫⁻ y, ENNReal.ofReal
                (truncPayoff e (T + 1) (m + 1) n v (urnCons (u, d) y))
                ∂(urnTrajectoryFrom ρ hρ ν s₁))]
          have hinner : ∀ j : ℕ,
              (∑ c : Fin (addColors j u).colors,
                urnDraw ρ hρ (addColors j u) c *
                  (∫⁻ y, ENNReal.ofReal
                      (truncPayoff e (T + 1) (m + 1) n v (urnCons (u, d) y))
                    ∂(urnTrajectoryFrom ρ hρ ν (addColors j u, c.val))))
                = ENNReal.ofReal
                    (Aold ρ ν e (T + 1) (m + 1) n (v ++ List.replicate j 0)) := by
            intro j
            exact color_sum_integral_eq hρ he0 he1 hcolors j
              (fun m' n' v' u' d' h' => ih m' n' v' u' d' h')
          simp_rw [hinner]
          have hterm : ∀ j : ℕ,
              ν j * ENNReal.ofReal
                  (Aold ρ ν e (T + 1) (m + 1) n (v ++ List.replicate j 0))
                = ENNReal.ofReal
                    ((ν j).toReal *
                      Aold ρ ν e (T + 1) (m + 1) n (v ++ List.replicate j 0)) := by
            intro j
            conv_lhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top ν j)]
            rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          simp_rw [hterm]
          have hnonneg : ∀ j : ℕ,
              0 ≤ (ν j).toReal *
                  Aold ρ ν e (T + 1) (m + 1) n (v ++ List.replicate j 0) := fun j =>
            mul_nonneg ENNReal.toReal_nonneg
              (Aold_Hold_bounds hρ he0 he1 (T + 1) (m + 1) n _).1.1
          have hsumm : Summable fun j : ℕ =>
              (ν j).toReal *
                Aold ρ ν e (T + 1) (m + 1) n (v ++ List.replicate j 0) := by
            refine Summable.of_nonneg_of_le hnonneg (fun j => ?_) (summable_pmf_toReal ν)
            calc (ν j).toReal *
                  Aold ρ ν e (T + 1) (m + 1) n (v ++ List.replicate j 0)
                ≤ (ν j).toReal * 1 :=
                  mul_le_mul_of_nonneg_left
                    (Aold_Hold_bounds hρ he0 he1 (T + 1) (m + 1) n _).1.2
                    ENNReal.toReal_nonneg
              _ = (ν j).toReal := mul_one _
          rw [Hold_succ_succ (ρ := ρ) (ν := ν) (e := e) (T := T) (m := m)
              (n := n) (v := v)]
          rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm]


lemma Aold_nzero_eq_Afun (ρ : ℝ) (ν : PMF ℕ) (e : ℕ → ℝ) :
    ∀ T m v, Aold ρ ν e T m 0 v = Afun ρ ν e T m v ∧
      Hold ρ ν e T m 0 v = Hfun ρ ν e T m v := by
  intro T
  induction T with
  | zero =>
      intro m v
      cases m with
      | zero => constructor <;> simp
      | succ m => constructor <;> simp
  | succ T ih =>
      have hA : ∀ m v, Aold ρ ν e (T + 1) m 0 v = Afun ρ ν e (T + 1) m v := by
        intro m v
        cases m with
        | zero => simp
        | succ m =>
            rw [Aold_succ_succ, Afun_succ_succ]
            have h1 := (ih m v).2
            have h2 : (∑ r ∈ Finset.range v.length,
                Hold ρ ν e T (m + 1) 0 (v.set r (v.getD r 0 + 1)))
                = ∑ r ∈ Finset.range v.length,
                  Hfun ρ ν e T (m + 1) (v.set r (v.getD r 0 + 1)) := by
              refine Finset.sum_congr rfl fun r _ => (ih (m + 1) _).2
            simp only [h1, h2]
            norm_num
      have hH : ∀ m v, Hold ρ ν e (T + 1) m 0 v = Hfun ρ ν e (T + 1) m v := by
        intro m v
        cases m with
        | zero => simp
        | succ m =>
            rw [Hold_succ_succ, Hfun_succ_succ]
            refine tsum_congr fun j => ?_
            rw [hA (m + 1) (v ++ List.replicate j 0)]
      intro m v
      exact ⟨hA m v, hH m v⟩

@[expose] noncomputable def newColorProdE (e : ℕ → ℝ) (m : ℕ)
    (y : ℕ → UrnState × ℕ) : ℝ :=
  ((List.range ((y ((urnZeroTime y m).untopD 0)).1.colors - (y 0).1.colors)).map
    fun r => e (urnColorCount y ((urnZeroTime y m).untopD 0) ((y 0).1.colors + r))).prod

lemma newColorProd_eq_newColorProdE (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d m : ℕ)
    (y : ℕ → UrnState × ℕ) :
    newColorProd ρ hρ ν d m y
      = newColorProdE (fun k => extReal ρ hρ ν d k) m y := rfl

lemma newColorProdE_nonneg {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k) (m : ℕ)
    (y : ℕ → UrnState × ℕ) : 0 ≤ newColorProdE e m y := by
  unfold newColorProdE
  refine List.prod_nonneg fun a ha => ?_
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
  exact he0 _

lemma newColorProdE_bounds {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1)
    (m : ℕ) (y : ℕ → UrnState × ℕ) :
    0 ≤ newColorProdE e m y ∧ newColorProdE e m y ≤ 1 := by
  unfold newColorProdE
  have h : ((List.range ((y ((urnZeroTime y m).untopD 0)).1.colors -
        (y 0).1.colors)).map fun r =>
          e (urnColorCount y ((urnZeroTime y m).untopD 0) ((y 0).1.colors + r)))
      = ((List.range ((y ((urnZeroTime y m).untopD 0)).1.colors -
          (y 0).1.colors)).map fun r =>
            urnColorCount y ((urnZeroTime y m).untopD 0) ((y 0).1.colors + r)).map e := by
    rw [List.map_map]
    rfl
  rw [h]
  exact prodE_bounds he0 he1 _

lemma truncPayoff_eq_newColorProdE_of_init {e : ℕ → ℝ} {T m n : ℕ}
    {u : UrnState} {y : ℕ → UrnState × ℕ}
    (hy0 : (y 0).1 = u) (hcolors : u.colors = n + 1) :
    truncPayoff e T m n [] y
      = if urnZeroTime y m ≤ (T : WithTop ℕ) then newColorProdE e m y else 0 := by
  unfold truncPayoff newColorProdE
  have hy0col : (y 0).1.colors = n + 1 := by rw [hy0]; exact hcolors
  by_cases h : urnZeroTime y m ≤ (T : WithTop ℕ)
  · rw [ite_eq_left h, ite_eq_left h]
    have hlist : trackedVec n [] y ((urnZeroTime y m).untopD 0)
        = (List.range ((y ((urnZeroTime y m).untopD 0)).1.colors - (y 0).1.colors)).map
            fun r => urnColorCount y ((urnZeroTime y m).untopD 0)
              ((y 0).1.colors + r) := by
      refine List.ext_getElem ?_ ?_
      · rw [trackedVec_length, hy0col, List.length_map, List.length_range]
      · intro r hr1 hr2
        rw [trackedVec_getElem n [] y ((urnZeroTime y m).untopD 0) r hr1]
        have hr2' : r < (y ((urnZeroTime y m).untopD 0)).1.colors - (y 0).1.colors := by
          simpa using hr2
        simp only [List.getElem_map, List.getElem_range, List.getD_nil, zero_add]
        congr 1
        rw [hy0col]
    rw [hlist, List.map_map]
    simp only [Function.comp_def]
  · rw [ite_eq_right h, ite_eq_right h]

lemma truncPayoff_nonneg {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k) (T m n : ℕ)
    (v : List ℕ) (y : ℕ → UrnState × ℕ) : 0 ≤ truncPayoff e T m n v y := by
  unfold truncPayoff
  split_ifs with h
  · refine List.prod_nonneg fun a ha => ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    exact he0 k
  · rfl

lemma truncPayoff_monotone_T {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k) {m n : ℕ}
    {v : List ℕ} {y : ℕ → UrnState × ℕ} : Monotone fun T => truncPayoff e T m n v y := by
  intro T U hTU
  change truncPayoff e T m n v y ≤ truncPayoff e U m n v y
  unfold truncPayoff
  by_cases hT : urnZeroTime y m ≤ (T : WithTop ℕ)
  · have hU : urnZeroTime y m ≤ (U : WithTop ℕ) :=
      le_trans hT (WithTop.coe_le_coe.mpr hTU)
    rw [ite_eq_left hT, ite_eq_left hU]
  · rw [ite_eq_right hT]
    by_cases hU : urnZeroTime y m ≤ (U : WithTop ℕ)
    · rw [ite_eq_left hU]
      refine List.prod_nonneg fun a ha => ?_
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
      exact he0 k
    · rw [ite_eq_right hU]


lemma extE_eq_ofReal_prodE (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (d : ℕ) (L : List ℕ) :
    extE ρ hρ ν d L = ENNReal.ofReal ((L.map fun k => extReal ρ hρ ν d k).prod) := by
  induction L with
  | nil => simp [extE_empty]
  | cons a rest ih =>
      rw [extE_factor, List.map_cons, List.prod_cons]
      have hrest : ((List.map fun k => extE ρ hρ ν d [k]) rest).prod
          = extE ρ hρ ν d rest := (extE_factor ρ hρ ν d rest).symm
      have h1 : extE ρ hρ ν d [a] = ENNReal.ofReal (extReal ρ hρ ν d a) := by
        unfold extReal
        exact (ENNReal.ofReal_toReal (extE_ne_top ρ hρ ν d [a])).symm
      rw [hrest, ih, h1, ← ENNReal.ofReal_mul (extReal_nonneg ρ hρ ν d a)]
      rfl

lemma lintegral_newColorProd_fresh {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (d m : ℕ) :
    (∫⁻ y, ENNReal.ofReal
        (newColorProdE (fun k => extReal ρ hρ ν d k) m y)
        ∂(urnTrajectory ρ hρ ν))
      = ENNReal.ofReal (extReal ρ hρ ν (d + 1) m) := by
  have hae : ∀ᵐ y ∂(urnTrajectory ρ hρ ν),
      ENNReal.ofReal (newColorProdE (fun k => extReal ρ hρ ν d k) m y)
        = ENNReal.ofReal
            (((offspringList y m).map fun k => extReal ρ hρ ν d k).prod) := by
    filter_upwards [urnTrajectory_ae_zero ρ hρ ν] with y hy
    congr 1
    rw [← newColorProd_eq_newColorProdE ρ hρ ν d m y]
    exact newColorProd_eq_offspringList_of_init hρ ν d m hy
  rw [lintegral_congr_ae hae]
  rw [← tsum_offspringPMF_mul ρ hρ ν m
    (fun L : List ℕ => ENNReal.ofReal
      ((L.map fun k => extReal ρ hρ ν d k).prod))]
  have hsum_eq : (∑' L : List ℕ, offspringPMF ρ hρ ν m L *
        ENNReal.ofReal ((L.map fun k => extReal ρ hρ ν d k).prod))
      = ∑' L : List ℕ, offspringPMF ρ hρ ν m L * extE ρ hρ ν d L := by
    refine tsum_congr fun L => ?_
    rw [← extE_eq_ofReal_prodE ρ hρ ν d L]
  rw [hsum_eq]
  have h_ext : (∑' L : List ℕ, offspringPMF ρ hρ ν m L * extE ρ hρ ν d L)
      = extE ρ hρ ν (d + 1) [m] := by
    rw [extE_succ, bpStepPMF_singleton]
  rw [h_ext]
  unfold extReal
  exact (ENNReal.ofReal_toReal (extE_ne_top ρ hρ ν (d + 1) [m])).symm

lemma lintegral_newColorProd_eq_iSup_Hold {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {m n : ℕ} {u : UrnState} {d : ℕ} (hcolors : u.colors = n + 1) :
    (∫⁻ y, ENNReal.ofReal (newColorProdE e m y)
        ∂(urnTrajectoryFrom ρ hρ ν (u, d)))
      = ⨆ T : ℕ, ENNReal.ofReal (Hold ρ ν e T m n []) := by
  let F : ℕ → (ℕ → UrnState × ℕ) → ℝ≥0∞ := fun T y =>
    ENNReal.ofReal (truncPayoff e T m n [] y)
  have hmeas : ∀ T, Measurable (F T) := fun T =>
    measurable_ofReal_truncPayoff e T m n []
  have hmono : Monotone F := fun T U hTU y =>
    ENNReal.ofReal_le_ofReal (truncPayoff_monotone_T he0 hTU)
  have hlim : ∀ᵐ y ∂(urnTrajectoryFrom ρ hρ ν (u, d)),
      (⨆ T : ℕ, F T y) = ENNReal.ofReal (newColorProdE e m y) := by
    filter_upwards [urnTrajectoryFrom_ae_zero ρ hρ ν (u, d),
      urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν m u d] with y hy0 hfin
    have hy0col : (y 0).1 = u := by rw [hy0]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun T => ?_
      have heq := truncPayoff_eq_newColorProdE_of_init
        (e := e) (T := T) (m := m) (n := n) (u := u) hy0col hcolors
      show ENNReal.ofReal (truncPayoff e T m n [] y) ≤ _
      rw [heq]
      by_cases hT : urnZeroTime y m ≤ (T : WithTop ℕ)
      · rw [ite_eq_left hT]
      · rw [ite_eq_right hT]
        exact ENNReal.ofReal_le_ofReal (newColorProdE_nonneg he0 m y)
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hτ : urnZeroTime y m = (t : WithTop ℕ) := ht.symm
      have heq := truncPayoff_eq_newColorProdE_of_init
        (e := e) (T := t) (m := m) (n := n) (u := u) hy0col hcolors
      have hFt : F t y = ENNReal.ofReal (newColorProdE e m y) := by
        dsimp only [F]
        rw [heq, ite_eq_left (by rw [hτ])]
      rw [← hFt]
      exact le_iSup (fun T => F T y) t
  calc (∫⁻ y, ENNReal.ofReal (newColorProdE e m y)
        ∂(urnTrajectoryFrom ρ hρ ν (u, d)))
      = ∫⁻ y, (⨆ T : ℕ, F T y) ∂(urnTrajectoryFrom ρ hρ ν (u, d)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with y hy
        exact hy.symm
    _ = ⨆ T : ℕ, ∫⁻ y, F T y ∂(urnTrajectoryFrom ρ hρ ν (u, d)) :=
        lintegral_iSup hmeas hmono
    _ = ⨆ T : ℕ, ENNReal.ofReal (Hold ρ ν e T m n []) := by
        refine iSup_congr fun T => ?_
        exact lintegral_truncPayoff_eq_Hold hρ he0 he1 T m n [] u d hcolors


lemma ae_ofReal_newColorProdE_eq_iSup_truncPayoff {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {m n : ℕ} {u : UrnState} {d : ℕ} (hcolors : u.colors = n + 1) :
    ∀ᵐ y ∂(urnTrajectoryFrom ρ hρ ν (u, d)),
      (⨆ T : ℕ, ENNReal.ofReal (truncPayoff e T m n [] y))
        = ENNReal.ofReal (newColorProdE e m y) := by
  filter_upwards [urnTrajectoryFrom_ae_zero ρ hρ ν (u, d),
    urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν m u d] with y hy0 hfin
  have hy0col : (y 0).1 = u := by rw [hy0]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun T => ?_
    have heq := truncPayoff_eq_newColorProdE_of_init
      (e := e) (T := T) (m := m) (n := n) (u := u) hy0col hcolors
    show ENNReal.ofReal (truncPayoff e T m n [] y) ≤ _
    rw [heq]
    by_cases hT : urnZeroTime y m ≤ (T : WithTop ℕ)
    · rw [ite_eq_left hT]
    · rw [ite_eq_right hT]
      exact ENNReal.ofReal_le_ofReal (newColorProdE_nonneg he0 m y)
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hτ : urnZeroTime y m = (t : WithTop ℕ) := ht.symm
    have heq := truncPayoff_eq_newColorProdE_of_init
      (e := e) (T := t) (m := m) (n := n) (u := u) hy0col hcolors
    have hFt : ENNReal.ofReal (truncPayoff e t m n [] y)
        = ENNReal.ofReal (newColorProdE e m y) := by
      rw [heq, ite_eq_left (by rw [hτ])]
    rw [← hFt]
    exact le_iSup (fun T => ENNReal.ofReal (truncPayoff e T m n [] y)) t

lemma extReal_antitone {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (d : ℕ) :
    Antitone fun k : ℕ => extReal ρ hρ ν d k := by
  intro i j hij
  have hs := survReal_mono_type hρ hν_summ hρν d i j hij
  have hsi := survReal_eq_one_sub_extReal ρ hρ ν d i
  have hsj := survReal_eq_one_sub_extReal ρ hρ ν d j
  linarith

lemma Hinf_extReal_fresh {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (d m : ℕ) :
    Hinf ρ ν (fun k : ℕ => extReal ρ hρ ν d k) m []
      = extReal ρ hρ ν (d + 1) m := by
  set e : ℕ → ℝ := fun k => extReal ρ hρ ν d k with hedef
  have he0 : ∀ k, 0 ≤ e k := fun k => extReal_nonneg ρ hρ ν d k
  have he1 : ∀ k, e k ≤ 1 := fun k => extReal_le_one ρ hρ ν d k
  have heanti : Antitone e := extReal_antitone hρ hν_summ hρν d
  have hcol : (initialUrn : UrnState).colors = 0 + 1 := rfl
  have h1 := lintegral_newColorProd_eq_iSup_Hold hρ (e := e) he0 he1 hν_summ hρν
    (m := m) (n := 0) (u := initialUrn) (d := 0) hcol
  have hfresh : (∫⁻ y, ENNReal.ofReal (newColorProdE e m y)
        ∂(urnTrajectoryFrom ρ hρ ν (initialUrn, 0)))
      = ENNReal.ofReal (extReal ρ hρ ν (d + 1) m) := by
    have h := lintegral_newColorProd_fresh hρ ν d m
    simpa [hedef, urnTrajectory] using h
  have hleft : (⨆ T : ℕ, ENNReal.ofReal (Hold ρ ν e T m 0 []))
      = ENNReal.ofReal (extReal ρ hρ ν (d + 1) m) := by
    rw [← h1, hfresh]
  have hsup_eq : (⨆ T : ℕ, ENNReal.ofReal (Hfun ρ ν e T m []))
      = ENNReal.ofReal (extReal ρ hρ ν (d + 1) m) := by
    rw [← hleft]
    refine iSup_congr fun T => ?_
    rw [(Aold_nzero_eq_Afun ρ ν e T m []).2]
  have htoL : ((⨆ T : ℕ, ENNReal.ofReal (Hfun ρ ν e T m [])).toReal)
      = Hinf ρ ν e m [] := by
    rw [ENNReal.toReal_iSup (fun T => ENNReal.ofReal_ne_top)]
    have hfun : (fun T : ℕ => (ENNReal.ofReal (Hfun ρ ν e T m [])).toReal)
        = fun T => Hfun ρ ν e T m [] := by
      funext T
      exact ENNReal.toReal_ofReal (Afun_Hfun_bounds hρ he0 he1 T m []).2.1
    rw [hfun]
    rfl
  have htoR : (ENNReal.ofReal (extReal ρ hρ ν (d + 1) m)).toReal
      = extReal ρ hρ ν (d + 1) m :=
    ENNReal.toReal_ofReal (extReal_nonneg ρ hρ ν (d + 1) m)
  have h := congrArg ENNReal.toReal hsup_eq
  rw [htoL, htoR] at h
  exact h

lemma lintegral_newColorProdE_le_Hinf {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1)
    (heanti : Antitone e)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {m n : ℕ} {u : UrnState} {d : ℕ} (hcolors : u.colors = n + 1) :
    (∫⁻ y, ENNReal.ofReal (newColorProdE e m y)
        ∂(urnTrajectoryFrom ρ hρ ν (u, d)))
      ≤ ENNReal.ofReal (Hinf ρ ν e m []) := by
  rw [lintegral_newColorProd_eq_iSup_Hold hρ he0 he1 hν_summ hρν hcolors]
  refine iSup_le fun T => ?_
  exact ENNReal.ofReal_le_ofReal ((Hold_Aold_le hρ he0 he1 heanti T).1 m n [])

lemma lintegral_newColorSurv_ge {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (d m : ℕ) (u : UrnState) (δ n : ℕ) (hcolors : u.colors = n + 1) :
    ENNReal.ofReal (survReal ρ hρ ν (d + 1) m)
      ≤ ∫⁻ y, ENNReal.ofReal (newColorSurv ρ hρ ν d m y)
          ∂(urnTrajectoryFrom ρ hρ ν (u, δ)) := by
  set e : ℕ → ℝ := fun k => extReal ρ hρ ν d k with hedef
  have he0 : ∀ k, 0 ≤ e k := fun k => extReal_nonneg ρ hρ ν d k
  have he1 : ∀ k, e k ≤ 1 := fun k => extReal_le_one ρ hρ ν d k
  have heanti : Antitone e := extReal_antitone hρ hν_summ hρν d
  have hprod_le : (∫⁻ y, ENNReal.ofReal (newColorProdE e m y)
        ∂(urnTrajectoryFrom ρ hρ ν (u, δ)))
      ≤ ENNReal.ofReal (extReal ρ hρ ν (d + 1) m) := by
    refine (lintegral_newColorProdE_le_Hinf hρ he0 he1 heanti hν_summ hρν hcolors).trans ?_
    rw [Hinf_extReal_fresh hρ hν_summ hρν d m]
  have hprob : IsProbabilityMeasure (urnTrajectoryFrom ρ hρ ν (u, δ)) := by
    unfold urnTrajectoryFrom
    infer_instance
  have hae : ∀ᵐ y ∂(urnTrajectoryFrom ρ hρ ν (u, δ)),
      ENNReal.ofReal (newColorProdE e m y)
        = ENNReal.ofReal (newColorProd ρ hρ ν d m y) := by
    filter_upwards with y
    rw [newColorProd_eq_newColorProdE ρ hρ ν d m y]
  have hmeas_sup : Measurable fun y : ℕ → UrnState × ℕ =>
      (⨆ T : ℕ, ENNReal.ofReal (truncPayoff e T m n [] y)) :=
    Measurable.iSup fun T => measurable_ofReal_truncPayoff e T m n []
  have hAEM_prod : AEMeasurable (fun y : ℕ → UrnState × ℕ =>
      ENNReal.ofReal (newColorProdE e m y)) (urnTrajectoryFrom ρ hρ ν (u, δ)) :=
    hmeas_sup.aemeasurable.congr
      (ae_ofReal_newColorProdE_eq_iSup_truncPayoff hρ he0 hν_summ hρν hcolors)
  have hAEM_prodOld : AEMeasurable (fun y : ℕ → UrnState × ℕ =>
      ENNReal.ofReal (newColorProd ρ hρ ν d m y)) (urnTrajectoryFrom ρ hρ ν (u, δ)) :=
    hAEM_prod.congr hae
  have hcomp : ∀ y : ℕ → UrnState × ℕ,
      ENNReal.ofReal (newColorSurv ρ hρ ν d m y)
        = (1 : ℝ≥0∞) - ENNReal.ofReal (newColorProd ρ hρ ν d m y) := by
    intro y
    unfold newColorSurv
    rw [ENNReal.ofReal_sub 1 (newColorProd_bounds ρ hρ ν d m y).1,
      ENNReal.ofReal_one]
  have hle_one : ∀ y : ℕ → UrnState × ℕ,
      ENNReal.ofReal (newColorProd ρ hρ ν d m y) ≤ 1 := fun y =>
    ENNReal.ofReal_le_one.mpr (newColorProd_bounds ρ hρ ν d m y).2
  have hfin_int : (∫⁻ y, ENNReal.ofReal (newColorProd ρ hρ ν d m y)
      ∂(urnTrajectoryFrom ρ hρ ν (u, δ))) ≠ ⊤ := by
    have hle : (∫⁻ y, ENNReal.ofReal (newColorProd ρ hρ ν d m y)
        ∂(urnTrajectoryFrom ρ hρ ν (u, δ)))
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(urnTrajectoryFrom ρ hρ ν (u, δ)) :=
      lintegral_mono_ae (Filter.Eventually.of_forall hle_one)
    rw [lintegral_one, measure_univ] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hint_eq : (∫⁻ y, ENNReal.ofReal (newColorSurv ρ hρ ν d m y)
      ∂(urnTrajectoryFrom ρ hρ ν (u, δ)))
      = 1 - ∫⁻ y, ENNReal.ofReal (newColorProd ρ hρ ν d m y)
          ∂(urnTrajectoryFrom ρ hρ ν (u, δ)) := by
    calc (∫⁻ y, ENNReal.ofReal (newColorSurv ρ hρ ν d m y)
          ∂(urnTrajectoryFrom ρ hρ ν (u, δ)))
        = ∫⁻ y, ((1 : ℝ≥0∞) - ENNReal.ofReal (newColorProd ρ hρ ν d m y))
            ∂(urnTrajectoryFrom ρ hρ ν (u, δ)) := by
          refine lintegral_congr_ae (Filter.Eventually.of_forall fun y => hcomp y)
      _ = (∫⁻ _, (1 : ℝ≥0∞) ∂(urnTrajectoryFrom ρ hρ ν (u, δ))) -
            ∫⁻ y, ENNReal.ofReal (newColorProd ρ hρ ν d m y)
              ∂(urnTrajectoryFrom ρ hρ ν (u, δ)) :=
          lintegral_sub' hAEM_prodOld hfin_int
            (Filter.Eventually.of_forall hle_one)
      _ = 1 - ∫⁻ y, ENNReal.ofReal (newColorProd ρ hρ ν d m y)
              ∂(urnTrajectoryFrom ρ hρ ν (u, δ)) := by
          rw [lintegral_one, measure_univ]
  rw [hint_eq]
  have hprodOld_le : (∫⁻ y, ENNReal.ofReal (newColorProd ρ hρ ν d m y)
      ∂(urnTrajectoryFrom ρ hρ ν (u, δ)))
      ≤ ENNReal.ofReal (extReal ρ hρ ν (d + 1) m) := by
    have hcongr : (∫⁻ y, ENNReal.ofReal (newColorProd ρ hρ ν d m y)
        ∂(urnTrajectoryFrom ρ hρ ν (u, δ)))
        = ∫⁻ y, ENNReal.ofReal (newColorProdE e m y)
          ∂(urnTrajectoryFrom ρ hρ ν (u, δ)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with y hy
      exact hy.symm
    rw [hcongr]
    exact hprod_le
  have hsurv_ofReal : ENNReal.ofReal (survReal ρ hρ ν (d + 1) m)
      = 1 - ENNReal.ofReal (extReal ρ hρ ν (d + 1) m) := by
    rw [survReal_eq_one_sub_extReal ρ hρ ν (d + 1) m]
    rw [ENNReal.ofReal_sub 1 (extReal_nonneg ρ hρ ν (d + 1) m),
      ENNReal.ofReal_one]
  rw [hsurv_ofReal]
  exact tsub_le_tsub_left hprodOld_le 1

lemma measurable_ofReal_truncPayoff_var (e : ℕ → ℝ) (T m : ℕ) :
    Measurable fun y : ℕ → UrnState × ℕ =>
      ENNReal.ofReal
        (truncPayoff e T m ((y 0).1.colors - 1) [] y) := by
  let g : (Π _ : Finset.Iic T, UrnState × ℕ) → ℝ≥0∞ := fun f =>
    ENNReal.ofReal (truncPayoff e T m
      (((extendPrefix f) 0).1.colors - 1) [] (extendPrefix f))
  have hg : Measurable g := Measurable.of_discrete
  have hcomp : (fun y : ℕ → UrnState × ℕ =>
      ENNReal.ofReal (truncPayoff e T m ((y 0).1.colors - 1) [] y))
      = g ∘ Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) T := by
    funext y
    dsimp only [g, Function.comp_apply]
    let y' : ℕ → UrnState × ℕ :=
      extendPrefix (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) T y)
    have hagree : ∀ k ≤ T, y k = y' k := fun k hk =>
      (extendPrefix_frestrictLe_agree T y hk).symm
    have hn : (y' 0).1.colors - 1 = (y 0).1.colors - 1 := by
      have h0 := hagree 0 (Nat.zero_le T)
      rw [← h0]
    congr 1
    rw [hn]
    exact truncPayoff_eq_of_agree (e := e) (T := T) (m := m)
      (n := (y 0).1.colors - 1) (v := []) hagree
  rw [hcomp]
  exact hg.comp (Preorder.measurable_frestrictLe T)

lemma ofReal_newColorProdE_eq_ite {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k) (m : ℕ) :
    ∀ y : ℕ → UrnState × ℕ,
      ENNReal.ofReal (newColorProdE e m y)
        = if urnZeroTime y m = ⊤ then 1
          else ⨆ T : ℕ, ENNReal.ofReal
            (truncPayoff e T m ((y 0).1.colors - 1) [] y) := by
  intro y
  by_cases htop : urnZeroTime y m = ⊤
  · rw [ite_eq_left htop]
    unfold newColorProdE
    rw [htop]
    have hτ : (WithTop.untopD 0 (⊤ : WithTop ℕ)) = 0 := rfl
    simp [hτ]
  · rw [ite_eq_right htop]
    set u : UrnState := (y 0).1 with hudef
    set n : ℕ := u.colors - 1 with hndef
    have hcolors : u.colors = n + 1 := by
      have := u.one_le
      omega
    have hy0 : (y 0).1 = u := rfl
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htop
    have hτ : urnZeroTime y m = (t : WithTop ℕ) := ht.symm
    have hn : (y 0).1.colors - 1 = n := rfl
    refine le_antisymm ?_ ?_
    · have heq := truncPayoff_eq_newColorProdE_of_init
        (e := e) (T := t) (m := m) (n := n) (u := u) hy0 hcolors
      have hFt : ENNReal.ofReal (truncPayoff e t m n [] y)
          = ENNReal.ofReal (newColorProdE e m y) := by
        rw [heq, ite_eq_left (by rw [hτ])]
      rw [← hFt]
      exact le_iSup (fun T => ENNReal.ofReal
        (truncPayoff e T m ((y 0).1.colors - 1) [] y)) t
    · refine iSup_le fun T => ?_
      have heq := truncPayoff_eq_newColorProdE_of_init
        (e := e) (T := T) (m := m) (n := n) (u := u) hy0 hcolors
      show ENNReal.ofReal (truncPayoff e T m n [] y) ≤ _
      rw [heq]
      by_cases hT : urnZeroTime y m ≤ (T : WithTop ℕ)
      · rw [ite_eq_left hT]
      · rw [ite_eq_right hT]
        exact ENNReal.ofReal_le_ofReal (newColorProdE_nonneg he0 m y)

lemma measurable_ofReal_newColorProdE {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k) (m : ℕ) :
    Measurable fun y : ℕ → UrnState × ℕ =>
      ENNReal.ofReal (newColorProdE e m y) := by
  have hsup : Measurable fun y : ℕ → UrnState × ℕ =>
      (⨆ T : ℕ, ENNReal.ofReal
        (truncPayoff e T m ((y 0).1.colors - 1) [] y)) :=
    Measurable.iSup fun T => measurable_ofReal_truncPayoff_var e T m
  have hG : Measurable fun y : ℕ → UrnState × ℕ =>
      if urnZeroTime y m = ⊤ then (1 : ℝ≥0∞)
      else ⨆ T : ℕ, ENNReal.ofReal
        (truncPayoff e T m ((y 0).1.colors - 1) [] y) :=
    Measurable.ite (measurableSet_urnZeroTime_eq_top m) measurable_const hsup
  have heq : (fun y : ℕ → UrnState × ℕ => ENNReal.ofReal (newColorProdE e m y))
      = fun y : ℕ → UrnState × ℕ =>
          if urnZeroTime y m = ⊤ then (1 : ℝ≥0∞)
          else ⨆ T : ℕ, ENNReal.ofReal
            (truncPayoff e T m ((y 0).1.colors - 1) [] y) := by
    funext y
    exact ofReal_newColorProdE_eq_ite he0 m y
  rw [heq]
  exact hG

lemma measurable_ofReal_newColorSurv (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (d m : ℕ) :
    Measurable fun y : ℕ → UrnState × ℕ =>
      ENNReal.ofReal (newColorSurv ρ hρ ν d m y) := by
  set e : ℕ → ℝ := fun k => extReal ρ hρ ν d k with hedef
  have he0 : ∀ k, 0 ≤ e k := fun k => extReal_nonneg ρ hρ ν d k
  have hprod_meas : Measurable fun y : ℕ → UrnState × ℕ =>
      ENNReal.ofReal (newColorProd ρ hρ ν d m y) := by
    have heq : (fun y : ℕ → UrnState × ℕ =>
        ENNReal.ofReal (newColorProd ρ hρ ν d m y))
        = fun y : ℕ → UrnState × ℕ =>
          ENNReal.ofReal (newColorProdE e m y) := by
      funext y
      rw [newColorProd_eq_newColorProdE ρ hρ ν d m y]
    rw [heq]
    exact measurable_ofReal_newColorProdE he0 m
  have hcomp : (fun y : ℕ → UrnState × ℕ =>
      ENNReal.ofReal (newColorSurv ρ hρ ν d m y))
      = fun y : ℕ → UrnState × ℕ =>
          (1 : ℝ≥0∞) - ENNReal.ofReal (newColorProd ρ hρ ν d m y) := by
    funext y
    unfold newColorSurv
    rw [ENNReal.ofReal_sub 1 (newColorProd_bounds ρ hρ ν d m y).1,
      ENNReal.ofReal_one]
  rw [hcomp]
  exact measurable_const.sub hprod_meas

lemma urnTrajectoryFrom_eq_trajFrom' {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (s₀ : UrnState × ℕ) :
    urnTrajectoryFrom ρ hρ ν s₀ =
      trajFrom (fun p : UrnState × ℕ => urnStepPMF ρ hρ ν p.1) s₀ := by
  simp only [urnTrajectoryFrom, trajFrom]
  congr 1

lemma urnTrajectory_eq_trajFrom' {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) :
    urnTrajectory ρ hρ ν =
      trajFrom (fun p : UrnState × ℕ => urnStepPMF ρ hρ ν p.1) (initialUrn, 0) := by
  unfold urnTrajectory
  exact urnTrajectoryFrom_eq_trajFrom' hρ ν (initialUrn, 0)

lemma offspringList_eq_of_agree_zeroTime {x y : ℕ → UrnState × ℕ} {m t : ℕ}
    (h : ∀ k ≤ t, x k = y k) (hx : urnZeroTime x m = (t : WithTop ℕ)) :
    offspringList x m = offspringList y m := by
  have hty : urnZeroTime y m = (t : WithTop ℕ) := by
    have hle : urnZeroTime x m ≤ (t : WithTop ℕ) := le_of_eq hx
    exact (urnZeroTime_eq_of_agree_of_le (T := t) h hle).symm.trans hx
  refine List.ext_getElem ?_ ?_
  · unfold offspringList
    simp only [List.length_map, List.length_range]
    unfold urnColorsAtZeroTime
    rw [hx, hty]
    have hun : (WithTop.untopD 0 ((t : ℕ) : WithTop ℕ)) = t :=
      WithTop.untopD_coe 0 t
    rw [hun, h t le_rfl]
  · intro r hr1 hr2
    have hr1' : r < urnColorsAtZeroTime x m := by
      simpa [offspringList] using hr1
    have hr2' : r < urnColorsAtZeroTime y m := by
      simpa [offspringList] using hr2
    have hAx : (offspringList x m)[r]
        = urnColorCount x ((urnZeroTime x m).untopD 0) (r + 1) := by
      simp only [offspringList, urnDrawCountAtZeroTime, List.getElem_map, List.getElem_range]
    have hAy : (offspringList y m)[r]
        = urnColorCount y ((urnZeroTime y m).untopD 0) (r + 1) := by
      simp only [offspringList, urnDrawCountAtZeroTime, List.getElem_map, List.getElem_range]
    rw [hAx, hAy, hx, hty]
    have hun : (WithTop.untopD 0 ((t : ℕ) : WithTop ℕ)) = t :=
      WithTop.untopD_coe 0 t
    rw [hun]
    exact urnColorCount_eq_of_agree h (le_refl t)

lemma lintegral_weighted_stopping_urn {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (m : ℕ)
    {h : (ℕ → UrnState × ℕ) → ℝ≥0∞}
    (hprefix : ∀ t (x y : ℕ → UrnState × ℕ), (∀ k ≤ t, x k = y k) →
      urnZeroTime x m = (t : WithTop ℕ) → h x = h y)
    {g : (ℕ → UrnState × ℕ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, (if urnZeroTime x m ≠ ⊤ then
        h x * g (mcDrop ((urnZeroTime x m).untopD 0) x) else 0)
        ∂(urnTrajectory ρ hρ ν))
      = ∫⁻ x, (if urnZeroTime x m ≠ ⊤ then
          h x * ∫⁻ y, g y ∂(urnTrajectoryFrom ρ hρ ν (x ((urnZeroTime x m).untopD 0)))
          else 0) ∂(urnTrajectory ρ hρ ν) := by
  let step : UrnState × ℕ → PMF (UrnState × ℕ) := fun p => urnStepPMF ρ hρ ν p.1
  let s₀ : UrnState × ℕ := (initialUrn, 0)
  let aat : ∀ t, (Π _ : Finset.Iic t, UrnState × ℕ) → ℝ≥0∞ := fun t f =>
    if urnZeroTime (extendPrefix f) m = (t : WithTop ℕ) then
      h (extendPrefix f) else 0
  have hmeas_aat : ∀ t, Measurable (aat t) := fun t => Measurable.of_discrete
  have hagree : ∀ (t : ℕ) (x : ℕ → UrnState × ℕ), ∀ k ≤ t,
      extendPrefix (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x) k = x k :=
    fun t x k hk => extendPrefix_frestrictLe_agree t x hk
  have haat_eval : ∀ (t : ℕ) (x : ℕ → UrnState × ℕ),
      aat t (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x)
        = if urnZeroTime x m = (t : WithTop ℕ) then h x else 0 := by
    intro t x
    dsimp only [aat]
    have hag := hagree t x
    by_cases hxt : urnZeroTime x m = (t : WithTop ℕ)
    · have hle : urnZeroTime x m ≤ (t : WithTop ℕ) := le_of_eq hxt
      have hτeq := urnZeroTime_eq_of_agree_of_le (x := x)
        (y := extendPrefix (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x))
        (fun k hk => (hag k hk).symm) hle
      have hext : urnZeroTime
          (extendPrefix (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x)) m
          = (t : WithTop ℕ) := by
        rw [← hτeq]
        exact hxt
      rw [ite_eq_left hxt, ite_eq_left hext]
      exact (hprefix t x
        (extendPrefix (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x))
        (fun k hk => (hag k hk).symm) hxt).symm
    · have hext : ¬ urnZeroTime
          (extendPrefix (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x)) m
          = (t : WithTop ℕ) := by
        intro he
        have hle := le_of_eq he
        have hτeq := urnZeroTime_eq_of_agree_of_le (x := extendPrefix
          (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x))
          (y := x) hag hle
        exact hxt (hτeq.symm.trans he)
      rw [ite_eq_right hxt, ite_eq_right hext]
  have hsum_eval : ∀ (q : ℕ → (ℕ → UrnState × ℕ) → ℝ≥0∞)
      (x : ℕ → UrnState × ℕ),
      (∑' t : ℕ,
          aat t (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x) * q t x)
        = if urnZeroTime x m ≠ ⊤ then
            h x * q ((urnZeroTime x m).untopD 0) x else 0 := by
    intro q x
    by_cases htop : urnZeroTime x m = ⊤
    · have hcond : ¬ urnZeroTime x m ≠ ⊤ := by simp [htop]
      rw [ite_eq_right hcond]
      have hzero : ∀ t : ℕ,
          aat t (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x) * q t x = 0 := by
        intro t
        rw [haat_eval t x]
        have hne : urnZeroTime x m ≠ (t : WithTop ℕ) := by simp [htop]
        rw [ite_eq_right hne, zero_mul]
      have : (fun t : ℕ =>
          aat t (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x) * q t x)
          = fun _ : ℕ => 0 := funext hzero
      rw [this]
      simp
    · obtain ⟨t0, ht0⟩ := WithTop.ne_top_iff_exists.mp htop
      have hτ : urnZeroTime x m = (t0 : WithTop ℕ) := ht0.symm
      have hun : (WithTop.untopD 0 ((t0 : ℕ) : WithTop ℕ)) = t0 :=
        WithTop.untopD_coe 0 t0
      rw [ite_eq_left htop, hτ, hun]
      rw [tsum_eq_single t0]
      · rw [haat_eval t0 x, ite_eq_left hτ]
      · intro t htne
        rw [haat_eval t x]
        have hne : urnZeroTime x m ≠ (t : WithTop ℕ) := by
          rw [hτ]
          intro h
          exact htne (WithTop.coe_inj.mp h).symm
        rw [ite_eq_right hne, zero_mul]
  have htraj : urnTrajectory ρ hρ ν = trajFrom step s₀ := urnTrajectory_eq_trajFrom' hρ ν
  rw [htraj]
  have hmeas_term : ∀ t : ℕ, Measurable fun x : ℕ → UrnState × ℕ =>
      aat t (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x) *
        g (mcDrop t x) := by
    intro t
    have h1 : Measurable fun x : ℕ → UrnState × ℕ =>
        aat t (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x) :=
      (hmeas_aat t).comp (Preorder.measurable_frestrictLe t)
    exact h1.mul (hg.comp (measurable_mcDrop t))
  calc (∫⁻ x, (if urnZeroTime x m ≠ ⊤ then
          h x * g (mcDrop ((urnZeroTime x m).untopD 0) x) else 0)
          ∂(trajFrom step s₀))
      = ∫⁻ x, (∑' t : ℕ,
          aat t (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x) *
            g (mcDrop t x)) ∂(trajFrom step s₀) := by
        refine lintegral_congr fun x => ?_
        exact (hsum_eval (fun t x => g (mcDrop t x)) x).symm
    _ = ∑' t : ℕ, ∫⁻ x,
          aat t (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x) *
            g (mcDrop t x) ∂(trajFrom step s₀) :=
        lintegral_tsum (fun t => (hmeas_term t).aemeasurable)
    _ = ∑' t : ℕ, ∫⁻ x,
          aat t (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x) *
            (∫⁻ y, g y ∂(trajFrom step (x t))) ∂(trajFrom step s₀) := by
        refine tsum_congr fun t => ?_
        have hdet := lintegral_trajFrom_shift_det step t s₀
          (h := aat t) (hmeas_aat t) hg
        exact hdet
    _ = ∑' t : ℕ, ∫⁻ x,
          aat t (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x) *
            (∫⁻ y, g y ∂(urnTrajectoryFrom ρ hρ ν (x t))) ∂(trajFrom step s₀) := by
        refine tsum_congr fun t => ?_
        refine lintegral_congr fun x => ?_
        rw [urnTrajectoryFrom_eq_trajFrom' hρ ν (x t)]
    _ = ∫⁻ x, (∑' t : ℕ,
          aat t (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x) *
            (∫⁻ y, g y ∂(urnTrajectoryFrom ρ hρ ν (x t)))) ∂(trajFrom step s₀) := by
        rw [lintegral_tsum]
        intro t
        have h1 : Measurable fun x : ℕ → UrnState × ℕ =>
            aat t (Preorder.frestrictLe (π := fun _ : ℕ => UrnState × ℕ) t x) :=
          (hmeas_aat t).comp (Preorder.measurable_frestrictLe t)
        have h2 : Measurable fun x : ℕ → UrnState × ℕ =>
            ∫⁻ y, g y ∂(urnTrajectoryFrom ρ hρ ν (x t)) := by
          have hm : Measurable fun s : UrnState × ℕ =>
              ∫⁻ y, g y ∂(urnTrajectoryFrom ρ hρ ν s) :=
            fun _ _ => (Set.to_countable _).measurableSet
          exact hm.comp (measurable_pi_apply t)
        exact (h1.mul h2).aemeasurable
    _ = ∫⁻ x, (if urnZeroTime x m ≠ ⊤ then
          h x * ∫⁻ y, g y ∂(urnTrajectoryFrom ρ hρ ν (x ((urnZeroTime x m).untopD 0)))
          else 0) ∂(trajFrom step s₀) := by
        refine lintegral_congr fun x => ?_
        exact hsum_eval (fun t x =>
          ∫⁻ y, g y ∂(urnTrajectoryFrom ρ hρ ν (x t))) x
    _ = ∫⁻ x, (if urnZeroTime x m ≠ ⊤ then
          h x * ∫⁻ y, g y ∂(urnTrajectoryFrom ρ hρ ν (x ((urnZeroTime x m).untopD 0)))
          else 0) ∂(urnTrajectory ρ hρ ν) := by
        rw [htraj]

lemma summable_offspringPMF_mul_shortfall {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) (d i : ℕ) :
    Summable fun L : List ℕ =>
      (offspringPMF ρ hρ ν i L).toReal * survShortfallPoint ρ hρ ν d L := by
  have hP := summable_offspringPMF_list_sum_surv hρ hν_summ hν_pos hcrit d i
  refine Summable.of_nonneg_of_le
    (fun L => mul_nonneg ENNReal.toReal_nonneg (survShortfallPoint_nonneg ρ hρ ν d L))
    (fun L => ?_) hP
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [survShortfallPoint_eq]
  have h0 := survListReal_nonneg ρ hρ ν d L
  linarith

lemma ofReal_survShortfall_eq_lintegral {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) (d i : ℕ) :
    ENNReal.ofReal (survShortfall ρ hρ ν d i)
      = ∫⁻ x, ENNReal.ofReal
          (survShortfallPoint ρ hρ ν d (offspringList x i))
          ∂(urnTrajectory ρ hρ ν) := by
  have hsumm := summable_offspringPMF_mul_shortfall hρ hν_summ hν_pos hcrit d i
  unfold survShortfall
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun L => mul_nonneg ENNReal.toReal_nonneg (survShortfallPoint_nonneg ρ hρ ν d L)) hsumm]
  have hterm : ∀ L : List ℕ,
      ENNReal.ofReal ((offspringPMF ρ hρ ν i L).toReal * survShortfallPoint ρ hρ ν d L)
        = offspringPMF ρ hρ ν i L *
            ENNReal.ofReal (survShortfallPoint ρ hρ ν d L) := by
    intro L
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp_rw [hterm]
  rw [tsum_offspringPMF_mul ρ hρ ν i
    (fun L => ENNReal.ofReal (survShortfallPoint ρ hρ ν d L))]

lemma lintegral_survListReal_offspringList {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (d m : ℕ) :
    (∫⁻ x, ENNReal.ofReal
        (survListReal ρ hρ ν d (offspringList x m))
        ∂(urnTrajectory ρ hρ ν))
      = ENNReal.ofReal (survReal ρ hρ ν (d + 1) m) := by
  have hsumm := summable_offspringPMF_list_sum_survListReal ρ hρ ν d m
  rw [survReal_succ_eq_tsum_survListReal]
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun L => mul_nonneg ENNReal.toReal_nonneg (survListReal_nonneg ρ hρ ν d L)) hsumm]
  have hterm : ∀ L : List ℕ,
      ENNReal.ofReal ((offspringPMF ρ hρ ν m L).toReal * survListReal ρ hρ ν d L)
        = offspringPMF ρ hρ ν m L * ENNReal.ofReal (survListReal ρ hρ ν d L) := by
    intro L
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp_rw [hterm]
  rw [tsum_offspringPMF_mul ρ hρ ν m
    (fun L => ENNReal.ofReal (survListReal ρ hρ ν d L))]

lemma measurable_ofReal_survListReal_offspringList {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (d m : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ =>
      ENNReal.ofReal (survListReal ρ hρ ν d (offspringList x m)) := by
  have hL : Measurable fun L : List ℕ =>
      ENNReal.ofReal (survListReal ρ hρ ν d L) := Measurable.of_discrete
  exact hL.comp (measurable_offspringList m)

theorem survShortfall_2m_ge {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (d m : ℕ) (hm : 1 ≤ m) :
    (survReal ρ hρ ν (d + 1) m) ^ 2 ≤ survShortfall ρ hρ ν d (2 * m) := by
  set μ := urnTrajectory ρ hρ ν with hμ
  set a : (ℕ → UrnState × ℕ) → ℝ := fun x =>
    survListReal ρ hρ ν d (offspringList x m) with hadef
  set H : (ℕ → UrnState × ℕ) → ℝ≥0∞ := fun x => ENNReal.ofReal (a x) with hHdef
  set G : (ℕ → UrnState × ℕ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (newColorSurv ρ hρ ν d m y) with hGdef
  have hGmeas : Measurable G := measurable_ofReal_newColorSurv ρ hρ ν d m
  have hprefixH : ∀ t (x y : ℕ → UrnState × ℕ), (∀ k ≤ t, x k = y k) →
      urnZeroTime x m = (t : WithTop ℕ) → H x = H y := by
    intro t x y hagree hx
    have hlist := offspringList_eq_of_agree_zeroTime hagree hx
    simp only [H, a, hlist]
  have hHmeas : Measurable H := by
    exact measurable_ofReal_survListReal_offspringList hρ ν d m
  have hgood : ∀ᵐ x ∂μ, UrnGood x := urnTrajectory_ae_good hρ hν_summ hρν
  have hτne : ∀ᵐ x ∂μ, urnZeroTime x m ≠ ⊤ := by
    filter_upwards [hgood] with x hx
    exact hx.2.2 m hm
  have hSM := lintegral_weighted_stopping_urn hρ ν m
    (h := H) hprefixH (g := G) hGmeas
  have hcond_ge : ∀ x : ℕ → UrnState × ℕ, urnZeroTime x m ≠ ⊤ →
      ENNReal.ofReal (survReal ρ hρ ν (d + 1) m)
        ≤ ∫⁻ y, G y ∂(urnTrajectoryFrom ρ hρ ν
            (x ((urnZeroTime x m).untopD 0))) := by
    intro x _
    set s := x ((urnZeroTime x m).untopD 0)
    have hcol : s.1.colors = (s.1.colors - 1) + 1 := by
      have := s.1.one_le
      omega
    have h := lintegral_newColorSurv_ge hρ hν_summ hρν d m s.1 s.2
      (s.1.colors - 1) hcol
    simpa [G, s] using h
  have hcond_ge_int :
      ENNReal.ofReal (survReal ρ hρ ν (d + 1) m) * ∫⁻ x, H x ∂μ
        ≤ ∫⁻ x, (if urnZeroTime x m ≠ ⊤ then
            H x * ∫⁻ y, G y ∂(urnTrajectoryFrom ρ hρ ν
              (x ((urnZeroTime x m).untopD 0))) else 0) ∂μ := by
    rw [← lintegral_const_mul _ hHmeas]
    refine lintegral_mono_ae ?_
    filter_upwards [hτne] with x hx
    rw [ite_eq_left hx, mul_comm (ENNReal.ofReal (survReal ρ hρ ν (d + 1) m))]
    exact mul_le_mul' le_rfl (hcond_ge x hx)
  have hintH : (∫⁻ x, H x ∂μ) = ENNReal.ofReal (survReal ρ hρ ν (d + 1) m) :=
    lintegral_survListReal_offspringList hρ ν d m
  have hLHS_ge : (ENNReal.ofReal (survReal ρ hρ ν (d + 1) m)) ^ 2
      ≤ ∫⁻ x, (if urnZeroTime x m ≠ ⊤ then
          H x * G (mcDrop ((urnZeroTime x m).untopD 0) x) else 0) ∂μ := by
    calc (ENNReal.ofReal (survReal ρ hρ ν (d + 1) m)) ^ 2
        = ENNReal.ofReal (survReal ρ hρ ν (d + 1) m) *
            ∫⁻ x, H x ∂μ := by rw [hintH, sq]
      _ = ∫⁻ x, ENNReal.ofReal (survReal ρ hρ ν (d + 1) m) * H x ∂μ := by
            rw [lintegral_const_mul _ hHmeas]
      _ = ∫⁻ x, (if urnZeroTime x m ≠ ⊤ then
              H x * ENNReal.ofReal (survReal ρ hρ ν (d + 1) m) else 0) ∂μ := by
            refine lintegral_congr_ae ?_
            filter_upwards [hτne] with x hx
            rw [ite_eq_left hx, mul_comm]
      _ ≤ ∫⁻ x, (if urnZeroTime x m ≠ ⊤ then
              H x * ∫⁻ y, G y ∂(urnTrajectoryFrom ρ hρ ν
                (x ((urnZeroTime x m).untopD 0))) else 0) ∂μ := by
            refine lintegral_mono_ae (Filter.Eventually.of_forall fun x => ?_)
            by_cases hx : urnZeroTime x m ≠ ⊤
            · rw [ite_eq_left hx, ite_eq_left hx]
              exact mul_le_mul' le_rfl (hcond_ge x hx)
            · rw [ite_eq_right hx, ite_eq_right hx]
      _ = ∫⁻ x, (if urnZeroTime x m ≠ ⊤ then
              H x * G (mcDrop ((urnZeroTime x m).untopD 0) x) else 0) ∂μ := hSM.symm
  have hpoint_short : ∀ᵐ x ∂μ,
      (if urnZeroTime x m ≠ ⊤ then
          H x * G (mcDrop ((urnZeroTime x m).untopD 0) x) else 0)
        ≤ ENNReal.ofReal
            (survShortfallPoint ρ hρ ν d (offspringList x (2 * m))) := by
    filter_upwards [hgood] with x hx
    have hxne : urnZeroTime x m ≠ ⊤ := hx.2.2 m hm
    rw [ite_eq_left hxne]
    have hmono_s : ∀ i j : ℕ, i ≤ j →
        survReal ρ hρ ν d i ≤ survReal ρ hρ ν d j :=
      fun i j hij => survReal_mono_type hρ hν_summ hρν d i j hij
    have hreal := shortfallPoint_offspringList_2m_ge hρ ν d hmono_s hx hm
    have htail_eq :
        (fun n : ℕ => x ((urnZeroTime x m).untopD 0 + n))
          = mcDrop ((urnZeroTime x m).untopD 0) x := by
      funext n
      simp [mcDrop, Nat.add_comm]
    rw [htail_eq] at hreal
    have ha0 : 0 ≤ a x := by
      simp only [a]
      exact survListReal_nonneg ρ hρ ν d _
    have hb0 : 0 ≤ newColorSurv ρ hρ ν d m
        (mcDrop ((urnZeroTime x m).untopD 0) x) := newColorSurv_nonneg _ _ _ _ _ _
    calc H x * G (mcDrop ((urnZeroTime x m).untopD 0) x)
        = ENNReal.ofReal (a x * newColorSurv ρ hρ ν d m
              (mcDrop ((urnZeroTime x m).untopD 0) x)) := by
          simp only [H, G]
          rw [← ENNReal.ofReal_mul ha0]
      _ ≤ ENNReal.ofReal
            (survShortfallPoint ρ hρ ν d (offspringList x (2 * m))) :=
          ENNReal.ofReal_le_ofReal hreal
  have hshort_int :
      (∫⁻ x, ENNReal.ofReal
          (survShortfallPoint ρ hρ ν d (offspringList x (2 * m)))
          ∂μ) = ENNReal.ofReal (survShortfall ρ hρ ν d (2 * m)) :=
    (ofReal_survShortfall_eq_lintegral hρ hν_summ hν_pos hcrit d (2 * m)).symm
  have hEN : (ENNReal.ofReal (survReal ρ hρ ν (d + 1) m)) ^ 2
      ≤ ENNReal.ofReal (survShortfall ρ hρ ν d (2 * m)) := by
    calc _ ≤ ∫⁻ x, (if urnZeroTime x m ≠ ⊤ then
            H x * G (mcDrop ((urnZeroTime x m).untopD 0) x) else 0) ∂μ := hLHS_ge
      _ ≤ ∫⁻ x, ENNReal.ofReal
            (survShortfallPoint ρ hρ ν d (offspringList x (2 * m))) ∂μ :=
          lintegral_mono_ae hpoint_short
      _ = ENNReal.ofReal (survShortfall ρ hρ ν d (2 * m)) := hshort_int
  have hsq : ENNReal.ofReal ((survReal ρ hρ ν (d + 1) m) ^ 2)
      = (ENNReal.ofReal (survReal ρ hρ ν (d + 1) m)) ^ 2 := by
    rw [pow_two, ENNReal.ofReal_mul (survReal_nonneg ρ hρ ν (d + 1) m), pow_two]
  rw [← hsq] at hEN
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEN
  have hnn : 0 ≤ survReal ρ hρ ν (d + 1) m * survReal ρ hρ ν (d + 1) m :=
    mul_nonneg (survReal_nonneg ρ hρ ν (d + 1) m)
      (survReal_nonneg ρ hρ ν (d + 1) m)
  simpa [ENNReal.toReal_ofReal hnn,
    ENNReal.toReal_ofReal (survShortfall_nonneg ρ hρ ν d (2 * m)),
    pow_two] using hto

lemma piInf_pos {ρ : ℝ} (hρ1 : 1 < ρ) (k : ℕ) : 0 < piInf ρ k := by
  have hρpos : 0 < ρ := by linarith
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  unfold piInf
  exact mul_pos (by linarith) (pow_pos (inv_pos.mpr hρpos) k)

theorem piSurvReal_le_log_div_of_critical {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      piSurvReal ρ hρ ν N ≤ C * Real.log (N : ℝ) / (N : ℝ) := by
  have hρ1 : 1 < ρ := by rw [hcrit]; linarith
  exact piSurvReal_le_log_div hρ hρ1 hν_summ hν_pos hcrit hρν
    (fun d m hm => survShortfall_2m_ge hρ hν_summ hν_pos hcrit hρν d m hm)

theorem survReal_le_log_div {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      survReal ρ hρ ν N k ≤ C * Real.log (N : ℝ) / (N : ℝ) := by
  have hρ1 : 1 < ρ := by rw [hcrit]; linarith
  obtain ⟨C, hCpos, hC⟩ := piSurvReal_le_log_div_of_critical hρ hν_summ hν_pos hcrit hρν
  have hkpos : 0 < piInf ρ k := piInf_pos hρ1 k
  refine ⟨C / piInf ρ k, div_pos hCpos hkpos, fun N hN => ?_⟩
  have hq := hC N hN
  have hsumm := summable_piInf_mul_survReal hρ hρ1 ν N
  have hnonneg : ∀ i : ℕ, 0 ≤ piInf ρ i * survReal ρ hρ ν N i :=
    fun i => mul_nonneg (piInf_nonneg hρ1 i) (survReal_nonneg ρ hρ ν N i)
  have hsingle : piInf ρ k * survReal ρ hρ ν N k ≤ piSurvReal ρ hρ ν N := by
    rw [show piSurvReal ρ hρ ν N =
        ∑' i : ℕ, piInf ρ i * survReal ρ hρ ν N i from piSurvReal_eq_tsum hρ hρ1 ν N]
    simpa using hsumm.sum_le_tsum {k} (fun i _ => hnonneg i)
  have hmul : piInf ρ k * survReal ρ hρ ν N k ≤
      C * Real.log (N : ℝ) / (N : ℝ) := hsingle.trans hq
  calc survReal ρ hρ ν N k
      ≤ (C * Real.log (N : ℝ) / (N : ℝ)) / piInf ρ k := by
        rw [le_div_iff₀ hkpos]
        rwa [mul_comm] at hmul
    _ = (C / piInf ρ k) * Real.log (N : ℝ) / (N : ℝ) := by
        have hN0 : (N : ℝ) ≠ 0 := by positivity
        field_simp [hN0]


/-- Quantitative one-step geometric bound with an arbitrary target factor `c > 0`:
for `t ∈ (ρ/(1+m), √ρ)` the row generating function is eventually at most `c * t^i`. -/
private lemma critical_one_step_bound_factor {ρ m t c : ℝ} (hm : 0 < m)
    (hcrit : ρ = 1 + 2 * m) (ht1 : 1 < t) (ht2 : t ^ 2 < ρ)
    (hαt : ρ / (1 + m) < t) (hc : 0 < c) :
    ∃ K0 : ℕ, ∀ i : ℕ, K0 < i →
      m * (∑ ℓ ∈ Finset.Icc 1 i,
        (ρ / (1 + m)) ^ ℓ * (ρ / (1 + ρ - t)) ^ (i - ℓ + 1)) ≤ c * t ^ i := by
  have hρ : 0 < ρ := by rw [hcrit]; linarith
  have htρ : t < ρ := by nlinarith
  let α : ℝ := ρ / (1 + m)
  let β : ℝ := ρ / (1 + ρ - t)
  let M : ℝ := max α β
  have hα0 : 0 < α := div_pos hρ (by linarith)
  have hβden : 0 < 1 + ρ - t := by linarith
  have hβ0 : 0 < β := div_pos hρ hβden
  have hM0 : 0 < M := lt_of_lt_of_le hα0 (le_max_left _ _)
  have hβt : β < t := by
    rw [div_lt_iff₀ hβden]
    nlinarith [ht1, htρ, ht2]
  have hMt : M < t := max_lt hαt hβt
  have hq0 : 0 ≤ M / t := div_nonneg hM0.le (by linarith : (0 : ℝ) ≤ t)
  have hq1 : M / t < 1 := (div_lt_one (by linarith)).mpr hMt
  have hlim : Filter.Tendsto (fun i : ℕ => (i : ℝ) * (M / t) ^ i) Filter.atTop (nhds 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0 hq1
  have hε : 0 < c / (m * M) := by positivity
  rcases Metric.tendsto_atTop.1 hlim (c / (m * M)) hε with ⟨K0, hK0⟩
  refine ⟨K0, fun i hi => ?_⟩
  have hsmall := hK0 i (le_of_lt hi)
  have hsmall' : (i : ℝ) * (M / t) ^ i ≤ c / (m * M) := by
    have hnonneg : 0 ≤ (i : ℝ) * (M / t) ^ i :=
      mul_nonneg (Nat.cast_nonneg i) (pow_nonneg hq0 i)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hsmall
    linarith
  have hterm : ∀ ℓ ∈ Finset.Icc 1 i, α ^ ℓ * β ^ (i - ℓ + 1) ≤ M ^ (i + 1) := by
    intro ℓ hℓ
    have hℓi : ℓ ≤ i := (Finset.mem_Icc.mp hℓ).2
    have h1 : α ^ ℓ ≤ M ^ ℓ := pow_le_pow_left₀ hα0.le (le_max_left _ _) _
    have h2 : β ^ (i - ℓ + 1) ≤ M ^ (i - ℓ + 1) :=
      pow_le_pow_left₀ hβ0.le (le_max_right _ _) _
    calc α ^ ℓ * β ^ (i - ℓ + 1) ≤ M ^ ℓ * M ^ (i - ℓ + 1) :=
          mul_le_mul h1 h2 (pow_nonneg hβ0.le _) (pow_nonneg hM0.le _)
      _ = M ^ (ℓ + (i - ℓ + 1)) := (pow_add _ _ _).symm
      _ = M ^ (i + 1) := by congr 1; omega
  have hS : (∑ ℓ ∈ Finset.Icc 1 i, α ^ ℓ * β ^ (i - ℓ + 1)) ≤
      (i : ℝ) * M ^ (i + 1) := by
    calc (∑ ℓ ∈ Finset.Icc 1 i, α ^ ℓ * β ^ (i - ℓ + 1))
        ≤ ∑ _ℓ ∈ Finset.Icc 1 i, M ^ (i + 1) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 i).card : ℝ) * M ^ (i + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (i : ℝ) * M ^ (i + 1) := by
          rw [Nat.card_Icc]
          norm_num
  calc m * (∑ ℓ ∈ Finset.Icc 1 i,
        (ρ / (1 + m)) ^ ℓ * (ρ / (1 + ρ - t)) ^ (i - ℓ + 1))
      = m * (∑ ℓ ∈ Finset.Icc 1 i, α ^ ℓ * β ^ (i - ℓ + 1)) := by rfl
    _ ≤ m * ((i : ℝ) * M ^ (i + 1)) := by gcongr
    _ = (m * M) * ((i : ℝ) * (M / t) ^ i) * t ^ i := by
        field_simp [ht1.ne', hM0.ne']
        rw [div_pow]
        field_simp [ht1.ne']
        ring
    _ ≤ c * t ^ i := by
        have hmM : 0 ≤ m * M := mul_nonneg hm.le hM0.le
        have hmul : (m * M) * ((i : ℝ) * (M / t) ^ i) ≤ (m * M) * (c / (m * M)) :=
          mul_le_mul_of_nonneg_left hsmall' hmM
        have hc_eq : (m * M) * (c / (m * M)) = c := by field_simp [hm.ne', hM0.ne']
        have hle : (m * M) * ((i : ℝ) * (M / t) ^ i) ≤ c := by
          rwa [hc_eq] at hmul
        exact mul_le_mul_of_nonneg_right hle (pow_nonneg (by linarith : (0 : ℝ) ≤ t) i)

/-- ENNReal row generating function bound with factor `1/2` eventually. -/
private lemma critical_row_weighted_le_half {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    {t : ℝ} (ht1 : 1 < t) (ht2 : t ^ 2 < ρ)
    (hαt : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t) :
    ∃ K1 : ℕ, ∀ i : ℕ, K1 < i →
      (∑' k : ℕ, urnMatrixEntry ρ hρ ν i k * ENNReal.ofReal (t ^ k)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * t ^ i) := by
  let m : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hρν : m < ρ := by
    dsimp only [m]
    rw [hcrit]; linarith
  have ht0 : 0 ≤ t := by linarith
  have htdiv : t / (1 + ρ) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [ht1, ht2]
  obtain ⟨K1, hK1⟩ := critical_one_step_bound_factor (ρ := ρ) (m := m) (t := t)
    (c := 1 / 2) hν_pos hcrit ht1 ht2 hαt (by norm_num)
  refine ⟨K1, fun i hi => ?_⟩
  rw [tsum_urnMatrixEntry_mul_pow hρ hν_summ hρν ht0 htdiv i]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcritm : ρ = 1 + 2 * m := hcrit
  have hden : ρ - m = 1 + m := by rw [hcritm]; ring
  have h := hK1 i hi
  simpa [m, urnDeltaNMean, hden, Finset.mul_sum, mul_assoc] using h

/-- Real weighted row sum is summable for every type. -/
private lemma summable_urnMatrixEntry_toReal_mul_pow {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    {t : ℝ} (ht1 : 1 < t) (ht2 : t ^ 2 < ρ) (i : ℕ) :
    Summable fun k : ℕ => (urnMatrixEntry ρ hρ ν i k).toReal * t ^ k := by
  let m : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hρν : m < ρ := by dsimp only [m]; rw [hcrit]; linarith
  have ht0 : 0 ≤ t := by linarith
  have htdiv : t / (1 + ρ) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [ht1, ht2]
  have hENfinite : (∑' k : ℕ, urnMatrixEntry ρ hρ ν i k * ENNReal.ofReal (t ^ k)) ≠ ⊤ := by
    rw [tsum_urnMatrixEntry_mul_pow hρ hν_summ hρν ht0 htdiv i]
    exact ENNReal.ofReal_ne_top
  have hsumm := ENNReal.summable_toReal hENfinite
  refine hsumm.congr fun k => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht0 k)]

/-- Real weighted row generating function is eventually at most `(1/2) * t^i`. -/
private lemma tsum_urnMatrixEntry_toReal_mul_pow_le_half {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    {t : ℝ} (ht1 : 1 < t) (ht2 : t ^ 2 < ρ)
    (hαt : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t) :
    ∃ K1 : ℕ, ∀ i : ℕ, K1 < i →
      (∑' k : ℕ, (urnMatrixEntry ρ hρ ν i k).toReal * t ^ k) ≤ (1 / 2 : ℝ) * t ^ i := by
  let m : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hρν : m < ρ := by dsimp only [m]; rw [hcrit]; linarith
  obtain ⟨K1, hK1⟩ := critical_row_weighted_le_half hρ hν_summ hν_pos hcrit ht1 ht2 hαt
  refine ⟨K1, fun i hi => ?_⟩
  have hEN := hK1 i hi
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEN
  rw [ENNReal.tsum_toReal_eq (fun k =>
    ENNReal.mul_ne_top (urnMatrixEntry_ne_top hρ hν_summ hρν i k) ENNReal.ofReal_ne_top)] at hto
  have ht0 : 0 ≤ t := by linarith
  have hterm : ∀ k : ℕ, (urnMatrixEntry ρ hρ ν i k * ENNReal.ofReal (t ^ k)).toReal
      = (urnMatrixEntry ρ hρ ν i k).toReal * t ^ k := by
    intro k
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht0 k)]
  simp_rw [hterm] at hto
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (pow_nonneg ht0 i))] at hto
  exact hto

/-- Elementary inequality `(log D / D) / 2 ≤ log (D+1) / (D+1)` for `D ≥ 1`. -/
private lemma half_log_div_le_log_succ_div {D : ℕ} (hD : 1 ≤ D) :
    (Real.log (D : ℝ) / (D : ℝ)) / 2 ≤ Real.log ((D + 1 : ℕ) : ℝ) / ((D + 1 : ℕ) : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD1pos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by positivity
  have hbase1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hpow_le : (D : ℝ) ^ (D + 1) ≤ ((D + 1 : ℕ) : ℝ) ^ (2 * D) := by
    have h1 : (D : ℝ) ^ (D + 1) ≤ ((D + 1 : ℕ) : ℝ) ^ (D + 1) :=
      pow_le_pow_left₀ (by linarith) (by exact_mod_cast Nat.le_succ D) _
    have h2 : ((D + 1 : ℕ) : ℝ) ^ (D + 1) ≤ ((D + 1 : ℕ) : ℝ) ^ (2 * D) := by
      have hb1 : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D
      have hexp : D + 1 ≤ 2 * D := by omega
      exact pow_le_pow_right₀ hb1 hexp
    exact h1.trans h2
  have hlog_le := Real.log_le_log (pow_pos hDpos _) hpow_le
  rw [Real.log_pow, Real.log_pow] at hlog_le
  have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hbase1
  have hlogD1 : 0 ≤ Real.log ((D + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_pos D)
  have hcast : ((2 * D : ℕ) : ℝ) = 2 * (D : ℝ) := by norm_num
  rw [hcast] at hlog_le
  -- hlog_le : (D + 1) * log D ≤ 2 * D * log (D+1)
  have hD1cast : ((D + 1 : ℕ) : ℝ) = (D : ℝ) + 1 := by norm_num
  rw [hD1cast]
  have hmul : ((D : ℝ) + 1) * Real.log (D : ℝ) ≤ 2 * (D : ℝ) * Real.log ((D : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using hlog_le
  field_simp [hDpos.ne', (by linarith : ((D : ℝ) + 1) ≠ 0)]
  nlinarith [hmul]

/-- **Uniform type-weighted survival upper bound.** At criticality, for every
`t ∈ (ρ/(1 + νMean), √ρ)`, the fixed-type survival probability is bounded uniformly in
the type by `C * t^k * log D / D`. -/
theorem survReal_le_pow_mul_log_div {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    {t : ℝ} (ht1 : 1 < t) (ht2 : t ^ 2 < ρ)
    (hαt : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D k : ℕ), 2 ≤ D →
      survReal ρ hρ ν D k ≤ C * t ^ k * Real.log (D : ℝ) / (D : ℝ) := by
  let mean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hρν : mean < ρ := by dsimp only [mean]; rw [hcrit]; linarith
  have htpos : 0 < t := by linarith
  have ht0 : 0 ≤ t := htpos.le
  have hmean_eq : mean = ∑' j : ℕ, (j : ℝ) * (ν j).toReal := rfl
  -- contraction threshold and real row bound
  obtain ⟨K0, hrow⟩ := tsum_urnMatrixEntry_toReal_mul_pow_le_half
    (ρ := ρ) hρ hν_summ hν_pos hcrit ht1 ht2 hαt
  obtain ⟨C0, hC0pos, hC0⟩ := survReal_le_log_div (ρ := ρ) hρ hν_summ hν_pos hcrit hρν K0
  let B : ℕ → ℝ := fun d =>
    sSup (Set.range fun i : ℕ => survReal ρ hρ ν d i / t ^ i)
  have hti_pos : ∀ i : ℕ, 0 < t ^ i := fun i => pow_pos htpos i
  have hti_ge_one : ∀ i : ℕ, 1 ≤ t ^ i := fun i => one_le_pow₀ ht1.le
  have hB_bdd : ∀ d : ℕ, BddAbove (Set.range fun i : ℕ =>
      survReal ρ hρ ν d i / t ^ i) := by
    intro d
    refine ⟨1, ?_⟩
    rintro x ⟨i, rfl⟩
    rw [div_le_one (hti_pos i)]
    exact (survReal_le_one ρ hρ ν d i).trans (hti_ge_one i)
  have hB_le_one : ∀ d : ℕ, B d ≤ 1 := by
    intro d
    refine csSup_le (Set.range_nonempty fun i : ℕ =>
      survReal ρ hρ ν d i / t ^ i) ?_
    rintro x ⟨i, rfl⟩
    rw [div_le_one (hti_pos i)]
    exact (survReal_le_one ρ hρ ν d i).trans (hti_ge_one i)
  have hB_nonneg : ∀ d : ℕ, 0 ≤ B d := by
    intro d
    refine Real.sSup_nonneg ?_
    rintro x ⟨i, rfl⟩
    exact div_nonneg (survReal_nonneg ρ hρ ν d i) (hti_pos i).le
  have hB_upper : ∀ d i : ℕ, survReal ρ hρ ν d i ≤ B d * t ^ i := by
    intro d i
    have h := le_csSup (hB_bdd d)
      (Set.mem_range_self (f := fun i : ℕ => survReal ρ hρ ν d i / t ^ i) i)
    exact (div_le_iff₀ (hti_pos i)).mp h
  -- one-step contraction for `B`
  have hrec : ∀ d : ℕ, 1 ≤ d →
      B (d + 1) ≤ max (B d / 2)
        (C0 * Real.log ((d + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
    intro d hd
    refine csSup_le (Set.range_nonempty fun i : ℕ =>
      survReal ρ hρ ν (d + 1) i / t ^ i) ?_
    rintro x ⟨i, rfl⟩
    have hN2 : 2 ≤ d + 1 := by omega
    by_cases hi : i ≤ K0
    · have hmono := survReal_mono_type hρ hν_summ hρν (d + 1) i K0 hi
      have hsK := hC0 (d + 1) hN2
      have hdiv_le : survReal ρ hρ ν (d + 1) i / t ^ i ≤
          survReal ρ hρ ν (d + 1) K0 := by
        calc survReal ρ hρ ν (d + 1) i / t ^ i
            ≤ survReal ρ hρ ν (d + 1) i := by
              rw [div_le_iff₀ (hti_pos i)]
              have hge1 := hti_ge_one i
              have hnn := survReal_nonneg ρ hρ ν (d + 1) i
              nlinarith
          _ ≤ survReal ρ hρ ν (d + 1) K0 := hmono
      exact hdiv_le.trans (hsK.trans (le_max_right _ _))
    · have hiK : K0 < i := Nat.lt_of_not_ge hi
      have hs_succ : survReal ρ hρ ν (d + 1) i ≤
          ∑' j : ℕ, (urnMatrixEntry ρ hρ ν i j).toReal * survReal ρ hρ ν d j := by
        have hadd := survReal_succ_add_shortfall hρ hν_summ hν_pos hcrit hρν d i
        have hshort := survShortfall_nonneg ρ hρ ν d i
        linarith
      have hsummM := summable_urnMatrixEntry_toReal hρ hν_summ hν_pos hcrit i
      have hLsumm : Summable fun j : ℕ =>
          (urnMatrixEntry ρ hρ ν i j).toReal * survReal ρ hρ ν d j := by
        refine Summable.of_nonneg_of_le
          (fun j => mul_nonneg ENNReal.toReal_nonneg (survReal_nonneg ρ hρ ν d j)) ?_ hsummM
        intro j
        calc (urnMatrixEntry ρ hρ ν i j).toReal * survReal ρ hρ ν d j
            ≤ (urnMatrixEntry ρ hρ ν i j).toReal * 1 :=
              mul_le_mul_of_nonneg_left (survReal_le_one ρ hρ ν d j) ENNReal.toReal_nonneg
          _ = (urnMatrixEntry ρ hρ ν i j).toReal := mul_one _
      have hWsumm : Summable fun j : ℕ =>
          (urnMatrixEntry ρ hρ ν i j).toReal * t ^ j :=
        summable_urnMatrixEntry_toReal_mul_pow hρ hν_summ hν_pos hcrit ht1 ht2 i
      have hRsumm : Summable fun j : ℕ =>
          B d * ((urnMatrixEntry ρ hρ ν i j).toReal * t ^ j) :=
        hWsumm.mul_left (B d)
      have htsum_le : (∑' j : ℕ,
            (urnMatrixEntry ρ hρ ν i j).toReal * survReal ρ hρ ν d j) ≤
          ∑' j : ℕ, B d * ((urnMatrixEntry ρ hρ ν i j).toReal * t ^ j) := by
        refine Summable.tsum_le_tsum (fun j => ?_) hLsumm hRsumm
        have hsle := hB_upper d j
        have hMnn : 0 ≤ (urnMatrixEntry ρ hρ ν i j).toReal := ENNReal.toReal_nonneg
        calc (urnMatrixEntry ρ hρ ν i j).toReal * survReal ρ hρ ν d j
            ≤ (urnMatrixEntry ρ hρ ν i j).toReal * (B d * t ^ j) :=
              mul_le_mul_of_nonneg_left hsle hMnn
          _ = B d * ((urnMatrixEntry ρ hρ ν i j).toReal * t ^ j) := by ring
      have hrowi := hrow i hiK
      have hsum_le : (∑' j : ℕ,
            (urnMatrixEntry ρ hρ ν i j).toReal * survReal ρ hρ ν d j) ≤
          B d * ((1 / 2 : ℝ) * t ^ i) := by
        calc (∑' j : ℕ,
              (urnMatrixEntry ρ hρ ν i j).toReal * survReal ρ hρ ν d j)
            ≤ ∑' j : ℕ, B d * ((urnMatrixEntry ρ hρ ν i j).toReal * t ^ j) := htsum_le
          _ = B d * (∑' j : ℕ, (urnMatrixEntry ρ hρ ν i j).toReal * t ^ j) := by
              rw [tsum_mul_left]
          _ ≤ B d * ((1 / 2 : ℝ) * t ^ i) :=
              mul_le_mul_of_nonneg_left hrowi (hB_nonneg d)
      have hratio_le : survReal ρ hρ ν (d + 1) i / t ^ i ≤ B d / 2 := by
        have hle := hs_succ.trans hsum_le
        rw [div_le_iff₀ (hti_pos i)]
        calc survReal ρ hρ ν (d + 1) i
            ≤ B d * ((1 / 2 : ℝ) * t ^ i) := hle
          _ = (B d / 2) * t ^ i := by ring
      exact hratio_le.trans (le_max_left _ _)
  -- absorb the contraction over depth
  let C' : ℝ := max C0 (1 / Real.log 2) + 1
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC'pos : 0 < C' := by
    have h1 : 0 ≤ max C0 (1 / Real.log 2) := le_trans hC0pos.le (le_max_left _ _)
    dsimp only [C']
    linarith
  have hC'geC0 : C0 ≤ C' := by
    dsimp only [C']
    linarith [le_max_left C0 (1 / Real.log 2)]
  have hC'geInv : 1 / Real.log 2 ≤ C' := by
    dsimp only [C']
    linarith [le_max_right C0 (1 / Real.log 2)]
  have hC'log2 : 1 ≤ C' * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hC'geInv hlog2pos.le
    rw [one_div_mul_cancel hlog2pos.ne'] at h
    exact h
  have hB2 : B 2 ≤ C' * Real.log 2 / 2 := by
    have hrec1 := hrec 1 le_rfl
    refine hrec1.trans (max_le ?_ ?_)
    · have h1 : B 1 / 2 ≤ 1 / 2 := by linarith [hB_le_one 1]
      have h2 : (1 / 2 : ℝ) ≤ C' * Real.log 2 / 2 := by
        rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
        exact hC'log2
      exact h1.trans h2
    · have hlog2nn : 0 ≤ Real.log 2 := hlog2pos.le
      have hmul := mul_le_mul_of_nonneg_right hC'geC0 hlog2nn
      exact div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 2)
  have hstep : ∀ D : ℕ, 2 ≤ D →
      B D ≤ C' * Real.log (D : ℝ) / (D : ℝ) →
      B (D + 1) ≤ C' * Real.log ((D + 1 : ℕ) : ℝ) / ((D + 1 : ℕ) : ℝ) := by
    intro D hD ih
    have hrecD := hrec D (by omega)
    refine hrecD.trans (max_le ?_ ?_)
    · calc B D / 2 ≤ (C' * Real.log (D : ℝ) / (D : ℝ)) / 2 := by
            gcongr
        _ = C' * ((Real.log (D : ℝ) / (D : ℝ)) / 2) := by ring
        _ ≤ C' * (Real.log ((D + 1 : ℕ) : ℝ) / ((D + 1 : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left
              (half_log_div_le_log_succ_div (by omega)) hC'pos.le
        _ = C' * Real.log ((D + 1 : ℕ) : ℝ) / ((D + 1 : ℕ) : ℝ) := by ring
    · have hlog_nn : 0 ≤ Real.log ((D + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.succ_pos D)
      have hmul := mul_le_mul_of_nonneg_right hC'geC0 hlog_nn
      exact div_le_div_of_nonneg_right hmul (by positivity)
  have hBD : ∀ D : ℕ, 2 ≤ D →
      B D ≤ C' * Real.log (D : ℝ) / (D : ℝ) := by
    intro D hD
    induction D, hD using Nat.le_induction with
    | base => exact hB2
    | succ D hD ih => exact hstep D hD ih
  refine ⟨C', hC'pos, fun D k hD => ?_⟩
  have hratio := le_csSup (hB_bdd D)
    (Set.mem_range_self (f := fun i : ℕ => survReal ρ hρ ν D i / t ^ i) k)
  have htkpos := hti_pos k
  calc survReal ρ hρ ν D k
      = (survReal ρ hρ ν D k / t ^ k) * t ^ k := by
          field_simp [htkpos.ne']
    _ ≤ B D * t ^ k := mul_le_mul_of_nonneg_right hratio htkpos.le
    _ ≤ (C' * Real.log (D : ℝ) / (D : ℝ)) * t ^ k :=
          mul_le_mul_of_nonneg_right (hBD D hD) htkpos.le
    _ = C' * t ^ k * Real.log (D : ℝ) / (D : ℝ) := by ring

/-! ### Milestone 4A-4: type-1 truncated moment and survival lower bounds -/

/-- There is a fixed type cutoff `J0 ≥ 1` beyond which the `π_K * C * t^i` tail is
at most `1/8`. -/
lemma exists_piK_tail_bound {ρ t C : ℝ} (hρ : 0 < ρ) (ht1 : 1 ≤ t) (htρ : t < ρ)
    (hC0 : 0 ≤ C) :
    ∃ J0 : ℕ, 1 ≤ J0 ∧
      ENNReal.ofReal (C * ((t / ρ) ^ (J0 + 1) / (1 - t / ρ))) ≤
        ENNReal.ofReal (1 / 8) := by
  have ht0 : 0 ≤ t := by linarith
  have hr0 : 0 ≤ t / ρ := div_nonneg ht0 hρ.le
  have hr1 : t / ρ < 1 := (div_lt_one hρ).mpr htρ
  have hdenpos : 0 < 1 - t / ρ := sub_pos.mpr hr1
  have hlim0 : Tendsto (fun n : ℕ => (t / ρ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hlim : Tendsto (fun n : ℕ => C * ((t / ρ) ^ n / (1 - t / ρ))) atTop (𝓝 0) := by
    have h := hlim0.const_mul (C / (1 - t / ρ))
    have hEq : (fun n : ℕ => C * ((t / ρ) ^ n / (1 - t / ρ))) =
        fun n : ℕ => (C / (1 - t / ρ)) * (t / ρ) ^ n := by
      funext n
      field_simp [hdenpos.ne']
    rw [hEq]
    simpa using h
  have hev := hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let J0 := max N 1
  refine ⟨J0, le_max_right _ _, ?_⟩
  have hN' := hN J0 (le_max_left _ _)
  apply ENNReal.ofReal_le_ofReal
  have hpow_le : (t / ρ) ^ (J0 + 1) ≤ (t / ρ) ^ J0 := by
    rw [pow_succ]
    have hnonneg := pow_nonneg hr0 J0
    nlinarith [hr1, hnonneg]
  have hfac_nonneg : 0 ≤ C / (1 - t / ρ) := div_nonneg hC0 hdenpos.le
  calc C * ((t / ρ) ^ (J0 + 1) / (1 - t / ρ))
      = (C / (1 - t / ρ)) * (t / ρ) ^ (J0 + 1) := by ring
    _ ≤ (C / (1 - t / ρ)) * (t / ρ) ^ J0 :=
        mul_le_mul_of_nonneg_left hpow_le hfac_nonneg
    _ = C * ((t / ρ) ^ J0 / (1 - t / ρ)) := by ring
    _ ≤ 1 / 8 := hN'

/-- The truncated expectation matrix has zero row for type `0`. -/
private lemma urnMatrixTrunc_zero_row {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (K k : ℕ) :
    urnMatrixTrunc ρ hρ ν K 0 k = 0 := by
  unfold urnMatrixTrunc
  split_ifs with h
  · rw [urnMatrixEntry_eq_tsum hρ hν_summ hρν 0 k]
    simp
  · rfl

/-- Starting from type `0`, the truncated process has zero expected population in
every generation `d ≥ 1`. -/
private lemma bpRowMass_zero_type {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (K : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    bpRowMass ρ hρ ν K d 0 = 0 := by
  cases d with
  | zero => omega
  | succ r =>
      rw [bpRowMass_succ]
      have hzero : ∀ k : ℕ,
          urnMatrixTrunc ρ hρ ν K 0 k * bpRowMass ρ hρ ν K r k = 0 := by
        intro k
        rw [urnMatrixTrunc_zero_row hρ hν_summ hρν K k, zero_mul]
      simp_rw [hzero]
      simp

/-- The finite prefix of types `1, …, J` in the `π_K`-weighted first moment is at
least `1/8` once the tail is small. -/
private lemma piKWeightedFirstMoment_prefix_ge {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t C : ℝ} (ht : 1 ≤ t) (htρ : t < ρ) (hC0 : 0 ≤ C)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    {K d J : ℕ} (hJK : J ≤ K) (hJ1 : 1 ≤ J) (hd : 1 ≤ d)
    (hfirst : ENNReal.ofReal (1 / 4) ≤
      piKWeightedFirstMoment ρ hρ ν K d)
    (htail : ENNReal.ofReal (C * ((t / ρ) ^ (J + 1) / (1 - t / ρ))) ≤
      ENNReal.ofReal (1 / 8)) :
    ENNReal.ofReal (1 / 8) ≤
      ∑ i ∈ Finset.Icc 1 J,
        ENNReal.ofReal (piK ρ K i) * bpRowMass ρ hρ ν K d i := by
  let term : ℕ → ℝ≥0∞ := fun i =>
    ENNReal.ofReal (piK ρ K i) * bpRowMass ρ hρ ν K d i
  have hterm_nn : ∀ i : ℕ, 0 ≤ piK ρ K i := fun i => piK_nonneg hρ K i
  have hW_eq : piKWeightedFirstMoment ρ hρ ν K d =
      ∑ i ∈ Finset.range (K + 1), term i := by
    unfold piKWeightedFirstMoment
    rw [tsum_eq_sum (s := Finset.range (K + 1))]
    intro i hi
    have hgt : K < i := by
      have := Finset.mem_range.not.mp hi
      omega
    rw [piK_of_gt hgt, ENNReal.ofReal_zero, zero_mul]
  have hsplit_set : Finset.range (K + 1) =
      Finset.range (J + 1) ∪ Finset.Ico (J + 1) (K + 1) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (J + 1)) (Finset.Ico (J + 1) (K + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have h1 : i < J + 1 := Finset.mem_range.mp hi
    have h2 : J + 1 ≤ i := (Finset.mem_Ico.mp hj).1
    omega
  have hsum_split : (∑ i ∈ Finset.range (K + 1), term i) =
      (∑ i ∈ Finset.range (J + 1), term i)
        + ∑ i ∈ Finset.Ico (J + 1) (K + 1), term i := by
    rw [hsplit_set, Finset.sum_union hdisj]
  -- bound tail terms by a geometric sequence
  have hr0 : 0 ≤ t / ρ := div_nonneg (by linarith) hρ.le
  have hr1 : t / ρ < 1 := (div_lt_one hρ).mpr htρ
  have htail_fin_le : (∑ i ∈ Finset.Ico (J + 1) (K + 1), term i) ≤
      ∑' i : ℕ, if J < i then ENNReal.ofReal (C * (t / ρ) ^ i) else 0 := by
    have hpt : ∀ i ∈ Finset.Ico (J + 1) (K + 1),
        term i ≤ if J < i then ENNReal.ofReal (C * (t / ρ) ^ i) else 0 := by
      intro i hi
      have hiJ : J < i := by
        have := (Finset.mem_Ico.mp hi).1; omega
      rw [ite_eq_left hiJ]
      have hiK : i ≤ K := by
        have := (Finset.mem_Ico.mp hi).2; omega
      have hZ : 1 ≤ ∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j := one_le_piK_denom hρ K
      have hZpos : 0 < ∑ j ∈ Finset.range (K + 1), ρ⁻¹ ^ j := piK_denom_pos hρ K
      have hpow_nn : 0 ≤ (ρ⁻¹ : ℝ) ^ i := pow_nonneg (inv_nonneg.mpr hρ.le) i
      have hpi_le : ENNReal.ofReal (piK ρ K i) ≤ ENNReal.ofReal ((ρ⁻¹ : ℝ) ^ i) := by
        apply ENNReal.ofReal_le_ofReal
        rw [piK_of_le hiK]
        rw [div_le_iff₀ hZpos]
        nlinarith [hpow_nn, hZ]
      have hrow_le : bpRowMass ρ hρ ν K d i ≤ ENNReal.ofReal (C * t ^ i) := by
        have h := tsum_urnMatrixPowTrunc_le_rowBound (ρ := ρ) (t := t) (C := C)
          hρ ν K hC d i
        simpa [bpRowMass] using h
      calc term i
          ≤ ENNReal.ofReal ((ρ⁻¹ : ℝ) ^ i) * ENNReal.ofReal (C * t ^ i) :=
            mul_le_mul' hpi_le hrow_le
        _ = ENNReal.ofReal (C * (t / ρ) ^ i) := by
            rw [← ENNReal.ofReal_mul hpow_nn]
            congr 1
            have hpow_div : (ρ⁻¹ : ℝ) ^ i * t ^ i = (t / ρ) ^ i := by
              rw [← mul_pow]
              congr 1
              field_simp [hρ.ne']
            calc (ρ⁻¹ : ℝ) ^ i * (C * t ^ i)
                = C * ((ρ⁻¹ : ℝ) ^ i * t ^ i) := by ring
              _ = C * (t / ρ) ^ i := by rw [hpow_div]
    calc (∑ i ∈ Finset.Ico (J + 1) (K + 1), term i)
        ≤ ∑ i ∈ Finset.Ico (J + 1) (K + 1),
            (if J < i then ENNReal.ofReal (C * (t / ρ) ^ i) else 0) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ i ∈ Finset.range (K + 1),
            (if J < i then ENNReal.ofReal (C * (t / ρ) ^ i) else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro i hi
            have := (Finset.mem_Ico.mp hi).2
            exact Finset.mem_range.mpr (by omega)
          · intro i _ _
            by_cases h : J < i <;> simp [h]
      _ ≤ ∑' i : ℕ, if J < i then ENNReal.ofReal (C * (t / ρ) ^ i) else 0 :=
          sum_le_tsum (Finset.range (K + 1))
  have htail_geom : (∑' i : ℕ, if J < i then ENNReal.ofReal (C * (t / ρ) ^ i) else 0) ≤
      ENNReal.ofReal (C * ((t / ρ) ^ (J + 1) / (1 - t / ρ))) := by
    have hfun : (fun i : ℕ => if J < i then ENNReal.ofReal (C * (t / ρ) ^ i) else 0) =
        fun i : ℕ => if i ≤ J then (0 : ℝ≥0∞) else ENNReal.ofReal (C * (t / ρ) ^ i) := by
      funext i
      by_cases h : i ≤ J
      · have hnlt : ¬ J < i := by omega
        simp [h, hnlt]
      · have hlt : J < i := Nat.lt_of_not_ge h
        simp [h, hlt]
    rw [hfun]
    exact tsum_tail_geometric_le hr0 hr1 hC0 J
  have htail_fin_le' : (∑ i ∈ Finset.Ico (J + 1) (K + 1), term i) ≤
      ENNReal.ofReal (1 / 8) :=
    htail_fin_le.trans (htail_geom.trans htail)
  have hprefix_lower : ENNReal.ofReal (1 / 8) ≤
      ∑ i ∈ Finset.range (J + 1), term i := by
    have hWle : piKWeightedFirstMoment ρ hρ ν K d ≤
        (∑ i ∈ Finset.range (J + 1), term i) + ENNReal.ofReal (1 / 8) := by
      rw [hW_eq, hsum_split]
      exact add_le_add le_rfl htail_fin_le'
    have hquarter : ENNReal.ofReal (1 / 4) =
        ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hcomb : ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) ≤
        (∑ i ∈ Finset.range (J + 1), term i) + ENNReal.ofReal (1 / 8) := by
      rw [← hquarter]
      exact hfirst.trans hWle
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hcomb
  -- remove the type `0` term
  have hterm0 : term 0 = 0 := by
    have hrow0 := bpRowMass_zero_type hρ hν_summ hρν K hd
    simp [term, hrow0]
  have hset : Finset.Icc 1 J = (Finset.range (J + 1)).erase 0 := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  have hprefix_eq : (∑ i ∈ Finset.range (J + 1), term i) =
      ∑ i ∈ Finset.Icc 1 J, term i := by
    have h0 : (0 : ℕ) ∈ Finset.range (J + 1) := Finset.mem_range.mpr (by omega)
    have hsplit0 := Finset.add_sum_erase (Finset.range (J + 1)) term h0
    rw [hterm0, zero_add] at hsplit0
    rw [hset]
    exact hsplit0.symm
  simpa [hprefix_eq, term] using hprefix_lower

/-- Explicit value of the type-`1` offspring expectation matrix row into type `i`. -/
private lemma urnMatrixEntry_one_eq {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (i : ℕ) :
    urnMatrixEntry ρ hρ ν 1 i =
      ENNReal.ofReal ((ρ / (1 + ρ) ^ (i + 1)) *
        urnDeltaNMean ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) 1) := by
  have hY : (urnYLaw ρ hρ 1 1 i).toReal = ρ / (1 + ρ) ^ (i + 1) := by
    rw [urnYLaw_apply]
    have h1p_pos : 0 < 1 + ρ := by linarith
    have hnn : 0 ≤ (Nat.choose (i + (1 - 1)) i : ℝ) *
        (ρ / (1 + ρ)) ^ (1 - 1 + 1) * (1 - ρ / (1 + ρ)) ^ i := by
      have hr_nn : 0 ≤ ρ / (1 + ρ) := div_nonneg hρ.le h1p_pos.le
      have hdiff_nn : 0 ≤ 1 - ρ / (1 + ρ) := by
        rw [sub_nonneg]
        exact div_le_one_of_le₀ (by linarith) h1p_pos.le
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_nn _))
        (pow_nonneg hdiff_nn _)
    rw [ENNReal.toReal_ofReal hnn]
    have hdiff : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by
      field_simp [h1p_pos.ne']
      ring
    simp only [Nat.sub_self, add_zero, Nat.choose_self, Nat.cast_one, one_mul, zero_add,
      pow_one, hdiff]
    rw [show (1 + ρ) ^ (i + 1) = (1 + ρ) ^ i * (1 + ρ) by rw [pow_succ]]
    field_simp [h1p_pos.ne']
    have hone : (1 / (1 + ρ)) * (1 + ρ) = 1 := by field_simp [h1p_pos.ne']
    rw [← mul_pow, hone, one_pow]
  rw [urnMatrixEntry_eq_tsum hρ hν_summ hρν 1 i]
  simp only [Finset.Icc_self, Finset.sum_singleton]
  rw [hY]

/-- For every fixed cutoff `J`, all types `1 ≤ i ≤ J` receive a uniformly positive
fraction of the `ρ^{-i}` left-eigenvector weight from a type-`1` particle. -/
private lemma exists_urnMatrixTrunc_one_ge_piK {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (J : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {K i : ℕ}, 1 ≤ J → J ≤ K → 1 ≤ i → i ≤ J →
      ENNReal.ofReal c * ENNReal.ofReal (piK ρ K i) ≤
        urnMatrixTrunc ρ hρ ν K 1 i := by
  let mean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hmean_eq : mean = ∑' j : ℕ, (j : ℝ) * (ν j).toReal := rfl
  have hratio_pos : 0 < ρ / (ρ - mean) := div_pos hρ (by linarith)
  have hdelta_pos : 0 < urnDeltaNMean ρ mean 1 := by
    unfold urnDeltaNMean
    simp only [pow_one]
    exact mul_pos hν_pos hratio_pos
  let r : ℝ := ρ / (1 + ρ)
  have hr_nn : 0 ≤ r := div_nonneg hρ.le (by positivity)
  have hr_le1 : r ≤ 1 := by
    dsimp only [r]
    rw [div_le_one (by positivity)]
    linarith
  let c : ℝ := urnDeltaNMean ρ mean 1 * r ^ (J + 1)
  have hr_pos : 0 < r := by
    dsimp only [r]
    positivity
  have hc_pos : 0 < c := mul_pos hdelta_pos (pow_pos hr_pos (J + 1))
  refine ⟨c, hc_pos, ?_⟩
  intro K i hJ1 hJK hi1 hiJ
  have hiK : i ≤ K := le_trans hiJ hJK
  have hK1 : 1 ≤ K := le_trans hJ1 hJK
  have hinv_nn : 0 ≤ (ρ⁻¹ : ℝ) ^ i := pow_nonneg (inv_nonneg.mpr hρ.le) i
  have hZ := one_le_piK_denom hρ K
  have hZpos := piK_denom_pos hρ K
  have hpi_le : piK ρ K i ≤ (ρ⁻¹ : ℝ) ^ i := by
    rw [piK_of_le hiK, div_le_iff₀ hZpos]
    have hpow_nn := hinv_nn
    nlinarith
  have hpow_le : r ^ (J + 1) ≤ r ^ (i + 1) :=
    pow_le_pow_of_le_one hr_nn hr_le1 (by omega)
  have hreal_le : c * (ρ⁻¹ : ℝ) ^ i ≤
      (ρ / (1 + ρ) ^ (i + 1)) * urnDeltaNMean ρ mean 1 := by
    calc c * (ρ⁻¹ : ℝ) ^ i
        = ((urnDeltaNMean ρ mean 1 * (ρ⁻¹ : ℝ) ^ i) * r ^ (J + 1)) := by
            dsimp only [c]; ring
      _ ≤ ((urnDeltaNMean ρ mean 1 * (ρ⁻¹ : ℝ) ^ i) * r ^ (i + 1)) := by
            refine mul_le_mul_of_nonneg_left hpow_le
              (mul_nonneg hdelta_pos.le hinv_nn)
      _ = (ρ / (1 + ρ) ^ (i + 1)) * urnDeltaNMean ρ mean 1 := by
            dsimp only [r]
            rw [div_pow]
            field_simp [show (1 + ρ) ≠ 0 by positivity, hρ.ne']
            have hcancel : (ρ⁻¹ : ℝ) ^ i * ρ ^ i = 1 := by
              rw [← mul_pow]
              field_simp [hρ.ne']
              simp
            calc (1 / ρ : ℝ) ^ i * ρ ^ (i + 1)
                = ((ρ⁻¹ : ℝ) ^ i * ρ ^ i) * ρ := by
                    rw [one_div, pow_succ]
                    ring
              _ = ρ := by rw [hcancel, one_mul]
  have hM_eq : urnMatrixEntry ρ hρ ν 1 i =
      ENNReal.ofReal ((ρ / (1 + ρ) ^ (i + 1)) * urnDeltaNMean ρ mean 1) := by
    have h := urnMatrixEntry_one_eq hρ hν_summ hρν i
    simpa [mean] using h
  have htr : urnMatrixTrunc ρ hρ ν K 1 i = urnMatrixEntry ρ hρ ν 1 i := by
    unfold urnMatrixTrunc
    rw [ite_eq_left ⟨hK1, hiK⟩]
  rw [htr, hM_eq]
  calc ENNReal.ofReal c * ENNReal.ofReal (piK ρ K i)
      ≤ ENNReal.ofReal c * ENNReal.ofReal ((ρ⁻¹ : ℝ) ^ i) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hpi_le)
    _ = ENNReal.ofReal (c * (ρ⁻¹ : ℝ) ^ i) :=
        (ENNReal.ofReal_mul hc_pos.le).symm
    _ ≤ ENNReal.ofReal ((ρ / (1 + ρ) ^ (i + 1)) * urnDeltaNMean ρ mean 1) :=
        ENNReal.ofReal_le_ofReal hreal_le

/-- Fixed cutoff form of the type-`1` one-step lower bound: if the prefix on types
`1, …, J` is at least `1/8`, then generation `d+1` from type `1` has a uniformly
positive expected population, with a constant independent of `K` and `d`. -/
private lemma bpRowMass_type_one_lower_const {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (J : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {K d : ℕ}, 1 ≤ J → J ≤ K →
      ENNReal.ofReal (1 / 8) ≤
        ∑ i ∈ Finset.Icc 1 J,
          ENNReal.ofReal (piK ρ K i) * bpRowMass ρ hρ ν K d i →
      ENNReal.ofReal c ≤ bpRowMass ρ hρ ν K (d + 1) 1 := by
  obtain ⟨c, hcpos, hMge⟩ :=
    exists_urnMatrixTrunc_one_ge_piK hρ hν_summ hρν hν_pos J
  refine ⟨c / 8, by positivity, ?_⟩
  intro K d hJ1 hJK hprefix
  let A : ℕ → ℝ≥0∞ := fun i =>
    urnMatrixTrunc ρ hρ ν K 1 i * bpRowMass ρ hρ ν K d i
  have hsum_bound : ENNReal.ofReal c *
        (∑ i ∈ Finset.Icc 1 J,
          ENNReal.ofReal (piK ρ K i) * bpRowMass ρ hρ ν K d i) ≤
      ∑ i ∈ Finset.Icc 1 J, A i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiJ : i ≤ J := (Finset.mem_Icc.mp hi).2
    have hM := hMge hJ1 hJK hi1 hiJ
    calc ENNReal.ofReal c *
          (ENNReal.ofReal (piK ρ K i) * bpRowMass ρ hρ ν K d i)
        = (ENNReal.ofReal c * ENNReal.ofReal (piK ρ K i)) *
            bpRowMass ρ hρ ν K d i := (mul_assoc _ _ _).symm
      _ ≤ urnMatrixTrunc ρ hρ ν K 1 i * bpRowMass ρ hρ ν K d i :=
          mul_le_mul' hM le_rfl
  have hbound1 : ENNReal.ofReal c * ENNReal.ofReal (1 / 8) ≤
      ∑ i ∈ Finset.Icc 1 J, A i :=
    (mul_le_mul' le_rfl hprefix).trans hsum_bound
  have hle_tsum : (∑ i ∈ Finset.Icc 1 J, A i) ≤
      bpRowMass ρ hρ ν K (d + 1) 1 := by
    rw [bpRowMass_succ]
    exact sum_le_tsum (Finset.Icc 1 J)
  have hcombined : ENNReal.ofReal c * ENNReal.ofReal (1 / 8) ≤
      bpRowMass ρ hρ ν K (d + 1) 1 := hbound1.trans hle_tsum
  have heq : ENNReal.ofReal c * ENNReal.ofReal (1 / 8) = ENNReal.ofReal (c / 8) := by
    rw [← ENNReal.ofReal_mul hcpos.le]
    congr 1
    ring
  rwa [heq] at hcombined

/-- Real first moment of the generation-`d` population for a single truncated type. -/
private lemma integral_length_bpTrajectoryTrunc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K i d : ℕ) :
    ∫ Z, ((Z d).length : ℝ) ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      (bpRowMass ρ hρ ν K d i).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun Z : ℕ → List ℕ => Nat.cast_nonneg (Z d).length)
    (measurable_bpLengthReal d).aestronglyMeasurable]
  congr 1
  have hEcongr : (fun Z : ℕ → List ℕ => ENNReal.ofReal (((Z d).length : ℕ) : ℝ)) =
      fun Z : ℕ → List ℕ => ((Z d).length : ℝ≥0∞) := by
    funext Z
    exact ENNReal.ofReal_natCast (Z d).length
  rw [hEcongr]
  exact bpTrajectoryTrunc_length ρ hρ ν K i d

/-- `∫⁻ ofReal (length²)` equals `∫⁻ length²` for the single-type truncated almost-sure
finite-norm integrand. -/
private lemma lintegral_ofReal_length_sq_bpTrajectoryTrunc (ρ : ℝ) (hρ : 0 < ρ)
    (ν : PMF ℕ) (K i d : ℕ) :
    ∫⁻ Z, ENNReal.ofReal ((((Z d).length : ℕ) : ℝ) ^ 2)
        ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      ∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2 ∂(bpTrajectoryTrunc ρ hρ ν K i) := by
  refine lintegral_congr fun Z => ?_
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg (Z d).length), ENNReal.ofReal_natCast]

/-- Integrability of the squared generation population for a single truncated type. -/
private lemma integrable_length_sq_bpTrajectoryTrunc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K i d : ℕ)
    (hfin : ∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2
      ∂(bpTrajectoryTrunc ρ hρ ν K i) < ⊤) :
    Integrable (fun Z : ℕ → List ℕ => ((Z d).length : ℝ) ^ 2)
      (bpTrajectoryTrunc ρ hρ ν K i) := by
  refine ⟨(measurable_bpLengthReal_sq d).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z : ℕ → List ℕ =>
    sq_nonneg ((Z d).length : ℝ))]
  rw [lintegral_ofReal_length_sq_bpTrajectoryTrunc]
  exact hfin

/-- Real second moment of the generation-`d` population for a single truncated type. -/
private lemma integral_length_sq_bpTrajectoryTrunc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K i d : ℕ) :
    ∫ Z, ((Z d).length : ℝ) ^ 2 ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      (∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρ ν K i)).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun Z : ℕ → List ℕ => sq_nonneg ((Z d).length : ℝ))
    (measurable_bpLengthReal_sq d).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun Z => ?_
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg (Z d).length), ENNReal.ofReal_natCast]

/-- The `π_K` weight of type `1` is bounded below uniformly in `K ≥ 1`. -/
private lemma piK_one_lower {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 < ρ) {K : ℕ} (hK : 1 ≤ K) :
    (1 - ρ⁻¹) * ρ⁻¹ ≤ piK ρ K 1 := by
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hZpos : 0 < ∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j := piK_denom_pos hρ K
  have hgeo : Summable fun j : ℕ => (ρ⁻¹ : ℝ) ^ j :=
    summable_geometric_of_lt_one hr0 hr1
  have hZle : (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j) ≤
      ∑' j : ℕ, (ρ⁻¹ : ℝ) ^ j :=
    hgeo.sum_le_tsum (Finset.range (K + 1)) (fun j _ => pow_nonneg hr0 j)
  rw [tsum_geometric_of_lt_one hr0 hr1] at hZle
  have hinv : 1 - ρ⁻¹ ≤ (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j)⁻¹ := by
    have ha_pos : 0 < (1 - ρ⁻¹)⁻¹ := inv_pos.mpr (sub_pos.mpr hr1)
    have h := (one_div_le_one_div ha_pos hZpos).mpr hZle
    simpa [one_div, inv_inv] using h
  rw [piK_of_le hK]
  have hnum : (ρ⁻¹ : ℝ) ^ 1 = ρ⁻¹ := pow_one _
  rw [hnum]
  calc (1 - ρ⁻¹) * ρ⁻¹ = ρ⁻¹ * (1 - ρ⁻¹) := by ring
    _ ≤ ρ⁻¹ * (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr hρ.le)
    _ = ρ⁻¹ / (∑ j ∈ Finset.range (K + 1), (ρ⁻¹ : ℝ) ^ j) := by
        rw [div_eq_mul_inv]

/-- Convert a weighted truncated second-moment upper bound into a single type-`1`
bound. -/
private lemma type_one_lintegral_length_sq_le_of_weighted {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : 1 < ρ) (ν : PMF ℕ) {K d : ℕ} (hK : 1 ≤ K)
    {B : ℝ} (hB : 0 ≤ B)
    (hW : piKWeightedSecondMoment ρ hρ ν K d ≤ ENNReal.ofReal B) :
    ∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2 ∂(bpTrajectoryTrunc ρ hρ ν K 1) ≤
      ENNReal.ofReal (B / ((1 - ρ⁻¹) * ρ⁻¹)) := by
  let L2 : ℝ≥0∞ := ∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2
    ∂(bpTrajectoryTrunc ρ hρ ν K 1)
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hcpi_pos : 0 < (1 - ρ⁻¹) * ρ⁻¹ := mul_pos (sub_pos.mpr hr1) (inv_pos.mpr hρ)
  have hcpi_ne0 : ENNReal.ofReal ((1 - ρ⁻¹) * ρ⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hcpi_pos).ne'
  have hpi_ge := piK_one_lower hρ hρ1 hK
  have hterm_le : ENNReal.ofReal ((1 - ρ⁻¹) * ρ⁻¹) * L2 ≤
      piKWeightedSecondMoment ρ hρ ν K d := by
    have h1 : ENNReal.ofReal ((1 - ρ⁻¹) * ρ⁻¹) * L2 ≤
        ENNReal.ofReal (piK ρ K 1) * L2 :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hpi_ge) le_rfl
    have h2 : ENNReal.ofReal (piK ρ K 1) * L2 ≤
        piKWeightedSecondMoment ρ hρ ν K d := by
      unfold piKWeightedSecondMoment
      exact le_tsum (fun i : ℕ => ENNReal.ofReal (piK ρ K i) *
        ∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2
          ∂(bpTrajectoryTrunc ρ hρ ν K i)) 1
    exact h1.trans h2
  have hprod_fin : ENNReal.ofReal ((1 - ρ⁻¹) * ρ⁻¹) * L2 ≤ ENNReal.ofReal B :=
    hterm_le.trans hW
  have hfinite : L2 ≠ ⊤ := by
    intro htop
    have hprod_top : ENNReal.ofReal ((1 - ρ⁻¹) * ρ⁻¹) * L2 = ⊤ := by
      rw [htop]
      exact ENNReal.mul_top hcpi_ne0
    rw [hprod_top] at hprod_fin
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hprod_fin)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_fin
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcpi_pos.le,
    ENNReal.toReal_ofReal hB] at hto
  change L2 ≤ ENNReal.ofReal (B / ((1 - ρ⁻¹) * ρ⁻¹))
  rw [← ENNReal.ofReal_toReal hfinite]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hcpi_pos]
  linarith

/-- **Type-1 truncated first moment.** Along the `4A-3` truncation horizon `K = ⌈c log d⌉`,
there is a fixed `c₁ > 0` such that for all large `d`, the expected truncated generation at
depth `d + 1`, started from one particle of type `1`, is at least `c₁`. -/
theorem eventually_type_one_bpRowMass_ge {ρ t C c : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (ht : 1 ≤ t) (htρ : t < ρ) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρ ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal c₁ ≤
        bpRowMass ρ hρ ν (⌈c * Real.log d⌉₊) (d + 1) 1 := by
  obtain ⟨J0, hJ1, htail⟩ := exists_piK_tail_bound (ρ := ρ) (t := t) (C := C) hρ ht htρ hC0
  obtain ⟨c₁, hc₁pos, hlower⟩ :=
    bpRowMass_type_one_lower_const (ρ := ρ) hρ hν_summ hm_pos hρν J0
  refine ⟨c₁, hc₁pos, ?_⟩
  have hfirst := piKWeightedFirstMoment_ge_quarter (ρ := ρ) (t := t) (C := C) (c := c)
    hρ ν ht htρ hC0 hc hclog hC hfin hν_summ hρν hm_pos hcrit
  have hKt := tendsto_ceil_const_mul_log_atTop hc
  have hJK : ∀ᶠ d : ℕ in atTop, J0 ≤ ⌈c * Real.log d⌉₊ :=
    hKt.eventually (eventually_ge_atTop J0)
  filter_upwards [hfirst, hJK, eventually_ge_atTop (1 : ℕ)] with d hfirst_d hJK_d hd1
  have hprefix := piKWeightedFirstMoment_prefix_ge (ρ := ρ) hρ hν_summ hρν
    ht htρ hC0 hC hJK_d hJ1 hd1 hfirst_d htail
  exact hlower hJ1 hJK_d hprefix

/-- **Type-1 truncated second moment.** Dividing the `π_K`-weighted second-moment bound
by the uniform lower bound on `π_K(1)` gives an `O(d log d)` bound for the generation-`(d+1)`
truncated population started from type `1`. -/
theorem eventually_type_one_second_moment_le {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ d : ℕ in atTop,
      (∫⁻ Z, ((Z (d + 1)).length : ℝ≥0∞) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log d⌉₊) 1)
        ≤ ENNReal.ofReal (C₁ * (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ))))) ∧
      (∫ Z, ((Z (d + 1)).length : ℝ) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log d⌉₊) 1)
        ≤ C₁ * (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ)))) := by
  have hρ1 : 1 < ρ := by rw [hρ]; linarith
  let Dcoef : ℝ := C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2)
  let Ecoef : ℝ := C ^ 2 / (1 - t ^ 2 / ρ)
  let Kc : ℝ := 1 + Ecoef + Dcoef * (c + 2)
  have hD0 : 0 ≤ Dcoef := by
    dsimp only [Dcoef]
    have hmax : 0 ≤ max 1 (κ ^ 2) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hE0 : 0 ≤ Ecoef := by
    dsimp only [Ecoef]
    have hratio : t ^ 2 / ρ < 1 := (div_lt_one hρpos).mpr ht2
    exact div_nonneg (sq_nonneg C) (by linarith)
  have hc2 : 0 ≤ c + 2 := by linarith
  have hKc_nonneg : 0 ≤ Kc := by
    dsimp only [Kc]
    have hprod : 0 ≤ Dcoef * (c + 2) := mul_nonneg hD0 hc2
    linarith
  have hcpi_pos : 0 < (1 - ρ⁻¹) * ρ⁻¹ := by
    have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρpos.le
    have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
    exact mul_pos (sub_pos.mpr hr1) (inv_pos.mpr hρpos)
  let C₁ : ℝ := 3 * Kc / ((1 - ρ⁻¹) * ρ⁻¹)
  refine ⟨C₁, ?_, ?_⟩
  · dsimp only [C₁]
    have hnum : 0 < 3 * Kc := by
      have h1 : 0 ≤ Kc := hKc_nonneg
      nlinarith
    exact div_pos hnum hcpi_pos
  have hlog1 : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop 1)
  have hK1ev : ∀ᶠ d : ℕ in atTop, 1 ≤ ⌈c * Real.log d⌉₊ :=
    (tendsto_ceil_const_mul_log_atTop hc).eventually (eventually_ge_atTop 1)
  filter_upwards [hlog1, eventually_ge_atTop (1 : ℕ), hK1ev] with d hlogd hd1 hK1
  set K : ℕ := ⌈c * Real.log d⌉₊ with hKdef
  have hlogd0 : 0 ≤ Real.log (d : ℝ) := by linarith
  have hKle_d : ((K + 1 : ℕ) : ℝ) ≤ (c + 2) * Real.log (d : ℝ) := by
    have hceil : ((K : ℕ) : ℝ) < c * Real.log d + 1 := by
      rw [hKdef]
      exact Nat.ceil_lt_add_one (mul_nonneg hc.le hlogd0)
    have hcs : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rw [hcs]
    have hc0 : 0 ≤ c := hc.le
    have hdiff : (c + 2) * Real.log d - (c * Real.log d + 1 + 1)
        = 2 * (Real.log d - 1) := by ring
    have hnn : 0 ≤ 2 * (Real.log d - 1) := by
      have : 0 ≤ Real.log d - 1 := by linarith
      positivity
    linarith
  have hlog_le : Real.log (d : ℝ) ≤ Real.log (((d + 1 : ℕ) : ℝ)) := by
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hle : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
    exact Real.log_le_log hdpos hle
  have hlogD1 : 1 ≤ Real.log (((d + 1 : ℕ) : ℝ)) := le_trans hlogd hlog_le
  have hKleD : ((K + 1 : ℕ) : ℝ) ≤ (c + 2) * Real.log (((d + 1 : ℕ) : ℝ)) :=
    hKle_d.trans (mul_le_mul_of_nonneg_left hlog_le hc2)
  have hmon := piKWeightedSecondMoment_le_dlogd (ρ := ρ) (t := t) (C := C) ν K
    hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0
    hC hν_summ hρν hm_pos hcrit (d + 1)
  have hEnv := second_envelope_bound (d := d + 1) (by omega) hlogD1 hD0 hE0 hc.le
    (K := K) (hKc := rfl) hKleD
  have hWle : piKWeightedSecondMoment ρ hρpos ν K (d + 1) ≤
      ENNReal.ofReal (3 * (Kc * (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ))))) :=
    hmon.trans hEnv
  have hX_nonneg : 0 ≤ 3 * (Kc * (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ)))) := by
    have hDnonneg : 0 ≤ ((d + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hlogD_nonneg : 0 ≤ Real.log (((d + 1 : ℕ) : ℝ)) := by linarith
    positivity
  have hL2le := type_one_lintegral_length_sq_le_of_weighted hρpos hρ1 ν
    (K := K) (d := d + 1) hK1 hX_nonneg hWle
  have hL2_target : ∫⁻ Z, ((Z (d + 1)).length : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν K 1) ≤
      ENNReal.ofReal (C₁ * (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ)))) := by
    have heq : (3 * (Kc * (((d + 1 : ℕ) : ℝ) *
        Real.log (((d + 1 : ℕ) : ℝ))))) / ((1 - ρ⁻¹) * ρ⁻¹)
        = C₁ * (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ))) := by
      dsimp only [C₁]
      ring
    rwa [heq] at hL2le
  refine ⟨hL2_target, ?_⟩
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL2le
  have hBdiv_nonneg : 0 ≤ (3 * (Kc * (((d + 1 : ℕ) : ℝ) *
      Real.log (((d + 1 : ℕ) : ℝ))))) / ((1 - ρ⁻¹) * ρ⁻¹) :=
    div_nonneg hX_nonneg hcpi_pos.le
  rw [ENNReal.toReal_ofReal hBdiv_nonneg] at hto
  show ∫ Z, ((Z (d + 1)).length : ℝ) ^ 2
      ∂(bpTrajectoryTrunc ρ hρpos ν K 1) ≤ C₁ *
        (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ)))
  calc ∫ Z, ((Z (d + 1)).length : ℝ) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν K 1)
      = (∫⁻ Z, ((Z (d + 1)).length : ℝ≥0∞) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν K 1)).toReal :=
        integral_length_sq_bpTrajectoryTrunc ρ hρpos ν K 1 (d + 1)
    _ ≤ (3 * (Kc * (((d + 1 : ℕ) : ℝ) *
          Real.log (((d + 1 : ℕ) : ℝ))))) / ((1 - ρ⁻¹) * ρ⁻¹) := hto
    _ = C₁ * (((d + 1 : ℕ) : ℝ) * Real.log (((d + 1 : ℕ) : ℝ))) := by
        dsimp only [C₁]
        ring

/-- Truncated survival probability as a real-measure event. -/
private lemma survTruncE_eq_measureReal {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (K d i : ℕ) :
    (survTruncE ρ hρ ν K d [i]).toReal =
      (bpTrajectoryTrunc ρ hρ ν K i).real {Z : ℕ → List ℕ | Z d ≠ []} := by
  rw [measureReal_def]
  have hset : {Z : ℕ → List ℕ | Z d ≠ []} =
      {Z : ℕ → List ℕ | (Z d).length ≠ 0} := by
    ext Z
    simp [List.length_eq_zero_iff]
  have hE : survTruncE ρ hρ ν K d [i] =
      bpTrajectoryTrunc ρ hρ ν K i {Z : ℕ → List ℕ | Z d ≠ []} := by
    unfold survTruncE bpTrajectoryTrunc
    rw [hset, measure_set_length_ne_zero_eq_lint]
  rw [hE]

/-- **Type-1 survival lower bound.** Combining the type-1 first-moment lower bound with
the `O(d log d)` second-moment bound and Cauchy–Schwarz gives
`survReal D 1 ≥ c / (D log D)` eventually for a fixed `c > 0`. -/
theorem eventually_survReal_type_one_ge {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρpos ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ D : ℕ in atTop,
      c' / ((D : ℝ) * Real.log (D : ℝ)) ≤ survReal ρ hρpos ν D 1 := by
  have hρ1 : 1 < ρ := by rw [hρ]; linarith
  have htρ : t < ρ := by rw [hρ]; linarith
  obtain ⟨c1, hc1pos, hA⟩ := eventually_type_one_bpRowMass_ge (ρ := ρ) (t := t)
    (C := C) (c := c) hρpos ν ht htρ hC0 hc hclog hC hfin hν_summ hρν hm_pos hcrit
  obtain ⟨C1, hC1pos, hB⟩ := eventually_type_one_second_moment_le ν hm hρ hρpos ht1 ht ht2
    hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0 hc hC hν_summ hρν hm_pos hcrit
  refine ⟨c1 ^ 2 / C1, by positivity, ?_⟩
  have hlog1 : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop 1)
  have hQ : ∀ᶠ d : ℕ in atTop,
      (c1 ^ 2 / C1) /
          ((((d + 1 : ℕ) : ℝ)) * Real.log (((d + 1 : ℕ) : ℝ)))
        ≤ survReal ρ hρpos ν (d + 1) 1 := by
    filter_upwards [hA, hB, hlog1, eventually_ge_atTop (1 : ℕ)] with d hA_d hB_d hlogd hd1
    set K : ℕ := ⌈c * Real.log d⌉₊ with hKdef
    set Xval : ℝ := (((d + 1 : ℕ) : ℝ)) * Real.log (((d + 1 : ℕ) : ℝ)) with hXval
    let μtr : Measure (ℕ → List ℕ) := bpTrajectoryTrunc ρ hρpos ν K 1
    have : IsProbabilityMeasure μtr := by
      constructor
      dsimp only [μtr]
      unfold bpTrajectoryTrunc
      exact measure_univ
    have hlog_le : Real.log (d : ℝ) ≤ Real.log (((d + 1 : ℕ) : ℝ)) := by
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hle : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
      exact Real.log_le_log hdpos hle
    have hlogD1 : 1 ≤ Real.log (((d + 1 : ℕ) : ℝ)) := le_trans hlogd hlog_le
    have hXpos : 0 < Xval := by
      dsimp only [Xval]
      have hDpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      positivity
    have hBpos : 0 < C1 * Xval := mul_pos hC1pos hXpos
    -- lower bound on the single-type first moment
    have hrow_fin : bpRowMass ρ hρpos ν K (d + 1) 1 ≠ ⊤ := by
      have hrow := tsum_urnMatrixPowTrunc_le_rowBound (ρ := ρ) (t := t) (C := C)
        hρpos ν K hC (d + 1) 1
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa [bpRowMass] using hrow)
    have hInt_ge : c1 ≤ ∫ Z, ((Z (d + 1)).length : ℝ) ∂μtr := by
      have hto := ENNReal.toReal_mono hrow_fin hA_d
      rw [ENNReal.toReal_ofReal hc1pos.le] at hto
      rw [show (∫ Z, ((Z (d + 1)).length : ℝ) ∂μtr) =
          (bpRowMass ρ hρpos ν K (d + 1) 1).toReal by
        dsimp only [μtr]
        exact integral_length_bpTrajectoryTrunc ρ hρpos ν K 1 (d + 1)]
      exact hto
    -- integrability and Cauchy-Schwarz (Paley-Zygmund)
    have hL2_bound : ∫⁻ Z, ((Z (d + 1)).length : ℝ≥0∞) ^ 2 ∂μtr ≤
        ENNReal.ofReal (C1 * Xval) := by
      have h := hB_d.1
      simpa [K, Xval, μtr] using h
    have hIntSq_bound : ∫ Z, ((Z (d + 1)).length : ℝ) ^ 2 ∂μtr ≤ C1 * Xval := by
      have h := hB_d.2
      simpa [K, Xval, μtr] using h
    have hL2_fin : ∫⁻ Z, ((Z (d + 1)).length : ℝ≥0∞) ^ 2 ∂μtr < ⊤ :=
      lt_of_le_of_lt hL2_bound ENNReal.ofReal_lt_top
    have hint_sq : Integrable (fun Z : ℕ → List ℕ => ((Z (d + 1)).length : ℝ) ^ 2) μtr := by
      simpa [μtr] using integrable_length_sq_bpTrajectoryTrunc ρ hρpos ν K 1 (d + 1) hL2_fin
    have hPZ := sq_integral_le_meas_mul_sq_integral (μ := μtr)
      (X := fun Z : ℕ → List ℕ => ((Z (d + 1)).length : ℝ))
      (measurable_bpLengthReal (d + 1)) (fun Z => Nat.cast_nonneg _) hint_sq
    let P : ℝ := μtr.real {Z : ℕ → List ℕ | 0 < ((Z (d + 1)).length : ℝ)}
    have hPZ' : (∫ Z, ((Z (d + 1)).length : ℝ) ∂μtr) ^ 2 ≤
        P * ∫ Z, ((Z (d + 1)).length : ℝ) ^ 2 ∂μtr := by
      simpa [P] using hPZ
    have hP_nonneg : 0 ≤ P := measureReal_nonneg
    have hc1sq : c1 ^ 2 ≤ (∫ Z, ((Z (d + 1)).length : ℝ) ∂μtr) ^ 2 := by
      have h := mul_self_le_mul_self hc1pos.le hInt_ge
      simpa [sq] using h
    have hc1sq_PB : c1 ^ 2 ≤ P * (C1 * Xval) := by
      calc c1 ^ 2
          ≤ (∫ Z, ((Z (d + 1)).length : ℝ) ∂μtr) ^ 2 := hc1sq
        _ ≤ P * ∫ Z, ((Z (d + 1)).length : ℝ) ^ 2 ∂μtr := hPZ'
        _ ≤ P * (C1 * Xval) := mul_le_mul_of_nonneg_left hIntSq_bound hP_nonneg
    have hP_ge : c1 ^ 2 / (C1 * Xval) ≤ P := by
      rw [div_le_iff₀ hBpos]
      exact hc1sq_PB
    -- compare truncated survival to full survival
    have hP_eq : P = (survTruncE ρ hρpos ν K (d + 1) [1]).toReal := by
      have hset : {Z : ℕ → List ℕ | 0 < ((Z (d + 1)).length : ℝ)} =
          {Z : ℕ → List ℕ | Z (d + 1) ≠ []} := by
        ext Z
        constructor
        · intro h hzero
          simp only [Set.mem_ofPred_eq] at h
          rw [hzero] at h
          norm_num at h
        · intro hne
          have hlenne : (Z (d + 1)).length ≠ 0 := by
            simpa [List.length_eq_zero_iff] using hne
          exact_mod_cast Nat.pos_of_ne_zero hlenne
      dsimp only [P, μtr]
      rw [hset, ← survTruncE_eq_measureReal hρpos ν K (d + 1) 1]
    have hP_le_surv : P ≤ survReal ρ hρpos ν (d + 1) 1 := by
      rw [hP_eq]
      have hdomE := (surv_trunc_dom_full ρ hρpos ν K (d + 1)).2 [1] [1]
        (List.Sublist.refl [1])
      have hto := ENNReal.toReal_mono
        (survFullE_ne_top ρ hρpos ν (d + 1) [1]) hdomE
      simpa [survReal] using hto
    have hfrac_eq : c1 ^ 2 / (C1 * Xval) = (c1 ^ 2 / C1) / Xval := by
      field_simp [hC1pos.ne', hXpos.ne']
    rw [← hfrac_eq]
    exact hP_ge.trans hP_le_surv
  -- shift `d` to `D = d + 1`
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hQ
  refine ⟨N + 1, fun D hD => ?_⟩
  have hdN : N ≤ D - 1 := by omega
  have h := hN (D - 1) hdN
  have hDeq : D - 1 + 1 = D := by omega
  simpa [hDeq] using h

/-! ### Milestone 4A-5: type-1 truncated volume bounds -/

/-- Total truncated generation volume `∑_{d < D} |Z_d|` of a branching trajectory. -/
@[expose] noncomputable def bpVolume (D : ℕ) (Z : ℕ → List ℕ) : ℕ :=
  ∑ d ∈ Finset.range D, (Z d).length

lemma measurable_bpVolumeReal (D : ℕ) :
    Measurable fun Z : ℕ → List ℕ => ((bpVolume D Z : ℕ) : ℝ) := by
  have hEq : (fun Z : ℕ → List ℕ => ((bpVolume D Z : ℕ) : ℝ)) =
      fun Z => ∑ d ∈ Finset.range D, ((Z d).length : ℝ) := by
    funext Z
    simp [bpVolume, Nat.cast_sum]
  rw [hEq]
  exact Finset.measurable_sum _ fun d _ =>
    (Measurable.of_discrete (f := fun L : List ℕ => ((L.length : ℕ) : ℝ))).comp
      (measurable_pi_apply d)

lemma measurable_bpVolumeSqReal (D : ℕ) :
    Measurable fun Z : ℕ → List ℕ => ((bpVolume D Z : ℕ) : ℝ) ^ 2 :=
  (measurable_bpVolumeReal D).pow_const 2

/-- Truncated expectation matrix rows are monotone in the truncation level. -/
private lemma urnMatrixTrunc_mono_level {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {K1 K2 : ℕ} (hK : K1 ≤ K2) {i k : ℕ} (hi : i ≤ K1) (hk : k ≤ K1) :
    urnMatrixTrunc ρ hρ ν K1 i k ≤ urnMatrixTrunc ρ hρ ν K2 i k := by
  unfold urnMatrixTrunc
  rw [ite_eq_left ⟨hi, hk⟩]
  rw [ite_eq_left ⟨le_trans hi hK, le_trans hk hK⟩]

/-- Truncated row masses are monotone in the truncation level. -/
private lemma bpRowMass_mono_trunc {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {K1 K2 : ℕ} (hK : K1 ≤ K2) :
    ∀ (d i : ℕ), i ≤ K1 →
      bpRowMass ρ hρ ν K1 d i ≤ bpRowMass ρ hρ ν K2 d i := by
  intro d
  induction d with
  | zero =>
    intro i _
    have h0 : ∀ (K j : ℕ), bpRowMass ρ hρ ν K 0 j = 1 := by
      intro K j
      unfold bpRowMass
      simp only [urnMatrixPowTrunc_zero]
      rw [tsum_eq_single j]
      · simp
      · intro k hk
        simp [show ¬ j = k from fun h => hk h.symm]
    rw [h0, h0]
  | succ r ih =>
    intro i hi
    rw [bpRowMass_succ, bpRowMass_succ]
    refine tsum_le_tsum fun k => ?_
    by_cases hk : k ≤ K1
    · have hM := urnMatrixTrunc_mono_level hρ ν hK hi hk
      have hrow := ih k hk
      exact mul_le_mul' hM hrow
    · have hzeroM : urnMatrixTrunc ρ hρ ν K1 i k = 0 := by
        unfold urnMatrixTrunc
        rw [ite_eq_right (fun h => hk h.2)]
      rw [hzeroM, zero_mul]
      exact zero_le

/-- Type-`1` second-moment lintegral bound at a fixed truncation level `K`. -/
private lemma type_one_lintegral_length_sq_le_fixedK {m m₂ t ρ κ k1 a C : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    {K d : ℕ} (hK : 1 ≤ K) :
    ∫⁻ Z, ((Z d).length : ℝ≥0∞) ^ 2 ∂(bpTrajectoryTrunc ρ hρpos ν K 1) ≤
      ENNReal.ofReal
        ((1 + (d : ℝ) * (C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2)) *
            ((K + 1 : ℕ) : ℝ) + C ^ 2 / (1 - t ^ 2 / ρ)) /
          ((1 - ρ⁻¹) * ρ⁻¹)) := by
  have hρ1 : 1 < ρ := by rw [hρ]; linarith
  let Dcoef : ℝ := C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2)
  let Ecoef : ℝ := C ^ 2 / (1 - t ^ 2 / ρ)
  let B : ℝ := 1 + (d : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ) + Ecoef
  have hD0 : 0 ≤ Dcoef := by
    dsimp only [Dcoef]
    have hmax : 0 ≤ max 1 (κ ^ 2) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hE0 : 0 ≤ Ecoef := by
    dsimp only [Ecoef]
    have hratio : t ^ 2 / ρ < 1 := (div_lt_one hρpos).mpr ht2
    exact div_nonneg (sq_nonneg C) (by linarith)
  have hB_nonneg : 0 ≤ B := by
    dsimp only [B]
    have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have hK0 : 0 ≤ ((K + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hprod : 0 ≤ (d : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ) :=
      mul_nonneg (mul_nonneg hd0 hD0) hK0
    linarith
  have hmon := piKWeightedSecondMoment_le_dlogd (ρ := ρ) (t := t) (C := C) ν K
    hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0
    hC hν_summ hρν hm_pos hcrit d
  have hRHS_eq : (1 : ℝ≥0∞) + ((d : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal Dcoef * ((K + 1 : ℕ) : ℝ≥0∞)) + ENNReal.ofReal Ecoef =
      ENNReal.ofReal B := by
    have hKcast : ((K + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((K + 1 : ℕ) : ℝ) :=
      (ENNReal.ofReal_natCast (K + 1)).symm
    have hdcast : ((d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) :=
      (ENNReal.ofReal_natCast d).symm
    rw [hKcast, hdcast, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    have h12 : ENNReal.ofReal (1 : ℝ) +
          ENNReal.ofReal ((d : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ))) =
        ENNReal.ofReal (1 + (d : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ))) := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity)]
    rw [h12]
    have hpos : 0 ≤ 1 + (d : ℝ) * (Dcoef * ((K + 1 : ℕ) : ℝ)) := by positivity
    rw [← ENNReal.ofReal_add hpos hE0]
    congr 1
    dsimp only [B]
    ring
  have hWle : piKWeightedSecondMoment ρ hρpos ν K d ≤ ENNReal.ofReal B := by
    rw [← hRHS_eq]
    exact hmon
  have h := type_one_lintegral_length_sq_le_of_weighted hρpos hρ1 ν (K := K) (d := d)
    hK hB_nonneg hWle
  simpa [B, Dcoef, Ecoef] using h

/-- **Type-1 truncated volume second moment.** For `K = ⌈c log D⌉`,
`∫ (V_D^{(K)})² ≤ C D³ log D` eventually, with a uniform constant. -/
theorem eventually_type_one_bpVolume_sq_le {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ Cvol : ℝ, 0 < Cvol ∧ ∀ᶠ D : ℕ in atTop,
      (∫⁻ Z, (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)
        ≤ ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ)))) ∧
      (∫ Z, (((bpVolume D Z : ℕ) : ℝ)) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)
        ≤ Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
  have hρ1 : 1 < ρ := by rw [hρ]; linarith
  let Dcoef : ℝ := C ^ 2 * (2 * max 1 (κ ^ 2) * a ^ 2)
  let Ecoef : ℝ := C ^ 2 / (1 - t ^ 2 / ρ)
  let Kc : ℝ := 1 + Ecoef + Dcoef * (c + 2)
  have hD0 : 0 ≤ Dcoef := by
    dsimp only [Dcoef]
    have hmax : 0 ≤ max 1 (κ ^ 2) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hE0 : 0 ≤ Ecoef := by
    dsimp only [Ecoef]
    have hratio : t ^ 2 / ρ < 1 := (div_lt_one hρpos).mpr ht2
    exact div_nonneg (sq_nonneg C) (by linarith)
  have hc2 : 0 ≤ c + 2 := by linarith
  have hKc_nonneg : 0 ≤ Kc := by
    dsimp only [Kc]
    have hprod : 0 ≤ Dcoef * (c + 2) := mul_nonneg hD0 hc2
    linarith
  have hcpi_pos : 0 < (1 - ρ⁻¹) * ρ⁻¹ := by
    have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
    exact mul_pos (sub_pos.mpr hr1) (inv_pos.mpr hρpos)
  have hKc_pos : 0 < Kc := by
    dsimp only [Kc]
    have hprod : 0 ≤ Dcoef * (c + 2) := mul_nonneg hD0 hc2
    linarith
  let Cvol : ℝ := Kc / ((1 - ρ⁻¹) * ρ⁻¹)
  refine ⟨Cvol, ?_, ?_⟩
  · dsimp only [Cvol]
    exact div_pos hKc_pos hcpi_pos
  have hlog1 : ∀ᶠ D : ℕ in atTop, 1 ≤ Real.log (D : ℝ) :=
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop 1)
  have hK1ev : ∀ᶠ D : ℕ in atTop, 1 ≤ ⌈c * Real.log D⌉₊ :=
    (tendsto_ceil_const_mul_log_atTop hc).eventually (eventually_ge_atTop 1)
  filter_upwards [hlog1, eventually_ge_atTop (1 : ℕ), hK1ev] with D hlogD hD1 hK1
  set K : ℕ := ⌈c * Real.log D⌉₊ with hKdef
  have hlogD0 : 0 ≤ Real.log (D : ℝ) := by linarith
  have hKle : ((K + 1 : ℕ) : ℝ) ≤ (c + 2) * Real.log (D : ℝ) := by
    have hceil : ((K : ℕ) : ℝ) < c * Real.log D + 1 := by
      rw [hKdef]
      exact Nat.ceil_lt_add_one (mul_nonneg hc.le hlogD0)
    have hcs : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rw [hcs]
    have hdiff : (c + 2) * Real.log D - (c * Real.log D + 1 + 1)
        = 2 * (Real.log D - 1) := by ring
    have hnn : 0 ≤ 2 * (Real.log D - 1) := by
      have : 0 ≤ Real.log D - 1 := by linarith
      positivity
    linarith
  have hterm_bound : ∀ r ∈ Finset.range D,
      ∫⁻ Z, ((Z r).length : ℝ≥0∞) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν K 1)
        ≤ ENNReal.ofReal (Cvol * ((D : ℝ) * Real.log (D : ℝ))) := by
    intro r hr
    have hrD : r ≤ D := Nat.le_of_lt (Finset.mem_range.mp hr)
    have hrD' : (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast hrD
    have hr_nonneg : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hKpos : 0 ≤ ((K + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hstep := type_one_lintegral_length_sq_le_fixedK ν hm hρ hρpos ht1 ht ht2
      hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0 hC hν_summ hρν hm_pos hcrit
      (K := K) (d := r) hK1
    refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
    have hnum_le : 1 + (r : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ) + Ecoef ≤
        Kc * ((D : ℝ) * Real.log (D : ℝ)) := by
      have h1 : (1 : ℝ) ≤ 1 * ((D : ℝ) * Real.log (D : ℝ)) := by
        have hDnonneg : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
        have hprod : 1 ≤ (D : ℝ) * Real.log (D : ℝ) := by
          have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
          nlinarith
        simpa using hprod
      have h2 : Ecoef ≤ Ecoef * ((D : ℝ) * Real.log (D : ℝ)) := by
        have hprod : 1 ≤ (D : ℝ) * Real.log (D : ℝ) := by
          have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
          nlinarith
        nlinarith [hE0]
      have h3 : (r : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ) ≤
          Dcoef * (c + 2) * ((D : ℝ) * Real.log (D : ℝ)) := by
        have hKr : (r : ℝ) * ((K + 1 : ℕ) : ℝ) ≤
            (D : ℝ) * ((c + 2) * Real.log (D : ℝ)) := by
          exact mul_le_mul hrD' hKle hKpos (Nat.cast_nonneg D)
        calc (r : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ)
            = Dcoef * ((r : ℝ) * ((K + 1 : ℕ) : ℝ)) := by ring
          _ ≤ Dcoef * ((D : ℝ) * ((c + 2) * Real.log (D : ℝ))) :=
              mul_le_mul_of_nonneg_left hKr hD0
          _ = Dcoef * (c + 2) * ((D : ℝ) * Real.log (D : ℝ)) := by ring
      have hsum := add_le_add (add_le_add h1 h3) h2
      dsimp only [Kc]
      calc 1 + (r : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ) + Ecoef
          ≤ 1 * ((D : ℝ) * Real.log (D : ℝ)) +
              Dcoef * (c + 2) * ((D : ℝ) * Real.log (D : ℝ)) +
              Ecoef * ((D : ℝ) * Real.log (D : ℝ)) := hsum
        _ = (1 + Ecoef + Dcoef * (c + 2)) * ((D : ℝ) * Real.log (D : ℝ)) := by ring
    have hdiv_le : (1 + (r : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ) + Ecoef) /
        ((1 - ρ⁻¹) * ρ⁻¹) ≤ Cvol * ((D : ℝ) * Real.log (D : ℝ)) := by
      rw [div_le_iff₀ hcpi_pos]
      calc 1 + (r : ℝ) * Dcoef * ((K + 1 : ℕ) : ℝ) + Ecoef
          ≤ Kc * ((D : ℝ) * Real.log (D : ℝ)) := hnum_le
        _ = Cvol * ((D : ℝ) * Real.log (D : ℝ)) * ((1 - ρ⁻¹) * ρ⁻¹) := by
            dsimp only [Cvol]
            field_simp [hcpi_pos.ne']
        _ = (Cvol * ((D : ℝ) * Real.log (D : ℝ))) * ((1 - ρ⁻¹) * ρ⁻¹) := by ring
    simpa [Dcoef, Ecoef] using hdiv_le
  -- pointwise Chebyshev/Cauchy–Schwarz for the volume
  have hpoint : ∀ Z : ℕ → List ℕ,
      (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 ≤
        (D : ℝ≥0∞) * ∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞) ^ 2 := by
    intro Z
    have hreal : ((((bpVolume D Z : ℕ) : ℝ)) ^ 2) ≤
        (D : ℝ) * ∑ r ∈ Finset.range D, (((Z r).length : ℝ) ^ 2) := by
      have hsum_eq : (((bpVolume D Z : ℕ) : ℝ)) =
          ∑ r ∈ Finset.range D, (((Z r).length : ℝ)) := by
        simp [bpVolume, Nat.cast_sum]
      rw [hsum_eq]
      have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.range D)
        (f := fun r : ℕ => ((Z r).length : ℝ))
      simpa using hsq
    calc (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        = ENNReal.ofReal ((((bpVolume D Z : ℕ) : ℝ)) ^ 2) := by
            rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal
            ((D : ℝ) * ∑ r ∈ Finset.range D, (((Z r).length : ℝ) ^ 2)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = (D : ℝ≥0∞) * ∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞) ^ 2 := by
          have hsum_of : ENNReal.ofReal
                (∑ r ∈ Finset.range D, (((Z r).length : ℝ) ^ 2)) =
              ∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞) ^ 2 := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => sq_nonneg _)]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          have hDcast : (D : ℝ≥0∞) = ENNReal.ofReal (D : ℝ) := by simp
          rw [hDcast, ← hsum_of, ← ENNReal.ofReal_mul (Nat.cast_nonneg D)]
  have hmeasL2 : ∀ r ∈ Finset.range D,
      Measurable fun Z : ℕ → List ℕ => ((Z r).length : ℝ≥0∞) ^ 2 := by
    intro r _
    exact ((Measurable.of_discrete
      (f := fun L : List ℕ => (L.length : ℝ≥0∞))).comp (measurable_pi_apply r)).pow_const 2
  have hint_vol : ∫⁻ Z, (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
      ∂(bpTrajectoryTrunc ρ hρpos ν K 1) ≤
      ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
    let μ := bpTrajectoryTrunc ρ hρpos ν K 1
    have hmono := lintegral_mono (μ := μ) (fun Z => hpoint Z)
    have hsum_int : ∫⁻ Z, (∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞) ^ 2) ∂μ =
        ∑ r ∈ Finset.range D, ∫⁻ Z, ((Z r).length : ℝ≥0∞) ^ 2 ∂μ :=
      lintegral_finsetSum (Finset.range D) hmeasL2
    have hsum_meas : Measurable fun Z : ℕ → List ℕ =>
        ∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞) ^ 2 :=
      Finset.measurable_sum _ hmeasL2
    calc ∫⁻ Z, (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 ∂μ
        ≤ ∫⁻ Z, (D : ℝ≥0∞) *
            (∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞) ^ 2) ∂μ := hmono
      _ = (D : ℝ≥0∞) *
            ∫⁻ Z, (∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞) ^ 2) ∂μ :=
          lintegral_const_mul _ hsum_meas
      _ = (D : ℝ≥0∞) *
            ∑ r ∈ Finset.range D, ∫⁻ Z, ((Z r).length : ℝ≥0∞) ^ 2 ∂μ := by
          rw [hsum_int]
      _ ≤ (D : ℝ≥0∞) *
            ∑ _r ∈ Finset.range D,
              ENNReal.ofReal (Cvol * ((D : ℝ) * Real.log (D : ℝ))) := by
          refine mul_le_mul' le_rfl (Finset.sum_le_sum ?_)
          intro r hr
          have := hterm_bound r hr
          simpa [μ] using this
      _ = ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hcastD : (D : ℝ≥0∞) = ENNReal.ofReal (D : ℝ) := by simp
          have hDnn : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
          calc (D : ℝ≥0∞) * ((D : ℝ≥0∞) *
                ENNReal.ofReal (Cvol * ((D : ℝ) * Real.log (D : ℝ))))
              = (ENNReal.ofReal (D : ℝ) * ENNReal.ofReal (D : ℝ)) *
                  ENNReal.ofReal (Cvol * ((D : ℝ) * Real.log (D : ℝ))) := by
                  rw [hcastD]
                  exact (mul_assoc _ _ _).symm
            _ = ENNReal.ofReal ((D : ℝ) * (D : ℝ)) *
                  ENNReal.ofReal (Cvol * ((D : ℝ) * Real.log (D : ℝ))) := by
                  rw [← ENNReal.ofReal_mul hDnn]
            _ = ENNReal.ofReal (((D : ℝ) * (D : ℝ)) *
                  (Cvol * ((D : ℝ) * Real.log (D : ℝ)))) := by
                  rw [← ENNReal.ofReal_mul (mul_nonneg hDnn hDnn)]
            _ = ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
                  congr 1
                  ring
  have hInt_real_eq : ∫ Z, (((bpVolume D Z : ℕ)) : ℝ) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν K 1) =
      (∫⁻ Z, (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν K 1)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun Z : ℕ → List ℕ => sq_nonneg (((bpVolume D Z : ℕ)) : ℝ))
      (measurable_bpVolumeSqReal D).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun Z => ?_
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine ⟨by simpa [K] using hint_vol, ?_⟩
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hint_vol
  rw [ENNReal.toReal_ofReal (by
    have hCvol_nn : 0 ≤ Cvol := div_nonneg hKc_nonneg hcpi_pos.le
    have hDnn : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
    have hlog_nn : 0 ≤ Real.log (D : ℝ) := hlogD0
    have hD3 : 0 ≤ (D : ℝ) ^ 3 := pow_nonneg hDnn 3
    positivity)] at hto
  rw [hInt_real_eq]
  simpa [K] using hto

/-- Integrability of the generation-`d` population for a single truncated type. -/
private lemma integrable_length_bpTrajectoryTrunc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K i d : ℕ) (hfin : bpRowMass ρ hρ ν K d i ≠ ⊤) :
    Integrable (fun Z : ℕ → List ℕ => ((Z d).length : ℝ))
      (bpTrajectoryTrunc ρ hρ ν K i) := by
  refine ⟨(measurable_bpLengthReal d).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z : ℕ → List ℕ =>
    Nat.cast_nonneg (Z d).length)]
  have hcongr : (fun Z : ℕ → List ℕ => ENNReal.ofReal (((Z d).length : ℕ) : ℝ)) =
      fun Z : ℕ → List ℕ => ((Z d).length : ℝ≥0∞) := by
    funext Z
    exact ENNReal.ofReal_natCast (Z d).length
  rw [hcongr, bpTrajectoryTrunc_length]
  simpa [bpRowMass] using lt_top_iff_ne_top.mpr hfin

/-- **Type-1 truncated volume first moment.** For `K = ⌈c log D⌉`, eventually
`E_1[V_D^{(K)}] ≥ c' D` for a uniform `c' > 0`. -/
theorem eventually_type_one_bpVolume_first_moment_ge {ρ t C c : ℝ} (hρpos : 0 < ρ)
    (ν : PMF ℕ) (ht : 1 ≤ t) (htρ : t < ρ) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρpos ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ D : ℕ in atTop,
      c' * (D : ℝ) ≤
        ∫ Z, (((bpVolume D Z : ℕ) : ℝ))
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) := by
  obtain ⟨c1, hc1pos, hA⟩ := eventually_type_one_bpRowMass_ge (ρ := ρ) (t := t)
    (C := C) (c := c) hρpos ν ht htρ hC0 hc hclog hC hfin hν_summ hρν hm_pos hcrit
  have hA' := Filter.eventually_atTop.mp hA
  obtain ⟨N, hN⟩ := hA'
  have hK1ev : ∀ᶠ d : ℕ in atTop, 1 ≤ ⌈c * Real.log d⌉₊ :=
    (tendsto_ceil_const_mul_log_atTop hc).eventually (eventually_ge_atTop 1)
  obtain ⟨NK, hNK⟩ := Filter.eventually_atTop.mp hK1ev
  let L : ℕ := max (max N NK) 1
  have hL_ge_N : N ≤ L := le_trans (le_max_left N NK) (le_max_left _ _)
  have hL_ge_NK : NK ≤ L := le_trans (le_max_right N NK) (le_max_left _ _)
  have hL1 : 1 ≤ L := le_max_right _ _
  refine ⟨c1 / 2, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 * (L + 2) + 2, fun D hD => ?_⟩
  set K : ℕ := ⌈c * Real.log D⌉₊ with hKdef
  have hK_mem : 1 ≤ K := by
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hlogD_nonneg : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
    have hneg : 0 < c * Real.log (D : ℝ) := by
      rcases lt_or_eq_of_le hlogD_nonneg with hlt | heq
      · positivity
      · exfalso
        -- D > 1 since D > 2*(L+2)+2 ≥ 4, so log D > 0
        have hDgt1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 1 < D)
        have := Real.log_pos hDgt1
        linarith
    exact Nat.ceil_pos.mpr hneg
  -- integral of volume = sum of generation means
  have hInt_eq : ∫ Z, (((bpVolume D Z : ℕ) : ℝ))
        ∂(bpTrajectoryTrunc ρ hρpos ν K 1) =
      ∑ r ∈ Finset.range D,
        (bpRowMass ρ hρpos ν K r 1).toReal := by
    have hfun_eq : (fun Z : ℕ → List ℕ => (((bpVolume D Z : ℕ) : ℝ))) =
        fun Z => ∑ r ∈ Finset.range D, ((Z r).length : ℝ) := by
      funext Z
      simp [bpVolume, Nat.cast_sum]
    rw [hfun_eq]
    rw [MeasureTheory.integral_finsetSum (Finset.range D)]
    · refine Finset.sum_congr rfl fun r _ => ?_
      exact integral_length_bpTrajectoryTrunc ρ hρpos ν K 1 r
    · intro r _
      have hrow := tsum_urnMatrixPowTrunc_le_rowBound (ρ := ρ) (t := t) (C := C)
        hρpos ν K hC r 1
      have hfinr : bpRowMass ρ hρpos ν K r 1 ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa [bpRowMass] using hrow)
      exact integrable_length_bpTrajectoryTrunc ρ hρpos ν K 1 r hfinr
  rw [hInt_eq]
  -- lower bound on the sum over generations r = m + 1 for m in [L, D-2]
  have hsum_lower : ∑ r ∈ Finset.Icc (L + 1) (D - 1),
        (bpRowMass ρ hρpos ν K r 1).toReal ≥
      ((D - 1 - (L + 1) + 1 : ℕ) : ℝ) * c1 := by
    have hterm : ∀ r ∈ Finset.Icc (L + 1) (D - 1),
        c1 ≤ (bpRowMass ρ hρpos ν K r 1).toReal := by
      intro r hr
      obtain ⟨hrlo, hrhi⟩ := Finset.mem_Icc.mp hr
      have hm_lo : L ≤ r - 1 := by omega
      have hm_hi : r - 1 ≤ D - 2 := by omega
      let m : ℕ := r - 1
      have hmN : N ≤ m := le_trans hL_ge_N hm_lo
      have hmNK : NK ≤ m := le_trans hL_ge_NK hm_lo
      have hm1 : 1 ≤ m := le_trans hL1 hm_lo
      have hA_m := hN m hmN
      have hK_m1 : 1 ≤ ⌈c * Real.log m⌉₊ := hNK m hmNK
      have hm_le_D : m ≤ D := by omega
      have hlogm_le : Real.log (m : ℝ) ≤ Real.log (D : ℝ) := by
        have hpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hle : (m : ℝ) ≤ (D : ℝ) := by exact_mod_cast hm_le_D
        exact Real.log_le_log hpos hle
      have hKmK : ⌈c * Real.log m⌉₊ ≤ K := by
        rw [hKdef]
        exact Nat.ceil_mono (mul_le_mul_of_nonneg_left hlogm_le hc.le)
      have hm_trunc := bpRowMass_mono_trunc hρpos ν hKmK (m + 1) 1 hK_m1
      have hrm : m + 1 = r := by omega
      rw [← hrm]
      have hrow_le : ENNReal.ofReal c1 ≤ bpRowMass ρ hρpos ν K (m + 1) 1 :=
        hA_m.trans hm_trunc
      have hrow := tsum_urnMatrixPowTrunc_le_rowBound (ρ := ρ) (t := t) (C := C)
        hρpos ν K hC (m + 1) 1
      have hfinr : bpRowMass ρ hρpos ν K (m + 1) 1 ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa [bpRowMass] using hrow)
      have hto := ENNReal.toReal_mono hfinr hrow_le
      simpa [ENNReal.toReal_ofReal hc1pos.le] using hto
    calc ∑ r ∈ Finset.Icc (L + 1) (D - 1),
          (bpRowMass ρ hρpos ν K r 1).toReal
        = ∑ _r ∈ Finset.Icc (L + 1) (D - 1), c1 +
            ∑ r ∈ Finset.Icc (L + 1) (D - 1),
              ((bpRowMass ρ hρpos ν K r 1).toReal - c1) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            ring
      _ ≥ ∑ _r ∈ Finset.Icc (L + 1) (D - 1), c1 := by
            have hnn : 0 ≤ ∑ r ∈ Finset.Icc (L + 1) (D - 1),
                ((bpRowMass ρ hρpos ν K r 1).toReal - c1) :=
              Finset.sum_nonneg fun r hr => sub_nonneg.mpr (hterm r hr)
            linarith
      _ = ((D - 1 - (L + 1) + 1 : ℕ) : ℝ) * c1 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.Icc (L + 1) (D - 1)).card =
                D - 1 - (L + 1) + 1 := by
              rw [Nat.card_Icc]
              omega
            rw [hcard]
  have hsum_le_range : ∑ r ∈ Finset.Icc (L + 1) (D - 1),
        (bpRowMass ρ hρpos ν K r 1).toReal ≤
      ∑ r ∈ Finset.range D, (bpRowMass ρ hρpos ν K r 1).toReal := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro r hr
      have := (Finset.mem_Icc.mp hr).2
      exact Finset.mem_range.mpr (by omega)
    · intro r _ _
      exact ENNReal.toReal_nonneg
  have hcard_ge : ((D - 1 - (L + 1) + 1 : ℕ) : ℝ) ≥ (D : ℝ) / 2 := by
    have hnat : D ≤ 2 * (D - 1 - (L + 1) + 1) := by omega
    have hreal : (D : ℝ) ≤ 2 * ((D - 1 - (L + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hmul_ge : (D : ℝ) / 2 * c1 ≤
      ∑ r ∈ Finset.range D, (bpRowMass ρ hρpos ν K r 1).toReal := by
    calc (D : ℝ) / 2 * c1
        ≤ ((D - 1 - (L + 1) + 1 : ℕ) : ℝ) * c1 :=
          mul_le_mul_of_nonneg_right hcard_ge hc1pos.le
      _ ≤ ∑ r ∈ Finset.Icc (L + 1) (D - 1),
            (bpRowMass ρ hρpos ν K r 1).toReal := hsum_lower
      _ ≤ ∑ r ∈ Finset.range D, (bpRowMass ρ hρpos ν K r 1).toReal := hsum_le_range
  calc (c1 / 2) * (D : ℝ) = (D : ℝ) / 2 * c1 := by ring
    _ ≤ ∑ r ∈ Finset.range D, (bpRowMass ρ hρpos ν K r 1).toReal := hmul_ge

/-! ### Milestone 4C-1: finite-product Chebyshev bound -/

/-- **I.i.d. Chebyshev lower-tail bound.** For `M` independent copies of the type-`1`
truncated process, if the single-copy truncated volume has mean at least `c D` and second
moment at most `C D³ log D`, then the sum is at least `c M D / 2` except with probability
at most `4 C D log D / (c² M)`. -/
private lemma chebyshev_iid_bpVolume {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {K D M : ℕ} (hM : 0 < M) (hD : 0 < D) {c C : ℝ} (hc : 0 < c)
    (hmean : c * (D : ℝ) ≤
      ∫ Z, (((bpVolume D Z : ℕ) : ℝ))
        ∂(bpTrajectoryTrunc ρ hρ ν K 1))
    (hmem : MemLp (fun Z : ℕ → List ℕ => (((bpVolume D Z : ℕ) : ℝ))) 2
      (bpTrajectoryTrunc ρ hρ ν K 1))
    (hsq : (∫ Z, ((((bpVolume D Z : ℕ) : ℝ)) ^ 2)
        ∂(bpTrajectoryTrunc ρ hρ ν K 1)) ≤ C * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) :
    (Measure.pi (fun _ : Fin M => bpTrajectoryTrunc ρ hρ ν K 1)).real
      {ω : Fin M → (ℕ → List ℕ) |
        (∑ j : Fin M, (((bpVolume D (ω j) : ℕ) : ℝ))) ≤
          (c * (M : ℝ) * (D : ℝ)) / 2}
      ≤ 4 * C * (D : ℝ) * Real.log (D : ℝ) / (c ^ 2 * (M : ℝ)) := by
  let μ1 : Measure (ℕ → List ℕ) := bpTrajectoryTrunc ρ hρ ν K 1
  let Ω := Fin M → (ℕ → List ℕ)
  let μM : Measure Ω := Measure.pi (fun _ : Fin M => μ1)
  let V : (ℕ → List ℕ) → ℝ := fun Z => (((bpVolume D Z : ℕ) : ℝ))
  let X : Ω → ℝ := fun ω => ∑ j : Fin M, V (ω j)
  have hμ1_prob : IsProbabilityMeasure μ1 := by
    constructor
    dsimp only [μ1]
    unfold bpTrajectoryTrunc
    exact measure_univ
  have : IsProbabilityMeasure μ1 := hμ1_prob
  have hVint : Integrable V μ1 := hmem.integrable (by norm_num)
  have hcoord_int : ∀ j : Fin M, Integrable (fun ω : Ω => V (ω j)) μM := by
    intro j
    exact MeasureTheory.integrable_comp_eval (μ := fun _ : Fin M => μ1) (i := j) hVint
  have hmean_pi : (∫ ω, X ω ∂μM) = (M : ℝ) * (∫ Z, V Z ∂μ1) := by
    change ∫ ω : Ω, (∑ j : Fin M, V (ω j)) ∂μM = (M : ℝ) * ∫ Z, V Z ∂μ1
    rw [show (fun ω : Ω => ∑ j : Fin M, V (ω j)) =
        fun ω => ∑ j ∈ (Finset.univ : Finset (Fin M)), V (ω j) by
      funext ω; simp]
    rw [MeasureTheory.integral_finsetSum (Finset.univ)]
    · have hsingle : ∀ j : Fin M,
          (∫ ω : Ω, V (ω j) ∂μM) = ∫ Z, V Z ∂μ1 := fun j =>
        MeasureTheory.integral_comp_eval (μ := fun _ : Fin M => μ1) (i := j)
          (measurable_bpVolumeReal D).aestronglyMeasurable
      simp_rw [hsingle]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · exact fun j _ => hcoord_int j
  have hXint_ge : (M : ℝ) * (c * (D : ℝ)) ≤ ∫ ω, X ω ∂μM := by
    rw [hmean_pi]
    exact mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg M)
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hMP_eval : ∀ j : Fin M,
      MeasurePreserving (fun ω : Ω => ω j) μM μ1 := fun j =>
    measurePreserving_eval (fun _ : Fin M => μ1) j
  have hMemLp_coord : ∀ j : Fin M, MemLp (fun ω : Ω => V (ω j)) 2 μM := fun j =>
    hmem.comp_measurePreserving (hMP_eval j)
  have hVar_sum : ProbabilityTheory.variance X μM =
      (M : ℝ) * ProbabilityTheory.variance V μ1 := by
    have h := ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin M => μ1)
      (X := fun _ => V) (fun _ => hmem)
    have heq : X = (∑ i : Fin M, fun ω : Ω => V (ω i)) := by
      funext ω
      simp [X, Finset.sum_apply]
    rw [heq]
    dsimp only [μM]
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hVar_single_le : ProbabilityTheory.variance V μ1 ≤
      ∫ Z, (V Z) ^ 2 ∂μ1 :=
    ProbabilityTheory.variance_le_expectation_sq (μ := μ1) (X := V)
      (measurable_bpVolumeReal D).aestronglyMeasurable
  have hVar_le : ProbabilityTheory.variance X μM ≤
      (M : ℝ) * (C * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
    calc ProbabilityTheory.variance X μM
        = (M : ℝ) * ProbabilityTheory.variance V μ1 := hVar_sum
      _ ≤ (M : ℝ) * (∫ Z, (V Z) ^ 2 ∂μ1) :=
          mul_le_mul_of_nonneg_left hVar_single_le (Nat.cast_nonneg M)
      _ ≤ (M : ℝ) * (C * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) :=
          mul_le_mul_of_nonneg_left (by simpa [V, μ1] using hsq) (Nat.cast_nonneg M)
  have memLp_sum_finset : ∀ s : Finset (Fin M),
      MemLp (fun ω : Ω => ∑ j ∈ s, V (ω j)) 2 μM := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
    | insert a s ha ih =>
        have heq : (fun ω : Ω => ∑ j ∈ insert a s, V (ω j)) =
            fun ω => V (ω a) + ∑ j ∈ s, V (ω j) := by
          funext ω
          rw [Finset.sum_insert ha]
        rw [heq]
        exact (hMemLp_coord a).add ih
  have hXmem : MemLp X 2 μM := by
    have h := memLp_sum_finset Finset.univ
    simpa [X, Finset.sum_apply] using h
  let t : ℝ := c * (M : ℝ) * (D : ℝ) / 2
  have htpos : 0 < t := by
    dsimp only [t]
    positivity
  have hsub : {ω : Ω | X ω ≤ t} ⊆
      {ω : Ω | t ≤ |X ω - ∫ ω, X ω ∂μM|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hω' : X ω ≤ c * (M : ℝ) * (D : ℝ) / 2 := by simpa [t] using hω
    have hmean_ge : c * (M : ℝ) * (D : ℝ) ≤ ∫ ω, X ω ∂μM := by
      have := hXint_ge
      have hEq : (M : ℝ) * (c * (D : ℝ)) = c * (M : ℝ) * (D : ℝ) := by ring
      linarith
    have hle : t ≤ (∫ ω, X ω ∂μM) - X ω := by
      have ht_eq : t = c * (M : ℝ) * (D : ℝ) / 2 := rfl
      linarith
    have hnonneg : 0 ≤ (∫ ω, X ω ∂μM) - X ω := le_trans htpos.le hle
    have hsub_eq : X ω - ∫ ω, X ω ∂μM = -((∫ ω, X ω ∂μM) - X ω) := by ring
    rw [hsub_eq, abs_neg, abs_of_nonneg hnonneg]
    exact hle
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (μ := μM) hXmem (c := t) htpos
  have hreal_le : μM.real {ω : Ω | X ω ≤ t} ≤
      ProbabilityTheory.variance X μM / t ^ 2 := by
    calc μM.real {ω : Ω | X ω ≤ t}
        ≤ μM.real {ω : Ω | t ≤ |X ω - ∫ ω, X ω ∂μM|} := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ = (μM {ω : Ω | t ≤ |X ω - ∫ ω, X ω ∂μM|}).toReal := rfl
      _ ≤ (ENNReal.ofReal (ProbabilityTheory.variance X μM / t ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = ProbabilityTheory.variance X μM / t ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg X μM)
            (sq_nonneg t))
  refine hreal_le.trans ?_
  have hdiv : ProbabilityTheory.variance X μM / t ^ 2 ≤
      ((M : ℝ) * (C * ((D : ℝ) ^ 3 * Real.log (D : ℝ)))) / t ^ 2 :=
    div_le_div_of_nonneg_right hVar_le (sq_nonneg t)
  refine hdiv.trans_eq ?_
  dsimp only [t]
  field_simp [hc.ne', hMposR.ne', hDposR.ne']
  ring

/-- Finite second moment of `bpVolume` from a finite `ℝ≥0∞` lintegral of its square. -/
private lemma memLp_bpVolume_two_of_lintegral_lt {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {K D : ℕ}
    (hfin : ∫⁻ Z, (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρ ν K 1) < ⊤) :
    MemLp (fun Z : ℕ → List ℕ => (((bpVolume D Z : ℕ) : ℝ))) 2
      (bpTrajectoryTrunc ρ hρ ν K 1) := by
  rw [memLp_two_iff_integrable_sq (measurable_bpVolumeReal D).aestronglyMeasurable]
  refine ⟨(measurable_bpVolumeSqReal D).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z : ℕ → List ℕ =>
    sq_nonneg (((bpVolume D Z : ℕ) : ℝ)))]
  have hcongr : (fun Z : ℕ → List ℕ => ENNReal.ofReal
        ((((bpVolume D Z : ℕ) : ℝ)) ^ 2)) =
      fun Z : ℕ → List ℕ => (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 := by
    funext Z
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hcongr]
  exact hfin

/-- **Instantiated i.i.d. Chebyshev bound** for the type-1 truncated branching process
at truncation `K = ⌈c log D⌉`, uniform in `M ≥ 1`. -/
theorem eventually_chebyshev_iid_bpVolume {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρpos ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ᶠ D : ℕ in atTop, ∀ {M : ℕ}, 0 < M →
      (Measure.pi
          (fun _ : Fin M =>
            bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)).real
        {ω : Fin M → (ℕ → List ℕ) |
          (∑ j : Fin M, (((bpVolume D (ω j) : ℕ) : ℝ))) ≤
            (c₀ * (M : ℝ) * (D : ℝ)) / 2}
        ≤ 4 * C₀ * (D : ℝ) * Real.log (D : ℝ) / (c₀ ^ 2 * (M : ℝ)) := by
  have htρ : t < ρ := by rw [hρ]; linarith
  obtain ⟨c₀, hc₀pos, hMeanEv⟩ := eventually_type_one_bpVolume_first_moment_ge
    (ρ := ρ) (t := t) (C := C) (c := c) hρpos ν ht htρ hC0 hc hclog hC hfin hν_summ
    hρν hm_pos hcrit
  obtain ⟨C₀, hC₀pos, hSqEv⟩ := eventually_type_one_bpVolume_sq_le ν hm hρ hρpos ht1 ht ht2
    hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0 hc hC hν_summ hρν hm_pos hcrit
  refine ⟨c₀, C₀, hc₀pos, hC₀pos, ?_⟩
  filter_upwards [hMeanEv, hSqEv, eventually_ge_atTop (1 : ℕ)] with D hMeanD hSqD hD1
  intro M hM
  have hDpos : 0 < D := by omega
  have hsq : (∫ Z, ((((bpVolume D Z : ℕ) : ℝ)) ^ 2)
      ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)) ≤
      C₀ * ((D : ℝ) ^ 3 * Real.log (D : ℝ)) := hSqD.2
  have hL2_fin : ∫⁻ Z, (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) < ⊤ :=
    lt_of_le_of_lt hSqD.1 ENNReal.ofReal_lt_top
  have hmem := memLp_bpVolume_two_of_lintegral_lt hρpos ν hL2_fin
  exact chebyshev_iid_bpVolume hρpos ν hM hDpos hc₀pos hMeanD hmem hsq

/-! ### Milestone 4B-2: total-local-time bounds and root-loop-time tail -/

/-- Expected truncated total local time of the branching process up to generation `D`. -/
theorem lintegral_bpTrajectory_range_sum_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    (k D : ℕ) :
    ∫⁻ Z, (∑ d ∈ Finset.range D, ((Z d).sum : ℝ≥0∞))
        ∂(bpTrajectory ρ hρ ν k) ≤
      ENNReal.ofReal
        ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := by
  have hm : ∀ d ∈ Finset.range D,
      Measurable fun Z : ℕ → List ℕ => ((Z d).sum : ℝ≥0∞) := by
    intro d _
    exact (Measurable.of_discrete (f := fun L : List ℕ => (L.sum : ℝ≥0∞))).comp
      (measurable_pi_apply d)
  rw [MeasureTheory.lintegral_finsetSum (Finset.range D) hm]
  set C : ℝ := ρ ^ (k + 1) / (ρ - 1) ^ 2 with hC
  calc (∑ d ∈ Finset.range D,
        ∫⁻ Z, ((Z d).sum : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν k))
      ≤ ∑ _d ∈ Finset.range D, ENNReal.ofReal C := by
        exact Finset.sum_le_sum fun d _ =>
          critical_bp_expected_localTime_le hρ hν_summ hν_pos hcrit d k
    _ = ENNReal.ofReal ((D : ℝ) * C) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg D)]


/-- Finite-horizon total-local-time tail for the branching process, via Markov and the
critical generation-local-time bound. -/
theorem bpTrajectory_range_sum_gt_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    {k n D : ℕ} (hkn : k < n) :
    (bpTrajectory ρ hρ ν k).real
        {Z : ℕ → List ℕ | n < k + 2 * ∑ d ∈ Finset.range D, (Z d).sum}
      ≤ (2 / ((n - k : ℕ) : ℝ)) *
          ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := by
  let μ := bpTrajectory ρ hρ ν k
  let S : (ℕ → List ℕ) → ℕ := fun Z => ∑ d ∈ Finset.range D, (Z d).sum
  let ε : ℝ≥0∞ := ENNReal.ofReal (((n - k : ℕ) : ℝ) / 2)
  have hmS' : Measurable fun Z : ℕ → List ℕ => (S Z : ℝ≥0∞) := by
    have hEq : (fun Z : ℕ → List ℕ => (S Z : ℝ≥0∞)) =
        fun Z => ∑ d ∈ Finset.range D, ((Z d).sum : ℝ≥0∞) := by
      funext Z
      simp [S, Nat.cast_sum]
    rw [hEq]
    exact Finset.measurable_sum _ fun d _ =>
      (Measurable.of_discrete (f := fun L : List ℕ => (L.sum : ℝ≥0∞))).comp
        (measurable_pi_apply d)
  have hε_nonneg : 0 ≤ ((n - k : ℕ) : ℝ) / 2 := by positivity
  have hε_ne_zero : ε ≠ 0 := by
    have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hkn
    unfold ε
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hε_ne_top : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {Z : ℕ → List ℕ | n < k + 2 * S Z} ⊆
      {Z : ℕ → List ℕ | ε ≤ (S Z : ℝ≥0∞)} := by
    intro Z hZ
    have hlt : n - k < 2 * S Z := by
      have hZ' : k + (n - k) < k + 2 * S Z := by
        rwa [Nat.add_sub_of_le hkn.le]
      omega
    have hlt_real : ((n - k : ℕ) : ℝ) / 2 < (S Z : ℝ) := by
      have hcast : ((n - k : ℕ) : ℝ) < 2 * (S Z : ℝ) := by exact_mod_cast hlt
      linarith
    exact (ENNReal.ofReal_le_ofReal hlt_real.le).trans_eq (ENNReal.ofReal_natCast (S Z))
  have hint : ∫⁻ Z, ((S Z : ℝ≥0∞)) ∂μ ≤
      ENNReal.ofReal ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := by
    have hEq : (fun Z : ℕ → List ℕ => (S Z : ℝ≥0∞)) =
        fun Z => ∑ d ∈ Finset.range D, ((Z d).sum : ℝ≥0∞) := by
      funext Z
      simp [S, Nat.cast_sum]
    change ∫⁻ Z, (S Z : ℝ≥0∞) ∂μ ≤ _
    calc ∫⁻ Z, (S Z : ℝ≥0∞) ∂μ
        = ∫⁻ Z, (∑ d ∈ Finset.range D, ((Z d).sum : ℝ≥0∞)) ∂μ := by rw [hEq]
      _ ≤ ENNReal.ofReal ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) :=
          lintegral_bpTrajectory_range_sum_le hρ hν_summ hν_pos hcrit k D
  have hmark : ε * μ {Z : ℕ → List ℕ | ε ≤ (S Z : ℝ≥0∞)} ≤
      ENNReal.ofReal ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) :=
    (mul_meas_ge_le_lintegral hmS' ε).trans hint
  have hmul : ε * μ {Z : ℕ → List ℕ | n < k + 2 * S Z} ≤
      ENNReal.ofReal ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := by
    calc ε * μ {Z : ℕ → List ℕ | n < k + 2 * S Z}
        ≤ ε * μ {Z : ℕ → List ℕ | ε ≤ (S Z : ℝ≥0∞)} :=
          mul_le_mul' le_rfl (measure_mono hsub)
      _ ≤ ENNReal.ofReal ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := hmark
  have hμE_fin : μ {Z : ℕ → List ℕ | n < k + 2 * S Z} ≠ ⊤ := by
    have hprob : μ Set.univ = 1 := by
      change (bpTrajectory ρ hρ ν k) Set.univ = 1
      unfold bpTrajectory
      exact measure_univ
    have hle : μ {Z : ℕ → List ℕ | n < k + 2 * S Z} ≤ 1 := by
      have hle0 : μ {Z : ℕ → List ℕ | n < k + 2 * S Z} ≤ μ Set.univ :=
        measure_mono (Set.subset_univ _ :
          {Z : ℕ → List ℕ | n < k + 2 * S Z} ⊆ (Set.univ : Set (ℕ → List ℕ)))
      simpa [hprob] using hle0
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hC_nonneg : 0 ≤ ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := by
    have hρ1 : 1 < ρ := by rw [hcrit]; linarith
    have hden : 0 < (ρ - 1) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε_nonneg,
    ENNReal.toReal_ofReal hC_nonneg] at hto
  have hnkpos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hkn
  rw [measureReal_def]
  calc (μ {Z : ℕ → List ℕ | n < k + 2 * S Z}).toReal
      ≤ ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) / (((n - k : ℕ) : ℝ) / 2) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
    _ = (2 / ((n - k : ℕ) : ℝ)) *
          ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := by
        field_simp [hnkpos.ne']


/-- If the `k`-th root-loop crossing time is at most `n`, then at least `k` root loops
occurred by time `n`. -/
lemma rootLoopCount_ge_of_rootLoopTime_le {x : ℕ → TBRWState} {k n : ℕ}
    (h : rootLoopTime x k ≤ (n : WithTop ℕ)) : k ≤ rootLoopCount x n := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h)
  have hle : t ≤ n := WithTop.coe_le_coe.mp (by rwa [← ht] at h)
  have hcount := rootLoopCount_rootLoopTime ht.symm
  rw [← hcount]
  exact rootLoopCount_mono x hle

/-- Survival probability as a real-measure event for the branching trajectory. -/
lemma survReal_eq_measureReal {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (d i : ℕ) :
    survReal ρ hρ ν d i =
      (bpTrajectory ρ hρ ν i).real {Z : ℕ → List ℕ | Z d ≠ []} := by
  rw [measureReal_def, survReal]
  have hset : {Z : ℕ → List ℕ | Z d ≠ []} =
      {Z : ℕ → List ℕ | (Z d).length ≠ 0} := by
    ext Z
    simp [List.length_eq_zero_iff]
  have hE : survFullE ρ hρ ν d [i] =
      bpTrajectory ρ hρ ν i {Z : ℕ → List ℕ | Z d ≠ []} := by
    unfold survFullE bpTrajectory
    rw [hset, measure_set_length_ne_zero_eq_lint]
  rw [hE]

/-- **Root-loop-time tail.** At criticality, for `k < n`, the probability that fewer
than `k` root loops have occurred by time `n` is bounded by the depth-`D` branching
survival probability plus the Markov bound on the truncated total local time. -/
theorem tbrwTrajectory_rootLoopCount_lt_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hν_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal))
    {k n D : ℕ} (hkn : k < n) :
    (tbrwTrajectory ρ ν {x : ℕ → TBRWState | rootLoopCount x n < k}).toReal
      ≤ survReal ρ hρ ν D k +
        (2 / ((n - k : ℕ) : ℝ)) *
          ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) := by
  have hmean_lt : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ := by
    rw [hcrit]; linarith
  let μ := urnArrayMeasure ρ hρ ν
  let μbp := bpTrajectory ρ hρ ν k
  let S : (List ℕ → ℕ → UrnState × ℕ) → ℕ :=
    fun U => ∑ d ∈ Finset.range D, (simBP U k d).sum
  let B1 : Set (List ℕ → ℕ → UrnState × ℕ) := {U | simBP U k D ≠ []}
  let B2 : Set (List ℕ → ℕ → UrnState × ℕ) := {U | n < k + 2 * S U}
  let A : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | rootLoopCount (simTBRW U) n < k}
  let Bad : Set (List ℕ → ℕ → UrnState × ℕ) := {U | ¬ ValidUrnArray U}
  have hsub : A ⊆ (B1 ∪ B2) ∪ Bad := by
    intro U hU
    by_cases hvalid : ValidUrnArray U
    · by_cases hB1 : U ∈ B1
      · exact Or.inl (Or.inl hB1)
      · have hDempty : simBP U k D = [] := by
          by_contra hne
          exact hB1 hne
        have htime := simTBRW_rootLoopTime_le_of_simBP_eq_nil hvalid k D hDempty
        by_cases hB2 : U ∈ B2
        · exact Or.inl (Or.inr hB2)
        · have hB2' : k + 2 * S U ≤ n := not_lt.mp hB2
          obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htime.1
          have ht_untop : (rootLoopTime (simTBRW U) k).untopD 0 = t := by
            rw [← ht]; rfl
          have ht_le : t ≤ k + 2 * S U := by
            rw [← ht_untop]; exact htime.2
          have hτle : rootLoopTime (simTBRW U) k ≤ (n : WithTop ℕ) := by
            rw [← ht]
            exact WithTop.coe_le_coe.mpr (le_trans ht_le hB2')
          have hge : k ≤ rootLoopCount (simTBRW U) n :=
            rootLoopCount_ge_of_rootLoopTime_le hτle
          exact absurd hU (not_lt.mpr hge)
    · exact Or.inr hvalid
  have hnull : μ Bad = 0 := by
    have hae := ae_validUrnArray hρ hν_summ hmean_lt
    rwa [ae_iff] at hae
  have hA_le : μ A ≤ μ B1 + μ B2 := by
    calc μ A ≤ μ ((B1 ∪ B2) ∪ Bad) := measure_mono hsub
      _ ≤ μ (B1 ∪ B2) + μ Bad := measure_union_le _ _
      _ = μ (B1 ∪ B2) := by rw [hnull, add_zero]
      _ ≤ μ B1 + μ B2 := measure_union_le _ _
  -- measurability of the two branching trajectory events
  have hmeasS1 : MeasurableSet {Z : ℕ → List ℕ | Z D ≠ []} := by
    have hset : {Z : ℕ → List ℕ | Z D ≠ []} =
        {Z : ℕ → List ℕ | (Z D).length ≠ 0} := by
      ext Z; simp [List.length_eq_zero_iff]
    rw [hset]
    exact measurableSet_bpLength_ne_zero D
  have hmeasG : Measurable fun Z : ℕ → List ℕ => ∑ d ∈ Finset.range D, (Z d).sum := by
    have hEq : (fun Z : ℕ → List ℕ => ∑ d ∈ Finset.range D, (Z d).sum) =
        fun Z => (Finset.range D).sum (fun d => (Z d).sum) := rfl
    rw [hEq]
    exact Finset.measurable_sum _ fun d _ =>
      (Measurable.of_discrete (f := fun L : List ℕ => L.sum)).comp
        (measurable_pi_apply d)
  have hmeasSet2 : MeasurableSet {m : ℕ | n < k + 2 * m} := by
    exact MeasurableSet.of_discrete
  have hmeasS2 : MeasurableSet
      {Z : ℕ → List ℕ | n < k + 2 * ∑ d ∈ Finset.range D, (Z d).sum} := by
    change MeasurableSet ((fun Z : ℕ → List ℕ =>
      ∑ d ∈ Finset.range D, (Z d).sum) ⁻¹' {m : ℕ | n < k + 2 * m})
    exact hmeasG hmeasSet2
  have hmap1 : μ B1 = μbp {Z : ℕ → List ℕ | Z D ≠ []} := by
    change (urnArrayMeasure ρ hρ ν) ((fun U => simBP U k) ⁻¹'
      {Z : ℕ → List ℕ | Z D ≠ []}) = _
    rw [← Measure.map_apply (measurable_simBP k) hmeasS1, simBP_law]
  have hmap2 : μ B2 = μbp
      {Z : ℕ → List ℕ | n < k + 2 * ∑ d ∈ Finset.range D, (Z d).sum} := by
    change (urnArrayMeasure ρ hρ ν) ((fun U => simBP U k) ⁻¹'
      {Z : ℕ → List ℕ | n < k + 2 * ∑ d ∈ Finset.range D, (Z d).sum}) = _
    rw [← Measure.map_apply (measurable_simBP k) hmeasS2, simBP_law]
  have hreal1 : (μ B1).toReal = survReal ρ hρ ν D k := by
    rw [hmap1]
    change (bpTrajectory ρ hρ ν k {Z : ℕ → List ℕ | Z D ≠ []}).toReal = _
    rw [← measureReal_def, ← survReal_eq_measureReal hρ ν D k]
  have hreal2 : (μ B2).toReal = μbp.real
      {Z : ℕ → List ℕ | n < k + 2 * ∑ d ∈ Finset.range D, (Z d).sum} := by
    rw [hmap2]
    rfl
  -- trajectory pushforward
  let S3 : Set (ℕ → TBRWState) := {x | rootLoopCount x n < k}
  have hmeasS3 : MeasurableSet S3 := by
    exact (measurable_rootLoopCount n)
      (MeasurableSet.of_discrete (s := {m : ℕ | m < k}))
  have htraj : tbrwTrajectory ρ ν S3 = μ A := by
    rw [← simTBRW_law ρ hρ ν]
    exact Measure.map_apply measurable_simTBRW hmeasS3
  have hsum_fin : μ B1 + μ B2 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have hto := ENNReal.toReal_mono hsum_fin hA_le
  calc (tbrwTrajectory ρ ν S3).toReal
      = (μ A).toReal := by rw [htraj]
    _ ≤ (μ B1 + μ B2).toReal := hto
    _ = (μ B1).toReal + (μ B2).toReal := by
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    _ = survReal ρ hρ ν D k + μbp.real
          {Z : ℕ → List ℕ | n < k + 2 * ∑ d ∈ Finset.range D, (Z d).sum} := by
        rw [hreal1, hreal2]
    _ ≤ survReal ρ hρ ν D k +
          (2 / ((n - k : ℕ) : ℝ)) *
            ((D : ℝ) * (ρ ^ (k + 1) / (ρ - 1) ^ 2)) :=
        add_le_add le_rfl
          (bpTrajectory_range_sum_gt_le (D := D) hρ hν_summ hν_pos hcrit hkn)

/-- A.s. unbounded positive-draw children in the root urn. -/
private lemma exists_pos_apply_of_ne_one {ν : PMF ℕ} (hν0 : ν 0 < 1) :
    ∃ j : ℕ, j ≠ 0 ∧ 0 < ν j := by
  classical
  by_contra h
  push Not at h
  have hzero : ∀ j : ℕ, j ≠ 0 → ν j = 0 := fun j hj =>
    le_antisymm (h j hj) bot_le
  have hsum : (∑' j : ℕ, ν j) = ν 0 := by
    exact tsum_eq_single 0 (fun j hj => hzero j hj)
  rw [ν.tsum_coe] at hsum
  exact ne_of_lt hν0 hsum.symm

private def AvoidR (S : Type*) (R : S → S → Prop) (T : ℕ) (x : ℕ → S) : Prop :=
  ∀ t < T, ¬ R (x t) (x (t + 1))

private lemma measurableSet_avoidR {S : Type*} [MeasurableSpace S]
    (R : S → S → Prop)
    (hR : MeasurableSet {p : S × S | R p.1 p.2}) (T : ℕ) :
    MeasurableSet {x : ℕ → S | AvoidR S R T x} := by
  have hset : {x : ℕ → S | AvoidR S R T x} =
      ⋂ t : Fin T, (fun x : ℕ → S => (x t.val, x (t.val + 1))) ⁻¹'
        {p : S × S | ¬ R p.1 p.2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, AvoidR]
    constructor
    · intro h t
      exact h t.val t.isLt
    · intro h t ht
      exact h ⟨t, ht⟩
  rw [hset]
  refine MeasurableSet.iInter fun t => ?_
  exact (measurable_pi_apply t.val).prodMk (measurable_pi_apply (t.val + 1)) hR.compl

private lemma trajFrom_avoid_le_pow {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (Good : UrnState × ℕ → Prop) (R : UrnState × ℕ → UrnState × ℕ → Prop)
    [DecidableRel R]
    (hR : MeasurableSet {p : (UrnState × ℕ) × (UrnState × ℕ) | R p.1 p.2})
    (δ : ℝ≥0∞) (hδtop : δ ≠ ⊤)
    (hGood_support : ∀ s s', urnStepPMF ρ hρ ν s.1 s' ≠ 0 → Good s → Good s')
    (hOne : ∀ s, Good s →
      δ ≤ (∑' s', urnStepPMF ρ hρ ν s.1 s' * (if R s s' then (1 : ℝ≥0∞) else 0))) :
    ∀ (T : ℕ) (s₀ : UrnState × ℕ), Good s₀ →
      (trajFrom (fun p : UrnState × ℕ => urnStepPMF ρ hρ ν p.1) s₀)
          {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R T x} ≤ (1 - δ) ^ T := by
  classical
  intro T
  induction T with
  | zero =>
      intro s₀ _hgood
      have hset : {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R 0 x} = Set.univ := by
        ext x; simp [AvoidR]
      rw [hset, measure_univ, pow_zero]
  | succ T ih =>
      intro s₀ hgood
      let step : UrnState × ℕ → PMF (UrnState × ℕ) :=
        fun p => urnStepPMF ρ hρ ν p.1
      have hmeas : MeasurableSet
          {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x} :=
        measurableSet_avoidR R hR (T + 1)
      have hmeasT : MeasurableSet
          {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R T x} :=
        measurableSet_avoidR R hR T
      have h1 : (trajFrom step s₀)
            {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x} =
          ∫⁻ x, ({x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x}.indicator
            (fun _ => (1 : ℝ≥0∞))) x ∂(trajFrom step s₀) :=
        (lintegral_indicator_one hmeas).symm
      rw [h1]
      rw [lintegral_trajFrom step s₀ (Measurable.indicator measurable_const hmeas)]
      have hterm : ∀ s₁ : UrnState × ℕ,
          step s₀ s₁ *
            (∫⁻ y, ({x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x}.indicator
              (fun _ => (1 : ℝ≥0∞))) (mcCons s₀ y) ∂(trajFrom step s₁)) ≤
          step s₀ s₁ * (if ¬ R s₀ s₁ then (1 - δ) ^ T else 0) := by
        intro s₁
        by_cases hsp : step s₀ s₁ = 0
        · simp only [hsp, zero_mul, le_refl]
        · have hgood₁ : Good s₁ := hGood_support s₀ s₁ hsp hgood
          have hae := trajFrom_ae_zero step s₁
          by_cases hRss : R s₀ s₁
          · have hzero : ∀ᵐ y ∂(trajFrom step s₁),
                ({x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x}.indicator
                  (fun _ => (1 : ℝ≥0∞))) (mcCons s₀ y) = 0 := by
              filter_upwards [hae] with y hy
              have hnot : mcCons s₀ y ∉
                  {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x} := by
                intro hA
                have h0 := hA 0 (Nat.zero_lt_succ T)
                apply h0
                rw [show mcCons s₀ y 0 = s₀ from rfl,
                  show mcCons s₀ y 1 = y 0 from rfl, hy]
                exact hRss
              rw [Set.indicator_of_notMem hnot]
            have hint0 : (∫⁻ y, ({x : ℕ → UrnState × ℕ |
                  AvoidR (UrnState × ℕ) R (T + 1) x}.indicator
                  (fun _ => (1 : ℝ≥0∞))) (mcCons s₀ y) ∂(trajFrom step s₁)) = 0 := by
              rw [lintegral_congr_ae hzero, lintegral_zero]
            have hrhs0 : (if ¬ R s₀ s₁ then (1 - δ) ^ T else 0) = 0 := by
              simp [hRss]
            rw [hint0, hrhs0]
          · have hEq : (∫⁻ y, ({x : ℕ → UrnState × ℕ |
                  AvoidR (UrnState × ℕ) R (T + 1) x}.indicator
                  (fun _ => (1 : ℝ≥0∞))) (mcCons s₀ y) ∂(trajFrom step s₁)) =
                  (trajFrom step s₁)
                    {y : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R T y} := by
              rw [← lintegral_indicator_one hmeasT]
              refine lintegral_congr_ae ?_
              filter_upwards [hae] with y hy
              have heq : AvoidR (UrnState × ℕ) R (T + 1) (mcCons s₀ y) ↔
                    AvoidR (UrnState × ℕ) R T y := by
                constructor
                · intro hA t ht
                  have ht' : t + 1 < T + 1 := by omega
                  have hh := hA (t + 1) ht'
                  simpa [mcCons] using hh
                · intro hT t ht
                  cases t with
                  | zero =>
                      change ¬ R s₀ (y 0)
                      rw [show y 0 = s₁ from hy]
                      exact hRss
                  | succ t =>
                      have htT : t < T := by omega
                      have hh := hT t htT
                      simpa [mcCons] using hh
              by_cases hTry : AvoidR (UrnState × ℕ) R T y
              · have hmem1 : mcCons s₀ y ∈
                    {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x} :=
                  heq.mpr hTry
                have hmem2 : y ∈ {y : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R T y} :=
                  hTry
                rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
                simp
              · have hnotmem1 : mcCons s₀ y ∉
                    {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x} :=
                  fun h => hTry (heq.mp h)
                have hnotmem2 : y ∉ {y : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R T y} :=
                  hTry
                rw [Set.indicator_of_notMem hnotmem1, Set.indicator_of_notMem hnotmem2]
            have hrhs : (if ¬ R s₀ s₁ then (1 - δ) ^ T else 0) = (1 - δ) ^ T := by
              simp [hRss]
            rw [hEq, hrhs]
            exact mul_le_mul_right (ih s₁ hgood₁) (step s₀ s₁)
      have hsum_le : (∑' s₁ : UrnState × ℕ,
            step s₀ s₁ *
              (∫⁻ y, ({x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R (T + 1) x}.indicator
                (fun _ => (1 : ℝ≥0∞))) (mcCons s₀ y) ∂(trajFrom step s₁))) ≤
          ∑' s₁ : UrnState × ℕ,
            step s₀ s₁ * (if ¬ R s₀ s₁ then (1 - δ) ^ T else 0) :=
        tsum_le_tsum hterm
      refine hsum_le.trans ?_
      have hstep : ∀ s₁ : UrnState × ℕ,
          step s₀ s₁ * (if ¬ R s₀ s₁ then (1 - δ) ^ T else 0) =
            (step s₀ s₁ * (if ¬ R s₀ s₁ then (1 : ℝ≥0∞) else 0)) * ((1 - δ) ^ T) := by
        intro s₁
        by_cases hRss : R s₀ s₁
        · simp only [hRss, not_true_eq_false, ↓reduceIte, mul_zero, zero_mul]
        · simp only [hRss, not_false_eq_true, ↓reduceIte, mul_one]
      rw [tsum_congr hstep, ENNReal.tsum_mul_right]
      have hA := hOne s₀ hgood
      have hsplit : (1 : ℝ≥0∞) =
          (∑' s₁ : UrnState × ℕ,
            step s₀ s₁ * (if R s₀ s₁ then (1 : ℝ≥0∞) else 0)) +
          (∑' s₁ : UrnState × ℕ,
            step s₀ s₁ * (if ¬ R s₀ s₁ then (1 : ℝ≥0∞) else 0)) := by
        rw [← tsum_add]
        have hstep_all : (∑' s₁ : UrnState × ℕ, step s₀ s₁) = 1 :=
          (step s₀).tsum_coe
        rw [← hstep_all]
        refine tsum_congr fun s₁ => ?_
        by_cases h : R s₀ s₁ <;> simp [h]
      have hB_le : (∑' s₁ : UrnState × ℕ,
            step s₀ s₁ * (if ¬ R s₀ s₁ then (1 : ℝ≥0∞) else 0)) ≤ 1 - δ := by
        refine ENNReal.le_sub_of_add_le_right hδtop ?_
        calc (∑' s₁ : UrnState × ℕ,
              step s₀ s₁ * (if ¬ R s₀ s₁ then (1 : ℝ≥0∞) else 0)) + δ
            = δ + (∑' s₁ : UrnState × ℕ,
              step s₀ s₁ * (if ¬ R s₀ s₁ then (1 : ℝ≥0∞) else 0)) := add_comm _ _
          _ ≤ (∑' s₁ : UrnState × ℕ,
              step s₀ s₁ * (if R s₀ s₁ then (1 : ℝ≥0∞) else 0)) +
              (∑' s₁ : UrnState × ℕ,
                step s₀ s₁ * (if ¬ R s₀ s₁ then (1 : ℝ≥0∞) else 0)) :=
              add_le_add_left hA _
          _ = 1 := hsplit.symm
      calc (∑' s₁ : UrnState × ℕ,
            step s₀ s₁ * (if ¬ R s₀ s₁ then (1 : ℝ≥0∞) else 0)) * (1 - δ) ^ T
          ≤ (1 - δ) * (1 - δ) ^ T := mul_le_mul_left hB_le _
        _ = (1 - δ) ^ (T + 1) := by rw [pow_succ']

private def GrowthR (s s' : UrnState × ℕ) : Prop :=
  s.1.colors < s'.1.colors

private instance : DecidableRel GrowthR := fun s s' =>
  inferInstanceAs (Decidable (s.1.colors < s'.1.colors))

private lemma measurableSet_growthR :
    MeasurableSet {p : (UrnState × ℕ) × (UrnState × ℕ) | GrowthR p.1 p.2} := by
  have h1 : Measurable fun p : (UrnState × ℕ) × (UrnState × ℕ) => p.1.1.colors :=
    (measurable_from_top (f := fun u : UrnState => u.colors)).comp
      (measurable_fst.comp measurable_fst)
  have h2 : Measurable fun p : (UrnState × ℕ) × (UrnState × ℕ) => p.2.1.colors :=
    (measurable_from_top (f := fun u : UrnState => u.colors)).comp
      (measurable_fst.comp measurable_snd)
  exact measurableSet_lt h1 h2

private lemma urnStepPMF_growth_ge {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {j₀ : ℕ} (hj₀ : j₀ ≠ 0) (u : UrnState) :
    ν j₀ ≤ (∑' s₁ : UrnState × ℕ, urnStepPMF ρ hρ ν u s₁ *
      (if GrowthR (u, 0) s₁ then (1 : ℝ≥0∞) else 0)) := by
  classical
  rw [tsum_urnStepPMF_mul]
  let F : ℕ → ℝ≥0∞ := fun j =>
    ∑ c : Fin (addColors j u).colors,
      urnDraw ρ hρ (addColors j u) c *
        (if GrowthR (u, 0) (addColors j u, c.val) then (1 : ℝ≥0∞) else 0)
  let G : ℕ → ℝ≥0∞ := fun j => ν j * F j
  have htermG : G j₀ = ν j₀ := by
    have hcond_c : ∀ c : Fin (addColors j₀ u).colors,
        GrowthR (u, 0) (addColors j₀ u, c.val) := by
      intro c
      unfold GrowthR
      simp only [addColors_colors]
      omega
    have hsum : (∑ c : Fin (addColors j₀ u).colors,
        urnDraw ρ hρ (addColors j₀ u) c) = 1 := by
      have h' := (urnDraw ρ hρ (addColors j₀ u)).tsum_coe
      rwa [tsum_fintype] at h'
    have hF : F j₀ = 1 := by
      unfold F
      have hsum' : (∑ c : Fin (addColors j₀ u).colors,
          urnDraw ρ hρ (addColors j₀ u) c *
            (if GrowthR (u, 0) (addColors j₀ u, c.val) then (1 : ℝ≥0∞) else 0))
          = ∑ c : Fin (addColors j₀ u).colors,
              urnDraw ρ hρ (addColors j₀ u) c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond_c c)), mul_one]
      rw [hsum', hsum]
    have hG : G j₀ = ν j₀ * F j₀ := rfl
    rw [hG, hF, mul_one]
  refine le_trans (le_of_eq htermG.symm) ?_
  exact le_tsum G j₀

private lemma trajFrom_growth_avoid_le_pow {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {j₀ : ℕ} (hj₀ : j₀ ≠ 0) :
    ∀ (T : ℕ) (s₀ : UrnState × ℕ),
      (trajFrom (fun p : UrnState × ℕ => urnStepPMF ρ hρ ν p.1) s₀)
          {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) GrowthR T x} ≤
        (1 - ν j₀) ^ T := by
  classical
  have hOne : ∀ s : UrnState × ℕ, True →
      ν j₀ ≤ (∑' s', urnStepPMF ρ hρ ν s.1 s' *
        (if GrowthR s s' then (1 : ℝ≥0∞) else 0)) := by
    intro s _
    exact urnStepPMF_growth_ge hρ ν hj₀ s.1
  intro T s₀
  exact trajFrom_avoid_le_pow hρ ν (fun _ => True) GrowthR measurableSet_growthR
    (ν j₀) (PMF.apply_ne_top _ _) (fun _ _ _ _ => trivial) hOne T s₀ trivial

private lemma trajFrom_noGrowth_block_le {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {j₀ : ℕ} (hj₀ : j₀ ≠ 0) (N L : ℕ) :
    (urnTrajectory ρ hρ ν)
        {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) GrowthR L (mcDrop N x)} ≤
      (1 - ν j₀) ^ L := by
  classical
  let s₀ : UrnState × ℕ := (initialUrn, 0)
  let step : UrnState × ℕ → PMF (UrnState × ℕ) :=
    fun p => urnStepPMF ρ hρ ν p.1
  let A : Set (ℕ → UrnState × ℕ) :=
    {y : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) GrowthR L y}
  have hA : MeasurableSet A := measurableSet_avoidR GrowthR measurableSet_growthR L
  let g : (ℕ → UrnState × ℕ) → ℝ≥0∞ := A.indicator 1
  have hg : Measurable g := Measurable.indicator measurable_const hA
  have htraj : urnTrajectory ρ hρ ν = trajFrom step s₀ := urnTrajectory_eq_trajFrom' hρ ν
  have hleft : (urnTrajectory ρ hρ ν)
        {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) GrowthR L (mcDrop N x)} =
      ∫⁻ x, g (mcDrop N x) ∂(trajFrom step s₀) := by
    rw [htraj]
    have hpre : MeasurableSet {x : ℕ → UrnState × ℕ |
        AvoidR (UrnState × ℕ) GrowthR L (mcDrop N x)} :=
      hA.preimage (measurable_mcDrop N)
    have h1 : (trajFrom step s₀) {x : ℕ → UrnState × ℕ |
        AvoidR (UrnState × ℕ) GrowthR L (mcDrop N x)} =
        ∫⁻ x, ({x : ℕ → UrnState × ℕ |
          AvoidR (UrnState × ℕ) GrowthR L (mcDrop N x)}.indicator
          (fun _ => (1 : ℝ≥0∞))) x ∂(trajFrom step s₀) :=
      (lintegral_indicator_one hpre).symm
    rw [h1]
    refine lintegral_congr fun x => ?_
    change (if AvoidR (UrnState × ℕ) GrowthR L (mcDrop N x) then
      (1 : ℝ≥0∞) else 0) = g (mcDrop N x)
    by_cases h : AvoidR (UrnState × ℕ) GrowthR L (mcDrop N x)
    · simp [g, A, Set.indicator_of_mem, h]
    · simp [g, A, Set.indicator_of_notMem, h]
  rw [hleft]
  have hshift := lintegral_trajFrom_shift_det step N s₀
    (h := fun _ => (1 : ℝ≥0∞)) measurable_const (g := g) hg
  have hshift' : (∫⁻ x, g (mcDrop N x) ∂(trajFrom step s₀)) =
      ∫⁻ x, (∫⁻ y, g y ∂(trajFrom step (x N))) ∂(trajFrom step s₀) := by
    simpa only [one_mul] using hshift
  rw [hshift']
  have hinner : ∀ x : ℕ → UrnState × ℕ,
      (∫⁻ y, g y ∂(trajFrom step (x N))) ≤ (1 - ν j₀) ^ L := by
    intro x
    have hgint : (∫⁻ y, g y ∂(trajFrom step (x N))) =
        (trajFrom step (x N)) A := by
      simpa [g] using lintegral_indicator_one hA
    rw [hgint]
    exact trajFrom_growth_avoid_le_pow hρ ν hj₀ L (x N)
  calc (∫⁻ x, (∫⁻ y, g y ∂(trajFrom step (x N))) ∂(trajFrom step s₀))
      ≤ ∫⁻ _x : ℕ → UrnState × ℕ, ((1 - ν j₀) ^ L) ∂(trajFrom step s₀) :=
        lintegral_mono hinner
    _ = (1 - ν j₀) ^ L := by
        rw [lintegral_const, measure_univ, mul_one]

private theorem urnTrajectory_ae_colors_tendsto_unbounded {ρ : ℝ} (hρ : 0 < ρ)
    {ν : PMF ℕ} (hν0 : ν 0 < 1) :
    ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors := by
  classical
  obtain ⟨j₀, hj₀_ne, hνj₀⟩ := exists_pos_apply_of_ne_one hν0
  have hstep := urnTrajectory_ae_step ρ hρ ν
  have hmono : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ m : ℕ,
      (x m).1.colors ≤ (x (m + 1)).1.colors := by
    filter_upwards [hstep] with x hx m
    exact (hx m).1
  have hlt : ((1 : ℝ≥0∞) - ν j₀) < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top (by norm_num) hνj₀.ne'
  have hlim : Tendsto (fun L : ℕ => ((1 : ℝ≥0∞) - ν j₀) ^ L) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
  have htail_zero : ∀ N : ℕ,
      (urnTrajectory ρ hρ ν) {x : ℕ → UrnState × ℕ |
        ∀ m ≥ N, ¬ GrowthR (x m) (x (m + 1))} = 0 := by
    intro N
    have hle : ∀ L : ℕ,
        (urnTrajectory ρ hρ ν) {x : ℕ → UrnState × ℕ |
          ∀ m ≥ N, ¬ GrowthR (x m) (x (m + 1))} ≤ (1 - ν j₀) ^ L := by
      intro L
      refine le_trans (measure_mono ?_) (trajFrom_noGrowth_block_le hρ ν hj₀_ne N L)
      intro x hx t ht
      have ht' : N + t ≥ N := by omega
      have hh := hx (N + t) ht'
      change ¬ GrowthR (x (t + N)) (x (t + 1 + N))
      have e1 : t + N = N + t := Nat.add_comm _ _
      have e2 : t + 1 + N = N + t + 1 := by omega
      rw [e1, e2]
      exact hh
    have hμ0 : (urnTrajectory ρ hρ ν) {x : ℕ → UrnState × ℕ |
        ∀ m ≥ N, ¬ GrowthR (x m) (x (m + 1))} ≤ 0 :=
      ge_of_tendsto hlim (Eventually.of_forall hle)
    exact le_antisymm hμ0 bot_le
  have hinf : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ N : ℕ, ∃ m ≥ N,
      GrowthR (x m) (x (m + 1)) := by
    have hbad : (urnTrajectory ρ hρ ν)
        (⋃ N : ℕ, {x : ℕ → UrnState × ℕ |
          ∀ m ≥ N, ¬ GrowthR (x m) (x (m + 1))}) = 0 :=
      measure_iUnion_null_iff.mpr (fun N => htail_zero N)
    have hae : ∀ᵐ x ∂(urnTrajectory ρ hρ ν),
        x ∉ ⋃ N : ℕ, {x : ℕ → UrnState × ℕ |
          ∀ m ≥ N, ¬ GrowthR (x m) (x (m + 1))} := by
      rw [ae_iff]
      have hset : {a : ℕ → UrnState × ℕ | ¬ a ∉ ⋃ N : ℕ,
          {x : ℕ → UrnState × ℕ | ∀ m ≥ N, ¬ GrowthR (x m) (x (m + 1))}} =
          ⋃ N : ℕ, {x : ℕ → UrnState × ℕ |
            ∀ m ≥ N, ¬ GrowthR (x m) (x (m + 1))} := by
        ext a; simp
      rw [hset]
      exact hbad
    filter_upwards [hae] with x hx N
    by_contra hno
    push Not at hno
    exact hx (Set.mem_iUnion.mpr ⟨N, fun m hm => hno m hm⟩)
  filter_upwards [hmono, hinf] with x hxmono hxinf C
  have hmon : Monotone fun n => (x n).1.colors := monotone_nat_of_le_succ hxmono
  have hex : ∀ C : ℕ, ∃ n : ℕ, C ≤ (x n).1.colors := by
    intro C
    induction C with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ C ih =>
        obtain ⟨n, hCn⟩ := ih
        obtain ⟨m, hmn, hmgrowth⟩ := hxinf n
        have hlt : (x m).1.colors < (x (m + 1)).1.colors := hmgrowth
        have hle : (x n).1.colors ≤ (x m).1.colors := hmon hmn
        exact ⟨m + 1, by omega⟩
  obtain ⟨n, hn⟩ := hex C
  exact ⟨n, fun m hm => le_trans hn (hmon hm)⟩

private lemma stepPMF_draw_outside_card_ge {ρ : ℝ} (hρ : 0 < ρ)
    (S : Finset ℕ) {M : ℕ} (hS : S.card < M) {u : UrnState}
    (hcol : 2 * M + Nat.ceil ρ < u.colors) (j : ℕ) :
    (1 / 4 : ℝ≥0∞) ≤
      ∑ c : Fin (addColors j u).colors,
        urnDraw ρ hρ (addColors j u) c *
          (if c.val ≠ 0 ∧ c.val ∉ S then (1 : ℝ≥0∞) else 0) := by
  classical
  let u' := addColors j u
  let C := u'.colors
  have hC : 2 * M + Nat.ceil ρ < C := by
    have hu' : u.colors ≤ C := by
      dsimp [C, u']
      omega
    omega
  let Q : Finset (Fin C) := Finset.univ.filter fun c => c.val ≠ 0 ∧ c.val ∉ S
  have hQ_ge : C - M ≤ Q.card := by
    let Bad : Finset (Fin C) :=
      Finset.univ.filter fun c => ¬ (c.val ≠ 0 ∧ c.val ∉ S)
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin C)))
      (p := fun c : Fin C => c.val ≠ 0 ∧ c.val ∉ S)
    have hsum' : Q.card + Bad.card = C := by
      dsimp [Q, Bad, C]
      simpa using hsum
    let B1 : Finset (Fin C) := Finset.univ.filter fun c => c.val = 0
    let B2 : Finset (Fin C) := Finset.univ.filter fun c => c.val ∈ S
    have hBad_sub : Bad ⊆ B1 ∪ B2 := by
      intro c hc
      simp only [Bad, B1, B2, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union] at hc ⊢
      by_cases h0 : c.val = 0
      · left; exact h0
      · right
        by_contra hmem
        exact hc ⟨h0, hmem⟩
    have hB1_card : B1.card ≤ 1 := by
      have h0 : 1 ≤ C := u'.one_le
      let c0 : Fin C := ⟨0, by omega⟩
      have hB1_eq : B1 = {c0} := by
        ext c
        simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro hc
          exact Fin.ext hc
        · intro hc
          rw [hc]
      rw [hB1_eq, Finset.card_singleton]
    have hB2_card : B2.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun c : Fin C => c.val) ?_ ?_
      · intro c hc
        have hc' : c.val ∈ S := by
          simpa [B2] using hc
        exact hc'
      · intro c _ c' _ h
        exact Fin.ext h
    have hBad_card : Bad.card ≤ M := by
      calc Bad.card ≤ (B1 ∪ B2).card := Finset.card_le_card hBad_sub
        _ ≤ B1.card + B2.card := Finset.card_union_le B1 B2
        _ ≤ 1 + S.card := Nat.add_le_add hB1_card hB2_card
        _ ≤ M := by omega
    omega
  let T : ℕ := Nat.ceil ρ + (C - 1)
  have hT_le : T ≤ 4 * (C - M) := by
    dsimp [T]
    omega
  have hQ_pos : 1 ≤ Q.card := by
    have hCM : 0 < C - M := by omega
    omega
  have htotal_nat : urnTotal ρ u' ≤ (T : ℝ≥0∞) := by
    have hρceil : ENNReal.ofReal ρ ≤ (Nat.ceil ρ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.le_ceil ρ)
    dsimp only [urnTotal, u', C, T]
    rw [Nat.cast_add]
    exact add_le_add hρceil le_rfl
  have htotal_le : urnTotal ρ u' ≤ 4 * (Q.card : ℝ≥0∞) := by
    refine htotal_nat.trans ?_
    have hQge : C - M ≤ Q.card := hQ_ge
    calc (T : ℝ≥0∞) ≤ ((4 * (C - M) : ℕ) : ℝ≥0∞) := by exact_mod_cast hT_le
      _ = 4 * ((C - M : ℕ) : ℝ≥0∞) := by push_cast; norm_num
      _ ≤ 4 * (Q.card : ℝ≥0∞) := by
          gcongr
  have hsum_eq :
      (∑ c : Fin (addColors j u).colors,
        urnDraw ρ hρ (addColors j u) c *
          (if c.val ≠ 0 ∧ c.val ∉ S then (1 : ℝ≥0∞) else 0)) =
        (Q.card : ℝ≥0∞) / urnTotal ρ u' := by
    have hsum_eq' :
        (∑ c : Fin (addColors j u).colors,
          urnDraw ρ hρ (addColors j u) c *
            (if c.val ≠ 0 ∧ c.val ∉ S then (1 : ℝ≥0∞) else 0)) =
          ∑ c ∈ Q, urnDraw ρ hρ (addColors j u) c := by
      have hterm : ∀ c : Fin (addColors j u).colors,
          urnDraw ρ hρ (addColors j u) c *
              (if c.val ≠ 0 ∧ c.val ∉ S then (1 : ℝ≥0∞) else 0) =
            if c.val ≠ 0 ∧ c.val ∉ S then urnDraw ρ hρ (addColors j u) c else 0 := by
        intro c
        by_cases hc : c.val ≠ 0 ∧ c.val ∉ S <;> simp [hc]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
    rw [hsum_eq']
    have hconst : ∀ c ∈ Q, urnDraw ρ hρ (addColors j u) c =
        1 / urnTotal ρ u' := by
      intro c hc
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact urnDraw_nonroot ρ hρ u' c hc.1
    rw [Finset.sum_congr rfl hconst]
    simp [Finset.sum_const, nsmul_eq_mul, ENNReal.div_eq_inv_mul]
    rw [mul_comm]
  rw [hsum_eq]
  have htot_pos : 0 < urnTotal ρ u' := by
    dsimp [u']
    unfold urnTotal
    positivity
  have htot_ne_top : urnTotal ρ u' ≠ ⊤ := by
    dsimp [u']
    unfold urnTotal
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.natCast_ne_top _⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl htot_pos.ne') (Or.inl htot_ne_top)]
  have hquarter : (1 / 4 : ℝ≥0∞) * 4 = 1 := by
    rw [ENNReal.div_eq_inv_mul, mul_one, mul_comm]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc (1 / 4 : ℝ≥0∞) * urnTotal ρ u'
      ≤ (1 / 4 : ℝ≥0∞) * (4 * (Q.card : ℝ≥0∞)) := by gcongr
    _ = (1 / 4 * 4 : ℝ≥0∞) * (Q.card : ℝ≥0∞) := by rw [mul_assoc]
    _ = (Q.card : ℝ≥0∞) := by rw [hquarter, one_mul]

private lemma urnStepPMF_draw_outside_ge_quarter {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (S : Finset ℕ) {M : ℕ} (hS : S.card < M) {u : UrnState}
    (hcol : 2 * M + Nat.ceil ρ < u.colors) :
    (1 / 4 : ℝ≥0∞) ≤
      ∑' s₁ : UrnState × ℕ, urnStepPMF ρ hρ ν u s₁ *
        (if s₁.2 ≠ 0 ∧ s₁.2 ∉ S then (1 : ℝ≥0∞) else 0) := by
  classical
  rw [tsum_urnStepPMF_mul]
  have hpoint : ∀ j : ℕ,
      (1 / 4 : ℝ≥0∞) ≤
        ∑ c : Fin (addColors j u).colors,
          urnDraw ρ hρ (addColors j u) c *
            (if (addColors j u, c.val).2 ≠ 0 ∧ (addColors j u, c.val).2 ∉ S
              then (1 : ℝ≥0∞) else 0) := by
    intro j
    exact stepPMF_draw_outside_card_ge hρ S hS hcol j
  calc (1 / 4 : ℝ≥0∞) = (∑' j : ℕ, ν j) * (1 / 4) := by
        rw [ν.tsum_coe, one_mul]
    _ = ∑' j : ℕ, ν j * (1 / 4) := by rw [ENNReal.tsum_mul_right]
    _ ≤ ∑' j : ℕ, ν j *
          (∑ c : Fin (addColors j u).colors,
            urnDraw ρ hρ (addColors j u) c *
              (if (addColors j u, c.val).2 ≠ 0 ∧ (addColors j u, c.val).2 ∉ S
                then (1 : ℝ≥0∞) else 0)) := by
        refine tsum_le_tsum fun j => ?_
        exact mul_le_mul_right (hpoint j) (ν j)

private lemma measurableSet_outS_pair (S : Finset ℕ) :
    MeasurableSet {p : (UrnState × ℕ) × (UrnState × ℕ) |
      p.2.2 ≠ 0 ∧ p.2.2 ∉ S} := by
  have hSmeas : MeasurableSet {n : ℕ | n ≠ 0 ∧ n ∉ S} :=
    MeasurableSet.of_discrete
  have hf : Measurable fun p : (UrnState × ℕ) × (UrnState × ℕ) => p.2.2 :=
    measurable_snd.comp measurable_snd
  exact hf hSmeas

private lemma trajFrom_draw_outside_le {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (S : Finset ℕ) {M : ℕ} (hS : S.card < M) :
    ∀ (T : ℕ) (s₀ : UrnState × ℕ),
      2 * M + Nat.ceil ρ < s₀.1.colors →
      (trajFrom (fun p : UrnState × ℕ => urnStepPMF ρ hρ ν p.1) s₀)
          {x : ℕ → UrnState × ℕ |
            AvoidR (UrnState × ℕ) (fun _ s' : UrnState × ℕ =>
              s'.2 ≠ 0 ∧ s'.2 ∉ S) T x} ≤ (3 / 4) ^ T := by
  classical
  have hOne : ∀ s : UrnState × ℕ, 2 * M + Nat.ceil ρ < s.1.colors →
      1 / 4 ≤ (∑' s', urnStepPMF ρ hρ ν s.1 s' *
        (if (fun _ s' : UrnState × ℕ => s'.2 ≠ 0 ∧ s'.2 ∉ S) s s'
          then (1 : ℝ≥0∞) else 0)) := by
    intro s hcol
    exact urnStepPMF_draw_outside_ge_quarter hρ ν S hS hcol
  have hmain := trajFrom_avoid_le_pow hρ ν
    (fun s => 2 * M + Nat.ceil ρ < s.1.colors)
    (fun _ s' : UrnState × ℕ => s'.2 ≠ 0 ∧ s'.2 ∉ S) (measurableSet_outS_pair S) (1 / 4) (by norm_num)
    (by
      intro s s' hsp hgood
      have hle := urnStepPMF_support_colors hρ ν s.1 hsp
      omega)
    hOne
  have hsum_quarter : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
    calc (3 / 4 : ℝ≥0∞) + 1 / 4
        = (4 : ℝ≥0∞)⁻¹ * 3 + (4 : ℝ≥0∞)⁻¹ * 1 := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      _ = (4 : ℝ≥0∞)⁻¹ * 4 := by
            rw [← mul_add]
            norm_num
      _ = 1 := by
            rw [mul_comm]
            exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hsub : (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 :=
    ENNReal.sub_eq_of_eq_add (by norm_num : (1 / 4 : ℝ≥0∞) ≠ ⊤) hsum_quarter.symm
  intro T s₀ hcol
  have hres := hmain T s₀ hcol
  rw [hsub] at hres
  exact hres

private lemma trajFrom_block_draw_outside_le {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (S : Finset ℕ) {M : ℕ} (hS : S.card < M) (N L : ℕ) :
    (urnTrajectory ρ hρ ν)
      {x : ℕ → UrnState × ℕ |
        2 * M + Nat.ceil ρ < (x N).1.colors ∧
        AvoidR (UrnState × ℕ)
          (fun _ s' : UrnState × ℕ => s'.2 ≠ 0 ∧ s'.2 ∉ S) L (mcDrop N x)} ≤
      (3 / 4) ^ L := by
  classical
  let R : UrnState × ℕ → UrnState × ℕ → Prop :=
    fun _ s' => s'.2 ≠ 0 ∧ s'.2 ∉ S
  let s₀ : UrnState × ℕ := (initialUrn, 0)
  let step : UrnState × ℕ → PMF (UrnState × ℕ) :=
    fun p => urnStepPMF ρ hρ ν p.1
  let A0 : Set (ℕ → UrnState × ℕ) :=
    {y | AvoidR (UrnState × ℕ) R L y}
  have hRmeas : MeasurableSet {p : (UrnState × ℕ) × (UrnState × ℕ) | R p.1 p.2} :=
    measurableSet_outS_pair S
  have hA0 : MeasurableSet A0 := measurableSet_avoidR R hRmeas L
  let g : (ℕ → UrnState × ℕ) → ℝ≥0∞ := A0.indicator 1
  have hg : Measurable g := Measurable.indicator measurable_const hA0
  let idx : Finset.Iic N := ⟨N, Finset.mem_Iic.mpr le_rfl⟩
  let Fset : Set (Π _ : Finset.Iic N, UrnState × ℕ) :=
    {f | 2 * M + Nat.ceil ρ < (f idx).1.colors}
  have hFmeas : MeasurableSet Fset := by
    have hcol : Measurable fun f : (Π _ : Finset.Iic N, UrnState × ℕ) =>
        (f idx).1.colors :=
      (measurable_from_top (f := fun u : UrnState => u.colors)).comp
        (measurable_fst.comp (measurable_pi_apply idx))
    exact hcol (MeasurableSet.of_discrete (s := {n : ℕ | 2 * M + Nat.ceil ρ < n}))
  let hfun : (Π _ : Finset.Iic N, UrnState × ℕ) → ℝ≥0∞ := Fset.indicator 1
  have hhfun : Measurable hfun := Measurable.indicator measurable_const hFmeas
  let E : Set (ℕ → UrnState × ℕ) :=
    {x | 2 * M + Nat.ceil ρ < (x N).1.colors ∧ AvoidR (UrnState × ℕ) R L (mcDrop N x)}
  have hcolN : Measurable fun x : ℕ → UrnState × ℕ => (x N).1.colors :=
    (measurable_from_top (f := fun u : UrnState => u.colors)).comp
      (measurable_fst.comp (measurable_pi_apply N))
  have hE : MeasurableSet E := by
    have h1 : MeasurableSet {x : ℕ → UrnState × ℕ |
        2 * M + Nat.ceil ρ < (x N).1.colors} :=
      hcolN (MeasurableSet.of_discrete (s := {n : ℕ | 2 * M + Nat.ceil ρ < n}))
    have h2 : MeasurableSet {x : ℕ → UrnState × ℕ | AvoidR (UrnState × ℕ) R L (mcDrop N x)} :=
      hA0.preimage (measurable_mcDrop N)
    exact h1.inter h2
  have hmemF : ∀ x : ℕ → UrnState × ℕ,
      Preorder.frestrictLe N x ∈ Fset ↔ 2 * M + Nat.ceil ρ < (x N).1.colors := by
    intro x
    simp [Fset, idx]
  have htraj : urnTrajectory ρ hρ ν = trajFrom step s₀ := urnTrajectory_eq_trajFrom' hρ ν
  rw [htraj]
  have hleft : (trajFrom step s₀) E =
      ∫⁻ x, hfun (Preorder.frestrictLe N x) * g (mcDrop N x) ∂(trajFrom step s₀) := by
    rw [← lintegral_indicator_one hE]
    refine lintegral_congr fun x => ?_
    by_cases hx1 : 2 * M + Nat.ceil ρ < (x N).1.colors
    · by_cases hx2 : AvoidR (UrnState × ℕ) R L (mcDrop N x)
      · have hxE : x ∈ E := ⟨hx1, hx2⟩
        have hf : Preorder.frestrictLe N x ∈ Fset := (hmemF x).mpr hx1
        have hm : mcDrop N x ∈ A0 := hx2
        rw [Set.indicator_of_mem hxE]
        simp only [hfun, g, Set.indicator_of_mem hf, Set.indicator_of_mem hm,
          Pi.one_apply, mul_one]
      · have hxE : x ∉ E := fun h => hx2 h.2
        have hf : Preorder.frestrictLe N x ∈ Fset := (hmemF x).mpr hx1
        have hm : mcDrop N x ∉ A0 := hx2
        rw [Set.indicator_of_notMem hxE]
        simp only [hfun, g, Set.indicator_of_mem hf, Set.indicator_of_notMem hm,
          Pi.one_apply, mul_zero]
    · have hxE : x ∉ E := fun h => hx1 h.1
      have hf : Preorder.frestrictLe N x ∉ Fset := fun h => hx1 ((hmemF x).mp h)
      rw [Set.indicator_of_notMem hxE]
      simp only [hfun, Set.indicator_of_notMem hf, zero_mul]
  rw [hleft]
  have hshift := lintegral_trajFrom_shift_det step N s₀
    (h := hfun) hhfun (g := g) hg
  rw [hshift]
  have hgint : ∀ s : UrnState × ℕ,
      (∫⁻ y, g y ∂(trajFrom step s)) = (trajFrom step s) A0 := by
    intro s
    simpa [g] using lintegral_indicator_one hA0
  have hpoint : ∀ x : ℕ → UrnState × ℕ,
      hfun (Preorder.frestrictLe N x) * (∫⁻ y, g y ∂(trajFrom step (x N))) ≤
        (3 / 4) ^ L := by
    intro x
    by_cases hx1 : 2 * M + Nat.ceil ρ < (x N).1.colors
    · have hf : Preorder.frestrictLe N x ∈ Fset := (hmemF x).mpr hx1
      have hfun_one : hfun (Preorder.frestrictLe N x) = 1 := by
        simp only [hfun, Set.indicator_of_mem hf, Pi.one_apply]
      rw [hfun_one, one_mul, hgint]
      exact trajFrom_draw_outside_le hρ ν S hS L (x N) hx1
    · have hf : Preorder.frestrictLe N x ∉ Fset := fun h => hx1 ((hmemF x).mp h)
      have hfun_zero : hfun (Preorder.frestrictLe N x) = 0 := by
        simp only [hfun, Set.indicator_of_notMem hf]
      rw [hfun_zero, zero_mul]
      exact bot_le
  calc (∫⁻ x, hfun (Preorder.frestrictLe N x) *
          (∫⁻ y, g y ∂(trajFrom step (x N))) ∂(trajFrom step s₀))
      ≤ ∫⁻ _x : ℕ → UrnState × ℕ, ((3 / 4) ^ L) ∂(trajFrom step s₀) :=
        lintegral_mono hpoint
    _ = (3 / 4) ^ L := by rw [lintegral_const, measure_univ, mul_one]

private lemma urnTrajectory_ae_draw_outside_finset {ρ : ℝ} (hρ : 0 < ρ)
    {ν : PMF ℕ} (hν0 : ν 0 < 1) (S : Finset ℕ) :
    ∀ᵐ x ∂(urnTrajectory ρ hρ ν),
      ∃ t : ℕ, (x (t + 1)).2 ≠ 0 ∧ (x (t + 1)).2 ∉ S := by
  classical
  let M : ℕ := S.card + 1
  have hS : S.card < M := by dsimp [M]; omega
  let B : ℕ := 2 * M + Nat.ceil ρ
  let R : UrnState × ℕ → UrnState × ℕ → Prop :=
    fun _ s' => s'.2 ≠ 0 ∧ s'.2 ∉ S
  have hsub : (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 := by
    have hsum_quarter : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
      calc (3 / 4 : ℝ≥0∞) + 1 / 4
          = (4 : ℝ≥0∞)⁻¹ * 3 + (4 : ℝ≥0∞)⁻¹ * 1 := by
              rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        _ = (4 : ℝ≥0∞)⁻¹ * 4 := by
              rw [← mul_add]
              norm_num
        _ = 1 := by
              rw [mul_comm]
              exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    exact ENNReal.sub_eq_of_eq_add (by norm_num : (1 / 4 : ℝ≥0∞) ≠ ⊤) hsum_quarter.symm
  have hlt34 : (3 / 4 : ℝ≥0∞) < 1 := by
    rw [← hsub]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top (by norm_num) (by norm_num)
  have hlim : Tendsto (fun L : ℕ => ((3 / 4 : ℝ≥0∞)) ^ L) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt34
  have hForever : ∀ N : ℕ,
      (urnTrajectory ρ hρ ν) {x : ℕ → UrnState × ℕ |
        B < (x N).1.colors ∧ ∀ t : ℕ, ¬ R (x (N + t)) (x (N + t + 1))} = 0 := by
    intro N
    have hle : ∀ L : ℕ,
        (urnTrajectory ρ hρ ν) {x : ℕ → UrnState × ℕ |
          B < (x N).1.colors ∧ ∀ t : ℕ, ¬ R (x (N + t)) (x (N + t + 1))} ≤
          (3 / 4) ^ L := by
      intro L
      refine le_trans (measure_mono ?_)
        (trajFrom_block_draw_outside_le (ρ := ρ) hρ ν S hS N L)
      intro x hx
      refine ⟨hx.1, fun t ht => ?_⟩
      change ¬ R (x (t + N)) (x (t + 1 + N))
      have e1 : t + N = N + t := Nat.add_comm _ _
      have e2 : t + 1 + N = N + t + 1 := by omega
      rw [e1, e2]
      exact hx.2 t
    have hμ0 : (urnTrajectory ρ hρ ν) {x : ℕ → UrnState × ℕ |
        B < (x N).1.colors ∧ ∀ t : ℕ, ¬ R (x (N + t)) (x (N + t + 1))} ≤ 0 :=
      ge_of_tendsto hlim (Eventually.of_forall hle)
    exact le_antisymm hμ0 bot_le
  have hcolors := urnTrajectory_ae_colors_tendsto_unbounded hρ hν0
  have hnotcol : (urnTrajectory ρ hρ ν)
      {x : ℕ → UrnState × ℕ |
        ¬ ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors} = 0 :=
    ae_iff.mp hcolors
  let Bad : Set (ℕ → UrnState × ℕ) :=
    {x | ∀ t : ℕ, ¬ R (x t) (x (t + 1))}
  have hBad_zero : (urnTrajectory ρ hρ ν) Bad = 0 := by
    have hsubBad : Bad ⊆
        (Bad ∩ {x : ℕ → UrnState × ℕ |
          ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors}) ∪
        {x : ℕ → UrnState × ℕ |
          ¬ ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors} := by
      intro x hx
      by_cases hp : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors
      · left; exact ⟨hx, hp⟩
      · right; exact hp
    have hBad_col : (Bad ∩ {x : ℕ → UrnState × ℕ |
        ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors}) ⊆
        ⋃ N : ℕ, {x : ℕ → UrnState × ℕ |
          B < (x N).1.colors ∧ ∀ t : ℕ, ¬ R (x (N + t)) (x (N + t + 1))} := by
      intro x hx
      obtain ⟨hb, hc⟩ := hx
      obtain ⟨N, hN⟩ := hc (B + 1)
      refine Set.mem_iUnion.mpr ⟨N, ?_⟩
      have hBN : B < (x N).1.colors := by
        have := hN N le_rfl
        omega
      refine ⟨hBN, fun t => ?_⟩
      exact hb (N + t)
    have hUnion0 : (urnTrajectory ρ hρ ν)
        (⋃ N : ℕ, {x : ℕ → UrnState × ℕ |
          B < (x N).1.colors ∧ ∀ t : ℕ, ¬ R (x (N + t)) (x (N + t + 1))}) = 0 :=
      measure_iUnion_null hForever
    have hBad_le0 : (urnTrajectory ρ hρ ν) Bad ≤ 0 :=
      calc (urnTrajectory ρ hρ ν) Bad
          ≤ (urnTrajectory ρ hρ ν) ((Bad ∩ {x : ℕ → UrnState × ℕ |
              ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors}) ∪
            {x : ℕ → UrnState × ℕ |
              ¬ ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors}) :=
            measure_mono hsubBad
        _ ≤ (urnTrajectory ρ hρ ν) (Bad ∩ {x : ℕ → UrnState × ℕ |
              ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors}) +
            (urnTrajectory ρ hρ ν) {x : ℕ → UrnState × ℕ |
              ¬ ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (x n).1.colors} :=
            measure_union_le _ _
        _ ≤ (urnTrajectory ρ hρ ν) (⋃ N : ℕ, {x : ℕ → UrnState × ℕ |
              B < (x N).1.colors ∧ ∀ t : ℕ, ¬ R (x (N + t)) (x (N + t + 1))}) + 0 :=
            add_le_add (measure_mono hBad_col) (le_of_eq hnotcol)
        _ = 0 := by rw [hUnion0, zero_add]
    exact le_antisymm hBad_le0 bot_le
  rw [ae_iff]
  have hset : {x : ℕ → UrnState × ℕ |
      ¬ ∃ t : ℕ, (x (t + 1)).2 ≠ 0 ∧ (x (t + 1)).2 ∉ S} = Bad := by
    ext x
    simp only [Bad, Set.mem_ofPred_eq, not_exists, R]
  rw [hset]
  exact hBad_zero

private def urnSeenNonzero (x : ℕ → UrnState × ℕ) (t : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 t).image fun m => (x m).2).filter fun i => i ≠ 0

private lemma mem_urnSeenNonzero {x : ℕ → UrnState × ℕ} {t i : ℕ} :
    i ∈ urnSeenNonzero x t ↔
      i ≠ 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ t ∧ (x m).2 = i := by
  classical
  unfold urnSeenNonzero
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨m, hm, hdraw⟩, hne⟩
    rw [Finset.mem_Icc] at hm
    exact ⟨hne, m, hm.1, hm.2, hdraw⟩
  · rintro ⟨hne, m, hm1, hmt, hdraw⟩
    exact ⟨⟨m, Finset.mem_Icc.mpr ⟨hm1, hmt⟩, hdraw⟩, hne⟩

private lemma urnSeenNonzero_mono (x : ℕ → UrnState × ℕ) {t t' : ℕ} (ht : t ≤ t') :
    urnSeenNonzero x t ⊆ urnSeenNonzero x t' := by
  intro i hi
  rw [mem_urnSeenNonzero] at hi ⊢
  obtain ⟨hne, m, hm1, hmt, hdraw⟩ := hi
  exact ⟨hne, m, hm1, le_trans hmt ht, hdraw⟩

private lemma mem_urnSeenNonzero_of_draw {x : ℕ → UrnState × ℕ} {m t i : ℕ}
    (hm1 : 1 ≤ m) (hmt : m ≤ t) (hdraw : (x m).2 = i) (hne : i ≠ 0) :
    i ∈ urnSeenNonzero x t := by
  rw [mem_urnSeenNonzero]
  exact ⟨hne, m, hm1, hmt, hdraw⟩

private lemma urnPosCount_eq_card_posIdx (x : ℕ → UrnState × ℕ) (k : ℕ) :
    urnPosCount x k =
      ((Finset.range (urnColorsAtZeroTime x k)).filter
        fun m => 1 ≤ urnDrawCountAtZeroTime x k (m + 1)).card := by
  classical
  let N := urnColorsAtZeroTime x k
  let f : ℕ → ℕ := fun m => urnDrawCountAtZeroTime x k (m + 1)
  have hlist : offspringList x k = (List.range N).map f := rfl
  unfold urnPosCount
  rw [hlist, List.filter_map, List.length_map]
  change ((List.range N).filter fun m => 1 ≤ f m).length =
    ((Finset.range N).filter fun m => 1 ≤ f m).card
  have hnodup : ((List.range N).filter fun m => 1 ≤ f m).Nodup :=
    List.nodup_range.filter _
  have hto : ((List.range N).filter fun m => 1 ≤ f m).toFinset =
      (Finset.range N).filter fun m => 1 ≤ f m := by
    ext m
    simp [Finset.mem_filter]
  rw [← List.toFinset_card_of_nodup hnodup, hto]

private lemma card_seen_le_urnPosCount_of_good {x : ℕ → UrnState × ℕ}
    (hstep : ∀ m : ℕ, (x m).1.colors ≤ (x (m + 1)).1.colors ∧
      (x (m + 1)).2 < (x (m + 1)).1.colors)
    (hzero : ∀ k : ℕ, 1 ≤ k → urnZeroTime x k ≠ ⊤)
    {t M : ℕ} (hM : M ≤ (urnSeenNonzero x t).card) :
    M ≤ urnPosCount x (urnZeroCount x t + 1) := by
  classical
  let k : ℕ := urnZeroCount x t + 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hzt : urnZeroTime x k ≠ ⊤ := hzero k hk1
  let τ : ℕ := (urnZeroTime x k).untopD 0
  have hτcount : urnZeroCount x τ = k :=
    urnZeroCount_untopD_urnZeroTime x hzt
  have htτ : t < τ := by
    by_contra hle
    have hle' : τ ≤ t := le_of_not_gt hle
    have hcnt := urnZeroCount_mono x hle'
    rw [hτcount] at hcnt
    dsimp [k] at hcnt
    omega
  have hmono : Monotone fun n => (x n).1.colors :=
    monotone_nat_of_le_succ fun m => (hstep m).1
  let PosIdx : Finset ℕ :=
    (Finset.range (urnColorsAtZeroTime x k)).filter
      fun m => 1 ≤ urnDrawCountAtZeroTime x k (m + 1)
  have hpos_eq : urnPosCount x k = PosIdx.card :=
    urnPosCount_eq_card_posIdx x k
  have hcolors_def : urnColorsAtZeroTime x k = (x τ).1.colors - 1 := rfl
  have hmaps : Set.MapsTo (fun i : ℕ => i - 1) (urnSeenNonzero x t) PosIdx := by
    intro i hi
    change i ∈ urnSeenNonzero x t at hi
    rw [mem_urnSeenNonzero] at hi
    obtain ⟨hine, m, hm1, hmt, hdraw⟩ := hi
    have hmτ : m ≤ τ := le_of_lt (lt_of_le_of_lt hmt htτ)
    have hdrawlt : (x m).2 < (x m).1.colors := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simpa using (hstep m').2
    have hcol_t : (x m).1.colors ≤ (x t).1.colors := hmono hmt
    have hcol_τ : (x t).1.colors ≤ (x τ).1.colors := hmono htτ.le
    have hi_lt : i < (x τ).1.colors := by
      rw [← hdraw]
      exact lt_of_lt_of_le hdrawlt (le_trans hcol_t hcol_τ)
    have hτ1 : 1 ≤ (x τ).1.colors := (x τ).1.one_le
    have hi_pos : 1 ≤ i := by omega
    have hltN : i - 1 < urnColorsAtZeroTime x k := by
      rw [hcolors_def]
      omega
    have hi_sub : (i - 1) + 1 = i := by omega
    have hcnt_t : 1 ≤ urnColorCount x t i := by
      have hpos : 0 < urnColorCount x t i := by
        unfold urnColorCount
        rw [Finset.card_pos]
        refine ⟨m, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hm1, hmt⟩, hdraw⟩
      omega
    have hcnt_mono : urnColorCount x t i ≤ urnColorCount x τ i :=
      urnColorCount_mono x i htτ.le
    have hdraw_cnt : 1 ≤ urnDrawCountAtZeroTime x k (i - 1 + 1) := by
      rw [hi_sub]
      change 1 ≤ urnColorCount x ((urnZeroTime x k).untopD 0) i
      exact le_trans hcnt_t hcnt_mono
    change i - 1 ∈ PosIdx
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hltN, hdraw_cnt⟩
  have hinj : Set.InjOn (fun i : ℕ => i - 1) (urnSeenNonzero x t) := by
    intro i hi j hj hij
    change i ∈ urnSeenNonzero x t at hi
    change j ∈ urnSeenNonzero x t at hj
    rw [mem_urnSeenNonzero] at hi hj
    have hi_ne : i ≠ 0 := hi.1
    have hj_ne : j ≠ 0 := hj.1
    change i - 1 = j - 1 at hij
    omega
  have hcard_le : (urnSeenNonzero x t).card ≤ PosIdx.card :=
    Finset.card_le_card_of_injOn (fun i : ℕ => i - 1) hmaps hinj
  calc M ≤ (urnSeenNonzero x t).card := hM
    _ ≤ PosIdx.card := hcard_le
    _ = urnPosCount x k := hpos_eq.symm

private lemma exists_stable_urnSeenNonzero_of_card_lt {x : ℕ → UrnState × ℕ} {M : ℕ}
    (h : ∀ t : ℕ, (urnSeenNonzero x t).card < M) :
    ∃ t0 : ℕ, ∀ t ≥ t0, urnSeenNonzero x t = urnSeenNonzero x t0 := by
  classical
  have hMpos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (h 0)
  have h0card : (urnSeenNonzero x 0).card = 0 := by
    unfold urnSeenNonzero
    simp
  let R : Finset ℕ := (Finset.range M).filter fun c =>
    ∃ t : ℕ, (urnSeenNonzero x t).card = c
  have hR0 : 0 ∈ R := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_range.mpr hMpos, ⟨0, h0card⟩⟩
  let c0 : ℕ := R.max' ⟨0, hR0⟩
  have hc0mem : c0 ∈ R := Finset.max'_mem R ⟨0, hR0⟩
  obtain ⟨t0, ht0⟩ := (Finset.mem_filter.mp hc0mem).2
  refine ⟨t0, fun t ht => ?_⟩
  have hcard_t_le : (urnSeenNonzero x t).card ≤ c0 := by
    have hmem : (urnSeenNonzero x t).card ∈ R := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (h t), ⟨t, rfl⟩⟩
    exact Finset.le_max' R ((urnSeenNonzero x t).card) hmem
  rw [← ht0] at hcard_t_le
  have hmono := urnSeenNonzero_mono x ht
  exact (Finset.eq_of_subset_of_card_le hmono hcard_t_le).symm

private lemma urnTrajectory_ae_seen_unbounded {ρ : ℝ} (hρ : 0 < ρ)
    {ν : PMF ℕ} (hν0 : ν 0 < 1) :
    ∀ᵐ x ∂(urnTrajectory ρ hρ ν),
      ∀ M : ℕ, ∃ t : ℕ, M ≤ (urnSeenNonzero x t).card := by
  classical
  have hper : ∀ M : ℕ, ∀ᵐ x ∂(urnTrajectory ρ hρ ν),
      ∃ t : ℕ, M ≤ (urnSeenNonzero x t).card := by
    intro M
    let Bad : Set (ℕ → UrnState × ℕ) :=
      {x | ∀ t : ℕ, (urnSeenNonzero x t).card < M}
    have hBad_zero : (urnTrajectory ρ hρ ν) Bad = 0 := by
      have hcover : Bad ⊆
          ⋃ S : {S : Finset ℕ // S.card < M},
            {x : ℕ → UrnState × ℕ | ¬ ∃ t : ℕ,
              (x (t + 1)).2 ≠ 0 ∧ (x (t + 1)).2 ∉ S.val} := by
        intro x hx
        obtain ⟨t0, ht0⟩ := exists_stable_urnSeenNonzero_of_card_lt hx
        let S : Finset ℕ := urnSeenNonzero x t0
        have hScard : S.card < M := hx t0
        refine Set.mem_iUnion.mpr ⟨⟨S, hScard⟩, ?_⟩
        intro hout
        obtain ⟨t, htne, htnotS⟩ := hout
        have hmem : (x (t + 1)).2 ∈ urnSeenNonzero x (max (t + 1) t0) :=
          mem_urnSeenNonzero_of_draw (x := x) (m := t + 1) (t := max (t + 1) t0)
            (by omega) (le_max_left _ _) rfl htne
        rw [ht0 _ (le_max_right _ _)] at hmem
        exact htnotS hmem
      have hBad_le0 : (urnTrajectory ρ hρ ν) Bad ≤ 0 :=
        calc (urnTrajectory ρ hρ ν) Bad
            ≤ (urnTrajectory ρ hρ ν) (⋃ S : {S : Finset ℕ // S.card < M},
                {x : ℕ → UrnState × ℕ | ¬ ∃ t : ℕ,
                  (x (t + 1)).2 ≠ 0 ∧ (x (t + 1)).2 ∉ S.val}) :=
              measure_mono hcover
          _ = 0 := by
              refine measure_iUnion_null (fun S => ?_)
              have hS := urnTrajectory_ae_draw_outside_finset hρ hν0 S.val
              exact ae_iff.mp hS
      exact le_antisymm hBad_le0 bot_le
    have hnotBad : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), x ∉ Bad := by
      rw [ae_iff]
      simpa using hBad_zero
    filter_upwards [hnotBad] with x hx
    by_contra hno
    have hlt : ∀ t : ℕ, (urnSeenNonzero x t).card < M := by
      intro t
      by_contra hge
      exact hno ⟨t, le_of_not_gt hge⟩
    exact hx hlt
  exact ae_all_iff.mpr hper

private theorem urnTrajectory_ae_urnPosCount_unbounded_aux {ρ : ℝ} (hρ : 0 < ρ)
    {ν : PMF ℕ} (hν0 : ν 0 < 1)
    (hstep_all : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ m : ℕ,
      (x m).1.colors ≤ (x (m + 1)).1.colors ∧
        (x (m + 1)).2 < (x (m + 1)).1.colors)
    (hzero_all : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ k : ℕ, 1 ≤ k →
      urnZeroTime x k ≠ ⊤) :
    ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ M : ℕ, ∃ k : ℕ, M ≤ urnPosCount x k := by
  classical
  filter_upwards [urnTrajectory_ae_seen_unbounded hρ hν0, hstep_all, hzero_all]
    with x hxseen hxstep hxzero M
  obtain ⟨t, ht⟩ := hxseen M
  exact ⟨urnZeroCount x t + 1,
    card_seen_le_urnPosCount_of_good hxstep hxzero ht⟩


/-- Under `ν 0 < 1` and the subcritical urn growth assumptions, the number of
positive-draw children `urnPosCount x k` is unbounded along the urn trajectory a.s.;
hence the root stopping index `rootStopIndex U M` exists a.s. for every `M`. -/
theorem urnTrajectory_ae_urnPosCount_unbounded {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν0 : ν 0 < 1)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ M : ℕ, ∃ k : ℕ, M ≤ urnPosCount x k := by
  classical
  have hstep_all : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ m : ℕ,
      (x m).1.colors ≤ (x (m + 1)).1.colors ∧
        (x (m + 1)).2 < (x (m + 1)).1.colors :=
    urnTrajectory_ae_step ρ hρ ν
  have hzero_all : ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ k : ℕ, 1 ≤ k →
      urnZeroTime x k ≠ ⊤ := by
    have hper : ∀ k : ℕ, ∀ᵐ x ∂(urnTrajectory ρ hρ ν), 1 ≤ k →
        urnZeroTime x k ≠ ⊤ := by
      intro k
      by_cases hk : 1 ≤ k
      · filter_upwards
          [urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν k initialUrn 0]
          with x hx _
        exact hx
      · exact Filter.Eventually.of_forall fun _ h => absurd h hk
    exact ae_all_iff.mpr hper
  exact urnTrajectory_ae_urnPosCount_unbounded_aux hρ hν0 hstep_all hzero_all


/-- Along an independent urn array, the root urn has unbounded positive-draw children
almost surely, so `rootStopIndex U M` exists for every `M` almost surely. -/
theorem urnArrayMeasure_ae_rootPosCount_unbounded {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν0 : ν 0 < 1)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∀ᵐ U ∂(urnArrayMeasure ρ hρ ν), ∀ M : ℕ, ∃ k : ℕ, M ≤ rootPosCount U k := by
  have hmap : (urnArrayMeasure ρ hρ ν).map (fun U : List ℕ → ℕ → UrnState × ℕ => U []) =
      urnTrajectory ρ hρ ν := by
    unfold urnArrayMeasure
    exact Measure.infinitePi_map_eval (fun _ : List ℕ => urnTrajectory ρ hρ ν) []
  have hroot := urnTrajectory_ae_urnPosCount_unbounded hρ hν0 hν_summ hρν
  rw [← hmap] at hroot
  exact ae_of_ae_map (measurable_pi_apply ([] : List ℕ)).aemeasurable hroot

private lemma tsum_eq_zero_add_nat (f : ℕ → ℝ≥0∞) :
    f 0 + ∑' k : ℕ, f (k + 1) = ∑' k : ℕ, f k := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n => ?_
    rw [add_comm, ← Finset.sum_range_succ' f n]
    exact le_iSup (fun m => ∑ i ∈ Finset.range m, f i) (n + 1)
  · refine iSup_le fun n => ?_
    cases n with
    | zero => simp
    | succ n =>
        rw [Finset.sum_range_succ', add_comm]
        exact le_iSup (fun m => f 0 + ∑ i ∈ Finset.range m, f (i + 1)) n

private lemma urnYLaw_zero_toReal_le {ρ : ℝ} (hρ : 0 < ρ) (i ℓ : ℕ) :
    (urnYLaw ρ hρ i ℓ 0).toReal ≤ (1 + ρ) * (urnYLaw ρ hρ i ℓ 1).toReal := by
  have h1p : 0 < 1 + ρ := by linarith
  have hp0 : 0 ≤ ρ / (1 + ρ) := div_nonneg hρ.le h1p.le
  have hp1 : ρ / (1 + ρ) ≤ 1 := div_le_one_of_le₀ (by linarith) h1p.le
  have h1p_div : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by
    field_simp [h1p.ne']
    ring
  have hnonneg0 : 0 ≤ (Nat.choose (0 + (i - ℓ)) 0 : ℝ) *
      (ρ / (1 + ρ)) ^ (i - ℓ + 1) * (1 - ρ / (1 + ρ)) ^ 0 := by
    positivity
  have hnonneg1 : 0 ≤ (Nat.choose (1 + (i - ℓ)) 1 : ℝ) *
      (ρ / (1 + ρ)) ^ (i - ℓ + 1) * (1 - ρ / (1 + ρ)) ^ 1 := by
    positivity
  rw [urnYLaw_apply, urnYLaw_apply,
    ENNReal.toReal_ofReal hnonneg0, ENNReal.toReal_ofReal hnonneg1]
  have hchoose : (Nat.choose (1 + (i - ℓ)) 1 : ℝ) = ((i - ℓ + 1 : ℕ) : ℝ) := by
    rw [Nat.choose_one_right]
    push_cast
    ring
  have hr1 : (1 : ℝ) ≤ ((i - ℓ + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (i - ℓ)))
  have hp_pow_nonneg : 0 ≤ (ρ / (1 + ρ)) ^ (i - ℓ + 1) := pow_nonneg hp0 _
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one, hchoose]
  rw [h1p_div, pow_one]
  have hmul : (1 + ρ) * (((i - ℓ + 1 : ℕ) : ℝ) *
      (ρ / (1 + ρ)) ^ (i - ℓ + 1) * (1 / (1 + ρ))) =
      ((i - ℓ + 1 : ℕ) : ℝ) * (ρ / (1 + ρ)) ^ (i - ℓ + 1) := by
    field_simp [h1p.ne']
  rw [hmul]
  nlinarith

private lemma urnDeltaNMean_nonneg {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (ℓ : ℕ) :
    0 ≤ urnDeltaNMean ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) ℓ := by
  unfold urnDeltaNMean
  have hmean0 : 0 ≤ ∑' j : ℕ, (j : ℝ) * (ν j).toReal :=
    tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg j) ENNReal.toReal_nonneg
  have hratio : 0 ≤ ρ / (ρ - ∑' j : ℕ, (j : ℝ) * (ν j).toReal) :=
    div_nonneg hρ.le (by linarith)
  exact mul_nonneg hmean0 (pow_nonneg hratio ℓ)

private lemma urnMatrixEntry_zero_le_one {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (i : ℕ) :
    urnMatrixEntry ρ hρ ν i 0 ≤
      ENNReal.ofReal (1 + ρ) * urnMatrixEntry ρ hρ ν i 1 := by
  let mean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hterm : ∀ ℓ ∈ Finset.Icc 1 i,
      (urnYLaw ρ hρ i ℓ 0).toReal * urnDeltaNMean ρ mean ℓ ≤
        (1 + ρ) * ((urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ) := by
    intro ℓ hℓ
    have hℓi : ℓ ≤ i := (Finset.mem_Icc.mp hℓ).2
    have hy := urnYLaw_zero_toReal_le hρ i ℓ
    have hd := urnDeltaNMean_nonneg (ρ := ρ) hρ (ν := ν) hρν ℓ
    calc (urnYLaw ρ hρ i ℓ 0).toReal * urnDeltaNMean ρ mean ℓ
        ≤ ((1 + ρ) * (urnYLaw ρ hρ i ℓ 1).toReal) * urnDeltaNMean ρ mean ℓ :=
          mul_le_mul_of_nonneg_right hy hd
      _ = (1 + ρ) * ((urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ) := by ring
  have hsum : (∑ ℓ ∈ Finset.Icc 1 i,
        (urnYLaw ρ hρ i ℓ 0).toReal * urnDeltaNMean ρ mean ℓ) ≤
      (1 + ρ) * ∑ ℓ ∈ Finset.Icc 1 i,
        (urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ := by
    calc (∑ ℓ ∈ Finset.Icc 1 i,
          (urnYLaw ρ hρ i ℓ 0).toReal * urnDeltaNMean ρ mean ℓ)
        ≤ ∑ ℓ ∈ Finset.Icc 1 i,
            (1 + ρ) * ((urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ) :=
          Finset.sum_le_sum hterm
      _ = (1 + ρ) * ∑ ℓ ∈ Finset.Icc 1 i,
            (urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ := by
          rw [Finset.mul_sum]
  have h1 : urnMatrixEntry ρ hρ ν i 0 =
      ENNReal.ofReal (∑ ℓ ∈ Finset.Icc 1 i,
        (urnYLaw ρ hρ i ℓ 0).toReal * urnDeltaNMean ρ mean ℓ) :=
    urnMatrixEntry_eq_tsum hρ hν_summ hρν i 0
  have h2 : urnMatrixEntry ρ hρ ν i 1 =
      ENNReal.ofReal (∑ ℓ ∈ Finset.Icc 1 i,
        (urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ) :=
    urnMatrixEntry_eq_tsum hρ hν_summ hρν i 1
  rw [h1, h2]
  calc ENNReal.ofReal (∑ ℓ ∈ Finset.Icc 1 i,
        (urnYLaw ρ hρ i ℓ 0).toReal * urnDeltaNMean ρ mean ℓ)
      ≤ ENNReal.ofReal ((1 + ρ) * ∑ ℓ ∈ Finset.Icc 1 i,
          (urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ) :=
        ENNReal.ofReal_le_ofReal hsum
    _ = ENNReal.ofReal (1 + ρ) * ENNReal.ofReal
          (∑ ℓ ∈ Finset.Icc 1 i,
            (urnYLaw ρ hρ i ℓ 1).toReal * urnDeltaNMean ρ mean ℓ) := by
        rw [ENNReal.ofReal_mul (by linarith)]

private lemma urnMatrixTrunc_zero_le_one {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {K : ℕ} (hK : 1 ≤ K) (i : ℕ) :
    urnMatrixTrunc ρ hρ ν K i 0 ≤
      ENNReal.ofReal (1 + ρ) * urnMatrixTrunc ρ hρ ν K i 1 := by
  unfold urnMatrixTrunc
  by_cases hi : i ≤ K
  · rw [ite_eq_left ⟨hi, by omega⟩, ite_eq_left ⟨hi, hK⟩]
    exact urnMatrixEntry_zero_le_one hρ hν_summ hρν i
  · rw [ite_eq_right (by simp [hi]), ite_eq_right (by simp [hi])]
    simp

private lemma urnMatrixPowTrunc_col0_le_col1 {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {K : ℕ} (hK : 1 ≤ K) (d : ℕ) :
    urnMatrixPowTrunc ρ hρ ν K d 1 0 ≤
      ENNReal.ofReal (1 + ρ) * urnMatrixPowTrunc ρ hρ ν K d 1 1 := by
  cases d with
  | zero => simp
  | succ d =>
      rw [urnMatrixPowTrunc_succ, urnMatrixPowTrunc_succ]
      have hstep : ∀ j : ℕ,
          urnMatrixPowTrunc ρ hρ ν K d 1 j * urnMatrixTrunc ρ hρ ν K j 0 ≤
            urnMatrixPowTrunc ρ hρ ν K d 1 j *
              (ENNReal.ofReal (1 + ρ) * urnMatrixTrunc ρ hρ ν K j 1) := by
        intro j
        exact mul_le_mul' le_rfl (urnMatrixTrunc_zero_le_one hρ hν_summ hρν hK j)
      calc (∑' j : ℕ, urnMatrixPowTrunc ρ hρ ν K d 1 j * urnMatrixTrunc ρ hρ ν K j 0)
          ≤ ∑' j : ℕ, urnMatrixPowTrunc ρ hρ ν K d 1 j *
              (ENNReal.ofReal (1 + ρ) * urnMatrixTrunc ρ hρ ν K j 1) :=
            tsum_le_tsum hstep
        _ = ENNReal.ofReal (1 + ρ) *
              ∑' j : ℕ, urnMatrixPowTrunc ρ hρ ν K d 1 j * urnMatrixTrunc ρ hρ ν K j 1 := by
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun j => ?_
            ring

private noncomputable def bpPosRowMass (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K r i : ℕ) :
    ℝ≥0∞ :=
  ∑' k : ℕ, urnMatrixPowTrunc ρ hρ ν K r i (k + 1)

private lemma bpRowMass_le_posRowMass {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {K : ℕ} (hK : 1 ≤ K) (r : ℕ) :
    bpRowMass ρ hρ ν K r 1 ≤
      ENNReal.ofReal (2 + ρ) * bpPosRowMass ρ hρ ν K r 1 := by
  let f : ℕ → ℝ≥0∞ := fun k => urnMatrixPowTrunc ρ hρ ν K r 1 k
  have hsplit : f 0 + ∑' k : ℕ, f (k + 1) = ∑' k : ℕ, f k := tsum_eq_zero_add_nat f
  have hpos_eq : bpPosRowMass ρ hρ ν K r 1 = ∑' k : ℕ, f (k + 1) := rfl
  have hf0_le : f 0 ≤ ENNReal.ofReal (1 + ρ) * bpPosRowMass ρ hρ ν K r 1 := by
    have hf1_le : f 1 ≤ bpPosRowMass ρ hρ ν K r 1 := by
      rw [hpos_eq]
      exact le_tsum (fun k => f (k + 1)) 0
    calc f 0 ≤ ENNReal.ofReal (1 + ρ) * f 1 := by
          simpa [f] using urnMatrixPowTrunc_col0_le_col1 hρ hν_summ hρν hK r
      _ ≤ ENNReal.ofReal (1 + ρ) * bpPosRowMass ρ hρ ν K r 1 :=
          mul_le_mul' le_rfl hf1_le
  have hsum_le : ∑' k : ℕ, f (k + 1) ≤ bpPosRowMass ρ hρ ν K r 1 := le_rfl
  have hcadd : ENNReal.ofReal (2 + ρ) =
      ENNReal.ofReal (1 + ρ) + 1 := by
    rw [show (2 + ρ : ℝ) = (1 + ρ) + 1 by ring,
      ENNReal.ofReal_add (by linarith) (by norm_num), ENNReal.ofReal_one]
  calc ∑' k : ℕ, f k
      = f 0 + ∑' k : ℕ, f (k + 1) := hsplit.symm
    _ ≤ ENNReal.ofReal (1 + ρ) * bpPosRowMass ρ hρ ν K r 1 +
          bpPosRowMass ρ hρ ν K r 1 := add_le_add hf0_le hsum_le
    _ = (ENNReal.ofReal (1 + ρ) + 1) * bpPosRowMass ρ hρ ν K r 1 := by
        rw [add_mul, one_mul]
    _ = ENNReal.ofReal (2 + ρ) * bpPosRowMass ρ hρ ν K r 1 := by rw [hcadd]



private lemma list_map_sum_eq_tsum_count_aux (L : List ℕ) (f : ℕ → ℝ≥0∞) :
    (L.map f).sum = ∑' k : ℕ, (L.count k : ℝ≥0∞) * f k := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hterm : ∀ k : ℕ,
          (((a :: rest).count k : ℕ) : ℝ≥0∞) * f k =
            (if k = a then f a else 0) + (rest.count k : ℝ≥0∞) * f k := by
        intro k
        rw [List.count_cons, Nat.cast_add, right_distrib, add_comm]
        congr 1
        by_cases hk : k = a
        · subst hk
          simp
        · have hb : (a == k) = false := by
            rw [beq_eq_false_iff_ne]
            exact fun h => hk h.symm
          simp [hk, hb]
      have hsingle : (∑' k : ℕ, (if k = a then f a else 0)) = f a := by
        rw [tsum_eq_single a]
        · simp
        · intro k hk
          simp [hk]
      simp_rw [hterm]
      rw [tsum_add, hsingle]

private lemma list_length_eq_tsum_count_aux (L : List ℕ) :
    (((L.length : ℕ) : ℝ≥0∞)) = ∑' k : ℕ, (L.count k : ℝ≥0∞) := by
  have h := list_map_sum_eq_tsum_count_aux L (fun _ => (1 : ℝ≥0∞))
  simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] using h

private lemma count_filter_pos (L : List ℕ) (m : ℕ) :
    (L.filter fun y => 1 ≤ y).count (m + 1) = L.count (m + 1) := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
      rw [List.filter_cons]
      by_cases ha : 1 ≤ a
      · rw [ite_eq_left (decide_eq_true ha), List.count_cons, List.count_cons, ih]
      · rw [ite_eq_right (by simp [ha]), List.count_cons, ih]
        have hne : a ≠ m + 1 := by omega
        simp [hne]

private lemma count_filter_pos_zero (L : List ℕ) :
    (L.filter fun y => 1 ≤ y).count 0 = 0 := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
      rw [List.filter_cons]
      by_cases ha : 1 ≤ a
      · rw [ite_eq_left (decide_eq_true ha), List.count_cons, ih]
        have hne : a ≠ 0 := by omega
        simp [hne]
      · rw [ite_eq_right (by simp [ha])]
        exact ih

private lemma list_pos_length_eq_tsum_count (L : List ℕ) :
    (((L.filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞) =
      ∑' k : ℕ, (L.count (k + 1) : ℝ≥0∞) := by
  let Lp := L.filter fun y => 1 ≤ y
  have hlen := list_length_eq_tsum_count_aux Lp
  have hsplit : (∑' k : ℕ, (Lp.count k : ℝ≥0∞)) =
      ((Lp.count 0 : ℕ) : ℝ≥0∞) + ∑' k : ℕ, (Lp.count (k + 1) : ℝ≥0∞) :=
    (tsum_eq_zero_add_nat (fun k => (Lp.count k : ℝ≥0∞))).symm
  rw [hsplit, count_filter_pos_zero] at hlen
  simp only [Nat.cast_zero, zero_add] at hlen
  change (((Lp.length : ℕ) : ℝ≥0∞)) = ∑' k : ℕ, (L.count (k + 1) : ℝ≥0∞)
  rw [hlen]
  refine tsum_congr fun k => ?_
  exact_mod_cast congrArg (fun n : ℕ => (n : ℝ≥0∞)) (count_filter_pos L k)

/-- Positive-type generation volume of a branching trajectory: only particles with
type `≥ 1` are counted (type-`0` children are leaves with no local time). -/
@[expose] noncomputable def bpPosVolume (D : ℕ) (Z : ℕ → List ℕ) : ℕ :=
  ∑ d ∈ Finset.range D, ((Z d).filter fun y => 1 ≤ y).length

lemma measurable_bpPosVolumeReal (D : ℕ) :
    Measurable fun Z : ℕ → List ℕ => ((bpPosVolume D Z : ℕ) : ℝ) := by
  have hEq : (fun Z : ℕ → List ℕ => ((bpPosVolume D Z : ℕ) : ℝ)) =
      fun Z => ∑ d ∈ Finset.range D,
        (((Z d).filter fun y => 1 ≤ y).length : ℝ) := by
    funext Z
    simp [bpPosVolume, Nat.cast_sum]
  rw [hEq]
  exact Finset.measurable_sum _ fun d _ =>
    (Measurable.of_discrete (f := fun L : List ℕ =>
      (((L.filter fun y => 1 ≤ y).length : ℕ) : ℝ))).comp
      (measurable_pi_apply d)

lemma measurable_bpPosVolumeSqReal (D : ℕ) :
    Measurable fun Z : ℕ → List ℕ => ((bpPosVolume D Z : ℕ) : ℝ) ^ 2 :=
  (measurable_bpPosVolumeReal D).pow_const 2

lemma bpPosVolume_le_bpVolume (D : ℕ) (Z : ℕ → List ℕ) :
    bpPosVolume D Z ≤ bpVolume D Z := by
  unfold bpPosVolume bpVolume
  refine Finset.sum_le_sum fun d _ => ?_
  exact List.length_filter_le _ _

private lemma bpPosRowMass_le_bpRowMass (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K r : ℕ) :
    bpPosRowMass ρ hρ ν K r 1 ≤ bpRowMass ρ hρ ν K r 1 := by
  let f : ℕ → ℝ≥0∞ := fun k => urnMatrixPowTrunc ρ hρ ν K r 1 k
  have hsplit : f 0 + ∑' k : ℕ, f (k + 1) = ∑' k : ℕ, f k := tsum_eq_zero_add_nat f
  have hpos : bpPosRowMass ρ hρ ν K r 1 = ∑' k : ℕ, f (k + 1) := rfl
  have hrow : bpRowMass ρ hρ ν K r 1 = ∑' k : ℕ, f k := rfl
  rw [hpos, hrow, ← hsplit]
  exact le_add_self

private lemma lintegral_pos_length_gen (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (K i d : ℕ) :
    ∫⁻ Z, (((Z d).filter fun y => 1 ≤ y).length : ℝ≥0∞)
        ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      ∑' k : ℕ, urnMatrixPowTrunc ρ hρ ν K d i (k + 1) := by
  have hcongr : ∫⁻ Z, (((Z d).filter fun y => 1 ≤ y).length : ℝ≥0∞)
        ∂(bpTrajectoryTrunc ρ hρ ν K i) =
      ∫⁻ Z, (∑' k : ℕ, ((Z d).count (k + 1) : ℝ≥0∞))
        ∂(bpTrajectoryTrunc ρ hρ ν K i) :=
    lintegral_congr fun Z => list_pos_length_eq_tsum_count (Z d)
  rw [hcongr, lintegral_tsum]
  · exact tsum_congr fun k => bpTrajectoryTrunc_count_expectation ρ hρ ν K d i (k + 1)
  · intro k
    exact (((Measurable.of_discrete (f := fun L : List ℕ => (L.count (k + 1) : ℝ≥0∞))).comp
      (measurable_pi_apply d))).aemeasurable

private lemma lintegral_bpPosVolume_eq_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K D : ℕ) :
    ∫⁻ Z, ((bpPosVolume D Z : ℕ) : ℝ≥0∞) ∂(bpTrajectoryTrunc ρ hρ ν K 1) =
      ∑ r ∈ Finset.range D, bpPosRowMass ρ hρ ν K r 1 := by
  have hcongr : ∫⁻ Z, ((bpPosVolume D Z : ℕ) : ℝ≥0∞)
        ∂(bpTrajectoryTrunc ρ hρ ν K 1) =
      ∫⁻ Z, (∑ r ∈ Finset.range D,
        (((Z r).filter fun y => 1 ≤ y).length : ℝ≥0∞))
        ∂(bpTrajectoryTrunc ρ hρ ν K 1) := by
    refine lintegral_congr fun Z => ?_
    simp [bpPosVolume, Nat.cast_sum]
  rw [hcongr, lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun r _ => ?_
    exact lintegral_pos_length_gen ρ hρ ν K 1 r
  · intro r _
    have hm : Measurable fun Z : ℕ → List ℕ =>
        (((Z r).filter fun y => 1 ≤ y).length : ℝ≥0∞) :=
      (Measurable.of_discrete (f := fun L : List ℕ =>
        (((L.filter fun y => 1 ≤ y).length : ℕ) : ℝ≥0∞))).comp (measurable_pi_apply r)
    exact hm

private lemma lintegral_bpVolume_eq_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K D : ℕ) :
    ∫⁻ Z, ((bpVolume D Z : ℕ) : ℝ≥0∞) ∂(bpTrajectoryTrunc ρ hρ ν K 1) =
      ∑ r ∈ Finset.range D, bpRowMass ρ hρ ν K r 1 := by
  have hcongr : ∫⁻ Z, ((bpVolume D Z : ℕ) : ℝ≥0∞)
        ∂(bpTrajectoryTrunc ρ hρ ν K 1) =
      ∫⁻ Z, (∑ r ∈ Finset.range D, ((Z r).length : ℝ≥0∞))
        ∂(bpTrajectoryTrunc ρ hρ ν K 1) := by
    refine lintegral_congr fun Z => ?_
    simp [bpVolume, Nat.cast_sum]
  rw [hcongr, lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun r _ => ?_
    exact bpTrajectoryTrunc_length ρ hρ ν K 1 r
  · intro r _
    exact ((Measurable.of_discrete (f := fun L : List ℕ => (L.length : ℝ≥0∞))).comp
      (measurable_pi_apply r))

private lemma integral_bpPosVolume_eq_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K D : ℕ) (hrowfin : ∀ r : ℕ, bpRowMass ρ hρ ν K r 1 ≠ ⊤) :
    ∫ Z, ((bpPosVolume D Z : ℕ) : ℝ) ∂(bpTrajectoryTrunc ρ hρ ν K 1) =
      ∑ r ∈ Finset.range D, (bpPosRowMass ρ hρ ν K r 1).toReal := by
  have hnn : ∀ Z : ℕ → List ℕ, 0 ≤ ((bpPosVolume D Z : ℕ) : ℝ) :=
    fun Z => Nat.cast_nonneg _
  have hmeas : AEStronglyMeasurable (fun Z : ℕ → List ℕ => ((bpPosVolume D Z : ℕ) : ℝ))
      (bpTrajectoryTrunc ρ hρ ν K 1) := (measurable_bpPosVolumeReal D).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas]
  have hof : (fun Z : ℕ → List ℕ => ENNReal.ofReal ((bpPosVolume D Z : ℕ) : ℝ)) =
      fun Z : ℕ → List ℕ => ((bpPosVolume D Z : ℕ) : ℝ≥0∞) := by
    funext Z
    exact ENNReal.ofReal_natCast (bpPosVolume D Z)
  rw [hof, lintegral_bpPosVolume_eq_sum]
  have hfin : ∀ r ∈ Finset.range D, bpPosRowMass ρ hρ ν K r 1 ≠ ⊤ := by
    intro r _
    exact ne_top_of_le_ne_top (hrowfin r)
      (bpPosRowMass_le_bpRowMass ρ hρ ν K r)
  exact ENNReal.toReal_sum hfin

private lemma integral_bpVolume_eq_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (K D : ℕ) (hrowfin : ∀ r : ℕ, bpRowMass ρ hρ ν K r 1 ≠ ⊤) :
    ∫ Z, ((bpVolume D Z : ℕ) : ℝ) ∂(bpTrajectoryTrunc ρ hρ ν K 1) =
      ∑ r ∈ Finset.range D, (bpRowMass ρ hρ ν K r 1).toReal := by
  have hnn : ∀ Z : ℕ → List ℕ, 0 ≤ ((bpVolume D Z : ℕ) : ℝ) :=
    fun Z => Nat.cast_nonneg _
  have hmeas : AEStronglyMeasurable (fun Z : ℕ → List ℕ => ((bpVolume D Z : ℕ) : ℝ))
      (bpTrajectoryTrunc ρ hρ ν K 1) := (measurable_bpVolumeReal D).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas]
  have hof : (fun Z : ℕ → List ℕ => ENNReal.ofReal ((bpVolume D Z : ℕ) : ℝ)) =
      fun Z : ℕ → List ℕ => ((bpVolume D Z : ℕ) : ℝ≥0∞) := by
    funext Z
    exact ENNReal.ofReal_natCast (bpVolume D Z)
  rw [hof, lintegral_bpVolume_eq_sum]
  have hfin : ∀ r ∈ Finset.range D, bpRowMass ρ hρ ν K r 1 ≠ ⊤ := by
    intro r _
    exact hrowfin r
  exact ENNReal.toReal_sum hfin

/-- **Type-1 positive-volume first moment.** For `K = ⌈c log D⌉`, eventually
`E_1[bpPosVolume D] ≥ c' D`, with the same uniform constant scale as `bpVolume`. -/
theorem eventually_type_one_bpPosVolume_first_moment_ge {ρ t C c : ℝ} (hρpos : 0 < ρ)
    (ν : PMF ℕ) (ht : 1 ≤ t) (htρ : t < ρ) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρpos ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ D : ℕ in atTop,
      c' * (D : ℝ) ≤
        ∫ Z, (((bpPosVolume D Z : ℕ) : ℝ))
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) := by
  obtain ⟨c0, hc0pos, hVol⟩ := eventually_type_one_bpVolume_first_moment_ge
    (ρ := ρ) (t := t) (C := C) (c := c) hρpos ν ht htρ hC0 hc hclog hC hfin
    hν_summ hρν hm_pos hcrit
  refine ⟨c0 / (2 + ρ), by positivity, ?_⟩
  have hK1 : ∀ᶠ D : ℕ in atTop, 1 ≤ ⌈c * Real.log D⌉₊ :=
    (tendsto_ceil_const_mul_log_atTop hc).eventually (eventually_ge_atTop 1)
  filter_upwards [hVol, hK1] with D hD hK
  set K : ℕ := ⌈c * Real.log D⌉₊ with hKdef
  have hrowfin : ∀ r : ℕ, bpRowMass ρ hρpos ν K r 1 ≠ ⊤ := by
    intro r
    have h := tsum_urnMatrixPowTrunc_le_rowBound (ρ := ρ) (t := t) (C := C)
      hρpos ν K hC r 1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa [bpRowMass] using h)
  have hposfin : ∀ r : ℕ, bpPosRowMass ρ hρpos ν K r 1 ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top (hrowfin r) (bpPosRowMass_le_bpRowMass ρ hρpos ν K r)
  have hIvol := integral_bpVolume_eq_sum ρ hρpos ν K D hrowfin
  have hIpos := integral_bpPosVolume_eq_sum ρ hρpos ν K D hrowfin
  have hrow_le : ∀ r ∈ Finset.range D,
      (bpRowMass ρ hρpos ν K r 1).toReal ≤
        (2 + ρ) * (bpPosRowMass ρ hρpos ν K r 1).toReal := by
    intro r _
    have hle := bpRowMass_le_posRowMass hρpos hν_summ hρν hK r
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hposfin r)) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 + ρ)] at hto
    exact hto
  have hsum_le : ∑ r ∈ Finset.range D, (bpRowMass ρ hρpos ν K r 1).toReal ≤
      (2 + ρ) * ∑ r ∈ Finset.range D, (bpPosRowMass ρ hρpos ν K r 1).toReal := by
    calc ∑ r ∈ Finset.range D, (bpRowMass ρ hρpos ν K r 1).toReal
        ≤ ∑ r ∈ Finset.range D, (2 + ρ) * (bpPosRowMass ρ hρpos ν K r 1).toReal :=
          Finset.sum_le_sum hrow_le
      _ = (2 + ρ) * ∑ r ∈ Finset.range D, (bpPosRowMass ρ hρpos ν K r 1).toReal := by
          rw [Finset.mul_sum]
  have hvol_le : ∫ Z, ((bpVolume D Z : ℕ) : ℝ) ∂(bpTrajectoryTrunc ρ hρpos ν K 1) ≤
      (2 + ρ) * ∫ Z, ((bpPosVolume D Z : ℕ) : ℝ)
        ∂(bpTrajectoryTrunc ρ hρpos ν K 1) := by
    rw [hIvol, hIpos]
    exact hsum_le
  have hpos_target : (c0 / (2 + ρ)) * (D : ℝ) ≤
      ∫ Z, ((bpPosVolume D Z : ℕ) : ℝ) ∂(bpTrajectoryTrunc ρ hρpos ν K 1) := by
    have hD0 : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
    have h1 : (c0 / (2 + ρ)) * (D : ℝ) * (2 + ρ) ≤
        (∫ Z, ((bpPosVolume D Z : ℕ) : ℝ) ∂(bpTrajectoryTrunc ρ hρpos ν K 1)) * (2 + ρ) := by
      calc (c0 / (2 + ρ)) * (D : ℝ) * (2 + ρ)
          = c0 * (D : ℝ) := by field_simp [show (2 + ρ) ≠ 0 by positivity]
        _ ≤ ∫ Z, ((bpVolume D Z : ℕ) : ℝ) ∂(bpTrajectoryTrunc ρ hρpos ν K 1) := hD
        _ ≤ (∫ Z, ((bpPosVolume D Z : ℕ) : ℝ)
              ∂(bpTrajectoryTrunc ρ hρpos ν K 1)) * (2 + ρ) := by
            rw [mul_comm]
            exact hvol_le
    exact le_of_mul_le_mul_right h1 (by linarith : (0 : ℝ) < 2 + ρ)
  simpa [K] using hpos_target


/-- **Type-1 positive-volume second moment.** Same `C D³ log D` bound as `bpVolume`,
since `bpPosVolume ≤ bpVolume`. -/
theorem eventually_type_one_bpPosVolume_sq_le {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ Cvol : ℝ, 0 < Cvol ∧ ∀ᶠ D : ℕ in atTop,
      (∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)
        ≤ ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ)))) ∧
      (∫ Z, (((bpPosVolume D Z : ℕ) : ℝ)) ^ 2
          ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)
        ≤ Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
  obtain ⟨Cvol, hCvol, hEv⟩ := eventually_type_one_bpVolume_sq_le ν hm hρ hρpos ht1 ht ht2
    hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0 hc hC hν_summ hρν hm_pos hcrit
  refine ⟨Cvol, hCvol, ?_⟩
  filter_upwards [hEv, eventually_ge_atTop (3 : ℕ)] with D hD hD3
  have hpt : ∀ Z : ℕ → List ℕ,
      (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 ≤ (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 := by
    intro Z
    have hle : (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ≤ (((bpVolume D Z : ℕ)) : ℝ≥0∞) := by
      exact_mod_cast bpPosVolume_le_bpVolume D Z
    exact pow_le_pow_left' hle 2
  have hlint : ∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) ≤
      ∫⁻ Z, (((bpVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) :=
    lintegral_mono hpt
  have h1 : ∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) ≤
      ENNReal.ofReal (Cvol * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) :=
    hlint.trans hD.1
  have hInt_eq : ∫ Z, (((bpPosVolume D Z : ℕ) : ℝ)) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) =
      (∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun Z : ℕ → List ℕ => sq_nonneg (((bpPosVolume D Z : ℕ)) : ℝ))
      (measurable_bpPosVolumeSqReal D).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun Z => ?_
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine ⟨h1, ?_⟩
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by
    have hCvol_nn : 0 ≤ Cvol := hCvol.le
    have hDnn : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
    have hlog_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
    positivity)] at hto
  rw [← hInt_eq] at hto
  exact hto

private lemma chebyshev_iid_bpPosVolume {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {K D M : ℕ} (hM : 0 < M) (hD : 0 < D) {c C : ℝ} (hc : 0 < c)
    (hmean : c * (D : ℝ) ≤
      ∫ Z, (((bpPosVolume D Z : ℕ) : ℝ))
        ∂(bpTrajectoryTrunc ρ hρ ν K 1))
    (hmem : MemLp (fun Z : ℕ → List ℕ => (((bpPosVolume D Z : ℕ) : ℝ))) 2
      (bpTrajectoryTrunc ρ hρ ν K 1))
    (hsq : (∫ Z, ((((bpPosVolume D Z : ℕ) : ℝ)) ^ 2)
        ∂(bpTrajectoryTrunc ρ hρ ν K 1)) ≤ C * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) :
    (Measure.pi (fun _ : Fin M => bpTrajectoryTrunc ρ hρ ν K 1)).real
      {ω : Fin M → (ℕ → List ℕ) |
        (∑ j : Fin M, (((bpPosVolume D (ω j) : ℕ) : ℝ))) ≤
          (c * (M : ℝ) * (D : ℝ)) / 2}
      ≤ 4 * C * (D : ℝ) * Real.log (D : ℝ) / (c ^ 2 * (M : ℝ)) := by
  let μ1 : Measure (ℕ → List ℕ) := bpTrajectoryTrunc ρ hρ ν K 1
  let Ω := Fin M → (ℕ → List ℕ)
  let μM : Measure Ω := Measure.pi (fun _ : Fin M => μ1)
  let V : (ℕ → List ℕ) → ℝ := fun Z => (((bpPosVolume D Z : ℕ) : ℝ))
  let X : Ω → ℝ := fun ω => ∑ j : Fin M, V (ω j)
  have hμ1_prob : IsProbabilityMeasure μ1 := by
    constructor
    dsimp only [μ1]
    unfold bpTrajectoryTrunc
    exact measure_univ
  have : IsProbabilityMeasure μ1 := hμ1_prob
  have hVint : Integrable V μ1 := hmem.integrable (by norm_num)
  have hcoord_int : ∀ j : Fin M, Integrable (fun ω : Ω => V (ω j)) μM := by
    intro j
    exact MeasureTheory.integrable_comp_eval (μ := fun _ : Fin M => μ1) (i := j) hVint
  have hmean_pi : (∫ ω, X ω ∂μM) = (M : ℝ) * (∫ Z, V Z ∂μ1) := by
    change ∫ ω : Ω, (∑ j : Fin M, V (ω j)) ∂μM = (M : ℝ) * ∫ Z, V Z ∂μ1
    rw [show (fun ω : Ω => ∑ j : Fin M, V (ω j)) =
        fun ω => ∑ j ∈ (Finset.univ : Finset (Fin M)), V (ω j) by
      funext ω; simp]
    rw [MeasureTheory.integral_finsetSum (Finset.univ)]
    · have hsingle : ∀ j : Fin M,
          (∫ ω : Ω, V (ω j) ∂μM) = ∫ Z, V Z ∂μ1 := fun j =>
        MeasureTheory.integral_comp_eval (μ := fun _ : Fin M => μ1) (i := j)
          (measurable_bpPosVolumeReal D).aestronglyMeasurable
      simp_rw [hsingle]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · exact fun j _ => hcoord_int j
  have hXint_ge : (M : ℝ) * (c * (D : ℝ)) ≤ ∫ ω, X ω ∂μM := by
    rw [hmean_pi]
    exact mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg M)
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hMP_eval : ∀ j : Fin M,
      MeasurePreserving (fun ω : Ω => ω j) μM μ1 := fun j =>
    measurePreserving_eval (fun _ : Fin M => μ1) j
  have hMemLp_coord : ∀ j : Fin M, MemLp (fun ω : Ω => V (ω j)) 2 μM := fun j =>
    hmem.comp_measurePreserving (hMP_eval j)
  have hVar_sum : ProbabilityTheory.variance X μM =
      (M : ℝ) * ProbabilityTheory.variance V μ1 := by
    have h := ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin M => μ1)
      (X := fun _ => V) (fun _ => hmem)
    have heq : X = (∑ i : Fin M, fun ω : Ω => V (ω i)) := by
      funext ω
      simp [X, Finset.sum_apply]
    rw [heq]
    dsimp only [μM]
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hVar_single_le : ProbabilityTheory.variance V μ1 ≤
      ∫ Z, (V Z) ^ 2 ∂μ1 :=
    ProbabilityTheory.variance_le_expectation_sq (μ := μ1) (X := V)
      (measurable_bpPosVolumeReal D).aestronglyMeasurable
  have hVar_le : ProbabilityTheory.variance X μM ≤
      (M : ℝ) * (C * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) := by
    calc ProbabilityTheory.variance X μM
        = (M : ℝ) * ProbabilityTheory.variance V μ1 := hVar_sum
      _ ≤ (M : ℝ) * (∫ Z, (V Z) ^ 2 ∂μ1) :=
          mul_le_mul_of_nonneg_left hVar_single_le (Nat.cast_nonneg M)
      _ ≤ (M : ℝ) * (C * ((D : ℝ) ^ 3 * Real.log (D : ℝ))) :=
          mul_le_mul_of_nonneg_left (by simpa [V, μ1] using hsq) (Nat.cast_nonneg M)
  have memLp_sum_finset : ∀ s : Finset (Fin M),
      MemLp (fun ω : Ω => ∑ j ∈ s, V (ω j)) 2 μM := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
    | insert a s ha ih =>
        have heq : (fun ω : Ω => ∑ j ∈ insert a s, V (ω j)) =
            fun ω => V (ω a) + ∑ j ∈ s, V (ω j) := by
          funext ω
          rw [Finset.sum_insert ha]
        rw [heq]
        exact (hMemLp_coord a).add ih
  have hXmem : MemLp X 2 μM := by
    have h := memLp_sum_finset Finset.univ
    simpa [X, Finset.sum_apply] using h
  let t : ℝ := c * (M : ℝ) * (D : ℝ) / 2
  have htpos : 0 < t := by
    dsimp only [t]
    positivity
  have hsub : {ω : Ω | X ω ≤ t} ⊆
      {ω : Ω | t ≤ |X ω - ∫ ω, X ω ∂μM|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hω' : X ω ≤ c * (M : ℝ) * (D : ℝ) / 2 := by simpa [t] using hω
    have hmean_ge : c * (M : ℝ) * (D : ℝ) ≤ ∫ ω, X ω ∂μM := by
      have := hXint_ge
      have hEq : (M : ℝ) * (c * (D : ℝ)) = c * (M : ℝ) * (D : ℝ) := by ring
      linarith
    have hle : t ≤ (∫ ω, X ω ∂μM) - X ω := by
      have ht_eq : t = c * (M : ℝ) * (D : ℝ) / 2 := rfl
      linarith
    have hnonneg : 0 ≤ (∫ ω, X ω ∂μM) - X ω := le_trans htpos.le hle
    have hsub_eq : X ω - ∫ ω, X ω ∂μM = -((∫ ω, X ω ∂μM) - X ω) := by ring
    rw [hsub_eq, abs_neg, abs_of_nonneg hnonneg]
    exact hle
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (μ := μM) hXmem (c := t) htpos
  have hreal_le : μM.real {ω : Ω | X ω ≤ t} ≤
      ProbabilityTheory.variance X μM / t ^ 2 := by
    calc μM.real {ω : Ω | X ω ≤ t}
        ≤ μM.real {ω : Ω | t ≤ |X ω - ∫ ω, X ω ∂μM|} := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ = (μM {ω : Ω | t ≤ |X ω - ∫ ω, X ω ∂μM|}).toReal := rfl
      _ ≤ (ENNReal.ofReal (ProbabilityTheory.variance X μM / t ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = ProbabilityTheory.variance X μM / t ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg X μM)
            (sq_nonneg t))
  refine hreal_le.trans ?_
  have hdiv : ProbabilityTheory.variance X μM / t ^ 2 ≤
      ((M : ℝ) * (C * ((D : ℝ) ^ 3 * Real.log (D : ℝ)))) / t ^ 2 :=
    div_le_div_of_nonneg_right hVar_le (sq_nonneg t)
  refine hdiv.trans_eq ?_
  dsimp only [t]
  field_simp [hc.ne', hMposR.ne', hDposR.ne']
  ring

/-- Finite second moment of `bpPosVolume` from a finite `ℝ≥0∞` lintegral of its square. -/
private lemma memLp_bpPosVolume_two_of_lintegral_lt {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    {K D : ℕ}
    (hfin : ∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρ ν K 1) < ⊤) :
    MemLp (fun Z : ℕ → List ℕ => (((bpPosVolume D Z : ℕ) : ℝ))) 2
      (bpTrajectoryTrunc ρ hρ ν K 1) := by
  rw [memLp_two_iff_integrable_sq (measurable_bpPosVolumeReal D).aestronglyMeasurable]
  refine ⟨(measurable_bpPosVolumeSqReal D).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z : ℕ → List ℕ =>
    sq_nonneg (((bpPosVolume D Z : ℕ) : ℝ)))]
  have hcongr : (fun Z : ℕ → List ℕ => ENNReal.ofReal
        ((((bpPosVolume D Z : ℕ) : ℝ)) ^ 2)) =
      fun Z : ℕ → List ℕ => (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2 := by
    funext Z
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hcongr]
  exact hfin

/-- **Instantiated i.i.d. Chebyshev bound** for the type-1 truncated branching process
at truncation `K = ⌈c log D⌉`, uniform in `M ≥ 1`. -/
theorem eventually_chebyshev_iid_bpPosVolume {m m₂ t ρ κ k1 a C c : ℝ} (ν : PMF ℕ)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρpos ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ᶠ D : ℕ in atTop, ∀ {M : ℕ}, 0 < M →
      (Measure.pi
          (fun _ : Fin M =>
            bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)).real
        {ω : Fin M → (ℕ → List ℕ) |
          (∑ j : Fin M, (((bpPosVolume D (ω j) : ℕ) : ℝ))) ≤
            (c₀ * (M : ℝ) * (D : ℝ)) / 2}
        ≤ 4 * C₀ * (D : ℝ) * Real.log (D : ℝ) / (c₀ ^ 2 * (M : ℝ)) := by
  have htρ : t < ρ := by rw [hρ]; linarith
  obtain ⟨c₀, hc₀pos, hMeanEv⟩ := eventually_type_one_bpPosVolume_first_moment_ge
    (ρ := ρ) (t := t) (C := C) (c := c) hρpos ν ht htρ hC0 hc hclog hC hfin hν_summ
    hρν hm_pos hcrit
  obtain ⟨C₀, hC₀pos, hSqEv⟩ := eventually_type_one_bpPosVolume_sq_le ν hm hρ hρpos ht1 ht ht2
    hκ hk1 hmean hsecond hmean_top hsecond_top hconst ha hC0 hc hC hν_summ hρν hm_pos hcrit
  refine ⟨c₀, C₀, hc₀pos, hC₀pos, ?_⟩
  filter_upwards [hMeanEv, hSqEv, eventually_ge_atTop (1 : ℕ)] with D hMeanD hSqD hD1
  intro M hM
  have hDpos : 0 < D := by omega
  have hsq : (∫ Z, ((((bpPosVolume D Z : ℕ) : ℝ)) ^ 2)
      ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1)) ≤
      C₀ * ((D : ℝ) ^ 3 * Real.log (D : ℝ)) := hSqD.2
  have hL2_fin : ∫⁻ Z, (((bpPosVolume D Z : ℕ)) : ℝ≥0∞) ^ 2
        ∂(bpTrajectoryTrunc ρ hρpos ν (⌈c * Real.log D⌉₊) 1) < ⊤ :=
    lt_of_le_of_lt hSqD.1 ENNReal.ofReal_lt_top
  have hmem := memLp_bpPosVolume_two_of_lintegral_lt hρpos ν hL2_fin
  exact chebyshev_iid_bpPosVolume hρpos ν hM hDpos hc₀pos hMeanD hmem hsq

/-! ### Milestone 4B-2: total-local-time bounds and root-loop-time tail -/



/-! ### Step 3A: root-stop-index conditional Chebyshev bound -/

/-- Index list of positive entries of a list of offspring types. -/
private noncomputable def positiveChildIdxListFromOffspring (l : List ℕ) : List ℕ :=
  ((List.range l.length).filter fun m => 1 ≤ l.getD m 0).map fun m => m + 1

/-- Positive-draw child indices of the root urn at its `k`-th zero time. -/
private noncomputable def activeChildList (x : ℕ → UrnState × ℕ) (k : ℕ) : List ℕ :=
  positiveChildIdxListFromOffspring (offspringList x k)

/-- `j`-th active child index (fallback `0` if out of range). -/
private noncomputable def activeChildAt (x : ℕ → UrnState × ℕ) (k j : ℕ) : ℕ :=
  (activeChildList x k).getD j 0

private lemma map_range_getD_eq (l : List ℕ) :
    (List.range l.length).map (fun m => l.getD m 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem_of_lt hi2

private lemma length_activeChildList (x : ℕ → UrnState × ℕ) (k : ℕ) :
    (activeChildList x k).length = urnPosCount x k := by
  unfold activeChildList positiveChildIdxListFromOffspring urnPosCount
  rw [List.length_map]
  let l := offspringList x k
  change ((List.range l.length).filter fun m => 1 ≤ l.getD m 0).length =
    (l.filter fun y => 1 ≤ y).length
  rw [← List.length_map (f := fun m => l.getD m 0)]
  have hf := List.filter_map (p := fun y : ℕ => decide (1 ≤ y))
    (f := fun m => l.getD m 0) (l := List.range l.length)
  rw [map_range_getD_eq l] at hf
  rw [show List.map (fun m => l.getD m 0)
      (List.filter (fun m => decide (1 ≤ l.getD m 0)) (List.range l.length)) =
      List.filter (fun y => decide (1 ≤ y)) l from by
    simpa [Function.comp_def] using hf.symm]

private lemma mem_activeChildList_iff {x : ℕ → UrnState × ℕ} {k c : ℕ} :
    c ∈ activeChildList x k ↔
      1 ≤ c ∧ c ≤ urnColorsAtZeroTime x k ∧
        1 ≤ urnDrawCountAtZeroTime x k c := by
  unfold activeChildList positiveChildIdxListFromOffspring
  rw [List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [List.mem_filter] at hm
    rcases hm with ⟨hmrange, hmpos⟩
    have hmpos : 1 ≤ (offspringList x k).getD m 0 := of_decide_eq_true hmpos
    have hmN : m < (offspringList x k).length := List.mem_range.mp hmrange
    have hN : (offspringList x k).length = urnColorsAtZeroTime x k := by
      simp [offspringList]
    rw [List.getD_eq_getElem_of_lt hmN] at hmpos
    have hget : (offspringList x k)[m] = urnDrawCountAtZeroTime x k (m + 1) := by
      simp only [offspringList, List.getElem_map, List.getElem_range]
    rw [hget] at hmpos
    refine ⟨by omega, ?_, ?_⟩
    · rw [← hN]; omega
    · simpa using hmpos
  · rintro ⟨hc1, hcle, hdraw⟩
    have hN : (offspringList x k).length = urnColorsAtZeroTime x k := by
      simp [offspringList]
    let m := c - 1
    refine ⟨m, ?_, by omega⟩
    rw [List.mem_filter]
    constructor
    · rw [List.mem_range, hN]; omega
    · have hmN : m < (offspringList x k).length := by rw [hN]; omega
      rw [List.getD_eq_getElem_of_lt hmN]
      have hget : (offspringList x k)[m] = urnDrawCountAtZeroTime x k (m + 1) := by
        simp only [offspringList, List.getElem_map, List.getElem_range]
      rw [hget]
      have hm1 : m + 1 = c := by dsimp [m]; omega
      rw [hm1]
      exact decide_eq_true hdraw

private lemma activeChildAt_props {x : ℕ → UrnState × ℕ} {k M : ℕ}
    (hlen : M ≤ (activeChildList x k).length) (j : Fin M) :
    1 ≤ activeChildAt x k j.val ∧
      activeChildAt x k j.val ≤ urnColorsAtZeroTime x k ∧
        1 ≤ urnDrawCountAtZeroTime x k (activeChildAt x k j.val) := by
  have hjlt : j.val < (activeChildList x k).length := lt_of_lt_of_le j.isLt hlen
  have hmem : activeChildAt x k j.val ∈ activeChildList x k := by
    unfold activeChildAt
    rw [List.getD_eq_getElem_of_lt hjlt]
    exact List.getElem_mem hjlt
  exact mem_activeChildList_iff.mp hmem

private lemma activeChildList_nodup (x : ℕ → UrnState × ℕ) (k : ℕ) :
    (activeChildList x k).Nodup := by
  unfold activeChildList positiveChildIdxListFromOffspring
  have hfilt : ((List.range (offspringList x k).length).filter fun m =>
      1 ≤ (offspringList x k).getD m 0).Nodup :=
    List.nodup_range.sublist List.filter_sublist
  exact hfilt.map (fun a b hab => by omega)

private lemma activeChildAt_injective {x : ℕ → UrnState × ℕ} {k M : ℕ}
    (hlen : M ≤ (activeChildList x k).length) :
    Function.Injective (fun j : Fin M => activeChildAt x k j.val) := by
  intro j₁ j₂ h
  have hlen1 : j₁.val < (activeChildList x k).length := lt_of_lt_of_le j₁.isLt hlen
  have hlen2 : j₂.val < (activeChildList x k).length := lt_of_lt_of_le j₂.isLt hlen
  have heq : (activeChildList x k)[j₁.val] = (activeChildList x k)[j₂.val] := by
    have h1 : activeChildAt x k j₁.val = (activeChildList x k)[j₁.val] := by
      unfold activeChildAt; exact List.getD_eq_getElem_of_lt hlen1
    have h2 : activeChildAt x k j₂.val = (activeChildList x k)[j₂.val] := by
      unfold activeChildAt; exact List.getD_eq_getElem_of_lt hlen2
    rw [← h1, ← h2]; exact h
  have hnd := activeChildList_nodup x k
  exact Fin.ext (hnd.getElem_inj_iff.mp heq)

private lemma measurable_activeChildAt (k j : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => activeChildAt x k j := by
  unfold activeChildAt activeChildList
  exact (Measurable.of_discrete
    (f := fun l : List ℕ =>
      (positiveChildIdxListFromOffspring l).getD j 0)).comp (measurable_offspringList k)


private noncomputable def joinRoot (x : ℕ → UrnState × ℕ)
    (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :
    List ℕ → ℕ → UrnState × ℕ :=
  fun w => if h : w = [] then x else V ⟨w, h⟩

private noncomputable def splitRoot (U : List ℕ → ℕ → UrnState × ℕ) :
    (ℕ → UrnState × ℕ) × ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :=
  (U [], fun w => U w.1)

private lemma measurable_joinRoot :
    Measurable fun p : (ℕ → UrnState × ℕ) ×
        ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) =>
      joinRoot p.1 p.2 := by
  refine Measurable.of_eval fun w => ?_
  by_cases hw : w = []
  · subst hw
    have hfun : (fun p : (ℕ → UrnState × ℕ) ×
        ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) => joinRoot p.1 p.2 []) =
        fun p => p.1 := by
      funext p; simp [joinRoot]
    rw [hfun]
    exact measurable_fst
  · have hfun : (fun p : (ℕ → UrnState × ℕ) ×
        ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) => joinRoot p.1 p.2 w) =
        fun p => p.2 ⟨w, hw⟩ := by
      funext p; simp [joinRoot, hw]
    rw [hfun]
    exact (measurable_pi_apply (⟨w, hw⟩ : {w : List ℕ // w ≠ []})).comp measurable_snd

private lemma measurable_splitRoot : Measurable splitRoot :=
  (measurable_pi_apply ([] : List ℕ)).prodMk
    (Measurable.of_eval fun w => measurable_pi_apply w.1)

private lemma splitRoot_joinRoot (x : ℕ → UrnState × ℕ)
    (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :
    splitRoot (joinRoot x V) = (x, V) := by
  refine Prod.ext ?_ ?_
  · simp [splitRoot, joinRoot]
  · funext w
    simp [splitRoot, joinRoot, w.2]

private lemma joinRoot_splitRoot (U : List ℕ → ℕ → UrnState × ℕ) :
    joinRoot (splitRoot U).1 (splitRoot U).2 = U := by
  funext w
  by_cases hw : w = []
  · subst hw; simp [joinRoot, splitRoot]
  · simp [joinRoot, splitRoot, hw]

private lemma validUrnArray_of_forall_urnGood {U : List ℕ → ℕ → UrnState × ℕ}
    (h : ∀ w, UrnGood (U w)) : ValidUrnArray U := by
  intro w
  obtain ⟨h0, hstep, hzero⟩ := h w
  refine ⟨h0, hstep, fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [urnZeroTime_zero]
    exact WithTop.coe_ne_top
  · exact hzero k hk

private lemma ae_nonroot_urnGood {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∀ᵐ V ∂(Measure.infinitePi
        fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν),
      ∀ w : {w : List ℕ // w ≠ []}, UrnGood (V w) := by
  rw [ae_all_iff]
  intro w
  have hgood := urnTrajectory_ae_good hρ hν_summ hρν
  have hmap := Measure.infinitePi_map_eval
    (fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν) w
  rw [← hmap] at hgood
  exact ae_of_ae_map (measurable_pi_apply w).aemeasurable hgood

private lemma urnPosCount_zero_of_init {x : ℕ → UrnState × ℕ}
    (hx0 : x 0 = (initialUrn, 0)) : urnPosCount x 0 = 0 := by
  unfold urnPosCount
  have hlist : offspringList x 0 = [] := by
    unfold offspringList
    rw [urnColorsAtZeroTime_zero_of_init hx0]
    simp
  rw [hlist]
  simp

private lemma urnStopIndex_pos_of_pos {x : ℕ → UrnState × ℕ} {M : ℕ}
    (hM : 0 < M) (hx0 : x 0 = (initialUrn, 0))
    (h : ∃ k : ℕ, M ≤ urnPosCount x k) :
    1 ≤ urnStopIndex x M := by
  by_contra hlt
  have h0 : urnStopIndex x M = 0 := by omega
  have hspec := urnStopIndex_spec h
  rw [h0, urnPosCount_zero_of_init hx0] at hspec
  omega

private lemma measurable_nonroot_simBPTrunc (K c : ℕ) :
    Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      simBPTrunc (nonrootShift c V) K 1 := by
  have hshift : Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      nonrootShift c V :=
    Measurable.of_eval fun w =>
      measurable_pi_apply (⟨c :: w, by simp⟩ : {w : List ℕ // w ≠ []})
  exact (measurable_simBPTrunc K 1).comp hshift


private instance bpTrajectoryTrunc_isProbabilityMeasure (ρ : ℝ) (hρ : 0 < ρ)
    (ν : PMF ℕ) (K i : ℕ) :
    IsProbabilityMeasure (bpTrajectoryTrunc ρ hρ ν K i) := by
  constructor
  unfold bpTrajectoryTrunc
  exact measure_univ

private theorem rootLoopCount_ge_rootStopIndex_le_of_cheb {ρ : ℝ} (hρpos : 0 < ρ)
    {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hν0 : ν 0 < 1)
    {c0 C0 : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0)
    {D K M n : ℕ} (hD1 : 1 ≤ D) (hM : 0 < M)
    (hn : (n : ℝ) < c0 * (M : ℝ) * (D : ℝ) / 2)
    (hcheb : (Measure.pi
        (fun _ : Fin M => bpTrajectoryTrunc ρ hρpos ν K 1)).real
        {ω : Fin M → (ℕ → List ℕ) |
          (∑ j : Fin M, (((bpPosVolume D (ω j) : ℕ) : ℝ))) ≤
            (c0 * (M : ℝ) * (D : ℝ)) / 2}
        ≤ 4 * C0 * (D : ℝ) * Real.log (D : ℝ) / (c0 ^ 2 * (M : ℝ))) :
    (urnArrayMeasure ρ hρpos ν).real
      {U : List ℕ → ℕ → UrnState × ℕ |
        rootStopIndex U M ≤ rootLoopCount (simTBRW U) n}
      ≤ 4 * C0 * (D : ℝ) * Real.log (D : ℝ) / (c0 ^ 2 * (M : ℝ)) := by
  classical
  let μroot := urnTrajectory ρ hρpos ν
  let μnr := Measure.infinitePi
    fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρpos ν
  let μ := urnArrayMeasure ρ hρpos ν
  let E : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | rootStopIndex U M ≤ rootLoopCount (simTBRW U) n}
  let B : ℝ := 4 * C0 * (D : ℝ) * Real.log (D : ℝ) / (c0 ^ 2 * (M : ℝ))
  let W : Set (Fin M → (ℕ → List ℕ)) :=
    {ω : Fin M → (ℕ → List ℕ) |
      (∑ j : Fin M, (((bpPosVolume D (ω j) : ℕ) : ℝ))) ≤
        (c0 * (M : ℝ) * (D : ℝ)) / 2}
  let S : Set ((ℕ → UrnState × ℕ) ×
      ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ)) :=
    (fun p => joinRoot p.1 p.2) ⁻¹' E
  have hmeasCount : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      rootLoopCount (simTBRW U) n :=
    (measurable_rootLoopCount n).comp measurable_simTBRW
  have hmeasStop : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      rootStopIndex U M := measurable_rootStopIndex M
  have hmeasE : MeasurableSet E := measurableSet_le hmeasStop hmeasCount
  have hS_meas : MeasurableSet S := measurable_joinRoot hmeasE
  have hpre_split : splitRoot ⁻¹' S = E := by
    ext U
    simp only [Set.mem_preimage, S]
    rw [joinRoot_splitRoot U]
  have hμE : μ E = (μroot.prod μnr) S := by
    calc μ E = μ (splitRoot ⁻¹' S) := by rw [hpre_split]
      _ = (μ.map splitRoot) S := (Measure.map_apply measurable_splitRoot hS_meas).symm
      _ = (μroot.prod μnr) S := by
        have hsplit := urnArrayMeasure_map_split_root (ρ := ρ) hρpos ν
        have hmap : μ.map splitRoot = μroot.prod μnr := by
          change (urnArrayMeasure ρ hρpos ν).map
            (fun U : List ℕ → ℕ → UrnState × ℕ =>
              (U [], fun w : {w : List ℕ // w ≠ []} => U w.1)) =
            (urnTrajectory ρ hρpos ν).prod
              (Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
                urnTrajectory ρ hρpos ν)
          exact hsplit
        rw [hmap]
  have hroot_good : ∀ᵐ x ∂μroot, UrnGood x :=
    urnTrajectory_ae_good hρpos hν_summ hρν
  have hroot_unb : ∀ᵐ x ∂μroot, ∀ M : ℕ, ∃ k : ℕ, M ≤ urnPosCount x k :=
    urnTrajectory_ae_urnPosCount_unbounded hρpos hν0 hν_summ hρν
  have hnr_good : ∀ᵐ V ∂μnr,
      ∀ w : {w : List ℕ // w ≠ []}, UrnGood (V w) :=
    ae_nonroot_urnGood hρpos hν_summ hρν
  have hbad_null : μnr {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
      ¬ ∀ w, UrnGood (V w)} = 0 := by
    rw [ae_iff] at hnr_good
    exact hnr_good
  have hW_meas : MeasurableSet W := by
    have hX : Measurable fun ω : Fin M → (ℕ → List ℕ) =>
        ∑ j : Fin M, (((bpPosVolume D (ω j) : ℕ) : ℝ)) :=
      Finset.measurable_sum _ fun j _ =>
        (measurable_bpPosVolumeReal D).comp (measurable_pi_apply j)
    exact measurableSet_le hX measurable_const
  have hsec : ∀ᵐ x ∂μroot,
      μnr (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal B := by
    filter_upwards [hroot_good, hroot_unb] with x hxgood hxunb
    let k := urnStopIndex x M
    have hkexists : ∃ k : ℕ, M ≤ urnPosCount x k := hxunb M
    have hk_spec : M ≤ urnPosCount x k := urnStopIndex_spec hkexists
    have hk_pos : 1 ≤ k := urnStopIndex_pos_of_pos hM hxgood.1 hkexists
    have hlen : M ≤ (activeChildList x k).length := by
      rw [length_activeChildList]
      exact hk_spec
    let c : Fin M → ℕ := fun j => activeChildAt x k j.val
    have hc_inj : Function.Injective c := activeChildAt_injective hlen
    have hc_one : ∀ j : Fin M, 1 ≤ c j := fun j =>
      (activeChildAt_props hlen j).1
    have hc_le : ∀ j : Fin M, c j ≤ urnColorsAtZeroTime x k := fun j =>
      (activeChildAt_props hlen j).2.1
    have hc_pos : ∀ j : Fin M,
        1 ≤ urnDrawCountAtZeroTime x k (c j) := fun j =>
      (activeChildAt_props hlen j).2.2
    let G : ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) →
        (Fin M → (ℕ → List ℕ)) :=
      fun V j => simBPTrunc (nonrootShift (c j) V) K 1
    have hG_meas : Measurable G :=
      Measurable.of_eval fun j => measurable_nonroot_simBPTrunc K (c j)
    have hsub : Prod.mk x ⁻¹' S ⊆
        {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
          ¬ ∀ w, UrnGood (V w)} ∪ G ⁻¹' W := by
      intro V hV
      by_cases hVbad : V ∈ {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
          ¬ ∀ w, UrnGood (V w)}
      · exact Or.inl hVbad
      · right
        have hVgood : ∀ w : {w : List ℕ // w ≠ []}, UrnGood (V w) := by
          by_contra hnot
          exact hVbad hnot
        let U := joinRoot x V
        have hUvalid : ValidUrnArray U := by
          refine validUrnArray_of_forall_urnGood fun w => ?_
          by_cases hw : w = []
          · subst hw
            simpa [U, joinRoot] using hxgood
          · simpa [U, joinRoot, hw] using hVgood ⟨w, hw⟩
        have hV_event : rootStopIndex U M ≤ rootLoopCount (simTBRW U) n := by
          have hV' : joinRoot x V ∈ E := by simpa [S] using hV
          simpa [E, U] using hV'
        have hkroot : rootStopIndex U M = k := by
          simp [rootStopIndex, k, U, joinRoot]
        have hpath := sum_filter_pos_simBPTrunc_le (U := U) (k := k) (n := n)
          (D := D) (K := K) (M := M) hUvalid hk_pos
          (by simpa [hkroot] using hV_event) c hc_inj hc_one hc_pos hc_le
        have hshift_eq : ∀ j : Fin M,
            shiftUrnArray [c j] U = nonrootShift (c j) V := by
          intro j
          funext w
          simp [shiftUrnArray, nonrootShift, U, joinRoot]
        have hpath' : ∑ j : Fin M, ∑ d ∈ Finset.range D,
            ((simBPTrunc (nonrootShift (c j) V) K 1 d).filter
              fun y => 1 ≤ y).length ≤ n := by
          simpa [hshift_eq] using hpath
        have hsumNat : (∑ j : Fin M,
            bpPosVolume D (simBPTrunc (nonrootShift (c j) V) K 1)) ≤ n := by
          simpa [bpPosVolume] using hpath'
        have hsumReal : (∑ j : Fin M,
            ((bpPosVolume D (simBPTrunc (nonrootShift (c j) V) K 1) : ℕ) : ℝ)) ≤
            (n : ℝ) := by
          exact_mod_cast hsumNat
        have hlow : (∑ j : Fin M,
            (((bpPosVolume D (G V j) : ℕ) : ℝ))) ≤
            (c0 * (M : ℝ) * (D : ℝ)) / 2 := by
          change (∑ j : Fin M,
            ((bpPosVolume D (simBPTrunc (nonrootShift (c j) V) K 1) : ℕ) : ℝ)) ≤
              (c0 * (M : ℝ) * (D : ℝ)) / 2
          exact le_of_lt (hsumReal.trans_lt hn)
        change G V ∈ W
        exact hlow
    have hlow_meas : μnr (G ⁻¹' W) =
        Measure.pi (fun _ : Fin M => bpTrajectoryTrunc ρ hρpos ν K 1) W := by
      rw [← Measure.map_apply hG_meas hW_meas,
        nonroot_shift_bpTrunc_law ρ hρpos ν c hc_inj K]
    have hcheb_enn : Measure.pi
        (fun _ : Fin M => bpTrajectoryTrunc ρ hρpos ν K 1) W ≤
        ENNReal.ofReal B := by
      have hne : Measure.pi
          (fun _ : Fin M => bpTrajectoryTrunc ρ hρpos ν K 1) W ≠ ⊤ :=
        measure_ne_top _ _
      calc Measure.pi (fun _ : Fin M => bpTrajectoryTrunc ρ hρpos ν K 1) W
          = ENNReal.ofReal ((Measure.pi
              (fun _ : Fin M => bpTrajectoryTrunc ρ hρpos ν K 1) W).toReal) :=
            (ENNReal.ofReal_toReal hne).symm
        _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (by
            simpa [measureReal_def, W, B] using hcheb)
    calc μnr (Prod.mk x ⁻¹' S)
        ≤ μnr ({V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
            ¬ ∀ w, UrnGood (V w)} ∪ G ⁻¹' W) := measure_mono hsub
      _ ≤ μnr {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
            ¬ ∀ w, UrnGood (V w)} + μnr (G ⁻¹' W) := measure_union_le _ _
      _ = Measure.pi (fun _ : Fin M => bpTrajectoryTrunc ρ hρpos ν K 1) W := by
          rw [hbad_null, zero_add, hlow_meas]
      _ ≤ ENNReal.ofReal B := hcheb_enn
  have hInt_le : ∫⁻ x, μnr (Prod.mk x ⁻¹' S) ∂μroot ≤
      ∫⁻ x, ENNReal.ofReal B ∂μroot := lintegral_mono_ae hsec
  have hint_const : ∫⁻ x, ENNReal.ofReal B ∂μroot = ENNReal.ofReal B := by
    rw [lintegral_const, measure_univ, mul_one]
  have hμE_le : μ E ≤ ENNReal.ofReal B := by
    calc μ E = (μroot.prod μnr) S := hμE
      _ = ∫⁻ x, μnr (Prod.mk x ⁻¹' S) ∂μroot := Measure.prod_apply hS_meas
      _ ≤ ∫⁻ x, ENNReal.ofReal B ∂μroot := hInt_le
      _ = ENNReal.ofReal B := hint_const
  have hB_nonneg : 0 ≤ B := by
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
    dsimp only [B]
    positivity
  rw [measureReal_def]
  calc (μ E).toReal ≤ (ENNReal.ofReal B).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hμE_le
    _ = B := ENNReal.toReal_ofReal hB_nonneg


/-- **Step 3A: root-stop-index conditional Chebyshev bound.** In the critical regime
`ρ = 1 + 2 νMean`, for the type-1 truncation `K = ⌈c log D⌉` and `M ≥ 1`, the
probability that the simulated walk performs at least `rootStopIndex U M` root loops by
time `n` is bounded by the same i.i.d. Chebyshev estimate as in
`eventually_chebyshev_iid_bpPosVolume` whenever `n < c₀ M D / 2`. -/
theorem eventually_rootLoopCount_ge_rootStopIndex_le {m m₂ t ρ κ k1 a C c : ℝ}
    (ν : PMF ℕ) (hν0 : ν 0 < 1)
    (hm : 0 < m) (hρ : ρ = 1 + 2 * m) (hρpos : 0 < ρ) (ht1 : t < 1 + m)
    (ht : 1 ≤ t) (ht2 : t ^ 2 < ρ)
    (hκ : κ = m / (1 + m - t)) (hk1 : k1 = (t - 1) ^ 2 / (ρ - t ^ 2))
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hconst : (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0)
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hclog : 1 < c * Real.log (ρ / t))
    (hC : ∀ (d i : ℕ), (∑' k : ℕ, urnMatrixPow ρ hρpos ν d i k) ≤
      ENNReal.ofReal (C * t ^ i))
    (hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρpos ν d i k ≠ ⊤)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal)
    (hcrit : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ᶠ D : ℕ in atTop, ∀ {M n : ℕ}, 0 < M →
      (n : ℝ) < c₀ * (M : ℝ) * (D : ℝ) / 2 →
      (urnArrayMeasure ρ hρpos ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          rootStopIndex U M ≤ rootLoopCount (simTBRW U) n}
        ≤ 4 * C₀ * (D : ℝ) * Real.log (D : ℝ) / (c₀ ^ 2 * (M : ℝ)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hCheb⟩ := eventually_chebyshev_iid_bpPosVolume ν
    hm hρ hρpos ht1 ht ht2 hκ hk1 hmean hsecond hmean_top hsecond_top hconst
    ha hC0 hc hclog hC hfin hν_summ hρν hm_pos hcrit
  refine ⟨c₀, C₀, hc₀, hC₀, ?_⟩
  filter_upwards [hCheb, eventually_ge_atTop (1 : ℕ)] with D hD hD1
  intro M n hM hn
  have hchebD := hD (M := M) hM
  exact rootLoopCount_ge_rootStopIndex_le_of_cheb hρpos hν_summ hρν hν0 hc₀ hC₀
    hD1 hM hn hchebD


/-! ### Single-urn Step 3B auxiliary lemmas -/

/-- Conditional-expectation identity one step ahead on `trajFrom`, with the integrand
allowed to depend on the whole finite prefix up to time `r` and on the state at time `r+1`. -/
private theorem lintegral_trajFrom_next {S : Type*} [Countable S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S]
    (step : S → PMF S) (s₀ : S) (r : ℕ)
    {F : (Π _ : Finset.Iic r, S) → S → ℝ≥0∞}
    (hF : Measurable fun p : (Π _ : Finset.Iic r, S) × S => F p.1 p.2) :
    ∫⁻ x, F (Preorder.frestrictLe r x) (x (r + 1)) ∂(trajFrom step s₀) =
      ∫⁻ x, (∑' s', step (x r) s' *
        F (Preorder.frestrictLe r x) s') ∂(trajFrom step s₀) := by
  classical
  have hpre : ∀ s' : S, Measurable fun x : ℕ → S =>
      F (Preorder.frestrictLe r x) s' := by
    intro s'
    have h1 : Measurable fun x : ℕ → S =>
        (Preorder.frestrictLe r x, s') :=
      (Preorder.measurable_frestrictLe r).prodMk measurable_const
    exact hF.comp h1
  have hnextEq : ∀ x : ℕ → S,
      F (Preorder.frestrictLe r x) (x (r + 1)) =
        ∑' s', F (Preorder.frestrictLe r x) s' *
          (if x (r + 1) = s' then (1 : ℝ≥0∞) else 0) := by
    intro x
    rw [tsum_eq_single (x (r + 1)) (fun s' hs' => by
      have hne : x (r + 1) ≠ s' := Ne.symm hs'
      simp [hne])]
    simp
  have hRHS : (fun x : ℕ → S => ∑' s', step (x r) s' *
      F (Preorder.frestrictLe r x) s') =
      fun x => ∑' s', F (Preorder.frestrictLe r x) s' * step (x r) s' := by
    funext x
    refine tsum_congr fun s' => mul_comm _ _
  rw [lintegral_congr fun x => hnextEq x]
  simp_rw [hRHS]
  have hmeasTerm : ∀ s' : S, Measurable fun x : ℕ → S =>
      F (Preorder.frestrictLe r x) s' * (if x (r + 1) = s' then (1 : ℝ≥0∞) else 0) := by
    intro s'
    refine (hpre s').mul ?_
    exact (Measurable.of_discrete
      (f := fun y : S => if y = s' then (1 : ℝ≥0∞) else 0)).comp (measurable_pi_apply (r + 1))
  have hmeasTerm2 : ∀ s' : S, Measurable fun x : ℕ → S =>
      F (Preorder.frestrictLe r x) s' * step (x r) s' := by
    intro s'
    refine (hpre s').mul ?_
    exact (Measurable.of_discrete (f := fun y : S => step y s')).comp (measurable_pi_apply r)
  rw [lintegral_tsum (fun s' => (hmeasTerm s').aemeasurable),
    lintegral_tsum (fun s' => (hmeasTerm2 s').aemeasurable)]
  refine tsum_congr fun s' => ?_
  let h : (Π _ : Finset.Iic r, S) → ℝ≥0∞ := fun p => F p s'
  let K : S → S → ℝ≥0∞ := fun _ y => if y = s' then 1 else 0
  have hh : Measurable h := by
    have : h = fun p => F p s' := rfl
    rw [this]
    exact hF.comp (measurable_id.prodMk measurable_const)
  have hK : Measurable fun p : S × S => K p.1 p.2 := by
    exact Measurable.of_discrete
  have hpair := lintegral_trajFrom_pair step r s₀ hh hK
  -- rewrite both sides of hpair to our terms
  have hleft : ∫⁻ x, h (Preorder.frestrictLe r x) * K (x r) (x (r + 1))
        ∂(trajFrom step s₀) =
      ∫⁻ x, F (Preorder.frestrictLe r x) s' *
        (if x (r + 1) = s' then (1 : ℝ≥0∞) else 0) ∂(trajFrom step s₀) := by
    refine lintegral_congr fun x => ?_
    simp [h, K]
  have hinner : ∀ x : ℕ → S,
      (∑' y : S, step (x r) y * K (x r) y) = step (x r) s' := by
    intro x
    rw [tsum_eq_single s' (fun y hy => by simp [K, hy])]
    simp [K]
  have hright : ∫⁻ x, h (Preorder.frestrictLe r x) *
        (∑' y : S, step (x r) y * K (x r) y) ∂(trajFrom step s₀) =
      ∫⁻ x, F (Preorder.frestrictLe r x) s' * step (x r) s'
        ∂(trajFrom step s₀) := by
    refine lintegral_congr fun x => ?_
    simp [h, hinner x]
  rw [hleft, hright] at hpair
  exact hpair


/-- Draw count of colour `c` in the first `r` steps, read from a finite prefix of length `r`. -/
private noncomputable def prefixColorCount (r : ℕ)
    (p : Π _ : Finset.Iic r, UrnState × ℕ) (c : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 r,
    if h : m ≤ r then
      (if (p ⟨m, Finset.mem_Iic.mpr h⟩).2 = c then 1 else 0)
    else 0

/-- Number `C_r = colors_r - 1` of non-root colours at time `r`. -/
private noncomputable def prefixColorC (r : ℕ)
    (p : Π _ : Finset.Iic r, UrnState × ℕ) : ℕ :=
  (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1.colors - 1

/-- `A_r = ∑_{c≤C_r} t^{Y_r^c}` read from a prefix of length `r`. -/
private noncomputable def prefixColorA (t : ℝ) (r : ℕ)
    (p : Π _ : Finset.Iic r, UrnState × ℕ) : ℝ :=
  ∑ c ∈ Finset.Icc 1 (prefixColorC r p), t ^ prefixColorCount r p c

/-- `A_{r+1}` computed from a prefix up to `r` and the next state. -/
private noncomputable def prefixNextColorA (t : ℝ) (r : ℕ)
    (p : Π _ : Finset.Iic r, UrnState × ℕ) (s' : UrnState × ℕ) : ℝ :=
  ∑ c ∈ Finset.Icc 1 (s'.1.colors - 1),
    t ^ (prefixColorCount r p c + if s'.2 = c then 1 else 0)

private noncomputable def colorC (x : ℕ → UrnState × ℕ) (r : ℕ) : ℕ :=
  (x r).1.colors - 1

private noncomputable def colorA (t : ℝ) (x : ℕ → UrnState × ℕ) (r : ℕ) : ℝ :=
  ∑ c ∈ Finset.Icc 1 (colorC x r), t ^ urnColorCount x r c

private lemma prefixColorCount_restrictLe (x : ℕ → UrnState × ℕ) (r c : ℕ) :
    prefixColorCount r (Preorder.frestrictLe r x) c = urnColorCount x r c := by
  unfold prefixColorCount urnColorCount
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmr : m ≤ r := (Finset.mem_Icc.mp hm).2
  simp only [Preorder.frestrictLe_apply, hmr, dite_true]
  by_cases h : (x m).2 = c <;> simp [h]

private lemma prefixColorC_restrictLe (x : ℕ → UrnState × ℕ) (r : ℕ) :
    prefixColorC r (Preorder.frestrictLe r x) = colorC x r := by
  simp [prefixColorC, colorC, Preorder.frestrictLe_apply]

private lemma prefixColorA_restrictLe (t : ℝ) (x : ℕ → UrnState × ℕ) (r : ℕ) :
    prefixColorA t r (Preorder.frestrictLe r x) = colorA t x r := by
  unfold prefixColorA colorA
  rw [prefixColorC_restrictLe]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [prefixColorCount_restrictLe]

private lemma prefixNextColorA_eq_colorA_succ (t : ℝ) (x : ℕ → UrnState × ℕ) (r : ℕ) :
    prefixNextColorA t r (Preorder.frestrictLe r x) (x (r + 1)) =
      colorA t x (r + 1) := by
  unfold prefixNextColorA colorA
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [prefixColorCount_restrictLe, urnColorCount_succ]


private lemma sum_shift_prefixColorCount (t : ℝ) {r : ℕ}
    (p : Π _ : Finset.Iic r, UrnState × ℕ) (j : ℕ)
    (hd_zero : ∀ i, (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1.colors ≤ i →
      prefixColorCount r p i = 0) :
    (∑ i ∈ Finset.Icc 1 (prefixColorC r p + j),
        t ^ prefixColorCount r p i) = prefixColorA t r p + j := by
  let C := prefixColorC r p
  have hCdef : C = (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1.colors - 1 := rfl
  have hsplit : Finset.Icc 1 (C + j) =
      Finset.Icc 1 C ∪ Finset.Icc (C + 1) (C + j) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 C) (Finset.Icc (C + 1) (C + j)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hnew : (∑ i ∈ Finset.Icc (C + 1) (C + j),
      t ^ prefixColorCount r p i) = (j : ℝ) := by
    have hconst : ∀ i ∈ Finset.Icc (C + 1) (C + j),
        t ^ prefixColorCount r p i = (1 : ℝ) := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      have hu : (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1.colors ≤ i := by omega
      rw [hd_zero i hu, pow_zero]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.Icc (C + 1) (C + j)).card = j := by
      rw [Nat.card_Icc]
      omega
    rw [hcard]
  rw [hnew]
  rfl

private lemma sum_urnDraw_prefixNextColorA (ρ : ℝ) (hρ : 0 < ρ)
    (t : ℝ) {r : ℕ} (p : Π _ : Finset.Iic r, UrnState × ℕ) (j : ℕ)
    (hd_zero : ∀ i, (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1.colors ≤ i →
      prefixColorCount r p i = 0) :
    (∑ c : Fin (addColors j (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1).colors,
        (urnDraw ρ hρ (addColors j (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1) c).toReal *
          prefixNextColorA t r p
            (addColors j (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1, c.val))
      = (prefixColorA t r p + j) +
          (t - 1) * (prefixColorA t r p + j) /
            (ρ + (prefixColorC r p : ℝ) + j) := by
  classical
  let u := (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1
  let C := prefixColorC r p
  let den : ℝ := ρ + C + j
  have huC : u.colors - 1 = C := rfl
  have hden : den = ρ + ((addColors j u).colors - 1 : ℕ) := by
    dsimp [den]
    have hC : C = u.colors - 1 := rfl
    have hsub : u.colors + j - 1 = C + j := by
      have hu1 : 1 ≤ u.colors := u.one_le
      have huc : u.colors = C + 1 := by omega
      rw [huc]
      omega
    change ρ + (C : ℝ) + (j : ℝ) = ρ + ↑(u.colors + j - 1)
    rw [hsub, Nat.cast_add]
    ring
  have hdenpos : 0 < den := by
    dsimp [den]
    positivity
  have hsum_weights : (∑ c : Fin (addColors j u).colors,
      (urnDraw ρ hρ (addColors j u) c).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
    have hsumE : (∑ c : Fin (addColors j u).colors,
        urnDraw ρ hρ (addColors j u) c) = 1 := by
      have h := (urnDraw ρ hρ (addColors j u)).tsum_coe
      simpa only [tsum_fintype] using h
    rw [hsumE, ENNReal.toReal_one]
  -- swap the `Fin`-colour sum and the `Icc` sum inside `prefixNextColorA`
  have hswap :
      (∑ c : Fin (addColors j u).colors,
        (urnDraw ρ hρ (addColors j u) c).toReal *
          prefixNextColorA t r p (addColors j u, c.val))
      = ∑ i ∈ Finset.Icc 1 (C + j),
          t ^ prefixColorCount r p i *
            (∑ c : Fin (addColors j u).colors,
              (urnDraw ρ hρ (addColors j u) c).toReal *
                (if c.val = i then t else (1 : ℝ))) := by
    dsimp only [prefixNextColorA]
    have hcol : (addColors j u).colors - 1 = C + j := by
      rw [addColors_colors]
      rw [show C = u.colors - 1 from rfl]
      have hu1 : 1 ≤ u.colors := u.one_le
      omega
    rw [hcol]
    calc
      (∑ c : Fin (addColors j u).colors,
        (urnDraw ρ hρ (addColors j u) c).toReal *
          ∑ i ∈ Finset.Icc 1 (C + j),
            t ^ (prefixColorCount r p i + if c.val = i then 1 else 0))
        = ∑ c : Fin (addColors j u).colors,
            ∑ i ∈ Finset.Icc 1 (C + j),
              (urnDraw ρ hρ (addColors j u) c).toReal *
                (t ^ prefixColorCount r p i *
                  (if c.val = i then t else (1 : ℝ))) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hci : c.val = i
            · simp [hci, pow_succ]
            · simp [hci]
      _ = ∑ i ∈ Finset.Icc 1 (C + j),
            ∑ c : Fin (addColors j u).colors,
              (urnDraw ρ hρ (addColors j u) c).toReal *
                (t ^ prefixColorCount r p i *
                  (if c.val = i then t else (1 : ℝ))) := Finset.sum_comm
      _ = ∑ i ∈ Finset.Icc 1 (C + j),
            t ^ prefixColorCount r p i *
              (∑ c : Fin (addColors j u).colors,
                (urnDraw ρ hρ (addColors j u) c).toReal *
                  (if c.val = i then t else (1 : ℝ))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            ring
  rw [hswap]
  have hinner : ∀ i ∈ Finset.Icc 1 (C + j),
      (∑ c : Fin (addColors j u).colors,
        (urnDraw ρ hρ (addColors j u) c).toReal *
          (if c.val = i then t else (1 : ℝ)))
        = 1 + (t - 1) / den := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hi_lt : i < (addColors j u).colors := by
      have hu1 : 1 ≤ u.colors := u.one_le
      have hcol : (addColors j u).colors = u.colors + j := addColors_colors j u
      have hC : C = u.colors - 1 := rfl
      rw [hcol]
      omega
    let ci : Fin (addColors j u).colors := ⟨i, hi_lt⟩
    have hci_ne : ci.val ≠ 0 := by dsimp [ci]; omega
    have hprob : (urnDraw ρ hρ (addColors j u) ci).toReal = 1 / den := by
      rw [urnDraw_nonroot_toReal ρ hρ (addColors j u) ci hci_ne]
      rw [hden]
    have hsplit : ∀ c : Fin (addColors j u).colors,
        (urnDraw ρ hρ (addColors j u) c).toReal *
          (if c.val = i then t else (1 : ℝ))
        = (urnDraw ρ hρ (addColors j u) c).toReal +
            (t - 1) * ((if c = ci then (urnDraw ρ hρ (addColors j u) c).toReal else 0)) := by
      intro c
      by_cases hc : c = ci
      · subst hc
        have hcoef : (if ci.val = i then t else (1 : ℝ)) = t := by
          simp [ci]
        have hif : (if ci = ci then (urnDraw ρ hρ (addColors j u) ci).toReal else 0)
            = (urnDraw ρ hρ (addColors j u) ci).toReal :=
          ite_eq_left rfl
        rw [hcoef, hif]
        ring
      · have hne : c.val ≠ i := by
          intro hval
          apply hc
          exact Fin.ext hval
        have hcoef : (if c.val = i then t else (1 : ℝ)) = 1 := ite_eq_right hne
        have hif : (if c = ci then (urnDraw ρ hρ (addColors j u) c).toReal else 0) = 0 :=
          ite_eq_right hc
        rw [hcoef, hif]
        ring
    rw [Finset.sum_congr rfl fun c _ => hsplit c]
    rw [Finset.sum_add_distrib, hsum_weights]
    have hsingle : (∑ c : Fin (addColors j u).colors,
        (t - 1) * (if c = ci then (urnDraw ρ hρ (addColors j u) c).toReal else 0))
        = (t - 1) * (urnDraw ρ hρ (addColors j u) ci).toReal := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single ci]
      · exact ite_eq_left rfl
      · intro c _ hc
        exact ite_eq_right hc
      · intro hnot
        exact absurd (Finset.mem_univ ci) hnot
    rw [hsingle, hprob]
    ring
  have hstep : ∀ i ∈ Finset.Icc 1 (C + j),
      t ^ prefixColorCount r p i *
        (∑ c : Fin (addColors j u).colors,
          (urnDraw ρ hρ (addColors j u) c).toReal *
            (if c.val = i then t else (1 : ℝ)))
      = t ^ prefixColorCount r p i * (1 + (t - 1) / den) := by
    intro i hi
    rw [hinner i hi]
  rw [Finset.sum_congr rfl hstep]
  rw [← Finset.sum_mul]
  have hsum_shift := sum_shift_prefixColorCount (t := t) (r := r) p j hd_zero
  rw [hsum_shift]
  dsimp [den]
  field_simp [show ρ + (C : ℝ) + j ≠ 0 by positivity]
  ring


private lemma tsum_urnStepPMF_prefixNextColorA_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) {m : ℝ}
    (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    {t : ℝ} (ht : 1 ≤ t) {r : ℕ}
    (p : Π _ : Finset.Iic r, UrnState × ℕ)
    (hd_zero : ∀ i, (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1.colors ≤ i →
      prefixColorCount r p i = 0) :
    (∑' s' : UrnState × ℕ,
      urnStepPMF ρ hρ ν (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1 s' *
        ENNReal.ofReal (prefixNextColorA t r p s'))
      ≤ ENNReal.ofReal
        ((1 + (t - 1) / (ρ + (prefixColorC r p : ℝ))) *
          (prefixColorA t r p + m)) := by
  classical
  let u := (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1
  let C := prefixColorC r p
  let A := prefixColorA t r p
  have ht0 : 0 ≤ t := by linarith
  have hA_nonneg : 0 ≤ A := by
    dsimp only [A]
    unfold prefixColorA
    refine Finset.sum_nonneg fun c _ => pow_nonneg ht0 _
  have hnext_nonneg : ∀ s' : UrnState × ℕ, 0 ≤ prefixNextColorA t r p s' := by
    intro s'
    unfold prefixNextColorA
    refine Finset.sum_nonneg fun c _ => pow_nonneg ht0 _
  have hconv : ∀ j : ℕ,
      (∑ c : Fin (addColors j u).colors,
        urnDraw ρ hρ (addColors j u) c *
          ENNReal.ofReal (prefixNextColorA t r p (addColors j u, c.val)))
      = ENNReal.ofReal ((A + (j : ℝ)) +
          (t - 1) * (A + (j : ℝ)) / (ρ + (C : ℝ) + (j : ℝ))) := by
    intro j
    have hterm : ∀ c : Fin (addColors j u).colors,
        urnDraw ρ hρ (addColors j u) c *
          ENNReal.ofReal (prefixNextColorA t r p (addColors j u, c.val))
        = ENNReal.ofReal ((urnDraw ρ hρ (addColors j u) c).toReal *
            prefixNextColorA t r p (addColors j u, c.val)) := by
      intro c
      refine (?_ : ENNReal.ofReal ((urnDraw ρ hρ (addColors j u) c).toReal *
        prefixNextColorA t r p (addColors j u, c.val)) = _).symm
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    calc
      (∑ c : Fin (addColors j u).colors,
        urnDraw ρ hρ (addColors j u) c *
          ENNReal.ofReal (prefixNextColorA t r p (addColors j u, c.val)))
        = ∑ c : Fin (addColors j u).colors,
            ENNReal.ofReal ((urnDraw ρ hρ (addColors j u) c).toReal *
              prefixNextColorA t r p (addColors j u, c.val)) :=
            Finset.sum_congr rfl fun c _ => hterm c
      _ = ENNReal.ofReal (∑ c : Fin (addColors j u).colors,
            (urnDraw ρ hρ (addColors j u) c).toReal *
              prefixNextColorA t r p (addColors j u, c.val)) :=
            (ENNReal.ofReal_sum_of_nonneg (fun c _ =>
              mul_nonneg ENNReal.toReal_nonneg (hnext_nonneg _))).symm
      _ = ENNReal.ofReal ((A + (j : ℝ)) +
            (t - 1) * (A + (j : ℝ)) / (ρ + (C : ℝ) + (j : ℝ))) := by
            rw [sum_urnDraw_prefixNextColorA ρ hρ t p j hd_zero]
  have hbound_j : ∀ j : ℕ,
      ENNReal.ofReal ((A + (j : ℝ)) +
          (t - 1) * (A + (j : ℝ)) / (ρ + (C : ℝ) + (j : ℝ)))
        ≤ ENNReal.ofReal ((1 + (t - 1) / (ρ + (C : ℝ))) *
            (A + (j : ℝ))) := by
    intro j
    refine ENNReal.ofReal_le_ofReal ?_
    have hAj : 0 ≤ A + (j : ℝ) := add_nonneg hA_nonneg (Nat.cast_nonneg j)
    have hnum : 0 ≤ (t - 1) * (A + (j : ℝ)) := mul_nonneg (by linarith) hAj
    have hden1 : 0 < ρ + (C : ℝ) := by positivity
    have hden2 : 0 < ρ + (C : ℝ) + (j : ℝ) := by positivity
    have hle_den : ρ + (C : ℝ) ≤ ρ + (C : ℝ) + (j : ℝ) := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hfrac : (t - 1) * (A + (j : ℝ)) / (ρ + (C : ℝ) + (j : ℝ)) ≤
        (t - 1) * (A + (j : ℝ)) / (ρ + (C : ℝ)) :=
      div_le_div_of_nonneg_left hnum hden1 hle_den
    calc
      (A + (j : ℝ)) + (t - 1) * (A + (j : ℝ)) / (ρ + (C : ℝ) + (j : ℝ))
          ≤ (A + (j : ℝ)) + (t - 1) * (A + (j : ℝ)) / (ρ + (C : ℝ)) := by
            linarith
      _ = (1 + (t - 1) / (ρ + (C : ℝ))) * (A + (j : ℝ)) := by
            field_simp [show ρ + (C : ℝ) ≠ 0 by positivity]
  have hstep1 :
      (∑' s' : UrnState × ℕ,
        urnStepPMF ρ hρ ν u s' * ENNReal.ofReal (prefixNextColorA t r p s'))
      = ∑' j : ℕ, ν j * ENNReal.ofReal ((A + (j : ℝ)) +
          (t - 1) * (A + (j : ℝ)) / (ρ + (C : ℝ) + (j : ℝ))) := by
    rw [show u = (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1 from rfl]
    rw [tsum_urnStepPMF_mul ρ hρ ν u
      (fun s' => ENNReal.ofReal (prefixNextColorA t r p s'))]
    refine tsum_congr fun j => ?_
    rw [hconv j]
  rw [hstep1]
  let coeff : ℝ := 1 + (t - 1) / (ρ + (C : ℝ))
  have hcoeff_nonneg : 0 ≤ coeff := by
    dsimp only [coeff]
    have : 0 ≤ (t - 1) / (ρ + (C : ℝ)) := div_nonneg (by linarith) (by positivity)
    linarith
  have htermeq : ∀ j : ℕ,
      ν j * ENNReal.ofReal (coeff * (A + (j : ℝ))) =
        ENNReal.ofReal ((ν j).toReal * (coeff * (A + (j : ℝ)))) := by
    intro j
    refine (?_ : ENNReal.ofReal ((ν j).toReal * (coeff * (A + (j : ℝ)))) = _).symm
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  have hterm_nonneg : ∀ j : ℕ, 0 ≤ (ν j).toReal * (coeff * (A + (j : ℝ))) := by
    intro j
    exact mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg hcoeff_nonneg (add_nonneg hA_nonneg (Nat.cast_nonneg j)))
  have hsumm_A : Summable fun j : ℕ => (ν j).toReal * (coeff * A) :=
    (summable_pmf_toReal ν).mul_right (coeff * A)
  have hsumm_j : Summable fun j : ℕ =>
      (ν j).toReal * (coeff * (j : ℝ)) := by
    have h := (summable_pmf_mul_natCast ν hmean_top).mul_left coeff
    refine h.congr fun j => ?_
    ring
  have hsumm : Summable fun j : ℕ =>
      (ν j).toReal * (coeff * (A + (j : ℝ))) := by
    have heq : (fun j : ℕ => (ν j).toReal * (coeff * (A + (j : ℝ)))) =
        fun j => (ν j).toReal * (coeff * A) + (ν j).toReal * (coeff * (j : ℝ)) := by
      funext j; ring
    rw [heq]
    exact hsumm_A.add hsumm_j
  calc
    (∑' j : ℕ, ν j * ENNReal.ofReal ((A + (j : ℝ)) +
        (t - 1) * (A + (j : ℝ)) / (ρ + (C : ℝ) + (j : ℝ))))
      ≤ ∑' j : ℕ, ν j * ENNReal.ofReal (coeff * (A + (j : ℝ))) := by
        refine tsum_le_tsum fun j => ?_
        exact mul_le_mul_right (hbound_j j) (ν j)
    _ = ∑' j : ℕ, ENNReal.ofReal ((ν j).toReal * (coeff * (A + (j : ℝ)))) := by
        refine tsum_congr fun j => htermeq j
    _ = ENNReal.ofReal (∑' j : ℕ, (ν j).toReal * (coeff * (A + (j : ℝ)))) :=
        (ENNReal.ofReal_tsum_of_nonneg hterm_nonneg hsumm).symm
    _ = ENNReal.ofReal (coeff * (A + m)) := by
        congr 1
        have htsum_add : (∑' j : ℕ,
            ((ν j).toReal * (coeff * A) + (ν j).toReal * (coeff * (j : ℝ)))) =
            (∑' j : ℕ, (ν j).toReal * (coeff * A)) +
              (∑' j : ℕ, (ν j).toReal * (coeff * (j : ℝ))) :=
          hsumm_A.tsum_add hsumm_j
        have hcongr : (∑' j : ℕ, (ν j).toReal * (coeff * (A + (j : ℝ)))) =
            ∑' j : ℕ,
              ((ν j).toReal * (coeff * A) + (ν j).toReal * (coeff * (j : ℝ))) := by
          refine tsum_congr fun j => ?_
          ring
        rw [hcongr, htsum_add]
        have h1 : (∑' j : ℕ, (ν j).toReal * (coeff * A)) = coeff * A := by
          rw [tsum_mul_right, tsum_pmf_toReal, one_mul]
        have h2 : (∑' j : ℕ, (ν j).toReal * (coeff * (j : ℝ))) = coeff * m := by
          have : (fun j : ℕ => (ν j).toReal * (coeff * (j : ℝ))) =
              fun j => coeff * ((ν j).toReal * (j : ℝ)) := by funext j; ring
          rw [this, tsum_mul_left, tsum_pmf_mul_natCast_eq ν hmean]
        rw [h1, h2]
        ring
    _ = ENNReal.ofReal ((1 + (t - 1) / (ρ + (C : ℝ))) * (A + m)) := rfl


private noncomputable def prefixGoodColor {r : ℕ} (R : ℕ) (c₁ : ℝ)
    (p : Π _ : Finset.Iic r, UrnState × ℕ) : Prop :=
  ∀ (s : ℕ) (hs : s ≤ r), R ≤ s →
    c₁ * (s : ℝ) ≤ (((p ⟨s, Finset.mem_Iic.mpr hs⟩).1.colors - 1 : ℕ) : ℝ)

private noncomputable def goodColor (x : ℕ → UrnState × ℕ) (R : ℕ) (c₁ : ℝ) (r : ℕ) : Prop :=
  ∀ s : ℕ, R ≤ s → s ≤ r → c₁ * (s : ℝ) ≤ (colorC x s : ℝ)

private lemma prefixGoodColor_restrictLe (x : ℕ → UrnState × ℕ) (R r : ℕ) (c₁ : ℝ) :
    prefixGoodColor R c₁ (r := r) (Preorder.frestrictLe r x) ↔ goodColor x R c₁ r := by
  constructor
  · intro h s hRs hsr
    have := h s hsr hRs
    simpa [colorC, Preorder.frestrictLe_apply] using this
  · intro h s hs hRs
    have := h s hRs hs
    simpa [colorC, Preorder.frestrictLe_apply] using this

/-- **One-step killed expectation inequality** for `A_r = ∑_{c≤C_r} t^{Y_r^c}`. -/
private lemma lintegral_colorA_succ_good_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) {m : ℝ}
    (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    (hm_nonneg : 0 ≤ m) {t : ℝ} (ht : 1 ≤ t) {R r : ℕ} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hrpos : 1 ≤ r) (hRr : R ≤ r) :
    ∫⁻ x, ENNReal.ofReal (colorA t x (r + 1)) *
        {x : ℕ → UrnState × ℕ | goodColor x R c₁ r}.indicator
          (fun _ => (1 : ℝ≥0∞)) x ∂(urnTrajectory ρ hρ ν)
      ≤ ∫⁻ x, ENNReal.ofReal
          ((1 + (t - 1) / (c₁ * (r : ℝ))) * (colorA t x r + m)) *
        {x : ℕ → UrnState × ℕ | goodColor x R c₁ r}.indicator
          (fun _ => (1 : ℝ≥0∞)) x ∂(urnTrajectory ρ hρ ν) := by
  classical
  let step : UrnState × ℕ → PMF (UrnState × ℕ) :=
    fun p => urnStepPMF ρ hρ ν p.1
  let s₀ : UrnState × ℕ := (initialUrn, 0)
  have htraj : urnTrajectory ρ hρ ν = trajFrom step s₀ := urnTrajectory_eq_trajFrom' hρ ν
  rw [htraj]
  let F : (Π _ : Finset.Iic r, UrnState × ℕ) → (UrnState × ℕ) → ℝ≥0∞ :=
    fun p s' => (if prefixGoodColor R c₁ p then (1 : ℝ≥0∞) else 0) *
      ENNReal.ofReal (prefixNextColorA t r p s')
  have hFmeas : Measurable fun p : (Π _ : Finset.Iic r, UrnState × ℕ) × (UrnState × ℕ) =>
      F p.1 p.2 := by
    refine Measurable.of_discrete
  have hnext := lintegral_trajFrom_next step s₀ r hFmeas
  have hL : (fun x : ℕ → UrnState × ℕ =>
        ENNReal.ofReal (colorA t x (r + 1)) *
          {x : ℕ → UrnState × ℕ | goodColor x R c₁ r}.indicator
            (fun _ => (1 : ℝ≥0∞)) x) =
      fun x => F (Preorder.frestrictLe r x) (x (r + 1)) := by
    funext x
    by_cases hg : goodColor x R c₁ r
    · have hgpre : prefixGoodColor R c₁ (Preorder.frestrictLe r x) :=
        (prefixGoodColor_restrictLe x R r c₁).mpr hg
      rw [Set.indicator_of_mem (show x ∈ {x : ℕ → UrnState × ℕ | goodColor x R c₁ r} from hg)]
      simp [F, hgpre, prefixNextColorA_eq_colorA_succ]
    · have hgpre : ¬ prefixGoodColor R c₁ (Preorder.frestrictLe r x) := by
        intro h; exact hg ((prefixGoodColor_restrictLe x R r c₁).mp h)
      rw [Set.indicator_of_notMem (show x ∉ {x : ℕ → UrnState × ℕ | goodColor x R c₁ r} from hg)]
      simp [F, hgpre]
  rw [hL, hnext]
  have hstep_all := urnTrajectory_ae_step ρ hρ ν
  rw [htraj] at hstep_all
  refine lintegral_mono_ae ?_
  filter_upwards [hstep_all] with x hxstep
  by_cases hg : goodColor x R c₁ r
  · have hgpre : prefixGoodColor R c₁ (Preorder.frestrictLe r x) :=
        (prefixGoodColor_restrictLe x R r c₁).mpr hg
    have hind1 : {x : ℕ → UrnState × ℕ | goodColor x R c₁ r}.indicator
          (fun _ => (1 : ℝ≥0∞)) x = 1 := by
      rw [Set.indicator_of_mem (show x ∈ {x : ℕ → UrnState × ℕ | goodColor x R c₁ r} from hg)]
    rw [hind1, mul_one]
    have hFval : ∀ s' : UrnState × ℕ,
        F (Preorder.frestrictLe r x) s' =
          ENNReal.ofReal (prefixNextColorA t r (Preorder.frestrictLe r x) s') := by
      intro s'
      simp [F, hgpre]
    have htsum_eq :
        (∑' s' : UrnState × ℕ, step (x r) s' * F (Preorder.frestrictLe r x) s') =
          ∑' s' : UrnState × ℕ, step (x r) s' *
            ENNReal.ofReal (prefixNextColorA t r (Preorder.frestrictLe r x) s') := by
      refine tsum_congr fun s' => ?_
      rw [hFval s']
    rw [htsum_eq]
    have hd_zero : ∀ i, (Preorder.frestrictLe r x ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1.colors ≤ i →
        prefixColorCount r (Preorder.frestrictLe r x) i = 0 := by
      intro i hi
      rw [prefixColorCount_restrictLe]
      exact urnColorCount_eq_zero_of_ge_colors hxstep hi
    have hcond := tsum_urnStepPMF_prefixNextColorA_le ρ hρ ν hmean hmean_top ht
      (r := r) (p := Preorder.frestrictLe r x) hd_zero
    have hCeq : prefixColorC r (Preorder.frestrictLe r x) = colorC x r :=
      prefixColorC_restrictLe x r
    have hAeq : prefixColorA t r (Preorder.frestrictLe r x) = colorA t x r :=
      prefixColorA_restrictLe t x r
    have hstep_eq : step (x r) = urnStepPMF ρ hρ ν
        (Preorder.frestrictLe r x ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1 := by
      simp [step, Preorder.frestrictLe_apply]
    rw [hstep_eq]
    have hCge : c₁ * (r : ℝ) ≤ (colorC x r : ℝ) := hg r hRr le_rfl
    have hden1 : 0 < ρ + (colorC x r : ℝ) := by positivity
    have hden2 : 0 < c₁ * (r : ℝ) := mul_pos hc₁ (by exact_mod_cast hrpos)
    have hdenle : c₁ * (r : ℝ) ≤ ρ + (colorC x r : ℝ) := by linarith
    have hfrac : (t - 1) / (ρ + (prefixColorC r (Preorder.frestrictLe r x) : ℝ)) ≤
        (t - 1) / (c₁ * (r : ℝ)) := by
      rw [hCeq]
      exact div_le_div_of_nonneg_left (by linarith) hden2 hdenle
    have hAm_nonneg : 0 ≤ colorA t x r + m := by
      have hA_nonneg : 0 ≤ colorA t x r := by
        unfold colorA
        refine Finset.sum_nonneg fun c _ => pow_nonneg (by linarith : (0 : ℝ) ≤ t) _
      exact add_nonneg hA_nonneg hm_nonneg
    have hcoef_le : 1 + (t - 1) / (ρ + (prefixColorC r (Preorder.frestrictLe r x) : ℝ)) ≤
        1 + (t - 1) / (c₁ * (r : ℝ)) := by linarith
    have hAeq' : prefixColorA t r (Preorder.frestrictLe r x) = colorA t x r := hAeq
    rw [hAeq', hCeq] at hcond
    refine hcond.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right hcoef_le hAm_nonneg
  · have hFzero : ∀ s' : UrnState × ℕ, F (Preorder.frestrictLe r x) s' = 0 := by
      intro s'
      have hgpre : ¬ prefixGoodColor R c₁ (Preorder.frestrictLe r x) := by
        intro h; exact hg ((prefixGoodColor_restrictLe x R r c₁).mp h)
      simp [F, hgpre]
    have hleft : (∑' s' : UrnState × ℕ,
        step (x r) s' * F (Preorder.frestrictLe r x) s') = 0 := by
      simp_rw [hFzero, mul_zero]
      simp
    rw [hleft]
    have hind0 : {x : ℕ → UrnState × ℕ | goodColor x R c₁ r}.indicator
          (fun _ => (1 : ℝ≥0∞)) x = 0 := by
      rw [Set.indicator_of_notMem]
      intro hx
      exact hg hx
    simp [hind0]


private noncomputable def goodSet (R : ℕ) (c₁ : ℝ) (r : ℕ) :
    Set (ℕ → UrnState × ℕ) :=
  {x | goodColor x R c₁ r}

private noncomputable def goodInd (R : ℕ) (c₁ : ℝ) (r : ℕ) :
    (ℕ → UrnState × ℕ) → ℝ≥0∞ :=
  (goodSet R c₁ r).indicator (fun _ => (1 : ℝ≥0∞))

private lemma measurable_goodInd (R : ℕ) (c₁ : ℝ) (r : ℕ) :
    Measurable (goodInd R c₁ r) := by
  have hset : MeasurableSet (goodSet R c₁ r) := by
    have heq : goodSet R c₁ r =
        Preorder.frestrictLe r ⁻¹'
          {p : Π _ : Finset.Iic r, UrnState × ℕ | prefixGoodColor R c₁ p} := by
      ext x
      simp only [goodSet, Set.mem_ofPred_eq, Set.mem_preimage]
      exact (prefixGoodColor_restrictLe x R r c₁).symm
    rw [heq]
    exact (Preorder.measurable_frestrictLe r) (MeasurableSet.of_discrete)
  exact measurable_const.indicator hset

private lemma goodColor_mono {x : ℕ → UrnState × ℕ} {R : ℕ} {c₁ : ℝ} {r r' : ℕ}
    (hrr : r ≤ r') (h : goodColor x R c₁ r') : goodColor x R c₁ r := by
  intro s hRs hsr
  exact h s hRs (le_trans hsr hrr)

private lemma goodInd_antitone (R : ℕ) (c₁ : ℝ) {r r' : ℕ} (hrr : r ≤ r')
    (x : ℕ → UrnState × ℕ) : goodInd R c₁ r' x ≤ goodInd R c₁ r x := by
  by_cases h : goodColor x R c₁ r'
  · have h' : goodColor x R c₁ r := goodColor_mono hrr h
    rw [goodInd, Set.indicator_of_mem (show x ∈ goodSet R c₁ r' from h),
      goodInd, Set.indicator_of_mem (show x ∈ goodSet R c₁ r from h')]
  · rw [goodInd, Set.indicator_of_notMem (show x ∉ goodSet R c₁ r' from h)]
    exact bot_le

private lemma measurable_colorA (t : ℝ) (r : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => colorA t x r := by
  have hpre : Measurable (Preorder.frestrictLe r : (ℕ → UrnState × ℕ) →
      Π _ : Finset.Iic r, UrnState × ℕ) := Preorder.measurable_frestrictLe r
  have hA : Measurable fun p : Π _ : Finset.Iic r, UrnState × ℕ => prefixColorA t r p :=
    Measurable.of_discrete
  have hcomp : (fun x : ℕ → UrnState × ℕ => prefixColorA t r (Preorder.frestrictLe r x)) =
      fun x => colorA t x r := by
    funext x
    exact prefixColorA_restrictLe t x r
  rw [← hcomp]
  exact hA.comp hpre

private lemma measurable_colorA_prod (t : ℝ) (r : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => ENNReal.ofReal (colorA t x r) :=
  ENNReal.measurable_ofReal.comp (measurable_colorA t r)

/-- Unconditional one-step expectation bound for `A_r`. -/
private lemma lintegral_colorA_succ_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) {m : ℝ}
    (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    (hm_nonneg : 0 ≤ m) {t : ℝ} (ht : 1 ≤ t) (r : ℕ) :
    ∫⁻ x, ENNReal.ofReal (colorA t x (r + 1)) ∂(urnTrajectory ρ hρ ν)
      ≤ ∫⁻ x, ENNReal.ofReal
          ((1 + (t - 1) / ρ) * (colorA t x r + m)) ∂(urnTrajectory ρ hρ ν) := by
  classical
  let step : UrnState × ℕ → PMF (UrnState × ℕ) :=
    fun p => urnStepPMF ρ hρ ν p.1
  let s₀ : UrnState × ℕ := (initialUrn, 0)
  have htraj : urnTrajectory ρ hρ ν = trajFrom step s₀ := urnTrajectory_eq_trajFrom' hρ ν
  let F : (Π _ : Finset.Iic r, UrnState × ℕ) → (UrnState × ℕ) → ℝ≥0∞ :=
    fun p s' => ENNReal.ofReal (prefixNextColorA t r p s')
  have hFmeas : Measurable fun p : (Π _ : Finset.Iic r, UrnState × ℕ) × (UrnState × ℕ) =>
      F p.1 p.2 := by
    exact Measurable.of_discrete
  have hnext := lintegral_trajFrom_next step s₀ r hFmeas
  have hL : (fun x : ℕ → UrnState × ℕ => ENNReal.ofReal (colorA t x (r + 1))) =
      fun x => F (Preorder.frestrictLe r x) (x (r + 1)) := by
    funext x
    simp [F, prefixNextColorA_eq_colorA_succ]
  rw [htraj, hL, hnext]
  have hstep_all := urnTrajectory_ae_step ρ hρ ν
  rw [htraj] at hstep_all
  refine lintegral_mono_ae ?_
  filter_upwards [hstep_all] with x hxstep
  have hd_zero : ∀ i, (Preorder.frestrictLe r x ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1.colors ≤ i →
      prefixColorCount r (Preorder.frestrictLe r x) i = 0 := by
    intro i hi
    rw [prefixColorCount_restrictLe]
    exact urnColorCount_eq_zero_of_ge_colors hxstep hi
  have hcond := tsum_urnStepPMF_prefixNextColorA_le ρ hρ ν hmean hmean_top ht
    (r := r) (p := Preorder.frestrictLe r x) hd_zero
  have hCeq : prefixColorC r (Preorder.frestrictLe r x) = colorC x r :=
    prefixColorC_restrictLe x r
  have hAeq : prefixColorA t r (Preorder.frestrictLe r x) = colorA t x r :=
    prefixColorA_restrictLe t x r
  have hstep_eq : step (x r) = urnStepPMF ρ hρ ν
      (Preorder.frestrictLe r x ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1 := by
    simp [step, Preorder.frestrictLe_apply]
  rw [hstep_eq]
  have hden1 : 0 < ρ := hρ
  have hden2 : 0 < ρ + (prefixColorC r (Preorder.frestrictLe r x) : ℝ) := by positivity
  have hdenle : ρ ≤ ρ + (prefixColorC r (Preorder.frestrictLe r x) : ℝ) := by
    have : (0 : ℝ) ≤ prefixColorC r (Preorder.frestrictLe r x) := Nat.cast_nonneg _
    linarith
  have hfrac : (t - 1) / (ρ + (prefixColorC r (Preorder.frestrictLe r x) : ℝ)) ≤
      (t - 1) / ρ :=
    div_le_div_of_nonneg_left (by linarith) hden1 hdenle
  have hAm_nonneg : 0 ≤ colorA t x r + m := by
    have hA_nonneg : 0 ≤ colorA t x r := by
      unfold colorA
      refine Finset.sum_nonneg fun c _ => pow_nonneg (by linarith : (0 : ℝ) ≤ t) _
    exact add_nonneg hA_nonneg hm_nonneg
  have hcoef_le : 1 + (t - 1) / (ρ + (prefixColorC r (Preorder.frestrictLe r x) : ℝ)) ≤
      1 + (t - 1) / ρ := by linarith
  rw [hAeq, hCeq] at hcond
  refine hcond.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right hcoef_le hAm_nonneg


private lemma goodInd_le_one (R : ℕ) (c₁ : ℝ) (r : ℕ) (x : ℕ → UrnState × ℕ) :
    goodInd R c₁ r x ≤ 1 := by
  by_cases h : goodColor x R c₁ r
  · rw [goodInd, Set.indicator_of_mem (show x ∈ goodSet R c₁ r from h)]
  · rw [goodInd, Set.indicator_of_notMem (show x ∉ goodSet R c₁ r from h)]
    exact bot_le

private lemma lintegral_goodInd_le_one (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (R : ℕ) (c₁ : ℝ) (r : ℕ) :
    ∫⁻ x, goodInd R c₁ r x ∂(urnTrajectory ρ hρ ν) ≤ 1 := by
  have h1 : ∫⁻ x, goodInd R c₁ r x ∂(urnTrajectory ρ hρ ν) ≤
      ∫⁻ _x : ℕ → UrnState × ℕ, (1 : ℝ≥0∞) ∂(urnTrajectory ρ hρ ν) :=
    lintegral_mono fun x => goodInd_le_one R c₁ r x
  simpa using h1

private lemma lintegral_colorA_zero (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (colorA t x 0) ∂(urnTrajectory ρ hρ ν) = 0 := by
  have hae : ∀ᵐ x ∂(urnTrajectory ρ hρ ν),
      ENNReal.ofReal (colorA t x 0) = 0 := by
    filter_upwards [urnTrajectory_ae_zero ρ hρ ν] with x hx
    have hC : colorC x 0 = 0 := by
      simp [colorC, hx, initialUrn]
    simp [colorA, hC]
  rw [lintegral_congr_ae hae]
  simp

private lemma lintegral_colorA_le_pow {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) {m : ℝ}
    (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    (hm_nonneg : 0 ≤ m) {t : ℝ} (ht : 1 ≤ t) :
    ∀ r : ℕ,
      ∫⁻ x, ENNReal.ofReal (colorA t x r) ∂(urnTrajectory ρ hρ ν)
        ≤ ENNReal.ofReal
          ((r : ℝ) * m * (1 + (t - 1) / ρ) ^ r) := by
  intro r
  induction r with
  | zero =>
      simpa using le_of_eq (lintegral_colorA_zero ρ hρ ν t)
  | succ r ih =>
      let β : ℝ := 1 + (t - 1) / ρ
      have hβ_ge_one : 1 ≤ β := by
        dsimp [β]
        have : 0 ≤ (t - 1) / ρ := div_nonneg (by linarith) hρ.le
        linarith
      have hβ_nonneg : 0 ≤ β := le_trans zero_le_one hβ_ge_one
      have hAnn : ∀ x : ℕ → UrnState × ℕ, 0 ≤ colorA t x r := by
        intro x
        unfold colorA
        refine Finset.sum_nonneg fun c _ => pow_nonneg (by linarith : (0 : ℝ) ≤ t) _
      have hpoint : ∀ x : ℕ → UrnState × ℕ,
          ENNReal.ofReal (β * (colorA t x r + m)) =
            ENNReal.ofReal β *
              (ENNReal.ofReal (colorA t x r) + ENNReal.ofReal m) := by
        intro x
        rw [ENNReal.ofReal_mul hβ_nonneg, ENNReal.ofReal_add (hAnn x) hm_nonneg]
      have hRHS :
          ∫⁻ x, ENNReal.ofReal (β * (colorA t x r + m)) ∂(urnTrajectory ρ hρ ν)
            = ENNReal.ofReal β *
                ((∫⁻ x, ENNReal.ofReal (colorA t x r) ∂(urnTrajectory ρ hρ ν)) +
                  ENNReal.ofReal m) := by
        calc
          (∫⁻ x, ENNReal.ofReal (β * (colorA t x r + m)) ∂(urnTrajectory ρ hρ ν))
              = ∫⁻ x, ENNReal.ofReal β *
                  (ENNReal.ofReal (colorA t x r) + ENNReal.ofReal m)
                  ∂(urnTrajectory ρ hρ ν) :=
                lintegral_congr fun x => hpoint x
          _ = ENNReal.ofReal β *
                ∫⁻ x, (ENNReal.ofReal (colorA t x r) + ENNReal.ofReal m)
                  ∂(urnTrajectory ρ hρ ν) :=
                lintegral_const_mul _ ((measurable_colorA_prod t r).add measurable_const)
          _ = ENNReal.ofReal β *
                ((∫⁻ x, ENNReal.ofReal (colorA t x r) ∂(urnTrajectory ρ hρ ν)) +
                  ∫⁻ _x : ℕ → UrnState × ℕ, ENNReal.ofReal m
                    ∂(urnTrajectory ρ hρ ν)) := by
                rw [lintegral_add_left (f := fun x => ENNReal.ofReal (colorA t x r))
                  (g := fun _ => ENNReal.ofReal m) (measurable_colorA_prod t r)]
          _ = ENNReal.ofReal β *
                ((∫⁻ x, ENNReal.ofReal (colorA t x r) ∂(urnTrajectory ρ hρ ν)) +
                  ENNReal.ofReal m) := by
                simp [lintegral_const, measure_univ]
      have hrec := lintegral_colorA_succ_le ρ hρ ν hmean hmean_top hm_nonneg ht r
      refine hrec.trans ?_
      change (∫⁻ x, ENNReal.ofReal (β * (colorA t x r + m))
        ∂(urnTrajectory ρ hρ ν)) ≤ _
      rw [hRHS]
      have hinner_le :
          (∫⁻ x, ENNReal.ofReal (colorA t x r) ∂(urnTrajectory ρ hρ ν)) +
              ENNReal.ofReal m
            ≤ ENNReal.ofReal ((r : ℝ) * m * β ^ r) + ENNReal.ofReal m :=
        add_le_add ih le_rfl
      refine (mul_le_mul_right hinner_le (ENNReal.ofReal β)).trans ?_
      have hpoly_nonneg : 0 ≤ (r : ℝ) * m * β ^ r :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg r) hm_nonneg) (pow_nonneg hβ_nonneg r)
      have hconv : ENNReal.ofReal β *
          (ENNReal.ofReal ((r : ℝ) * m * β ^ r) + ENNReal.ofReal m) =
          ENNReal.ofReal (β * (((r : ℝ) * m * β ^ r) + m)) := by
        rw [← ENNReal.ofReal_add hpoly_nonneg hm_nonneg,
          ← ENNReal.ofReal_mul hβ_nonneg]
      rw [hconv]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_le : β ≤ β ^ (r + 1) := by
        have := pow_le_pow_right₀ hβ_ge_one (Nat.succ_le_succ (Nat.zero_le r))
        simpa using this
      calc
        β * ((r : ℝ) * m * β ^ r + m)
            = (r : ℝ) * m * β ^ (r + 1) + m * β := by
              rw [pow_succ]; ring
        _ ≤ (r : ℝ) * m * β ^ (r + 1) + m * β ^ (r + 1) := by
              have hmul := mul_le_mul_of_nonneg_left hpow_le hm_nonneg
              linarith
        _ = ((r + 1 : ℕ) : ℝ) * m * β ^ (r + 1) := by
              push_cast
              ring

private lemma goodMass_succ_le {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) {m : ℝ}
    (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    (hm_nonneg : 0 ≤ m) {t : ℝ} (ht : 1 ≤ t) {R r : ℕ} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hrpos : 1 ≤ r) (hRr : R ≤ r) :
    ∫⁻ x, ENNReal.ofReal (colorA t x (r + 1)) * goodInd R c₁ (r + 1) x
        ∂(urnTrajectory ρ hρ ν)
      ≤ ENNReal.ofReal (1 + (t - 1) / (c₁ * (r : ℝ))) *
          ((∫⁻ x, ENNReal.ofReal (colorA t x r) * goodInd R c₁ r x
              ∂(urnTrajectory ρ hρ ν)) + ENNReal.ofReal m) := by
  let μ := urnTrajectory ρ hρ ν
  let IG : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (colorA t x r) * goodInd R c₁ r x ∂μ
  let coeff : ℝ := 1 + (t - 1) / (c₁ * (r : ℝ))
  have hcoeff_nonneg : 0 ≤ coeff := by
    dsimp [coeff]
    have hden : 0 < c₁ * (r : ℝ) := mul_pos hc₁ (by exact_mod_cast hrpos)
    have hfrac : 0 ≤ (t - 1) / (c₁ * (r : ℝ)) := div_nonneg (by linarith) hden.le
    linarith
  have hstep1 :
      (∫⁻ x, ENNReal.ofReal (colorA t x (r + 1)) * goodInd R c₁ (r + 1) x ∂μ)
        ≤ ∫⁻ x, ENNReal.ofReal (colorA t x (r + 1)) * goodInd R c₁ r x ∂μ := by
    refine lintegral_mono fun x => ?_
    exact mul_le_mul_right (goodInd_antitone R c₁ (Nat.le_succ r) x)
      (ENNReal.ofReal (colorA t x (r + 1)))
  have hstep2 :
      (∫⁻ x, ENNReal.ofReal (colorA t x (r + 1)) * goodInd R c₁ r x ∂μ)
        ≤ ∫⁻ x, ENNReal.ofReal (coeff * (colorA t x r + m)) * goodInd R c₁ r x ∂μ := by
    have hkilled := lintegral_colorA_succ_good_le ρ hρ ν hmean hmean_top hm_nonneg
      ht hc₁ hrpos hRr
    have hind_eq : ∀ x : ℕ → UrnState × ℕ,
        goodInd R c₁ r x =
          {x : ℕ → UrnState × ℕ | goodColor x R c₁ r}.indicator
            (fun _ => (1 : ℝ≥0∞)) x := by
      intro x
      rfl
    simp_rw [hind_eq]
    exact hkilled
  have hAnn : ∀ x : ℕ → UrnState × ℕ, 0 ≤ colorA t x r := by
    intro x
    unfold colorA
    refine Finset.sum_nonneg fun c _ => pow_nonneg (by linarith : (0 : ℝ) ≤ t) _
  have hstep3 :
      (∫⁻ x, ENNReal.ofReal (coeff * (colorA t x r + m)) * goodInd R c₁ r x ∂μ)
        ≤ ENNReal.ofReal coeff * (IG + ENNReal.ofReal m) := by
    have hpoint : ∀ x : ℕ → UrnState × ℕ,
        ENNReal.ofReal (coeff * (colorA t x r + m)) * goodInd R c₁ r x =
          ENNReal.ofReal coeff *
            ((ENNReal.ofReal (colorA t x r) * goodInd R c₁ r x) +
              ENNReal.ofReal m * goodInd R c₁ r x) := by
      intro x
      rw [ENNReal.ofReal_mul hcoeff_nonneg,
        ENNReal.ofReal_add (hAnn x) hm_nonneg]
      ring
    have hsplit :
        (∫⁻ x, (ENNReal.ofReal (colorA t x r) * goodInd R c₁ r x +
            ENNReal.ofReal m * goodInd R c₁ r x) ∂μ) =
          IG + ENNReal.ofReal m * ∫⁻ x, goodInd R c₁ r x ∂μ := by
      dsimp [IG]
      calc
        (∫⁻ x, (ENNReal.ofReal (colorA t x r) * goodInd R c₁ r x +
            ENNReal.ofReal m * goodInd R c₁ r x) ∂μ)
            = (∫⁻ x, ENNReal.ofReal (colorA t x r) * goodInd R c₁ r x ∂μ) +
                ∫⁻ x, ENNReal.ofReal m * goodInd R c₁ r x ∂μ :=
              lintegral_add_left
                (f := fun x => ENNReal.ofReal (colorA t x r) * goodInd R c₁ r x)
                (g := fun x => ENNReal.ofReal m * goodInd R c₁ r x)
                ((measurable_colorA_prod t r).mul (measurable_goodInd R c₁ r))
        _ = (∫⁻ x, ENNReal.ofReal (colorA t x r) * goodInd R c₁ r x ∂μ) +
                ENNReal.ofReal m * ∫⁻ x, goodInd R c₁ r x ∂μ := by
              rw [lintegral_const_mul (r := ENNReal.ofReal m)
                (f := fun x => goodInd R c₁ r x) (measurable_goodInd R c₁ r)]
    calc
      (∫⁻ x, ENNReal.ofReal (coeff * (colorA t x r + m)) * goodInd R c₁ r x ∂μ)
          = ∫⁻ x, ENNReal.ofReal coeff *
              (ENNReal.ofReal (colorA t x r) * goodInd R c₁ r x +
                ENNReal.ofReal m * goodInd R c₁ r x) ∂μ :=
            lintegral_congr fun x => hpoint x
      _ = ENNReal.ofReal coeff *
            ∫⁻ x, (ENNReal.ofReal (colorA t x r) * goodInd R c₁ r x +
              ENNReal.ofReal m * goodInd R c₁ r x) ∂μ :=
            lintegral_const_mul _
              (((measurable_colorA_prod t r).mul (measurable_goodInd R c₁ r)).add
                (measurable_const.mul (measurable_goodInd R c₁ r)))
      _ = ENNReal.ofReal coeff * (IG + ENNReal.ofReal m * ∫⁻ x, goodInd R c₁ r x ∂μ) := by
            rw [hsplit]
      _ ≤ ENNReal.ofReal coeff * (IG + ENNReal.ofReal m) := by
            refine mul_le_mul_right ?_ (ENNReal.ofReal coeff)
            have hμle := lintegral_goodInd_le_one ρ hρ ν R c₁ r
            have hmul := mul_le_mul_right hμle (ENNReal.ofReal m)
            exact add_le_add le_rfl (hmul.trans (by simp))
  calc
    (∫⁻ x, ENNReal.ofReal (colorA t x (r + 1)) * goodInd R c₁ (r + 1) x ∂μ)
        ≤ ∫⁻ x, ENNReal.ofReal (colorA t x (r + 1)) * goodInd R c₁ r x ∂μ := hstep1
    _ ≤ ∫⁻ x, ENNReal.ofReal (coeff * (colorA t x r + m)) * goodInd R c₁ r x ∂μ := hstep2
    _ ≤ ENNReal.ofReal coeff * (IG + ENNReal.ofReal m) := hstep3
    _ = ENNReal.ofReal (1 + (t - 1) / (c₁ * (r : ℝ))) *
          ((∫⁻ x, ENNReal.ofReal (colorA t x r) * goodInd R c₁ r x ∂μ) +
            ENNReal.ofReal m) := rfl


private lemma goodMass_le_colorMass (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (t : ℝ) (R : ℕ) (c₁ : ℝ) (r : ℕ) :
    ∫⁻ x, ENNReal.ofReal (colorA t x r) * goodInd R c₁ r x ∂(urnTrajectory ρ hρ ν)
      ≤ ∫⁻ x, ENNReal.ofReal (colorA t x r) ∂(urnTrajectory ρ hρ ν) := by
  refine lintegral_mono fun x => ?_
  have h := mul_le_mul_right (goodInd_le_one R c₁ r x)
    (ENNReal.ofReal (colorA t x r))
  simpa using h

private lemma goodMass_base_le {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) {m : ℝ}
    (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    (hm_nonneg : 0 ≤ m) {t : ℝ} (ht : 1 ≤ t) (R : ℕ) (c₁ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (colorA t x R) * goodInd R c₁ R x ∂(urnTrajectory ρ hρ ν)
      ≤ ENNReal.ofReal
        ((R : ℝ) * m * (1 + (t - 1) / ρ) ^ R) :=
  (goodMass_le_colorMass ρ hρ ν t R c₁ R).trans
    (lintegral_colorA_le_pow hρ ν hmean hmean_top hm_nonneg ht R)

private lemma goodMass_le_linear {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) {m : ℝ}
    (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    (hm_nonneg : 0 ≤ m) {t : ℝ} (ht : 1 ≤ t) {R : ℕ} (hR1 : 1 ≤ R)
    {c₁ C : ℝ} (hc₁ : 0 < c₁)
    (hη_lt : (t - 1) / c₁ < 1) (hC_nonneg : 0 ≤ C)
    (hC_big : 2 * m ≤ (1 - (t - 1) / c₁) * C)
    (hbase : ∫⁻ x, ENNReal.ofReal (colorA t x R) * goodInd R c₁ R x
        ∂(urnTrajectory ρ hρ ν) ≤ ENNReal.ofReal (C * (R : ℝ))) :
    ∀ r : ℕ, R ≤ r →
      ∫⁻ x, ENNReal.ofReal (colorA t x r) * goodInd R c₁ r x
          ∂(urnTrajectory ρ hρ ν) ≤ ENNReal.ofReal (C * (r : ℝ)) := by
  classical
  let η : ℝ := (t - 1) / c₁
  have hη_nonneg : 0 ≤ η := by
    dsimp [η]
    exact div_nonneg (by linarith) hc₁.le
  have hη_lt' : η < 1 := by simpa [η] using hη_lt
  have hCbig' : 2 * m ≤ (1 - η) * C := by simpa [η] using hC_big
  intro r hrR
  induction r, hrR using Nat.le_induction with
  | base => exact hbase
  | succ r hrR ih =>
      have hr1 : 1 ≤ r := le_trans hR1 hrR
      have hstep := goodMass_succ_le hρ ν hmean hmean_top hm_nonneg ht hc₁ hr1 hrR
      have hfactor : 1 + (t - 1) / (c₁ * (r : ℝ)) = 1 + η / (r : ℝ) := by
        dsimp [η]
        have hr0 : (r : ℝ) ≠ 0 := by positivity
        field_simp [hc₁.ne', hr0]
      rw [hfactor] at hstep
      have hcoef_nonneg : 0 ≤ 1 + η / (r : ℝ) := by
        have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
        have := div_nonneg hη_nonneg hrpos.le
        linarith
      have hCr_nonneg : 0 ≤ C * (r : ℝ) :=
        mul_nonneg hC_nonneg (Nat.cast_nonneg r)
      have hsum_le :
          (∫⁻ x, ENNReal.ofReal (colorA t x r) * goodInd R c₁ r x
              ∂(urnTrajectory ρ hρ ν)) + ENNReal.ofReal m
            ≤ ENNReal.ofReal (C * (r : ℝ)) + ENNReal.ofReal m :=
        add_le_add ih le_rfl
      refine hstep.trans ?_
      have hmul_le := mul_le_mul_right hsum_le (ENNReal.ofReal (1 + η / (r : ℝ)))
      refine hmul_le.trans ?_
      have hconv : ENNReal.ofReal (1 + η / (r : ℝ)) *
          (ENNReal.ofReal (C * (r : ℝ)) + ENNReal.ofReal m) =
          ENNReal.ofReal ((1 + η / (r : ℝ)) * (C * (r : ℝ) + m)) := by
        rw [← ENNReal.ofReal_add hCr_nonneg hm_nonneg,
          ← ENNReal.ofReal_mul hcoef_nonneg]
      rw [hconv]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
      have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hdiv_le_one : η / (r : ℝ) ≤ 1 := by
        rw [div_le_one hrpos]
        linarith
      have hmterm : m * (η / (r : ℝ)) ≤ m := by
        simpa using mul_le_mul_of_nonneg_left hdiv_le_one hm_nonneg
      have hCle : (1 + η / (r : ℝ)) * (C * (r : ℝ) + m) ≤ C * ((r + 1 : ℕ) : ℝ) := by
        have expand : (1 + η / (r : ℝ)) * (C * (r : ℝ) + m) =
            C * (r : ℝ) + C * η + m + m * (η / (r : ℝ)) := by
          field_simp [hrpos.ne']
          ring
        have hm_bound : C * η + m + m * (η / (r : ℝ)) ≤ C := by
          have h2m : 2 * m + C * η ≤ C := by nlinarith
          linarith
        rw [expand, Nat.cast_add, Nat.cast_one]
        linarith
      exact hCle


/-! #### Lemma 1 ingredients: breadth increments and their truncated sums -/

private noncomputable def colorInc (x : ℕ → UrnState × ℕ) (s : ℕ) : ℕ :=
  (x (s + 1)).1.colors - (x s).1.colors

private noncomputable def truncInc (B j : ℕ) : ℝ :=
  (min j B : ℕ)

private noncomputable def incTruncSum (B : ℕ) (x : ℕ → UrnState × ℕ) (N : ℕ) : ℝ :=
  ∑ s ∈ Finset.range N, truncInc B (colorInc x s)

private noncomputable def prefixIncTruncSum (B N : ℕ)
    (p : Π _ : Finset.Iic N, UrnState × ℕ) : ℝ :=
  ∑ s ∈ Finset.range N,
    if h : s + 1 ≤ N then
      truncInc B
        ((p ⟨s + 1, Finset.mem_Iic.mpr h⟩).1.colors -
          (p ⟨s, Finset.mem_Iic.mpr (le_trans (Nat.le_succ s) h)⟩).1.colors)
    else 0

private lemma prefixIncTruncSum_restrictLe (B N : ℕ) (x : ℕ → UrnState × ℕ) :
    prefixIncTruncSum B N (Preorder.frestrictLe N x) = incTruncSum B x N := by
  unfold prefixIncTruncSum incTruncSum
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsN : s < N := Finset.mem_range.mp hs
  have hle : s + 1 ≤ N := Nat.succ_le_of_lt hsN
  simp [hle, truncInc, colorInc, Preorder.frestrictLe_apply]

private lemma measurable_incTruncSum (B N : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => incTruncSum B x N := by
  have hpre : Measurable (Preorder.frestrictLe N : (ℕ → UrnState × ℕ) →
      Π _ : Finset.Iic N, UrnState × ℕ) := Preorder.measurable_frestrictLe N
  have hfun : Measurable fun p : Π _ : Finset.Iic N, UrnState × ℕ =>
      prefixIncTruncSum B N p := Measurable.of_discrete
  have hcomp : (fun x : ℕ → UrnState × ℕ =>
      prefixIncTruncSum B N (Preorder.frestrictLe N x)) = fun x => incTruncSum B x N := by
    funext x
    exact prefixIncTruncSum_restrictLe B N x
  rw [← hcomp]
  exact hfun.comp hpre

private lemma truncInc_nonneg (B j : ℕ) : 0 ≤ truncInc B j := by
  unfold truncInc
  exact Nat.cast_nonneg _

private lemma truncInc_le_self (B j : ℕ) : truncInc B j ≤ (j : ℝ) := by
  unfold truncInc
  exact_mod_cast Nat.min_le_left j B

private lemma truncInc_le_B (B j : ℕ) : truncInc B j ≤ (B : ℝ) := by
  unfold truncInc
  exact_mod_cast Nat.min_le_right j B

private lemma incTruncSum_nonneg (B N : ℕ) (x : ℕ → UrnState × ℕ) :
    0 ≤ incTruncSum B x N := by
  unfold incTruncSum
  exact Finset.sum_nonneg fun s _ => truncInc_nonneg B _

private lemma incTruncSum_le_colorC {B N : ℕ} {x : ℕ → UrnState × ℕ}
    (hstep : ∀ m, (x m).1.colors ≤ (x (m + 1)).1.colors)
    (h0 : (x 0).1.colors = 1) :
    incTruncSum B x N ≤ (colorC x N : ℝ) := by
  have hge : ∀ n : ℕ, 1 ≤ (x n).1.colors := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => exact le_trans ih (hstep n)
  have hsum : (∑ s ∈ Finset.range N, colorInc x s) = (x N).1.colors - 1 := by
    induction N with
    | zero => simp [h0]
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        unfold colorInc
        have hle := hstep N
        have hgeN := hge N
        omega
  calc
    incTruncSum B x N
        ≤ ∑ s ∈ Finset.range N, (colorInc x s : ℝ) := by
            unfold incTruncSum
            exact Finset.sum_le_sum fun s _ => truncInc_le_self B (colorInc x s)
    _ = ((∑ s ∈ Finset.range N, colorInc x s : ℕ) : ℝ) := by
            push_cast
            rfl
    _ = (colorC x N : ℝ) := by
            rw [hsum]
            rfl


private noncomputable def pmfTruncMGF (ν : PMF ℕ) (B : ℕ) (θ : ℝ) : ℝ :=
  ∑' j : ℕ, (ν j).toReal * Real.exp (θ * truncInc B j)

private lemma summable_pmfTruncMGF (ν : PMF ℕ) (B : ℕ) (θ : ℝ) :
    Summable fun j : ℕ => (ν j).toReal * Real.exp (θ * truncInc B j) := by
  let C : ℝ := Real.exp (|θ| * (B : ℝ))
  have hCpos : 0 < C := Real.exp_pos _
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) ?_
    ((summable_pmf_toReal ν).mul_right C)
  intro j
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Real.exp_le_exp.mpr ?_
  have hg0 : 0 ≤ truncInc B j := truncInc_nonneg B j
  have hgB : truncInc B j ≤ (B : ℝ) := truncInc_le_B B j
  have hθle : θ ≤ |θ| := le_abs_self θ
  have hB0 : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
  by_cases hθ : 0 ≤ θ
  · have h1 : θ * truncInc B j ≤ |θ| * truncInc B j :=
      mul_le_mul_of_nonneg_right (le_abs_self θ) hg0
    have h2 : |θ| * truncInc B j ≤ |θ| * (B : ℝ) :=
      mul_le_mul_of_nonneg_left hgB (abs_nonneg θ)
    linarith
  · have hθneg : θ ≤ 0 := le_of_not_ge hθ
    have h1 : θ * truncInc B j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθneg hg0
    have h2 : 0 ≤ |θ| * (B : ℝ) := mul_nonneg (abs_nonneg θ) hB0
    linarith

private lemma pmfTruncMGF_nonneg (ν : PMF ℕ) (B : ℕ) (θ : ℝ) :
    0 ≤ pmfTruncMGF ν B θ := by
  unfold pmfTruncMGF
  exact tsum_nonneg fun j => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le

private lemma pmfTruncMGF_ENNReal (ν : PMF ℕ) (B : ℕ) (θ : ℝ) :
    (∑' j : ℕ, ν j * ENNReal.ofReal (Real.exp (θ * truncInc B j)))
      = ENNReal.ofReal (pmfTruncMGF ν B θ) := by
  have hsumm := summable_pmfTruncMGF ν B θ
  have hnonneg : ∀ j : ℕ,
      0 ≤ (ν j).toReal * Real.exp (θ * truncInc B j) := fun j =>
    mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hterm : ∀ j : ℕ,
      ν j * ENNReal.ofReal (Real.exp (θ * truncInc B j)) =
        ENNReal.ofReal ((ν j).toReal * Real.exp (θ * truncInc B j)) := by
    intro j
    refine (?_ : ENNReal.ofReal ((ν j).toReal * Real.exp (θ * truncInc B j)) = _).symm
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm]
  rfl


private lemma measurable_exp_incTruncSum (B N : ℕ) (θ : ℝ) :
    Measurable fun x : ℕ → UrnState × ℕ =>
      ENNReal.ofReal (Real.exp (θ * incTruncSum B x N)) := by
  have h1 : Measurable fun x : ℕ → UrnState × ℕ => θ * incTruncSum B x N :=
    measurable_const.mul (measurable_incTruncSum B N)
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp h1)

private lemma tsum_urnStepPMF_exp_inc (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (B : ℕ) (θ : ℝ) (s0 : UrnState × ℕ) :
    (∑' s1 : UrnState × ℕ, urnStepPMF ρ hρ ν s0.1 s1 *
        ENNReal.ofReal (Real.exp (θ * truncInc B (s1.1.colors - s0.1.colors))))
      = ENNReal.ofReal (pmfTruncMGF ν B θ) := by
  classical
  rw [tsum_urnStepPMF_mul ρ hρ ν s0.1
    (fun s1 => ENNReal.ofReal (Real.exp (θ * truncInc B (s1.1.colors - s0.1.colors))))]
  have hinner : ∀ j : ℕ,
      (∑ c : Fin (addColors j s0.1).colors,
        urnDraw ρ hρ (addColors j s0.1) c *
          ENNReal.ofReal (Real.exp (θ * truncInc B
            ((addColors j s0.1, c.val).1.colors - s0.1.colors))))
        = ENNReal.ofReal (Real.exp (θ * truncInc B j)) := by
    intro j
    have hcolor : (addColors j s0.1).colors - s0.1.colors = j := by
      rw [addColors_colors, Nat.add_sub_cancel_left]
    have hterm : ∀ c : Fin (addColors j s0.1).colors,
        urnDraw ρ hρ (addColors j s0.1) c *
          ENNReal.ofReal (Real.exp (θ * truncInc B
            ((addColors j s0.1, c.val).1.colors - s0.1.colors)))
        = urnDraw ρ hρ (addColors j s0.1) c *
          ENNReal.ofReal (Real.exp (θ * truncInc B j)) := by
      intro c
      have hc : (addColors j s0.1, c.val).1.colors - s0.1.colors = j :=
        hcolor
      rw [hc]
    rw [Finset.sum_congr rfl fun c _ => hterm c]
    rw [← Finset.sum_mul]
    have hsum : (∑ c : Fin (addColors j s0.1).colors,
        urnDraw ρ hρ (addColors j s0.1) c) = 1 := by
      have h := (urnDraw ρ hρ (addColors j s0.1)).tsum_coe
      simpa only [tsum_fintype] using h
    rw [hsum, one_mul]
  simp_rw [hinner]
  exact pmfTruncMGF_ENNReal ν B θ

private lemma lintegral_exp_incTruncSum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (B N : ℕ) (θ : ℝ) (s0 : UrnState × ℕ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (θ * incTruncSum B x N))
        ∂(urnTrajectoryFrom ρ hρ ν s0)
      = (ENNReal.ofReal (pmfTruncMGF ν B θ)) ^ N := by
  classical
  let step : UrnState × ℕ → PMF (UrnState × ℕ) :=
    fun p => urnStepPMF ρ hρ ν p.1
  induction N generalizing s0 with
  | zero =>
      rw [urnTrajectoryFrom_eq_trajFrom' hρ ν s0]
      have hconst : (fun x : ℕ → UrnState × ℕ =>
          ENNReal.ofReal (Real.exp (θ * incTruncSum B x 0))) = fun _ => 1 := by
        funext x
        simp [incTruncSum]
      rw [hconst, lintegral_const, measure_univ, mul_one, pow_zero]
  | succ N ih =>
      rw [urnTrajectoryFrom_eq_trajFrom' hρ ν s0]
      let F : (ℕ → UrnState × ℕ) → ℝ≥0∞ :=
        fun x => ENNReal.ofReal (Real.exp (θ * incTruncSum B x (N + 1)))
      have hmeasF : Measurable F := measurable_exp_incTruncSum B (N + 1) θ
      rw [lintegral_trajFrom step s0 hmeasF]
      have hinner : ∀ s1 : UrnState × ℕ,
          ∫⁻ y, F (mcCons s0 y) ∂(trajFrom step s1) =
            ENNReal.ofReal (Real.exp (θ * truncInc B (s1.1.colors - s0.1.colors))) *
              (ENNReal.ofReal (pmfTruncMGF ν B θ)) ^ N := by
        intro s1
        have hae0 := trajFrom_ae_zero step s1
        have hpt : ∀ᵐ y ∂(trajFrom step s1),
            F (mcCons s0 y) =
              ENNReal.ofReal (Real.exp (θ * truncInc B (s1.1.colors - s0.1.colors))) *
                ENNReal.ofReal (Real.exp (θ * incTruncSum B y N)) := by
          filter_upwards [hae0] with y hy
          dsimp only [F]
          have hinc0 : colorInc (mcCons s0 y) 0 = s1.1.colors - s0.1.colors := by
            simp [colorInc, mcCons, hy]
          have hsum_shift :
              incTruncSum B (mcCons s0 y) (N + 1) =
                truncInc B (colorInc (mcCons s0 y) 0) + incTruncSum B y N := by
            unfold incTruncSum
            rw [Finset.sum_range_succ', add_comm]
            congr 1
          rw [hsum_shift, hinc0]
          rw [mul_add, Real.exp_add]
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [lintegral_congr_ae hpt]
        have hmeasN : Measurable fun y : ℕ → UrnState × ℕ =>
            ENNReal.ofReal (Real.exp (θ * incTruncSum B y N)) :=
          measurable_exp_incTruncSum B N θ
        rw [lintegral_const_mul _ hmeasN]
        rw [← urnTrajectoryFrom_eq_trajFrom' hρ ν s1, ih s1]
      simp_rw [hinner]
      have hfactor :
          (∑' s1 : UrnState × ℕ,
            step s0 s1 *
              (ENNReal.ofReal (Real.exp (θ * truncInc B (s1.1.colors - s0.1.colors))) *
                (ENNReal.ofReal (pmfTruncMGF ν B θ)) ^ N))
            = (∑' s1 : UrnState × ℕ,
                step s0 s1 *
                  ENNReal.ofReal (Real.exp (θ * truncInc B (s1.1.colors - s0.1.colors)))) *
              (ENNReal.ofReal (pmfTruncMGF ν B θ)) ^ N := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun s1 => ?_
        ring
      rw [hfactor]
      have hstep_sum := tsum_urnStepPMF_exp_inc ρ hρ ν B θ s0
      rw [hstep_sum, pow_succ']


private noncomputable def pmfTruncMean (ν : PMF ℕ) (B : ℕ) : ℝ :=
  ∑' j : ℕ, (ν j).toReal * truncInc B j

private lemma summable_pmfTruncMean (ν : PMF ℕ) (B : ℕ) :
    Summable fun j : ℕ => (ν j).toReal * truncInc B j := by
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg ENNReal.toReal_nonneg (truncInc_nonneg B j)) ?_
    ((summable_pmf_toReal ν).mul_right (B : ℝ))
  intro j
  exact mul_le_mul_of_nonneg_left (truncInc_le_B B j) ENNReal.toReal_nonneg

private lemma pmfTruncMean_nonneg (ν : PMF ℕ) (B : ℕ) :
    0 ≤ pmfTruncMean ν B := by
  unfold pmfTruncMean
  exact tsum_nonneg fun j => mul_nonneg ENNReal.toReal_nonneg (truncInc_nonneg B j)

private lemma pmfTruncMGF_exp_le {ν : PMF ℕ} {B : ℕ} (s : ℝ) :
    pmfTruncMGF ν B s ≤
      Real.exp (s * pmfTruncMean ν B + s ^ 2 * (B : ℝ) ^ 2 / 8) := by
  classical
  let μ := ν.toMeasure
  let g : ℕ → ℝ := fun j => truncInc B j
  let E : ℝ := pmfTruncMean ν B
  have hEeq : (∫ j, g j ∂μ) = E := by
    have hint_g : Integrable g μ := by
      refine Integrable.of_bound ?_ (B : ℝ) ?_
      · exact Measurable.of_discrete.aestronglyMeasurable
      · filter_upwards with j
        have hg0 : 0 ≤ g j := truncInc_nonneg B j
        have hgB : g j ≤ (B : ℝ) := truncInc_le_B B j
        rw [Real.norm_eq_abs, abs_of_nonneg hg0]
        exact hgB
    rw [PMF.integral_eq_tsum ν g hint_g]
    simp only [smul_eq_mul]
    rfl
  have hmeasg : AEMeasurable g μ :=
    (Measurable.of_discrete (f := g)).aemeasurable
  have hbg : ∀ᵐ j ∂μ, g j ∈ Set.Icc (0 : ℝ) (B : ℝ) := by
    filter_upwards with j
    exact ⟨truncInc_nonneg B j, truncInc_le_B B j⟩
  have hSub0 := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hmeasg hbg
  have hSub : ProbabilityTheory.HasSubgaussianMGF (fun j => g j - E)
      ((‖(B : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    simpa [hEeq] using hSub0
  have hmgf_bound := hSub.mgf_le s
  have hint_exp : Integrable (fun j => Real.exp (s * g j)) μ := by
    refine Integrable.of_bound ?_ (Real.exp (|s| * (B : ℝ))) ?_
    · exact (Real.measurable_exp.comp (measurable_const.mul
        (Measurable.of_discrete (f := g)))).aestronglyMeasurable
    · filter_upwards with j
      have hg0 : 0 ≤ g j := truncInc_nonneg B j
      have hgB : g j ≤ (B : ℝ) := truncInc_le_B B j
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hB0 : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
      by_cases hs : 0 ≤ s
      · have h1 : s * g j ≤ |s| * g j := mul_le_mul_of_nonneg_right (le_abs_self s) hg0
        have h2 : |s| * g j ≤ |s| * (B : ℝ) := mul_le_mul_of_nonneg_left hgB (abs_nonneg s)
        linarith
      · have hsneg : s ≤ 0 := le_of_not_ge hs
        have h1 : s * g j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hsneg hg0
        have h2 : 0 ≤ |s| * (B : ℝ) := mul_nonneg (abs_nonneg s) hB0
        linarith
  have hcenter : ProbabilityTheory.mgf (fun j => g j - E) μ s =
      Real.exp (-(s * E)) * pmfTruncMGF ν B s := by
    unfold ProbabilityTheory.mgf
    calc
      (∫ j, Real.exp (s * (g j - E)) ∂μ)
          = ∫ j, Real.exp (-(s * E)) * Real.exp (s * g j) ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun j => ?_)
            dsimp only
            rw [← Real.exp_add]
            congr 1
            ring
      _ = Real.exp (-(s * E)) * ∫ j, Real.exp (s * g j) ∂μ :=
            integral_const_mul _ _
      _ = Real.exp (-(s * E)) * pmfTruncMGF ν B s := by
            congr 1
            rw [PMF.integral_eq_tsum ν (fun j => Real.exp (s * g j)) hint_exp]
            unfold pmfTruncMGF
            refine tsum_congr fun j => ?_
            simp only [smul_eq_mul]
            rfl
  have hSub' : ProbabilityTheory.mgf (fun j => g j - E) μ s ≤
      Real.exp ((B : ℝ) ^ 2 * s ^ 2 / 8) := by
    have hnorm : ‖(B : ℝ) - 0‖₊ = (B : NNReal) := by
      rw [sub_zero]
      exact Real.nnNorm_natCast B
    have h := hmgf_bound
    rw [hnorm] at h
    refine h.trans_eq ?_
    congr 1
    norm_num
    ring
  have hMGF_eq : pmfTruncMGF ν B s =
      Real.exp (s * E) * ProbabilityTheory.mgf (fun j => g j - E) μ s := by
    calc
      pmfTruncMGF ν B s
          = Real.exp (s * E) * (Real.exp (-(s * E)) * pmfTruncMGF ν B s) := by
              rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (s * E) * ProbabilityTheory.mgf (fun j => g j - E) μ s := by
              rw [hcenter]
  rw [hMGF_eq]
  calc
    Real.exp (s * E) * ProbabilityTheory.mgf (fun j => g j - E) μ s
        ≤ Real.exp (s * E) * Real.exp ((B : ℝ) ^ 2 * s ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hSub' (Real.exp_pos _).le
    _ = Real.exp (s * E + s ^ 2 * (B : ℝ) ^ 2 / 8) := by
          rw [← Real.exp_add]
          congr 1
          ring


private lemma measurable_real_exp_incTruncSum (B N : ℕ) (θ : ℝ) :
    Measurable fun x : ℕ → UrnState × ℕ =>
      Real.exp (θ * incTruncSum B x N) :=
  Real.measurable_exp.comp (measurable_const.mul (measurable_incTruncSum B N))

private lemma mgf_neg_incTruncSum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (B N : ℕ) (lam : ℝ) :
    ProbabilityTheory.mgf (fun x => -incTruncSum B x N)
        (urnTrajectory ρ hρ ν) lam =
      (pmfTruncMGF ν B (-lam)) ^ N := by
  let μ := urnTrajectory ρ hρ ν
  let X : (ℕ → UrnState × ℕ) → ℝ := fun x => -incTruncSum B x N
  unfold ProbabilityTheory.mgf
  have hcongr : (fun x : ℕ → UrnState × ℕ => Real.exp (lam * X x)) =
      fun x => Real.exp ((-lam) * incTruncSum B x N) := by
    funext x
    congr 1
    dsimp [X]
    ring
  rw [hcongr]
  have hmeas : AEStronglyMeasurable
      (fun x : ℕ → UrnState × ℕ => Real.exp ((-lam) * incTruncSum B x N)) μ :=
    (measurable_real_exp_incTruncSum B N (-lam)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => (Real.exp_pos _).le) hmeas]
  change (∫⁻ x, ENNReal.ofReal (Real.exp ((-lam) * incTruncSum B x N))
      ∂(urnTrajectoryFrom ρ hρ ν (initialUrn, 0))).toReal = _
  have hlint := lintegral_exp_incTruncSum ρ hρ ν B N (-lam) (initialUrn, 0)
  rw [hlint, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (pmfTruncMGF_nonneg ν B (-lam))]

private lemma incTruncSum_lower_tail_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (B N : ℕ) {a lam : ℝ} (hlam : 0 ≤ lam) :
    (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
        incTruncSum B x N ≤ a * (N : ℝ)}
      ≤ Real.exp (lam * a * (N : ℝ)) *
          (pmfTruncMGF ν B (-lam)) ^ N := by
  let μ := urnTrajectory ρ hρ ν
  let X : (ℕ → UrnState × ℕ) → ℝ := fun x => -incTruncSum B x N
  have hint : Integrable (fun x => Real.exp (lam * X x)) μ := by
    refine Integrable.of_bound ?_ (1 : ℝ) ?_
    · exact (measurable_real_exp_incTruncSum B N (-lam)).aestronglyMeasurable.congr
        (ae_of_all _ fun x => by
          dsimp [X]
          rw [neg_mul, mul_neg])
    · filter_upwards with x
      have hsum0 : 0 ≤ incTruncSum B x N := incTruncSum_nonneg B N x
      have hprod0 : 0 ≤ lam * incTruncSum B x N := mul_nonneg hlam hsum0
      have hle : Real.exp (lam * X x) ≤ 1 := by
        dsimp [X]
        rw [show lam * (-incTruncSum B x N) = -(lam * incTruncSum B x N) by ring,
          Real.exp_neg]
        exact inv_le_one_of_one_le₀ (Real.one_le_exp hprod0)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hle
  have hcheb := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μ) (X := X)
    (-(a * (N : ℝ))) hlam hint
  have hset : {x : ℕ → UrnState × ℕ | incTruncSum B x N ≤ a * (N : ℝ)} =
      {x : ℕ → UrnState × ℕ | -(a * (N : ℝ)) ≤ X x} := by
    ext x
    dsimp [X]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine hcheb.trans_eq ?_
  rw [mgf_neg_incTruncSum ρ hρ ν B N lam]
  ring_nf


private lemma incTruncSum_lower_tail_exp (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {B : ℕ} (hB : 0 < B) {a : ℝ} (ha : a < pmfTruncMean ν B) (N : ℕ) :
    (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
        incTruncSum B x N ≤ a * (N : ℝ)}
      ≤ Real.exp (-(2 * (pmfTruncMean ν B - a) ^ 2 / ((B : ℝ) ^ 2)) * (N : ℝ)) := by
  let Bℝ : ℝ := (B : ℝ)
  let μt : ℝ := pmfTruncMean ν B
  let δ : ℝ := μt - a
  have hBpos : 0 < Bℝ := by
    dsimp [Bℝ]
    exact_mod_cast hB
  have hδpos : 0 < δ := by
    dsimp [δ, μt]
    linarith
  let lam : ℝ := 4 * δ / Bℝ ^ 2
  have hlampos : 0 < lam := by
    dsimp [lam]
    positivity
  have htail := incTruncSum_lower_tail_le ρ hρ ν B N (a := a) (lam := lam) hlampos.le
  have hmgf := pmfTruncMGF_exp_le (ν := ν) (B := B) (-lam)
  have hpow := pow_le_pow_left₀ (pmfTruncMGF_nonneg ν B (-lam)) hmgf N
  have hmul := mul_le_mul_of_nonneg_left hpow
    (Real.exp_pos (lam * a * (N : ℝ))).le
  refine htail.trans (hmul.trans_eq ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  dsimp only [lam, δ, μt, Bℝ] at *
  field_simp [hBpos.ne']
  ring


/-! #### Lemma 1: Hoeffding lower-envelope event for colour increments -/

private noncomputable def geoCheck (q : ℝ) (N0 : ℕ) : ℕ → ℕ
  | 0 => N0
  | j + 1 => Nat.floor (q * (geoCheck q N0 j : ℝ))

private lemma geoCheck_zero (q : ℝ) (N0 : ℕ) : geoCheck q N0 0 = N0 := rfl

private lemma geoCheck_succ_eq (q : ℝ) (N0 j : ℕ) :
    geoCheck q N0 (j + 1) = Nat.floor (q * (geoCheck q N0 j : ℝ)) := rfl

private lemma geoCheck_succ_le (q : ℝ) (N0 j : ℕ) (hq0 : 0 ≤ q) :
    (geoCheck q N0 (j + 1) : ℝ) ≤ q * (geoCheck q N0 j : ℝ) := by
  rw [geoCheck_succ_eq]
  exact Nat.floor_le (mul_nonneg hq0 (Nat.cast_nonneg _))

private lemma geoCheck_ge_N0 (q : ℝ) (N0 j : ℕ) (hq1 : 1 ≤ q) :
    N0 ≤ geoCheck q N0 j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
      have hstep : geoCheck q N0 j ≤ geoCheck q N0 (j + 1) := by
        rw [geoCheck_succ_eq]
        refine Nat.le_floor ?_
        have hcast : (geoCheck q N0 j : ℝ) ≤ q * (geoCheck q N0 j : ℝ) := by
          have hnn : 0 ≤ (geoCheck q N0 j : ℝ) := Nat.cast_nonneg _
          nlinarith
        exact hcast
      exact le_trans ih hstep

private lemma geoCheck_ge_qpow (q q' : ℝ) (hq'0 : 0 < q') (N0 j : ℕ)
    (hq1 : 1 ≤ q) (hq'q : q' < q) (hN0big : 1 ≤ (N0 : ℝ) * (q - q')) :
    (N0 : ℝ) * q' ^ j ≤ (geoCheck q N0 j : ℝ) := by
  induction j with
  | zero =>
      simp [geoCheck]
  | succ j ih =>
      have hNj_ge_N0 : N0 ≤ geoCheck q N0 j := geoCheck_ge_N0 q N0 j hq1
      have hdiff_nonneg : 0 ≤ q - q' := le_of_lt (sub_pos.mpr hq'q)
      have hgap : 1 ≤ (geoCheck q N0 j : ℝ) * (q - q') := by
        have hN0R : (N0 : ℝ) ≤ (geoCheck q N0 j : ℝ) := by exact_mod_cast hNj_ge_N0
        have hN0nonneg : 0 ≤ (N0 : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hfloor_gt : q' * (geoCheck q N0 j : ℝ) <
          (geoCheck q N0 (j + 1) : ℝ) := by
        rw [geoCheck_succ_eq]
        have hsub := Nat.sub_one_lt_floor (q * (geoCheck q N0 j : ℝ))
        have hmult : q * (geoCheck q N0 j : ℝ) - 1 ≥
            q' * (geoCheck q N0 j : ℝ) := by
          nlinarith
        linarith
      have hstep : q' * (geoCheck q N0 j : ℝ) ≤
          (geoCheck q N0 (j + 1) : ℝ) := le_of_lt hfloor_gt
      have hmul : q' * ((N0 : ℝ) * q' ^ j) ≤ q' * (geoCheck q N0 j : ℝ) :=
        mul_le_mul_of_nonneg_left ih hq'0.le
      calc
        (N0 : ℝ) * q' ^ (j + 1) = q' * ((N0 : ℝ) * q' ^ j) := by rw [pow_succ]; ring
        _ ≤ q' * (geoCheck q N0 j : ℝ) := hmul
        _ ≤ (geoCheck q N0 (j + 1) : ℝ) := hstep


private lemma incTruncSum_mono (B : ℕ) (x : ℕ → UrnState × ℕ) {N M : ℕ} (hNM : N ≤ M) :
    incTruncSum B x N ≤ incTruncSum B x M := by
  unfold incTruncSum
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr hNM)
    (fun s _ _ => truncInc_nonneg B (colorInc x s))

private lemma colorC_lower_envelope_tail (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {B : ℕ} (hB : 0 < B) {c₁ q : ℝ} (hc₁ : 0 < c₁) (hq1 : 1 < q)
    (hμq : q * c₁ < pmfTruncMean ν B)
    {N0 R2 : ℕ} (hN0pos : 1 ≤ N0)
    (hN0big : 1 ≤ (N0 : ℝ) * (q - (1 + q) / 2))
    (hN0rate : 1 ≤ (2 * (pmfTruncMean ν B - q * c₁) ^ 2 / ((B : ℝ) ^ 2)) *
      (N0 : ℝ) * ((1 + q) / 2 - 1)) :
    (urnTrajectory ρ hρ ν).real
      {x : ℕ → UrnState × ℕ | ∃ r : ℕ,
        N0 ≤ r ∧ r ≤ R2 ∧ colorC x r < c₁ * (r : ℝ)}
      ≤ 2 * Real.exp (-(2 * (pmfTruncMean ν B - q * c₁) ^ 2 / ((B : ℝ) ^ 2)) *
          (N0 : ℝ)) := by
  classical
  let μ := urnTrajectory ρ hρ ν
  let q' : ℝ := (1 + q) / 2
  have hq'1 : 1 < q' := by dsimp [q']; linarith
  have hq'lt : q' < q := by dsimp [q']; linarith
  have hq'0 : 0 < q' := lt_trans zero_lt_one hq'1
  have hq1' : 1 ≤ q := le_of_lt hq1
  let Nseq : ℕ → ℕ := geoCheck q N0
  let κ : ℝ := 2 * (pmfTruncMean ν B - q * c₁) ^ 2 / ((B : ℝ) ^ 2)
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast hB
  have hκpos : 0 < κ := by
    dsimp [κ]
    have hdiff : 0 < pmfTruncMean ν B - q * c₁ := by linarith
    positivity
  let E : ℕ → Set (ℕ → UrnState × ℕ) := fun j =>
    {x | incTruncSum B x (Nseq j) ≤ (q * c₁) * (Nseq j : ℝ)}
  let GoodPath : (ℕ → UrnState × ℕ) → Prop := fun x =>
    x 0 = (initialUrn, 0) ∧
      ∀ m : ℕ, (x m).1.colors ≤ (x (m + 1)).1.colors ∧
        (x (m + 1)).2 < (x (m + 1)).1.colors
  have hnull : μ {x : ℕ → UrnState × ℕ | ¬ GoodPath x} = 0 := by
    rw [← ae_iff]
    filter_upwards [urnTrajectory_ae_zero ρ hρ ν, urnTrajectory_ae_step ρ hρ ν]
      with x hx0 hxstep
    exact ⟨hx0, hxstep⟩
  let Bad : Set (ℕ → UrnState × ℕ) :=
    {x | ∃ r : ℕ, N0 ≤ r ∧ r ≤ R2 ∧ colorC x r < c₁ * (r : ℝ)}
  have hsub : Bad ⊆ {x | ¬ GoodPath x} ∪ ⋃ j : ℕ, E j := by
    intro x hx
    by_cases hgood : GoodPath x
    · right
      rcases hx with ⟨r, hN0r, hrR2, hCr⟩
      have hstep := hgood.2
      have hx0 : (x 0).1.colors = 1 := by
        rw [hgood.1]
        rfl
      -- find the first geometric checkpoint beyond r
      have hgrowth : Tendsto (fun j : ℕ => (N0 : ℝ) * q' ^ j) atTop atTop := by
        have hpow : Tendsto (fun j : ℕ => q' ^ j) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt hq'1
        have hN0posR : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast hN0pos
        exact hpow.const_mul_atTop hN0posR
      obtain ⟨J, hJ⟩ := eventually_atTop.mp
        (hgrowth.eventually (eventually_ge_atTop (r : ℝ)))
      have hJge : (r : ℝ) ≤ (N0 : ℝ) * q' ^ J := hJ J le_rfl
      have hNJ : (r : ℝ) ≤ (Nseq J : ℝ) :=
        hJge.trans (geoCheck_ge_qpow q q' hq'0 N0 J hq1' hq'lt hN0big)
      -- find minimal j with r < Nseq (j+1)
      have hex_future : ∃ j : ℕ, r < Nseq (j + 1) := by
        have hleNat : r ≤ Nseq J := by exact_mod_cast hNJ
        have hstrict : Nseq J < Nseq (J + 1) := by
          have hqN : q' * (Nseq J : ℝ) < (Nseq (J + 1) : ℝ) := by
            change q' * (geoCheck q N0 J : ℝ) < (geoCheck q N0 (J + 1) : ℝ)
            rw [geoCheck_succ_eq]
            have hgap : 1 ≤ (geoCheck q N0 J : ℝ) * (q - q') := by
              have hN0le : (N0 : ℝ) ≤ (geoCheck q N0 J : ℝ) := by
                exact_mod_cast geoCheck_ge_N0 q N0 J hq1'
              have hdiff : 0 ≤ q - q' := le_of_lt (sub_pos.mpr hq'lt)
              exact le_trans hN0big (mul_le_mul_of_nonneg_right hN0le hdiff)
            have hsub := Nat.sub_one_lt_floor (q * (geoCheck q N0 J : ℝ))
            have hmult : q * (geoCheck q N0 J : ℝ) - 1 ≥
                q' * (geoCheck q N0 J : ℝ) := by
              nlinarith
            linarith
          have hNseqJpos : 0 < (Nseq J : ℝ) := by
            change 0 < (geoCheck q N0 J : ℝ)
            have h0 : 0 < (N0 : ℝ) := by exact_mod_cast hN0pos
            have hle : (N0 : ℝ) ≤ (geoCheck q N0 J : ℝ) := by
              exact_mod_cast geoCheck_ge_N0 q N0 J hq1'
            linarith
          have hq'J_lt : (Nseq J : ℝ) < q' * (Nseq J : ℝ) := by
            have := mul_lt_mul_of_pos_right hq'1 hNseqJpos
            simpa using this
          exact_mod_cast (lt_trans hq'J_lt hqN)
        exact ⟨J, lt_of_le_of_lt hleNat hstrict⟩
      let j := Nat.find hex_future
      have hjprop : r < Nseq (j + 1) := Nat.find_spec hex_future
      have hjmin : ∀ i < j, ¬ r < Nseq (i + 1) := fun i hi => Nat.find_min hex_future hi
      have hNseqj_le : Nseq j ≤ r := by
        by_cases hj0 : j = 0
        · rw [hj0]
          simpa [Nseq, geoCheck_zero] using hN0r
        · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
          have hprev := hjmin (j - 1) (Nat.sub_one_lt hjpos.ne')
          have hprev' : Nseq ((j - 1) + 1) ≤ r := le_of_not_gt hprev
          have heq : (j - 1) + 1 = j := Nat.sub_add_cancel (Nat.succ_le_of_lt hjpos)
          simpa [heq] using hprev'
      have hNstep_le : (Nseq (j + 1) : ℝ) ≤ q * (Nseq j : ℝ) := by
        have hq0 : 0 ≤ q := le_trans zero_le_one hq1'
        simpa [Nseq] using geoCheck_succ_le q N0 j hq0
      have hc1r_lt : c₁ * (r : ℝ) < c₁ * (Nseq (j + 1) : ℝ) := by
        refine mul_lt_mul_of_pos_left ?_ hc₁
        exact_mod_cast hjprop
      have hto_threshold :
          c₁ * (Nseq (j + 1) : ℝ) ≤ (q * c₁) * (Nseq j : ℝ) := by
        calc
          c₁ * (Nseq (j + 1) : ℝ) ≤ c₁ * (q * (Nseq j : ℝ)) :=
            mul_le_mul_of_nonneg_left hNstep_le hc₁.le
          _ = (q * c₁) * (Nseq j : ℝ) := by ring
      have htr_le_N : incTruncSum B x (Nseq j) ≤ incTruncSum B x r :=
        incTruncSum_mono B x hNseqj_le
      have htr_le_C : incTruncSum B x r ≤ (colorC x r : ℝ) :=
        incTruncSum_le_colorC (B := B) (N := r) (x := x) (fun m => (hstep m).1) hx0
      have hE : x ∈ E j := by
        dsimp [E]
        calc
          incTruncSum B x (Nseq j) ≤ incTruncSum B x r := htr_le_N
          _ ≤ (colorC x r : ℝ) := htr_le_C
          _ ≤ c₁ * (r : ℝ) := le_of_lt hCr
          _ ≤ c₁ * (Nseq (j + 1) : ℝ) := le_of_lt hc1r_lt
          _ ≤ (q * c₁) * (Nseq j : ℝ) := hto_threshold
      exact Set.mem_iUnion.mpr ⟨j, hE⟩
    · exact Or.inl hgood
  -- pointwise tail bound at each checkpoint
  have htailE : ∀ j : ℕ,
      μ (E j) ≤ ENNReal.ofReal (Real.exp (-(κ * (Nseq j : ℝ)))) := by
    intro j
    have htail := incTruncSum_lower_tail_exp ρ hρ ν hB (a := q * c₁) hμq (Nseq j)
    have hreal : μ.real (E j) ≤ Real.exp (-(κ * (Nseq j : ℝ))) := by
      simpa [E, κ] using htail
    have hfin : μ (E j) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hreal
  -- checkpoint lower growth and geometric summation
  let r0 : ℝ := Real.exp (-(κ * (N0 : ℝ) * (q' - 1)))
  have hr0pos : 0 < r0 := Real.exp_pos _
  have hr0_nonneg : 0 ≤ r0 := hr0pos.le
  have hN0posR : 0 < (N0 : ℝ) := by exact_mod_cast hN0pos
  have hq'minus : 0 < q' - 1 := by linarith
  have hexp_pos : 0 < κ * (N0 : ℝ) * (q' - 1) :=
    mul_pos (mul_pos hκpos hN0posR) hq'minus
  have hr0_lt_one : r0 < 1 := by
    dsimp [r0]
    rw [Real.exp_lt_one_iff]
    linarith
  have hr0_le_half : r0 ≤ 1 / 2 := by
    have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : r0 ≤ Real.exp (-1) := by
      dsimp [r0]
      refine Real.exp_le_exp.mpr ?_
      have hκ' : κ = 2 * (pmfTruncMean ν B - q * c₁) ^ 2 / ((B : ℝ) ^ 2) := rfl
      rw [hκ']
      dsimp only [q']
      linarith [hN0rate]
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) hexp1
      norm_num at hinv
      simpa using hinv
    linarith
  have hgeom_eq : (∑' j : ℕ, r0 ^ j) = (1 - r0)⁻¹ :=
    tsum_geometric_of_lt_one hr0_nonneg hr0_lt_one
  have hgeom_le : (∑' j : ℕ, r0 ^ j) ≤ 2 := by
    rw [hgeom_eq]
    have hden : (1 / 2 : ℝ) ≤ 1 - r0 := by linarith
    have hinv : (1 - r0)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hden
    norm_num at hinv ⊢
    exact hinv
  have hsumm_geom : Summable fun j : ℕ => Real.exp (-(κ * (N0 : ℝ))) * r0 ^ j :=
    (summable_geometric_of_lt_one hr0_nonneg hr0_lt_one).mul_left _
  have hgeom_nonneg : ∀ j : ℕ, 0 ≤ Real.exp (-(κ * (N0 : ℝ))) * r0 ^ j := fun j =>
    mul_nonneg (Real.exp_pos _).le (pow_nonneg hr0_nonneg j)
  have hpow_linear : ∀ j : ℕ, (1 : ℝ) + (j : ℝ) * (q' - 1) ≤ q' ^ j := by
    intro j
    have h := one_add_mul_le_pow (R := ℝ) (a := q' - 1) (by linarith : (-2 : ℝ) ≤ q' - 1) j
    have hbase : 1 + (q' - 1) = q' := by ring
    rw [hbase] at h
    exact h
  have hterm_le : ∀ j : ℕ,
      Real.exp (-(κ * (Nseq j : ℝ))) ≤
        Real.exp (-(κ * (N0 : ℝ))) * r0 ^ j := by
    intro j
    have hqpow := geoCheck_ge_qpow q q' hq'0 N0 j hq1' hq'lt hN0big
    have hlin := hpow_linear j
    have hN0nn : 0 ≤ (N0 : ℝ) := hN0posR.le
    have hqminus_nn : 0 ≤ q' - 1 := hq'minus.le
    have hNlower : (N0 : ℝ) * (1 + (j : ℝ) * (q' - 1)) ≤ (Nseq j : ℝ) := by
      calc
        (N0 : ℝ) * (1 + (j : ℝ) * (q' - 1)) ≤ (N0 : ℝ) * q' ^ j :=
          mul_le_mul_of_nonneg_left hlin hN0nn
        _ ≤ (Nseq j : ℝ) := hqpow
    have hexp_le : -(κ * (Nseq j : ℝ)) ≤
        -(κ * (N0 : ℝ)) * (1 + (j : ℝ) * (q' - 1)) := by
      have : κ * ((N0 : ℝ) * (1 + (j : ℝ) * (q' - 1))) ≤ κ * (Nseq j : ℝ) :=
        mul_le_mul_of_nonneg_left hNlower hκpos.le
      nlinarith
    have hprod_pos : 0 < Real.exp (-(κ * (N0 : ℝ))) * r0 ^ j :=
      mul_pos (Real.exp_pos _) (pow_pos hr0pos j)
    rw [← Real.exp_log hprod_pos]
    refine Real.exp_le_exp.mpr ?_
    calc
      -(κ * (Nseq j : ℝ))
          ≤ -(κ * (N0 : ℝ)) * (1 + (j : ℝ) * (q' - 1)) := hexp_le
      _ = -(κ * (N0 : ℝ)) - (κ * (N0 : ℝ) * (q' - 1)) * j := by ring
      _ = -(κ * (N0 : ℝ)) + Real.log r0 * (j : ℝ) := by
            dsimp only [r0]
            rw [Real.log_exp]
            ring
      _ = -(κ * (N0 : ℝ)) + Real.log (r0 ^ j) := by
            rw [Real.log_pow]
            ring
      _ = Real.log (Real.exp (-(κ * (N0 : ℝ))) * r0 ^ j) := by
            rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero j (ne_of_gt hr0pos))]
            rw [Real.log_exp]
  have hgeom_bound :
      (∑' j : ℕ, ENNReal.ofReal (Real.exp (-(κ * (Nseq j : ℝ)))))
        ≤ ENNReal.ofReal (2 * Real.exp (-(κ * (N0 : ℝ)))) := by
    calc
      (∑' j : ℕ, ENNReal.ofReal (Real.exp (-(κ * (Nseq j : ℝ)))))
          ≤ ∑' j : ℕ, ENNReal.ofReal
              (Real.exp (-(κ * (N0 : ℝ))) * r0 ^ j) := by
            refine tsum_le_tsum fun j => ?_
            exact ENNReal.ofReal_le_ofReal (hterm_le j)
      _ = ENNReal.ofReal (∑' j : ℕ,
            Real.exp (-(κ * (N0 : ℝ))) * r0 ^ j) :=
            (ENNReal.ofReal_tsum_of_nonneg hgeom_nonneg hsumm_geom).symm
      _ = ENNReal.ofReal (Real.exp (-(κ * (N0 : ℝ))) * ∑' j : ℕ, r0 ^ j) := by
            rw [tsum_mul_left]
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(κ * (N0 : ℝ)))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := mul_le_mul_of_nonneg_left hgeom_le (Real.exp_pos (-(κ * (N0 : ℝ)))).le
            linarith
  have hμBad : μ Bad ≤ ENNReal.ofReal (2 * Real.exp (-(κ * (N0 : ℝ)))) := by
    calc
      μ Bad ≤ μ ({x | ¬ GoodPath x} ∪ ⋃ j : ℕ, E j) := measure_mono hsub
      _ ≤ μ {x | ¬ GoodPath x} + μ (⋃ j : ℕ, E j) := measure_union_le _ _
      _ ≤ 0 + ∑' j : ℕ, μ (E j) := by
            refine add_le_add ?_ (measure_iUnion_le E)
            rw [hnull]
      _ = ∑' j : ℕ, μ (E j) := zero_add _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(κ * (Nseq j : ℝ)))) := by
            refine tsum_le_tsum fun j => htailE j
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(κ * (N0 : ℝ)))) := hgeom_bound
  rw [measureReal_def]
  calc
    (μ Bad).toReal ≤ (ENNReal.ofReal (2 * Real.exp (-(κ * (N0 : ℝ))))).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hμBad
    _ = 2 * Real.exp (-(κ * (N0 : ℝ))) :=
      ENNReal.toReal_ofReal (by positivity)
    _ = 2 * Real.exp (-(2 * (pmfTruncMean ν B - q * c₁) ^ 2 / ((B : ℝ) ^ 2)) *
          (N0 : ℝ)) := by
      simp only [κ]
      congr 1
      ring_nf


/-! #### Lemma 4 ingredients: conditional nonroot branching survival -/

private lemma measurable_nonrootShift_map (c : ℕ) :
    Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      nonrootShift c V :=
  Measurable.of_eval fun w => measurable_pi_apply (⟨c :: w, by simp⟩ : {w : List ℕ // w ≠ []})

private lemma shiftUrnArray_joinRoot (x : ℕ → UrnState × ℕ)
    (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) (c : ℕ) :
    shiftUrnArray [c] (joinRoot x V) = nonrootShift c V := by
  funext w n
  simp [shiftUrnArray, joinRoot, nonrootShift]

private lemma nonrootShift_urnArray_law (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (c : ℕ) :
    (Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν).map
      (fun V => fun w : List ℕ => V ⟨c :: w, by simp⟩) =
      urnArrayMeasure ρ hρ ν := by
  let f : List ℕ → {w : List ℕ // w ≠ []} := fun w => ⟨c :: w, by simp⟩
  have hf : Function.Injective f := by
    intro w₁ w₂ h
    have hv : c :: w₁ = c :: w₂ := congrArg Subtype.val h
    exact (List.cons.inj hv).2
  simpa [f, urnArrayMeasure] using
    (infinitePi_map_comp_injective (μ := urnTrajectory ρ hρ ν) (f := f) hf)

private lemma nonrootShift_simBP_law (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (c k : ℕ) :
    (Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν).map
      (fun V => simBP (nonrootShift c V) k) =
      bpTrajectory ρ hρ ν k := by
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  have hcomp : (fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      simBP (nonrootShift c V) k) =
      (fun U : List ℕ → ℕ → UrnState × ℕ => simBP U k) ∘
        (fun V => nonrootShift c V) := rfl
  rw [hcomp, ← Measure.map_map (measurable_simBP k) (measurable_nonrootShift_map c)]
  have hlaw : μnr.map (fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      nonrootShift c V) = urnArrayMeasure ρ hρ ν := by
    change μnr.map (fun V => fun w : List ℕ => V ⟨c :: w, by simp⟩) = _
    exact nonrootShift_urnArray_law ρ hρ ν c
  rw [hlaw, simBP_law]

private lemma nonrootShift_simBP_nonempty_measure (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (c k d : ℕ) :
    (Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν)
        {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
          simBP (nonrootShift c V) k d ≠ []} =
      ENNReal.ofReal (survReal ρ hρ ν d k) := by
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  let μbp := bpTrajectory ρ hρ ν k
  have hmeasSet : MeasurableSet {Z : ℕ → List ℕ | Z d ≠ []} := by
    have hset : {Z : ℕ → List ℕ | Z d ≠ []} =
        {Z : ℕ → List ℕ | (Z d).length ≠ 0} := by
      ext Z
      simp [List.length_eq_zero_iff]
    rw [hset]
    exact measurableSet_bpLength_ne_zero d
  have hmeas : Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      simBP (nonrootShift c V) k :=
    (measurable_simBP k).comp (measurable_nonrootShift_map c)
  have hevent : {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
      simBP (nonrootShift c V) k d ≠ []} =
      (fun V => simBP (nonrootShift c V) k) ⁻¹' {Z : ℕ → List ℕ | Z d ≠ []} := rfl
  rw [hevent, ← Measure.map_apply hmeas hmeasSet, nonrootShift_simBP_law ρ hρ ν c k]
  have hreal : μbp.real {Z : ℕ → List ℕ | Z d ≠ []} = survReal ρ hρ ν d k :=
    (survReal_eq_measureReal hρ ν d k).symm
  have hE : survFullE ρ hρ ν d [k] = μbp {Z : ℕ → List ℕ | Z d ≠ []} := by
    unfold survFullE μbp bpTrajectory
    have hset : {Z : ℕ → List ℕ | Z d ≠ []} =
        {Z : ℕ → List ℕ | (Z d).length ≠ 0} := by
      ext Z
      simp [List.length_eq_zero_iff]
    rw [hset, measure_set_length_ne_zero_eq_lint]
  have hfin : μbp {Z : ℕ → List ℕ | Z d ≠ []} ≠ ⊤ := by
    rw [← hE]
    exact survFullE_ne_top ρ hρ ν d [k]
  rw [← ENNReal.ofReal_toReal hfin]
  exact congrArg ENNReal.ofReal hreal

private lemma exists_mem_of_flatMap_ne_nil {α β : Type*} {L : List α}
    {f : α → List β} (h : L.flatMap f ≠ []) :
    ∃ a ∈ L, f a ≠ [] := by
  induction L with
  | nil => simp at h
  | cons a rest ih =>
      by_cases ha : f a = []
      · simp only [List.flatMap_cons, ha, List.nil_append] at h
        obtain ⟨b, hb, hne⟩ := ih h
        exact ⟨b, List.mem_cons_of_mem _ hb, hne⟩
      · exact ⟨a, List.mem_cons_self, ha⟩

private lemma fin_sum_eq_list_sum_range (N : ℕ) (f : ℕ → ℝ) :
    (∑ m : Fin N, f m.val) = ((List.range N).map f).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      simp [List.range_succ]

private lemma nonroot_joinRoot_simBP_succ_tail_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hsurv : ∀ (D k : ℕ), 2 ≤ D →
      survReal ρ hρ ν D k ≤ C * t ^ k * Real.log (D : ℝ) / (D : ℝ))
    (x : ℕ → UrnState × ℕ) (k d : ℕ) (hd : 2 ≤ d) :
    (Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν)
        {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
          simBP (joinRoot x V) k (d + 1) ≠ []} ≤
      ENNReal.ofReal (C * Real.log (d : ℝ) / (d : ℝ) *
        ((offspringList x k).map fun y => t ^ y).sum) := by
  classical
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  let N := urnColorsAtZeroTime x k
  let y : ℕ → ℕ := fun m => urnDrawCountAtZeroTime x k (m + 1)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog_nonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hterm_nonneg : ∀ m : Fin N, 0 ≤ C * t ^ y m.val * Real.log (d : ℝ) / (d : ℝ) := by
    intro m
    have htpow : 0 ≤ t ^ y m.val := pow_nonneg ht _
    have hcd : 0 ≤ C * Real.log (d : ℝ) / (d : ℝ) := div_nonneg (mul_nonneg hC hlog_nonneg) hdpos.le
    calc 0 ≤ (C * Real.log (d : ℝ) / (d : ℝ)) * t ^ y m.val := mul_nonneg hcd htpow
      _ = C * t ^ y m.val * Real.log (d : ℝ) / (d : ℝ) := by ring
  have hsub : {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
      simBP (joinRoot x V) k (d + 1) ≠ []} ⊆
      ⋃ m : Fin N, {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
        simBP (nonrootShift (m.val + 1) V) (y m.val) d ≠ []} := by
    intro V hV
    have hflat : (List.range N).flatMap (fun m =>
        simBP (shiftUrnArray [m + 1] (joinRoot x V)) (y m) d) ≠ [] := by
      have hdecomp := simBP_succ_eq_flatMap_root (joinRoot x V) k d
      have hV' : simBP (joinRoot x V) k (d + 1) ≠ [] := by
        simpa using hV
      rw [hdecomp] at hV'
      simpa [N, y, joinRoot] using hV'
    obtain ⟨m, hm, hne⟩ := exists_mem_of_flatMap_ne_nil hflat
    have hmN : m < N := List.mem_range.mp hm
    refine Set.mem_iUnion.mpr ⟨⟨m, hmN⟩, ?_⟩
    have hshift : shiftUrnArray [m + 1] (joinRoot x V) = nonrootShift (m + 1) V :=
      shiftUrnArray_joinRoot x V (m + 1)
    simpa [hshift] using hne
  have hNnonempty : ∀ m : Fin N, 0 ≤ Real.log (d : ℝ) / (d : ℝ) * t ^ y m.val := by
    intro m
    exact mul_nonneg (div_nonneg hlog_nonneg hdpos.le) (pow_nonneg ht _)
  calc μnr {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
        simBP (joinRoot x V) k (d + 1) ≠ []}
      ≤ μnr (⋃ m : Fin N, {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
          simBP (nonrootShift (m.val + 1) V) (y m.val) d ≠ []}) := measure_mono hsub
    _ ≤ ∑' m : Fin N, μnr {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
          simBP (nonrootShift (m.val + 1) V) (y m.val) d ≠ []} := measure_iUnion_le _
    _ = ∑ m : Fin N, ENNReal.ofReal (survReal ρ hρ ν d (y m.val)) := by
        rw [tsum_fintype]
        refine Finset.sum_congr rfl fun m _ => ?_
        exact nonrootShift_simBP_nonempty_measure ρ hρ ν (m.val + 1) (y m.val) d
    _ ≤ ∑ m : Fin N, ENNReal.ofReal (C * t ^ y m.val * Real.log (d : ℝ) / (d : ℝ)) := by
        refine Finset.sum_le_sum fun m _ => ENNReal.ofReal_le_ofReal (hsurv d (y m.val) hd)
    _ = ENNReal.ofReal (∑ m : Fin N, C * t ^ y m.val * Real.log (d : ℝ) / (d : ℝ)) :=
        (ENNReal.ofReal_sum_of_nonneg (fun m _ => hterm_nonneg m)).symm
    _ = ENNReal.ofReal (C * Real.log (d : ℝ) / (d : ℝ) *
          ∑ m : Fin N, t ^ y m.val) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
    _ = ENNReal.ofReal (C * Real.log (d : ℝ) / (d : ℝ) *
          ((offspringList x k).map fun y => t ^ y).sum) := by
        congr 2
        have hlist : (offspringList x k).map (fun y : ℕ => t ^ y) =
            (List.range N).map (fun m => t ^ y m) := by
          simp [offspringList, N, y, List.map_map, Function.comp_def]
        rw [hlist, ← fin_sum_eq_list_sum_range N (fun m => t ^ y m)]


/-! #### Lemma 3 ingredients: seen colours and new-colour lower probability -/

private noncomputable def prefixSeenNonzero (r : ℕ)
    (p : Π _ : Finset.Iic r, UrnState × ℕ) : Finset ℕ :=
  ((Finset.Icc 1 r).image fun m =>
    if h : m ≤ r then (p ⟨m, Finset.mem_Iic.mpr h⟩).2 else 0).filter fun i => i ≠ 0

private lemma prefixSeenNonzero_restrictLe (x : ℕ → UrnState × ℕ) (r : ℕ) :
    prefixSeenNonzero r (Preorder.frestrictLe r x) = urnSeenNonzero x r := by
  classical
  unfold prefixSeenNonzero urnSeenNonzero
  ext i
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, Preorder.frestrictLe_apply]
  constructor
  · rintro ⟨⟨m, ⟨hm1, hmr⟩, hmeq⟩, hne⟩
    have hle : m ≤ r := hmr
    simp only [hle, dite_true] at hmeq
    exact ⟨⟨m, ⟨hm1, hmr⟩, hmeq⟩, hne⟩
  · rintro ⟨⟨m, ⟨hm1, hmr⟩, hmeq⟩, hne⟩
    refine ⟨⟨m, ⟨hm1, hmr⟩, ?_⟩, hne⟩
    simp [hmr, hmeq]

private lemma urnSeenNonzero_succ_def (x : ℕ → UrnState × ℕ) (r : ℕ) :
    urnSeenNonzero x (r + 1) =
      if (x (r + 1)).2 = 0 then urnSeenNonzero x r
      else insert (x (r + 1)).2 (urnSeenNonzero x r) := by
  classical
  unfold urnSeenNonzero
  have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    constructor
    · intro ⟨h1, h2⟩
      by_cases h : m = r + 1
      · exact Or.inl h
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (rfl | ⟨h1, h2⟩) <;> omega
  rw [hIcc, Finset.image_insert, Finset.filter_insert]
  by_cases hd : (x (r + 1)).2 = 0
  · have hnot : ¬ (x (r + 1)).2 ≠ 0 := by omega
    rw [ite_eq_right hnot, ite_eq_left hd]
  · rw [ite_eq_left hd, ite_eq_right hd]

private lemma urnSeenNonzero_succ_card (x : ℕ → UrnState × ℕ) (r : ℕ) :
    (urnSeenNonzero x (r + 1)).card =
      (urnSeenNonzero x r).card +
        if (x (r + 1)).2 ≠ 0 ∧ (x (r + 1)).2 ∉ urnSeenNonzero x r then 1 else 0 := by
  classical
  rw [urnSeenNonzero_succ_def]
  by_cases hd0 : (x (r + 1)).2 = 0
  · simp [hd0]
  · rw [ite_eq_right hd0]
    by_cases hmem : (x (r + 1)).2 ∈ urnSeenNonzero x r
    · rw [Finset.insert_eq_of_mem hmem]
      have hcond : ¬ ((x (r + 1)).2 ≠ 0 ∧ (x (r + 1)).2 ∉ urnSeenNonzero x r) := by
        intro h; exact h.2 hmem
      simp [hcond]
    · rw [Finset.card_insert_of_notMem hmem]
      have hcond : (x (r + 1)).2 ≠ 0 ∧ (x (r + 1)).2 ∉ urnSeenNonzero x r := ⟨hd0, hmem⟩
      simp [hcond]


private lemma sum_urnDraw_new_ge (ρ : ℝ) (hρ : 0 < ρ) (u : UrnState) (j : ℕ)
    (S : Finset ℕ) {M : ℕ}
    (h2M : 2 * M ≤ (addColors j u).colors - 1)
    (hzM : S.card < M)
    (hρC : ρ ≤ (((addColors j u).colors - 1 : ℕ) : ℝ)) :
    ENNReal.ofReal (1 / 4 : ℝ) ≤
      ∑ c : Fin (addColors j u).colors,
        urnDraw ρ hρ (addColors j u) c *
          (if c.val ≠ 0 ∧ c.val ∉ S then (1 : ℝ≥0∞) else 0) := by
  classical
  let N := (addColors j u).colors
  let Cj := N - 1
  let P : Fin N → Prop := fun c => c.val ≠ 0 ∧ c.val ∉ S
  have hN1 : 1 ≤ N := (addColors j u).one_le
  let zfin : Fin N := ⟨0, by omega⟩
  let A : Finset (Fin N) := Finset.univ.filter fun c : Fin N => c.val ≠ 0
  let B : Finset (Fin N) := A.filter fun c : Fin N => c.val ∈ S
  let newC : Finset (Fin N) := Finset.univ.filter P
  have hAeq : A = Finset.univ.erase zfin := by
    ext c
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · intro hc
      refine ⟨?_, trivial⟩
      intro hcz
      apply hc
      rw [hcz]
    · intro hc hval
      exact hc.1 (Fin.ext (by simpa [zfin] using hval))
  have hAcard : A.card = Cj := by
    rw [hAeq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hBcard : B.card ≤ S.card := by
    have hinj : Function.Injective (fun c : Fin N => c.val) := Fin.val_injective
    rw [← Finset.card_image_of_injective B hinj]
    refine Finset.card_le_card ?_
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
    exact (Finset.mem_filter.mp hc).2
  have hnewC_eq : newC = A \ B := by
    ext c
    simp only [newC, B, A, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hnewCard' : Cj - S.card ≤ newC.card := by
    rw [hnewC_eq]
    have hcard : (A \ B).card + B.card = A.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hle : B.card ≤ S.card := hBcard
    omega
  have hMpos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hzM
  have hCjpos : 0 < Cj := by omega
  have hnewhalf : (Cj : ℝ) / 2 ≤ (newC.card : ℝ) := by
    have hleNat : S.card ≤ Cj - S.card := by
      have : 2 * S.card < 2 * M := Nat.mul_lt_mul_of_pos_left hzM (by norm_num)
      omega
    have h2 : Cj ≤ 2 * newC.card := by omega
    have h2R : (Cj : ℝ) ≤ 2 * (newC.card : ℝ) := by exact_mod_cast h2
    linarith
  have hρCj : ρ ≤ (Cj : ℝ) := hρC
  have hden : 0 < ρ + (Cj : ℝ) := by linarith
  have hsum_eq :
      (∑ c : Fin N, urnDraw ρ hρ (addColors j u) c *
          (if P c then (1 : ℝ≥0∞) else 0))
        = ENNReal.ofReal ((newC.card : ℝ) / (ρ + (Cj : ℝ))) := by
    have hsum_filter :
        (∑ c : Fin N, urnDraw ρ hρ (addColors j u) c *
            (if P c then (1 : ℝ≥0∞) else 0))
          = ∑ c ∈ newC, urnDraw ρ hρ (addColors j u) c := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : P c
      · rw [ite_eq_left hc, mul_one, ite_eq_left hc]
      · rw [ite_eq_right hc, mul_zero, ite_eq_right hc]
    rw [hsum_filter]
    have hterm : ∀ c ∈ newC, urnDraw ρ hρ (addColors j u) c =
        ENNReal.ofReal (1 / (ρ + (Cj : ℝ))) := by
      intro c hc
      have hcP : P c := by simpa [newC] using hc
      have hcne : c.val ≠ 0 := hcP.1
      have hdraw := urnDraw_nonroot ρ hρ (addColors j u) c hcne
      have htot : urnTotal ρ (addColors j u) = ENNReal.ofReal (ρ + (Cj : ℝ)) := by
        rw [urnTotal_eq_ofReal ρ hρ (addColors j u)]
      rw [hdraw, htot, one_div]
      simpa [one_div] using (ENNReal.ofReal_inv_of_pos hden).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    field_simp [hden.ne']
  change ENNReal.ofReal (1 / 4 : ℝ) ≤
    ∑ c : Fin N, urnDraw ρ hρ (addColors j u) c *
      (if P c then (1 : ℝ≥0∞) else 0)
  rw [hsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 / 4 : ℝ) = ((Cj : ℝ) / 2) / (2 * (Cj : ℝ)) := by
        field_simp [show (Cj : ℝ) ≠ 0 by positivity]
        norm_num
    _ ≤ (newC.card : ℝ) / (ρ + (Cj : ℝ)) := by
        refine div_le_div₀ (by positivity) hnewhalf (by positivity) ?_
        linarith


private lemma urnStepPMF_new_prob_ge (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (u : UrnState)
    (S : Finset ℕ) {M : ℕ} (hzM : S.card < M)
    (h2M : 2 * M ≤ u.colors - 1) (hρC : ρ ≤ ((u.colors - 1 : ℕ) : ℝ)) :
    ENNReal.ofReal (1 / 4 : ℝ) ≤
      ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
        (if s'.2 ≠ 0 ∧ s'.2 ∉ S then (1 : ℝ≥0∞) else 0) := by
  classical
  let F : UrnState × ℕ → ℝ≥0∞ := fun s' =>
    if s'.2 ≠ 0 ∧ s'.2 ∉ S then (1 : ℝ≥0∞) else 0
  have hstep := tsum_urnStepPMF_mul ρ hρ ν u F
  change ENNReal.ofReal (1 / 4 : ℝ) ≤
    ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' * F s'
  rw [hstep]
  have hinner : ∀ j : ℕ, ENNReal.ofReal (1 / 4 : ℝ) ≤
      ∑ c : Fin (addColors j u).colors,
        urnDraw ρ hρ (addColors j u) c * F (addColors j u, c.val) := by
    intro j
    have h2Mj : 2 * M ≤ (addColors j u).colors - 1 := by
      rw [addColors_colors]
      have hu1 := u.one_le
      omega
    have hρCj : ρ ≤ (((addColors j u).colors - 1 : ℕ) : ℝ) := by
      rw [addColors_colors]
      have : ((u.colors + j - 1 : ℕ) : ℝ) = ((u.colors - 1 : ℕ) : ℝ) + (j : ℝ) := by
        have hu1 := u.one_le
        rw [show u.colors + j - 1 = (u.colors - 1) + j by omega, Nat.cast_add]
      rw [this]
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    exact sum_urnDraw_new_ge ρ hρ u j S h2Mj hzM hρCj
  calc (∑' j : ℕ, ν j *
        ∑ c : Fin (addColors j u).colors,
          urnDraw ρ hρ (addColors j u) c * F (addColors j u, c.val))
      ≥ ∑' j : ℕ, ν j * ENNReal.ofReal (1 / 4 : ℝ) := by
        refine tsum_le_tsum fun j => ?_
        exact mul_le_mul_right (hinner j) (ν j)
    _ = ENNReal.ofReal (1 / 4 : ℝ) := by
        rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]


private lemma urnStepPMF_seen_weighted_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (u : UrnState) (S : Finset ℕ) {M : ℕ} (hzM : S.card < M)
    (h2M : 2 * M ≤ u.colors - 1) (hρC : ρ ≤ ((u.colors - 1 : ℕ) : ℝ)) :
    (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
        ENNReal.ofReal ((1 / 2 : ℝ) ^
          (S.card + if s'.2 ≠ 0 ∧ s'.2 ∉ S then 1 else 0)))
      ≤ ENNReal.ofReal ((7 / 8 : ℝ) * (1 / 2 : ℝ) ^ S.card) := by
  classical
  let half : ℝ≥0∞ := ENNReal.ofReal (1 / 2 : ℝ)
  have hhalf : half = ENNReal.ofReal (1 / 2 : ℝ) := rfl
  have hhalf_sum : half + half = 1 := by
    rw [hhalf, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  let newP : UrnState × ℕ → Prop := fun s' => s'.2 ≠ 0 ∧ s'.2 ∉ S
  let B : UrnState × ℕ → ℝ≥0∞ := fun s' => if newP s' then 1 else 0
  let q : UrnState × ℕ → ℝ≥0∞ := fun s' => if newP s' then half else 1
  let P : ℝ≥0∞ := ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' * B s'
  let Q : ℝ≥0∞ := ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' * q s'
  have hPge : ENNReal.ofReal (1 / 4 : ℝ) ≤ P := by
    simpa [P, B, newP] using urnStepPMF_new_prob_ge ρ hρ ν u S hzM h2M hρC
  have hQeq : Q + half * P = 1 := by
    have hsumP : half * P =
        ∑' s' : UrnState × ℕ,
          urnStepPMF ρ hρ ν u s' * (half * B s') := by
      dsimp only [P]
      rw [← ENNReal.tsum_mul_left (a := half)]
      refine tsum_congr fun s' => ?_
      ring
    calc Q + half * P
        = (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' * q s') +
          (∑' s' : UrnState × ℕ,
            urnStepPMF ρ hρ ν u s' * (half * B s')) := by
            rw [show Q = ∑' s' : UrnState × ℕ,
              urnStepPMF ρ hρ ν u s' * q s' from rfl, hsumP]
      _ = ∑' s' : UrnState × ℕ,
            (urnStepPMF ρ hρ ν u s' * q s' +
              urnStepPMF ρ hρ ν u s' * (half * B s')) :=
            (tsum_add).symm
      _ = ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' := by
            refine tsum_congr fun s' => ?_
            by_cases hnew : newP s'
            · have hq : q s' = half := ite_eq_left hnew
              have hB : B s' = 1 := ite_eq_left hnew
              rw [hq, hB, mul_one, ← mul_add, hhalf_sum, mul_one]
            · have hq : q s' = 1 := ite_eq_right hnew
              have hB : B s' = 0 := ite_eq_right hnew
              rw [hq, hB, mul_one, mul_zero, mul_zero, add_zero]
      _ = 1 := (urnStepPMF ρ hρ ν u).tsum_coe
  have hhalfPge : ENNReal.ofReal (1 / 8 : ℝ) ≤ half * P := by
    calc ENNReal.ofReal (1 / 8 : ℝ)
        = half * ENNReal.ofReal (1 / 4 : ℝ) := by
            rw [hhalf, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            norm_num
      _ ≤ half * P := mul_le_mul_right hPge half
  have hQle : Q ≤ 1 - ENNReal.ofReal (1 / 8 : ℝ) := by
    refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
    calc Q + ENNReal.ofReal (1 / 8 : ℝ)
        ≤ Q + half * P := by
          have h := add_le_add_left hhalfPge Q
          simpa [add_comm] using h
      _ = 1 := hQeq
  have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 8 : ℝ) = ENNReal.ofReal (7 / 8 : ℝ) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub (1 : ℝ) (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    norm_num
  have hQle' : Q ≤ ENNReal.ofReal (7 / 8 : ℝ) := by rwa [hsub] at hQle
  let a : ℝ := (1 / 2 : ℝ) ^ S.card
  have ha0 : 0 ≤ a := pow_nonneg (by norm_num) _
  have hWeq : (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
        ENNReal.ofReal ((1 / 2 : ℝ) ^
          (S.card + if s'.2 ≠ 0 ∧ s'.2 ∉ S then 1 else 0)))
      = ENNReal.ofReal a * Q := by
    have hpt : ∀ s' : UrnState × ℕ,
        ENNReal.ofReal ((1 / 2 : ℝ) ^
          (S.card + if newP s' then 1 else 0))
          = ENNReal.ofReal a * q s' := by
      intro s'
      by_cases hnew : newP s'
      · have hq : q s' = half := ite_eq_left hnew
        rw [hq, ite_eq_left hnew, pow_add, pow_one]
        dsimp [a, half]
        rw [ENNReal.ofReal_mul (by positivity)]
      · have hq : q s' = 1 := ite_eq_right hnew
        rw [hq, ite_eq_right hnew, add_zero, mul_one]
    calc (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
          ENNReal.ofReal ((1 / 2 : ℝ) ^
            (S.card + if s'.2 ≠ 0 ∧ s'.2 ∉ S then 1 else 0)))
        = ∑' s' : UrnState × ℕ,
            urnStepPMF ρ hρ ν u s' * (ENNReal.ofReal a * q s') := by
            refine tsum_congr fun s' => ?_
            rw [hpt s']
      _ = ENNReal.ofReal a * ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' * q s' := by
            rw [← ENNReal.tsum_mul_left (a := ENNReal.ofReal a)]
            refine tsum_congr fun s' => ?_
            ring
      _ = ENNReal.ofReal a * Q := rfl
  rw [hWeq]
  calc ENNReal.ofReal a * Q
      ≤ ENNReal.ofReal a * ENNReal.ofReal (7 / 8 : ℝ) :=
        mul_le_mul_right hQle' _
    _ = ENNReal.ofReal ((7 / 8 : ℝ) * (1 / 2 : ℝ) ^ S.card) := by
        rw [← ENNReal.ofReal_mul ha0]
        congr 1
        dsimp [a]
        ring


private noncomputable def prefixSeenWeight (R0 : ℕ) (c1 : ℝ) (M r : ℕ)
    (p : Π _ : Finset.Iic r, UrnState × ℕ) : ℝ≥0∞ := by
  classical
  exact if prefixGoodColor R0 c1 p ∧ (prefixSeenNonzero r p).card < M then
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (prefixSeenNonzero r p).card)
  else 0

private noncomputable def seenWeight (R0 : ℕ) (c1 : ℝ) (M r : ℕ)
    (x : ℕ → UrnState × ℕ) : ℝ≥0∞ :=
  prefixSeenWeight R0 c1 M r (Preorder.frestrictLe r x)

private noncomputable def prefixSeenStepWeight (R0 : ℕ) (c1 : ℝ) (M r : ℕ)
    (p : Π _ : Finset.Iic r, UrnState × ℕ) (s' : UrnState × ℕ) : ℝ≥0∞ := by
  classical
  exact if prefixGoodColor R0 c1 p ∧ (prefixSeenNonzero r p).card < M then
    ENNReal.ofReal ((1 / 2 : ℝ) ^ ((prefixSeenNonzero r p).card +
      if s'.2 ≠ 0 ∧ s'.2 ∉ prefixSeenNonzero r p then 1 else 0))
  else 0

private lemma measurable_prefixSeenWeight (R0 : ℕ) (c1 : ℝ) (M r : ℕ) :
    Measurable fun p : Π _ : Finset.Iic r, UrnState × ℕ =>
      prefixSeenWeight R0 c1 M r p :=
  Measurable.of_discrete

private lemma measurable_seenWeight (R0 : ℕ) (c1 : ℝ) (M r : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => seenWeight R0 c1 M r x :=
  (measurable_prefixSeenWeight R0 c1 M r).comp (Preorder.measurable_frestrictLe r)

private noncomputable def seenWeightDirect (R0 : ℕ) (c1 : ℝ) (M r : ℕ)
    (x : ℕ → UrnState × ℕ) : ℝ≥0∞ := by
  classical
  exact if goodColor x R0 c1 r ∧ (urnSeenNonzero x r).card < M then
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (urnSeenNonzero x r).card)
  else 0

private lemma seenWeight_eq_direct (R0 : ℕ) (c1 : ℝ) (M r : ℕ)
    (x : ℕ → UrnState × ℕ) :
    seenWeight R0 c1 M r x = seenWeightDirect R0 c1 M r x := by
  classical
  unfold seenWeight seenWeightDirect prefixSeenWeight
  rw [prefixSeenNonzero_restrictLe, prefixGoodColor_restrictLe]

private lemma seenWeight_succ_le_step (R0 : ℕ) (c1 : ℝ) (M r : ℕ)
    (x : ℕ → UrnState × ℕ) :
    seenWeight R0 c1 M (r + 1) x ≤
      prefixSeenStepWeight R0 c1 M r (Preorder.frestrictLe r x) (x (r + 1)) := by
  classical
  rw [seenWeight_eq_direct]
  unfold seenWeightDirect prefixSeenStepWeight
  simp only [prefixSeenNonzero_restrictLe x r, prefixGoodColor_restrictLe x R0 r c1]
  by_cases hnext : goodColor x R0 c1 (r + 1) ∧ (urnSeenNonzero x (r + 1)).card < M
  · rw [ite_eq_left hnext]
    have hgoodr : goodColor x R0 c1 r := by
      intro s hRs hsr
      exact hnext.1 s hRs (le_trans hsr (Nat.le_succ r))
    have hcardle : (urnSeenNonzero x r).card ≤ (urnSeenNonzero x (r + 1)).card := by
      have hmono := urnSeenNonzero_mono x (Nat.le_succ r)
      exact Finset.card_le_card hmono
    have hcondr : goodColor x R0 c1 r ∧ (urnSeenNonzero x r).card < M :=
      ⟨hgoodr, lt_of_le_of_lt hcardle hnext.2⟩
    rw [ite_eq_left hcondr]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [urnSeenNonzero_succ_card x r]
  · rw [ite_eq_right hnext]
    exact bot_le


private lemma lintegral_seenWeight_succ_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (R0 M r : ℕ) (c1 : ℝ) (hR0r : R0 ≤ r)
    (h2M : (2 * (M : ℝ)) ≤ c1 * (r : ℝ))
    (hρc : ρ ≤ c1 * (r : ℝ)) :
    ∫⁻ x, seenWeight R0 c1 M (r + 1) x ∂(urnTrajectory ρ hρ ν)
      ≤ ENNReal.ofReal (7 / 8 : ℝ) *
          ∫⁻ x, seenWeight R0 c1 M r x ∂(urnTrajectory ρ hρ ν) := by
  classical
  let step : UrnState × ℕ → PMF (UrnState × ℕ) :=
    fun p => urnStepPMF ρ hρ ν p.1
  let s₀ : UrnState × ℕ := (initialUrn, 0)
  let F : (Π _ : Finset.Iic r, UrnState × ℕ) → (UrnState × ℕ) → ℝ≥0∞ :=
    fun p s' => prefixSeenStepWeight R0 c1 M r p s'
  have hFmeas : Measurable fun q :
      (Π _ : Finset.Iic r, UrnState × ℕ) × (UrnState × ℕ) => F q.1 q.2 :=
    Measurable.of_discrete
  have hnext := lintegral_trajFrom_next step s₀ r hFmeas
  have htraj := urnTrajectory_eq_trajFrom' hρ ν
  rw [htraj]
  calc ∫⁻ x, seenWeight R0 c1 M (r + 1) x ∂(trajFrom step s₀)
      ≤ ∫⁻ x, F (Preorder.frestrictLe r x) (x (r + 1))
          ∂(trajFrom step s₀) :=
        lintegral_mono fun x => seenWeight_succ_le_step R0 c1 M r x
    _ = ∫⁻ x, (∑' s' : UrnState × ℕ, step (x r) s' *
          F (Preorder.frestrictLe r x) s') ∂(trajFrom step s₀) := by
        rw [hnext]
    _ ≤ ∫⁻ x, ENNReal.ofReal (7 / 8 : ℝ) * seenWeight R0 c1 M r x
          ∂(trajFrom step s₀) := by
        refine lintegral_mono fun x => ?_
        by_cases hcond : prefixGoodColor R0 c1 (Preorder.frestrictLe r x) ∧
            (prefixSeenNonzero r (Preorder.frestrictLe r x)).card < M
        · let p := Preorder.frestrictLe r x
          let S := prefixSeenNonzero r p
          let z := S.card
          have hstep_eq : step (x r) = urnStepPMF ρ hρ ν (x r).1 := rfl
          rw [hstep_eq]
          have hprelast : p ⟨r, Finset.mem_Iic.mpr le_rfl⟩ = x r := by
            simp [p, Preorder.frestrictLe_apply]
          have hgoodPrefix := hcond.1
          have hgoodC : c1 * (r : ℝ) ≤ (colorC x r : ℝ) := by
            have h := hgoodPrefix r le_rfl hR0r
            have hxeval : (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1.colors = (x r).1.colors := by
              rw [hprelast]
            -- prefixGoodColor gives colors-1
            dsimp [p] at h
            simp only [colorC] at h ⊢
            exact h
          have h2Mreal : (2 * (M : ℝ)) ≤ (colorC x r : ℝ) :=
            le_trans h2M hgoodC
          have h2Mnat : 2 * M ≤ colorC x r := by exact_mod_cast h2Mreal
          have h2Mcolors : 2 * M ≤ (x r).1.colors - 1 := by
            simpa [colorC] using h2Mnat
          have hρC : ρ ≤ (((x r).1.colors - 1 : ℕ) : ℝ) := by
            have h := le_trans hρc hgoodC
            simpa [colorC] using h
          have hzM : S.card < M := hcond.2
          have hS : S = urnSeenNonzero x r := prefixSeenNonzero_restrictLe x r
          have hstepWeight := urnStepPMF_seen_weighted_le ρ hρ ν (x r).1 S hzM h2Mcolors hρC
          have hF_eq : ∀ s' : UrnState × ℕ,
              F (Preorder.frestrictLe r x) s' =
                ENNReal.ofReal ((1 / 2 : ℝ) ^
                  (S.card + if s'.2 ≠ 0 ∧ s'.2 ∉ S then 1 else 0)) := by
            intro s'
            unfold F prefixSeenStepWeight
            rw [ite_eq_left hcond]
          have hsum_eq : (∑' s' : UrnState × ℕ, step (x r) s' *
                F (Preorder.frestrictLe r x) s') =
              ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν (x r).1 s' *
                ENNReal.ofReal ((1 / 2 : ℝ) ^
                  (S.card + if s'.2 ≠ 0 ∧ s'.2 ∉ S then 1 else 0)) := by
            refine tsum_congr fun s' => ?_
            rw [hstep_eq, hF_eq s']
          rw [hsum_eq]
          refine hstepWeight.trans_eq ?_
          have hweight_eq : seenWeight R0 c1 M r x =
              ENNReal.ofReal ((1 / 2 : ℝ) ^ S.card) := by
            rw [seenWeight_eq_direct]
            unfold seenWeightDirect
            have hgoodx : goodColor x R0 c1 r := by
              rw [← prefixGoodColor_restrictLe x R0 r c1]
              exact hcond.1
            have hcardeq : (urnSeenNonzero x r).card = S.card := by rw [hS]
            have hcondx : goodColor x R0 c1 r ∧ (urnSeenNonzero x r).card < M :=
              ⟨hgoodx, by rw [hcardeq]; exact hcond.2⟩
            rw [ite_eq_left hcondx, hcardeq]
          rw [hweight_eq]
          rw [show ENNReal.ofReal ((7 / 8 : ℝ) * (1 / 2 : ℝ) ^ S.card) =
              ENNReal.ofReal (7 / 8 : ℝ) *
                ENNReal.ofReal ((1 / 2 : ℝ) ^ S.card) from by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 7 / 8)]]
        · have hFzero : ∀ s' : UrnState × ℕ,
              F (Preorder.frestrictLe r x) s' = 0 := by
            intro s'
            have hnot : ¬ (prefixGoodColor R0 c1 (Preorder.frestrictLe r x) ∧
                (prefixSeenNonzero r (Preorder.frestrictLe r x)).card < M) := hcond
            unfold F prefixSeenStepWeight
            rw [ite_eq_right hnot]
          simp_rw [hFzero, mul_zero]
          rw [tsum_zero]
          exact bot_le
    _ = ENNReal.ofReal (7 / 8 : ℝ) *
          ∫⁻ x, seenWeight R0 c1 M r x ∂(trajFrom step s₀) := by
        rw [lintegral_const_mul _ (measurable_seenWeight R0 c1 M r)]


private lemma measurable_urnSeenNonzero_card (r : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => (urnSeenNonzero x r).card := by
  have hcomp : (fun x : ℕ → UrnState × ℕ => (urnSeenNonzero x r).card) =
      (fun p : Π _ : Finset.Iic r, UrnState × ℕ => (prefixSeenNonzero r p).card) ∘
        (Preorder.frestrictLe r) := by
    funext x
    simp [prefixSeenNonzero_restrictLe]
  rw [hcomp]
  exact (Measurable.of_discrete (f := fun p : Π _ : Finset.Iic r, UrnState × ℕ =>
    (prefixSeenNonzero r p).card)).comp (Preorder.measurable_frestrictLe r)

private lemma measurableSet_goodColor (R : ℕ) (c1 : ℝ) (r : ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ | goodColor x R c1 r} := by
  have hpre : MeasurableSet (goodInd R c1 r ⁻¹' {1}) :=
    (measurable_goodInd R c1 r) (measurableSet_singleton (1 : ℝ≥0∞))
  convert hpre using 1
  ext x
  unfold goodInd goodSet
  by_cases hx : goodColor x R c1 r <;> simp [hx]

private lemma seenWeight_le_one (R0 : ℕ) (c1 : ℝ) (M r : ℕ)
    (x : ℕ → UrnState × ℕ) :
    seenWeight R0 c1 M r x ≤ 1 := by
  classical
  rw [seenWeight_eq_direct]
  unfold seenWeightDirect
  by_cases h : goodColor x R0 c1 r ∧ (urnSeenNonzero x r).card < M
  · rw [ite_eq_left h]
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  · rw [ite_eq_right h]
    exact bot_le

private lemma lintegral_seenWeight_le_one (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (R0 : ℕ) (c1 : ℝ) (M r : ℕ) :
    ∫⁻ x, seenWeight R0 c1 M r x ∂(urnTrajectory ρ hρ ν) ≤ 1 := by
  calc ∫⁻ x, seenWeight R0 c1 M r x ∂(urnTrajectory ρ hρ ν)
      ≤ ∫⁻ _x : ℕ → UrnState × ℕ, (1 : ℝ≥0∞) ∂(urnTrajectory ρ hρ ν) :=
        lintegral_mono fun x => seenWeight_le_one R0 c1 M r x
    _ = 1 := by rw [lintegral_one, measure_univ]

private lemma lintegral_seenWeight_chain_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (R0 M S n : ℕ) (c1 : ℝ)
    (hR0 : ∀ r, S ≤ r → r < S + n → R0 ≤ r)
    (h2M : ∀ r, S ≤ r → r < S + n → (2 * (M : ℝ)) ≤ c1 * (r : ℝ))
    (hρc : ∀ r, S ≤ r → r < S + n → ρ ≤ c1 * (r : ℝ)) :
    ∫⁻ x, seenWeight R0 c1 M (S + n) x ∂(urnTrajectory ρ hρ ν)
      ≤ (ENNReal.ofReal (7 / 8 : ℝ)) ^ n *
          ∫⁻ x, seenWeight R0 c1 M S x ∂(urnTrajectory ρ hρ ν) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hih := ih
        (fun r hr hrlt => hR0 r hr (by omega))
        (fun r hr hrlt => h2M r hr (by omega))
        (fun r hr hrlt => hρc r hr (by omega))
      have hlast := lintegral_seenWeight_succ_le ρ hρ ν R0 M (S + n) c1
        (hR0 (S + n) (by omega) (by omega))
        (h2M (S + n) (by omega) (by omega))
        (hρc (S + n) (by omega) (by omega))
      have hstep : (∫⁻ x, seenWeight R0 c1 M (S + (n + 1)) x
            ∂(urnTrajectory ρ hρ ν))
          ≤ ENNReal.ofReal (7 / 8 : ℝ) *
            ∫⁻ x, seenWeight R0 c1 M (S + n) x ∂(urnTrajectory ρ hρ ν) := by
        simpa [Nat.add_assoc] using hlast
      calc ∫⁻ x, seenWeight R0 c1 M (S + (n + 1)) x ∂(urnTrajectory ρ hρ ν)
          ≤ ENNReal.ofReal (7 / 8 : ℝ) *
              ∫⁻ x, seenWeight R0 c1 M (S + n) x ∂(urnTrajectory ρ hρ ν) := hstep
        _ ≤ ENNReal.ofReal (7 / 8 : ℝ) *
              ((ENNReal.ofReal (7 / 8 : ℝ)) ^ n *
                ∫⁻ x, seenWeight R0 c1 M S x ∂(urnTrajectory ρ hρ ν)) :=
              mul_le_mul_right hih _
        _ = (ENNReal.ofReal (7 / 8 : ℝ)) ^ (n + 1) *
                ∫⁻ x, seenWeight R0 c1 M S x ∂(urnTrajectory ρ hρ ν) := by
              rw [pow_succ]
              ring

private lemma urnSeenNonzero_lt_tail_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (R0 M S R : ℕ) (c1 : ℝ) (hM : 0 < M) (hSR : S ≤ R)
    (hR0 : ∀ r, S ≤ r → r < R → R0 ≤ r)
    (h2M : ∀ r, S ≤ r → r < R → (2 * (M : ℝ)) ≤ c1 * (r : ℝ))
    (hρc : ∀ r, S ≤ r → r < R → ρ ≤ c1 * (r : ℝ)) :
    (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ |
          goodColor x R0 c1 R ∧ (urnSeenNonzero x R).card < M}
      ≤ (2 : ℝ) ^ (M - 1) * (7 / 8 : ℝ) ^ (R - S) := by
  classical
  let μ := urnTrajectory ρ hρ ν
  let E : Set (ℕ → UrnState × ℕ) :=
    {x | goodColor x R0 c1 R ∧ (urnSeenNonzero x R).card < M}
  have hEmeas : MeasurableSet E :=
    (measurableSet_goodColor R0 c1 R).inter
      ((measurable_urnSeenNonzero_card R)
        (MeasurableSet.of_discrete (s := {n : ℕ | n < M})))
  let n := R - S
  have hSRn : S + n = R := Nat.add_sub_of_le hSR
  have hchain : ∫⁻ x, seenWeight R0 c1 M R x ∂μ
      ≤ (ENNReal.ofReal (7 / 8 : ℝ)) ^ n *
          ∫⁻ x, seenWeight R0 c1 M S x ∂μ := by
    have h := lintegral_seenWeight_chain_le ρ hρ ν R0 M S n c1
      (fun r hr hrlt => hR0 r hr (by rw [hSRn] at hrlt; exact hrlt))
      (fun r hr hrlt => h2M r hr (by rw [hSRn] at hrlt; exact hrlt))
      (fun r hr hrlt => hρc r hr (by rw [hSRn] at hrlt; exact hrlt))
    rwa [hSRn] at h
  have hInt : ∫⁻ x, seenWeight R0 c1 M R x ∂μ ≤
      (ENNReal.ofReal (7 / 8 : ℝ)) ^ n := by
    calc ∫⁻ x, seenWeight R0 c1 M R x ∂μ
        ≤ (ENNReal.ofReal (7 / 8 : ℝ)) ^ n *
            ∫⁻ x, seenWeight R0 c1 M S x ∂μ := hchain
      _ ≤ (ENNReal.ofReal (7 / 8 : ℝ)) ^ n * 1 :=
            mul_le_mul_right (lintegral_seenWeight_le_one ρ hρ ν R0 c1 M S) _
      _ = (ENNReal.ofReal (7 / 8 : ℝ)) ^ n := mul_one _
  let c : ℝ := (1 / 2 : ℝ) ^ (M - 1)
  have hc_nonneg : 0 ≤ c := pow_nonneg (by norm_num) _
  have hpoint : ∀ x : ℕ → UrnState × ℕ,
      E.indicator (fun _ => ENNReal.ofReal c) x ≤ seenWeight R0 c1 M R x := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      rw [seenWeight_eq_direct]
      unfold seenWeightDirect
      have hcond : goodColor x R0 c1 R ∧ (urnSeenNonzero x R).card < M := hx
      rw [ite_eq_left hcond]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard : (urnSeenNonzero x R).card ≤ M - 1 := by omega
      exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) hcard
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hconst_le : ENNReal.ofReal c * μ E ≤
      ∫⁻ x, seenWeight R0 c1 M R x ∂μ := by
    calc ENNReal.ofReal c * μ E
        = ∫⁻ x, E.indicator (fun _ => ENNReal.ofReal c) x ∂μ := by
          rw [lintegral_indicator_const hEmeas (ENNReal.ofReal c), mul_comm]
      _ ≤ ∫⁻ x, seenWeight R0 c1 M R x ∂μ := lintegral_mono hpoint
  have hInt_le_c_ge : ENNReal.ofReal c * μ E ≤
      (ENNReal.ofReal (7 / 8 : ℝ)) ^ n :=
    hconst_le.trans hInt
  -- solve for μ E via toReal
  have hcpos : 0 < c := pow_pos (by norm_num) _
  have hfin : μ E ≠ ⊤ := measure_ne_top _ _
  have hpowfinite : (ENNReal.ofReal (7 / 8 : ℝ)) ^ n ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    exact pow_le_one₀ bot_le (ENNReal.ofReal_le_one.mpr (by norm_num))
  have hrealMul : c * (μ E).toReal ≤ (7 / 8 : ℝ) ^ n := by
    have hto := ENNReal.toReal_mono hpowfinite hInt_le_c_ge
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nonneg,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 7 / 8)] at hto
    exact hto
  have hbound : (μ E).toReal ≤ (7 / 8 : ℝ) ^ n / c := by
    rw [le_div_iff₀ hcpos]
    linarith
  have hdiv : (7 / 8 : ℝ) ^ n / c = (2 : ℝ) ^ (M - 1) * (7 / 8 : ℝ) ^ n := by
    dsimp [c]
    have hc2 : (1 / 2 : ℝ) ^ (M - 1) = ((2 : ℝ) ^ (M - 1))⁻¹ := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
    rw [hc2, div_inv_eq_mul, mul_comm]
  change (μ E).toReal ≤ (2 : ℝ) ^ (M - 1) * (7 / 8 : ℝ) ^ (R - S)
  calc (μ E).toReal ≤ (7 / 8 : ℝ) ^ n / c := hbound
    _ = (2 : ℝ) ^ (M - 1) * (7 / 8 : ℝ) ^ n := hdiv
    _ = (2 : ℝ) ^ (M - 1) * (7 / 8 : ℝ) ^ (R - S) := by rw [show n = R - S from rfl]


private lemma tsum_pmf_mul_ofReal (ν : PMF ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ j, 0 ≤ f j) (hsumm : Summable fun j : ℕ => (ν j).toReal * f j) :
    (∑' j : ℕ, ν j * ENNReal.ofReal (f j)) =
      ENNReal.ofReal (∑' j : ℕ, (ν j).toReal * f j) := by
  have hterm : ∀ j : ℕ,
      ν j * ENNReal.ofReal (f j) = ENNReal.ofReal ((ν j).toReal * f j) := by
    intro j
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp_rw [hterm]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg ENNReal.toReal_nonneg (hf0 j)) hsumm).symm

private lemma urnStepPMF_newColors_pow (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (u : UrnState) (k : ℕ) :
    (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
        ENNReal.ofReal ((((s'.1.colors - u.colors : ℕ) : ℝ) ^ k)))
      = ∑' j : ℕ, ν j * ENNReal.ofReal ((j : ℝ) ^ k) := by
  classical
  rw [tsum_urnStepPMF_mul]
  refine tsum_congr fun j => ?_
  have hinner : (∑ c : Fin (addColors j u).colors,
      urnDraw ρ hρ (addColors j u) c *
        ENNReal.ofReal (((((addColors j u, c.val).1.colors - u.colors : ℕ) : ℝ) ^ k)))
      = ENNReal.ofReal ((j : ℝ) ^ k) := by
    have hdiff : ∀ c : Fin (addColors j u).colors,
        ((((addColors j u, c.val).1.colors - u.colors : ℕ) : ℝ) ^ k) = (j : ℝ) ^ k := by
      intro c
      rw [addColors_colors, Nat.add_sub_cancel_left]
    have hcongr : (∑ c : Fin (addColors j u).colors,
        urnDraw ρ hρ (addColors j u) c *
          ENNReal.ofReal (((((addColors j u, c.val).1.colors - u.colors : ℕ) : ℝ) ^ k)))
        = ∑ c : Fin (addColors j u).colors,
            urnDraw ρ hρ (addColors j u) c * ENNReal.ofReal ((j : ℝ) ^ k) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hdiff c]
    rw [hcongr, ← Finset.sum_mul]
    have hsum := (urnDraw ρ hρ (addColors j u)).tsum_coe
    rw [tsum_fintype] at hsum
    rw [hsum, one_mul]
  rw [hinner]

private lemma urnStepPMF_newColors_mean_eq (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (u : UrnState) {m : ℝ} (hmean : (leafMean ν).toReal = m)
    (hmean_top : leafMean ν ≠ ⊤) :
    (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
        ENNReal.ofReal (((s'.1.colors - u.colors : ℕ) : ℝ)))
      = ENNReal.ofReal m := by
  have h := urnStepPMF_newColors_pow ρ hρ ν u 1
  simp only [pow_one] at h
  exact h.trans
    ((tsum_pmf_mul_ofReal ν (fun j : ℕ => (j : ℝ)) (fun j => Nat.cast_nonneg j)
      (summable_pmf_mul_natCast ν hmean_top)).trans
      (by rw [tsum_pmf_mul_natCast_eq ν hmean]))

private lemma urnStepPMF_newColors_sq_eq (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (u : UrnState) {m₂ : ℝ} (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hsecond_top : leafSecondMoment ν ≠ ⊤) :
    (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
        ENNReal.ofReal ((((s'.1.colors - u.colors : ℕ) : ℝ) ^ 2)))
      = ENNReal.ofReal m₂ := by
  have h := urnStepPMF_newColors_pow ρ hρ ν u 2
  exact h.trans
    ((tsum_pmf_mul_ofReal ν (fun j : ℕ => (j : ℝ) ^ 2) (fun j => sq_nonneg _)
      (summable_pmf_mul_sq ν hsecond_top)).trans
      (by rw [tsum_pmf_mul_sq_eq ν hsecond]))


private lemma measurable_colorC (r : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => colorC x r :=
  (Measurable.of_discrete (f := fun p : UrnState × ℕ => p.1.colors - 1)).comp
    (measurable_pi_apply r)

private lemma measurable_colorC_ofReal (r : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => ENNReal.ofReal (colorC x r : ℝ) :=
  ENNReal.measurable_ofReal.comp
    ((measurable_of_countable fun n : ℕ => (n : ℝ)).comp (measurable_colorC r))

private lemma lintegral_colorC_succ_eq (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {m : ℝ} (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    (r : ℕ) :
    ∫⁻ x, ENNReal.ofReal (colorC x (r + 1) : ℝ) ∂(urnTrajectory ρ hρ ν)
      = (∫⁻ x, ENNReal.ofReal (colorC x r : ℝ) ∂(urnTrajectory ρ hρ ν)) +
          ENNReal.ofReal m := by
  classical
  let μ := urnTrajectory ρ hρ ν
  let step : UrnState × ℕ → PMF (UrnState × ℕ) :=
    fun p => urnStepPMF ρ hρ ν p.1
  let s₀ : UrnState × ℕ := (initialUrn, 0)
  let F : (Π _ : Finset.Iic r, UrnState × ℕ) → (UrnState × ℕ) → ℝ≥0∞ :=
    fun p s' => ENNReal.ofReal
      ((prefixColorC r p : ℝ) +
        (((s'.1.colors - (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1.colors : ℕ) : ℝ)))
  have hFmeas : Measurable fun q :
      (Π _ : Finset.Iic r, UrnState × ℕ) × (UrnState × ℕ) => F q.1 q.2 :=
    Measurable.of_discrete
  have hnext := lintegral_trajFrom_next step s₀ r hFmeas
  have hae : (fun x : ℕ → UrnState × ℕ =>
        ENNReal.ofReal (colorC x (r + 1) : ℝ))
      =ᵐ[μ] fun x => F (Preorder.frestrictLe r x) (x (r + 1)) := by
    filter_upwards [urnTrajectory_ae_step ρ hρ ν] with x hx
    simp only [F, prefixColorC_restrictLe]
    congr 1
    norm_cast
    have h1 : (x r).1.colors ≤ (x (r + 1)).1.colors := (hx r).1
    have h0 : 1 ≤ (x r).1.colors := (x r).1.one_le
    dsimp [colorC]
    omega
  have hcond_eq : ∀ x : ℕ → UrnState × ℕ,
      (∑' s' : UrnState × ℕ, step (x r) s' *
        F (Preorder.frestrictLe r x) s') =
      ENNReal.ofReal (colorC x r : ℝ) + ENNReal.ofReal m := by
    intro x
    let u := (x r).1
    let C : ℕ := colorC x r
    have hstep : step (x r) = urnStepPMF ρ hρ ν u := rfl
    have hbase : prefixColorC r (Preorder.frestrictLe r x) = C :=
      prefixColorC_restrictLe x r
    have hlast : (Preorder.frestrictLe r x ⟨r, Finset.mem_Iic.mpr le_rfl⟩) = x r := by
      simp [Preorder.frestrictLe_apply]
    have hF : ∀ s' : UrnState × ℕ,
        F (Preorder.frestrictLe r x) s' =
          ENNReal.ofReal (C : ℝ) +
            ENNReal.ofReal (((s'.1.colors - u.colors : ℕ) : ℝ)) := by
      intro s'
      have hlastc : (Preorder.frestrictLe r x ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1.colors =
          u.colors := by simp [u, Preorder.frestrictLe_apply]
      have hFval : F (Preorder.frestrictLe r x) s' =
          ENNReal.ofReal ((C : ℝ) + ((s'.1.colors - u.colors : ℕ) : ℝ)) := by
        simp only [F, hbase, hlastc, C]
      rw [hFval, ENNReal.ofReal_add (Nat.cast_nonneg C) (Nat.cast_nonneg _)]
    have hsum : (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
        (ENNReal.ofReal (C : ℝ) + ENNReal.ofReal (((s'.1.colors - u.colors : ℕ) : ℝ))))
        = ENNReal.ofReal (C : ℝ) + ENNReal.ofReal m := by
      have hsplit : (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
          (ENNReal.ofReal (C : ℝ) + ENNReal.ofReal (((s'.1.colors - u.colors : ℕ) : ℝ))))
          = (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' * ENNReal.ofReal (C : ℝ)) +
            (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
              ENNReal.ofReal (((s'.1.colors - u.colors : ℕ) : ℝ))) := by
        calc (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
              (ENNReal.ofReal (C : ℝ) + ENNReal.ofReal (((s'.1.colors - u.colors : ℕ) : ℝ))))
            = ∑' s' : UrnState × ℕ,
                (urnStepPMF ρ hρ ν u s' * ENNReal.ofReal (C : ℝ) +
                  urnStepPMF ρ hρ ν u s' *
                    ENNReal.ofReal (((s'.1.colors - u.colors : ℕ) : ℝ))) := by
              refine tsum_congr fun s' => ?_
              ring
          _ = _ := tsum_add
      rw [hsplit]
      have hfirst : (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' * ENNReal.ofReal (C : ℝ)) =
          ENNReal.ofReal (C : ℝ) := by
        rw [show (fun s' : UrnState × ℕ =>
            urnStepPMF ρ hρ ν u s' * ENNReal.ofReal (C : ℝ)) =
            fun s' => ENNReal.ofReal (C : ℝ) * urnStepPMF ρ hρ ν u s' by
          funext s'; exact mul_comm _ _]
        rw [ENNReal.tsum_mul_left]
        have hts := (urnStepPMF ρ hρ ν u).tsum_coe
        rw [hts, mul_one]
      rw [hfirst, urnStepPMF_newColors_mean_eq ρ hρ ν u hmean hmean_top]
    have hstepF : (∑' s' : UrnState × ℕ, step (x r) s' *
        F (Preorder.frestrictLe r x) s') =
        ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
          (ENNReal.ofReal (C : ℝ) +
            ENNReal.ofReal (((s'.1.colors - u.colors : ℕ) : ℝ))) := by
      refine tsum_congr fun s' => ?_
      rw [hstep, hF s']
    exact hstepF.trans hsum
  have htraj := urnTrajectory_eq_trajFrom' hρ ν
  dsimp [μ] at hae
  rw [htraj] at hae ⊢
  change ∫⁻ x, ENNReal.ofReal (colorC x (r + 1) : ℝ) ∂(trajFrom step s₀) = _
  calc ∫⁻ x, ENNReal.ofReal (colorC x (r + 1) : ℝ) ∂(trajFrom step s₀)
      = ∫⁻ x, F (Preorder.frestrictLe r x) (x (r + 1)) ∂(trajFrom step s₀) :=
        lintegral_congr_ae hae
    _ = ∫⁻ x, (∑' s' : UrnState × ℕ, step (x r) s' *
          F (Preorder.frestrictLe r x) s') ∂(trajFrom step s₀) := by
        rw [hnext]
    _ = ∫⁻ x, (ENNReal.ofReal (colorC x r : ℝ) + ENNReal.ofReal m)
          ∂(trajFrom step s₀) := by
        refine lintegral_congr fun x => hcond_eq x
    _ = (∫⁻ x, ENNReal.ofReal (colorC x r : ℝ) ∂(trajFrom step s₀)) +
          ENNReal.ofReal m := by
        rw [lintegral_add_left (measurable_colorC_ofReal r)]
        simp [lintegral_const, measure_univ]
    _ = (∫⁻ x, ENNReal.ofReal (colorC x r : ℝ) ∂μ) + ENNReal.ofReal m := by
        rw [← htraj]


private lemma lintegral_colorC_eq (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {m : ℝ} (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    (r : ℕ) :
    ∫⁻ x, ENNReal.ofReal (colorC x r : ℝ) ∂(urnTrajectory ρ hρ ν)
      = ENNReal.ofReal ((r : ℝ) * m) := by
  have hm_nonneg : 0 ≤ m := by
    rw [← hmean, leafMean_toReal_eq_tsum]
    exact tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg j) ENNReal.toReal_nonneg
  induction r with
  | zero =>
      have hae : ∀ᵐ x ∂(urnTrajectory ρ hρ ν),
          ENNReal.ofReal (colorC x 0 : ℝ) = 0 := by
        filter_upwards [urnTrajectory_ae_zero ρ hρ ν] with x hx
        have hC : colorC x 0 = 0 := by simp [colorC, hx, initialUrn]
        simp [hC]
      rw [lintegral_congr_ae hae, lintegral_zero]
      simp
  | succ r ih =>
      rw [lintegral_colorC_succ_eq ρ hρ ν hmean hmean_top r, ih]
      rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg r) hm_nonneg) hm_nonneg]
      congr 1
      push_cast
      ring

private lemma tsum_pmf_sub_mean (ν : PMF ℕ) {m : ℝ}
    (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤) :
    (∑' j : ℕ, (ν j).toReal * ((j : ℝ) - m)) = 0 := by
  have h0 := summable_pmf_toReal ν
  have h1 := summable_pmf_mul_natCast ν hmean_top
  have h0m : Summable fun j : ℕ => (ν j).toReal * m := h0.mul_right m
  have hsum : (∑' j : ℕ, (ν j).toReal * ((j : ℝ) - m)) =
      (∑' j : ℕ, (ν j).toReal * (j : ℝ)) - ∑' j : ℕ, (ν j).toReal * m := by
    rw [← h1.tsum_sub h0m]
    refine tsum_congr fun j => ?_
    ring
  rw [hsum, tsum_pmf_mul_natCast_eq ν hmean]
  have hmul : (∑' j : ℕ, (ν j).toReal * m) = m := by
    rw [tsum_mul_right, tsum_pmf_toReal, one_mul]
  rw [hmul, sub_self]

private lemma tsum_pmf_sub_mean_sq (ν : PMF ℕ) {m m₂ : ℝ}
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤) :
    (∑' j : ℕ, (ν j).toReal * ((j : ℝ) - m) ^ 2) = m₂ - m ^ 2 := by
  have h0 := summable_pmf_toReal ν
  have h1 := summable_pmf_mul_natCast ν hmean_top
  have h2 := summable_pmf_mul_sq ν hsecond_top
  have hg : Summable fun j : ℕ => (ν j).toReal * (2 * m * (j : ℝ)) := by
    refine (h1.mul_left (2 * m)).congr fun j => ?_
    ring
  have hh : Summable fun j : ℕ => (ν j).toReal * m ^ 2 := h0.mul_right _
  have hfg : Summable fun j : ℕ =>
      (ν j).toReal * (j : ℝ) ^ 2 - (ν j).toReal * (2 * m * (j : ℝ)) := h2.sub hg
  have hsum : (∑' j : ℕ, (ν j).toReal * ((j : ℝ) - m) ^ 2) =
      (∑' j : ℕ, (((ν j).toReal * (j : ℝ) ^ 2 -
          (ν j).toReal * (2 * m * (j : ℝ))) +
        (ν j).toReal * m ^ 2)) := by
    refine tsum_congr fun j => ?_
    ring
  rw [hsum, hfg.tsum_add hh, h2.tsum_sub hg]
  have hgval : (∑' j : ℕ, (ν j).toReal * (2 * m * (j : ℝ))) = 2 * m ^ 2 := by
    have hre : (fun j : ℕ => (ν j).toReal * (2 * m * (j : ℝ))) =
        fun j => (2 * m) * ((ν j).toReal * (j : ℝ)) := by
      funext j; ring
    rw [hre, tsum_mul_left, tsum_pmf_mul_natCast_eq ν hmean]
    ring
  have hhval : (∑' j : ℕ, (ν j).toReal * m ^ 2) = m ^ 2 := by
    have hre : (fun j : ℕ => (ν j).toReal * m ^ 2) =
        fun j => m ^ 2 * (ν j).toReal := by
      funext j; ring
    rw [hre, tsum_mul_left, tsum_pmf_toReal, mul_one]
  rw [hgval, hhval, tsum_pmf_mul_sq_eq ν hsecond]
  ring

private lemma tsum_pmf_shift_sq (ν : PMF ℕ) {m m₂ : ℝ}
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤) (A : ℝ) :
    (∑' j : ℕ, (ν j).toReal * (A + (j : ℝ) - m) ^ 2) = A ^ 2 + (m₂ - m ^ 2) := by
  have h0 := summable_pmf_toReal ν
  have h1 := summable_pmf_mul_natCast ν hmean_top
  have h2 := summable_pmf_mul_sq ν hsecond_top
  have h0A : Summable fun j : ℕ => (ν j).toReal * A ^ 2 := h0.mul_right _
  have hjm : Summable fun j : ℕ => (ν j).toReal * ((j : ℝ) - m) := by
    refine (h1.sub (h0.mul_right m)).congr fun j => ?_
    ring
  have hA_jm : Summable fun j : ℕ => (ν j).toReal * (2 * A * ((j : ℝ) - m)) := by
    refine (hjm.mul_left (2 * A)).congr fun j => ?_
    ring
  have hjm_sq : Summable fun j : ℕ => (ν j).toReal * ((j : ℝ) - m) ^ 2 := by
    have hg : Summable fun j : ℕ => (ν j).toReal * (2 * m * (j : ℝ)) := by
      refine (h1.mul_left (2 * m)).congr fun j => ?_
      ring
    have hh : Summable fun j : ℕ => (ν j).toReal * m ^ 2 := h0.mul_right _
    refine ((h2.sub hg).add hh).congr fun j => ?_
    ring
  have hsplit : (∑' j : ℕ, (ν j).toReal * (A + (j : ℝ) - m) ^ 2) =
      (∑' j : ℕ, (ν j).toReal * A ^ 2) +
        ((∑' j : ℕ, (ν j).toReal * (2 * A * ((j : ℝ) - m))) +
          ∑' j : ℕ, (ν j).toReal * ((j : ℝ) - m) ^ 2) := by
    calc (∑' j : ℕ, (ν j).toReal * (A + (j : ℝ) - m) ^ 2)
        = ∑' j : ℕ, ((ν j).toReal * A ^ 2 +
            ((ν j).toReal * (2 * A * ((j : ℝ) - m)) +
              (ν j).toReal * ((j : ℝ) - m) ^ 2)) := by
            refine tsum_congr fun j => ?_
            ring
      _ = (∑' j : ℕ, (ν j).toReal * A ^ 2) +
            ∑' j : ℕ, ((ν j).toReal * (2 * A * ((j : ℝ) - m)) +
              (ν j).toReal * ((j : ℝ) - m) ^ 2) :=
            h0A.tsum_add (hA_jm.add hjm_sq)
      _ = (∑' j : ℕ, (ν j).toReal * A ^ 2) +
            ((∑' j : ℕ, (ν j).toReal * (2 * A * ((j : ℝ) - m))) +
              ∑' j : ℕ, (ν j).toReal * ((j : ℝ) - m) ^ 2) := by
            rw [hA_jm.tsum_add hjm_sq]
  rw [hsplit]
  have hAval : (∑' j : ℕ, (ν j).toReal * A ^ 2) = A ^ 2 := by
    have hre : (fun j : ℕ => (ν j).toReal * A ^ 2) =
        fun j => A ^ 2 * (ν j).toReal := by funext j; ring
    rw [hre, tsum_mul_left, tsum_pmf_toReal, mul_one]
  have hBval : (∑' j : ℕ, (ν j).toReal * (2 * A * ((j : ℝ) - m))) = 0 := by
    have hre : (fun j : ℕ => (ν j).toReal * (2 * A * ((j : ℝ) - m))) =
        fun j => (2 * A) * ((ν j).toReal * ((j : ℝ) - m)) := by funext j; ring
    rw [hre, tsum_mul_left, tsum_pmf_sub_mean ν hmean hmean_top, mul_zero]
  have hjm_val := tsum_pmf_sub_mean_sq ν hmean hsecond hmean_top hsecond_top
  rw [hAval, hBval, hjm_val]
  ring


private lemma summable_pmf_shift_sq (ν : PMF ℕ) {m : ℝ}
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤) (A : ℝ) :
    Summable fun j : ℕ => (ν j).toReal * (A + (j : ℝ) - m) ^ 2 := by
  have h0 := summable_pmf_toReal ν
  have h1 := summable_pmf_mul_natCast ν hmean_top
  have h2 := summable_pmf_mul_sq ν hsecond_top
  have h0A : Summable fun j : ℕ => (ν j).toReal * A ^ 2 := h0.mul_right _
  have hjm : Summable fun j : ℕ => (ν j).toReal * ((j : ℝ) - m) := by
    refine (h1.sub (h0.mul_right m)).congr fun j => ?_
    ring
  have hA_jm : Summable fun j : ℕ => (ν j).toReal * (2 * A * ((j : ℝ) - m)) := by
    refine (hjm.mul_left (2 * A)).congr fun j => ?_
    ring
  have hjm_sq : Summable fun j : ℕ => (ν j).toReal * ((j : ℝ) - m) ^ 2 := by
    have hg : Summable fun j : ℕ => (ν j).toReal * (2 * m * (j : ℝ)) := by
      refine (h1.mul_left (2 * m)).congr fun j => ?_
      ring
    have hh : Summable fun j : ℕ => (ν j).toReal * m ^ 2 := h0.mul_right _
    refine ((h2.sub hg).add hh).congr fun j => ?_
    ring
  refine (h0A.add (hA_jm.add hjm_sq)).congr fun j => ?_
  ring

private lemma urnStepPMF_dev_sq_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (u : UrnState) {m m₂ : ℝ}
    (hmean : (leafMean ν).toReal = m) (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤) (A : ℝ) :
    (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
        ENNReal.ofReal ((A + (((s'.1.colors - u.colors : ℕ) : ℝ)) - m) ^ 2))
      ≤ ENNReal.ofReal (A ^ 2 + (m₂ + m ^ 2)) := by
  classical
  have hsumm := summable_pmf_shift_sq (m := m) ν hmean_top hsecond_top A
  have hconv : (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
        ENNReal.ofReal ((A + (((s'.1.colors - u.colors : ℕ) : ℝ)) - m) ^ 2))
      = ∑' j : ℕ, ν j * ENNReal.ofReal ((A + (j : ℝ) - m) ^ 2) := by
    rw [tsum_urnStepPMF_mul]
    refine tsum_congr fun j => ?_
    have hinner : (∑ c : Fin (addColors j u).colors,
        urnDraw ρ hρ (addColors j u) c *
          ENNReal.ofReal ((A +
            ((((addColors j u, c.val).1.colors - u.colors : ℕ) : ℝ)) - m) ^ 2))
        = ENNReal.ofReal ((A + (j : ℝ) - m) ^ 2) := by
      have hdiff : ∀ c : Fin (addColors j u).colors,
          (A + ((((addColors j u, c.val).1.colors - u.colors : ℕ) : ℝ)) - m) ^ 2 =
            (A + (j : ℝ) - m) ^ 2 := by
        intro c
        rw [addColors_colors, Nat.add_sub_cancel_left]
      have hcongr : (∑ c : Fin (addColors j u).colors,
          urnDraw ρ hρ (addColors j u) c *
            ENNReal.ofReal ((A +
              ((((addColors j u, c.val).1.colors - u.colors : ℕ) : ℝ)) - m) ^ 2))
          = ∑ c : Fin (addColors j u).colors,
              urnDraw ρ hρ (addColors j u) c *
                ENNReal.ofReal ((A + (j : ℝ) - m) ^ 2) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hdiff c]
      rw [hcongr, ← Finset.sum_mul]
      have hsum := (urnDraw ρ hρ (addColors j u)).tsum_coe
      rw [tsum_fintype] at hsum
      rw [hsum, one_mul]
    rw [hinner]
  rw [hconv]
  have hof := tsum_pmf_mul_ofReal ν (fun j : ℕ => (A + (j : ℝ) - m) ^ 2)
    (fun j => sq_nonneg _) hsumm
  rw [hof, tsum_pmf_shift_sq ν hmean hsecond hmean_top hsecond_top A]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [sq_nonneg m]

private lemma leafSecondMoment_nonneg {ν : PMF ℕ} {m₂ : ℝ}
    (hsecond : (leafSecondMoment ν).toReal = m₂) : 0 ≤ m₂ := by
  rw [← hsecond, leafSecondMoment_toReal_eq_tsum]
  exact tsum_nonneg fun j =>
    mul_nonneg (sq_nonneg (j : ℝ)) ENNReal.toReal_nonneg

private lemma lintegral_colorC_dev_sq_succ_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤) (r : ℕ) :
    ∫⁻ x, ENNReal.ofReal
        (((colorC x (r + 1) : ℝ) - ((r + 1 : ℕ) : ℝ) * m) ^ 2)
          ∂(urnTrajectory ρ hρ ν)
      ≤ (∫⁻ x, ENNReal.ofReal
          (((colorC x r : ℝ) - (r : ℝ) * m) ^ 2) ∂(urnTrajectory ρ hρ ν)) +
        ENNReal.ofReal (m₂ + m ^ 2) := by
  classical
  let μ := urnTrajectory ρ hρ ν
  let step : UrnState × ℕ → PMF (UrnState × ℕ) :=
    fun p => urnStepPMF ρ hρ ν p.1
  let s₀ : UrnState × ℕ := (initialUrn, 0)
  let F : (Π _ : Finset.Iic r, UrnState × ℕ) → (UrnState × ℕ) → ℝ≥0∞ :=
    fun p s' => ENNReal.ofReal
      (((prefixColorC r p : ℝ) - (r : ℝ) * m +
        (((s'.1.colors - (p ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1.colors : ℕ) : ℝ)) - m) ^ 2)
  have hFmeas : Measurable fun q :
      (Π _ : Finset.Iic r, UrnState × ℕ) × (UrnState × ℕ) => F q.1 q.2 :=
    Measurable.of_discrete
  have hnext := lintegral_trajFrom_next step s₀ r hFmeas
  have hae : (fun x : ℕ → UrnState × ℕ =>
        ENNReal.ofReal (((colorC x (r + 1) : ℝ) - ((r + 1 : ℕ) : ℝ) * m) ^ 2))
      =ᵐ[μ] fun x => F (Preorder.frestrictLe r x) (x (r + 1)) := by
    filter_upwards [urnTrajectory_ae_step ρ hρ ν] with x hx
    simp only [F]
    congr 1
    have hnat : colorC x (r + 1) =
        prefixColorC r (Preorder.frestrictLe r x) +
          ((x (r + 1)).1.colors - (x r).1.colors) := by
      rw [prefixColorC_restrictLe]
      dsimp [colorC]
      have h1 : (x r).1.colors ≤ (x (r + 1)).1.colors := (hx r).1
      have h0 : 1 ≤ (x r).1.colors := (x r).1.one_le
      omega
    rw [hnat, prefixColorC_restrictLe]
    simp only [Preorder.frestrictLe_apply]
    push_cast
    ring
  have hcond_le : ∀ x : ℕ → UrnState × ℕ,
      (∑' s' : UrnState × ℕ, step (x r) s' *
        F (Preorder.frestrictLe r x) s') ≤
      ENNReal.ofReal (((colorC x r : ℝ) - (r : ℝ) * m) ^ 2 + (m₂ + m ^ 2)) := by
    intro x
    let u := (x r).1
    let C : ℕ := colorC x r
    let A : ℝ := (C : ℝ) - (r : ℝ) * m
    have hbase : prefixColorC r (Preorder.frestrictLe r x) = C :=
      prefixColorC_restrictLe x r
    have hlastc : (Preorder.frestrictLe r x ⟨r, Finset.mem_Iic.mpr le_rfl⟩).1.colors =
        u.colors := by simp [u, Preorder.frestrictLe_apply]
    have hstepF : (∑' s' : UrnState × ℕ, step (x r) s' *
        F (Preorder.frestrictLe r x) s') =
        ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
          ENNReal.ofReal ((A + (((s'.1.colors - u.colors : ℕ) : ℝ)) - m) ^ 2) := by
      refine tsum_congr fun s' => ?_
      have hstep : step (x r) = urnStepPMF ρ hρ ν u := rfl
      have hFval : F (Preorder.frestrictLe r x) s' =
          ENNReal.ofReal ((A + (((s'.1.colors - u.colors : ℕ) : ℝ)) - m) ^ 2) := by
        simp only [F, hbase, hlastc, A, C]
      rw [hstep, hFval]
    rw [hstepF]
    have hbound := urnStepPMF_dev_sq_le ρ hρ ν u hmean hsecond hmean_top hsecond_top A
    exact hbound
  have htraj := urnTrajectory_eq_trajFrom' hρ ν
  dsimp [μ] at hae
  rw [htraj] at hae ⊢
  calc ∫⁻ x, ENNReal.ofReal
        (((colorC x (r + 1) : ℝ) - ((r + 1 : ℕ) : ℝ) * m) ^ 2)
        ∂(trajFrom step s₀)
      = ∫⁻ x, F (Preorder.frestrictLe r x) (x (r + 1))
          ∂(trajFrom step s₀) := lintegral_congr_ae hae
    _ = ∫⁻ x, (∑' s' : UrnState × ℕ, step (x r) s' *
          F (Preorder.frestrictLe r x) s') ∂(trajFrom step s₀) := by
        rw [hnext]
    _ ≤ ∫⁻ x, ENNReal.ofReal
          (((colorC x r : ℝ) - (r : ℝ) * m) ^ 2 + (m₂ + m ^ 2))
          ∂(trajFrom step s₀) :=
        lintegral_mono hcond_le
    _ = (∫⁻ x, ENNReal.ofReal
          (((colorC x r : ℝ) - (r : ℝ) * m) ^ 2) ∂(trajFrom step s₀)) +
          ENNReal.ofReal (m₂ + m ^ 2) := by
        have hpt : ∀ x : ℕ → UrnState × ℕ,
            ENNReal.ofReal (((colorC x r : ℝ) - (r : ℝ) * m) ^ 2 + (m₂ + m ^ 2)) =
              ENNReal.ofReal (((colorC x r : ℝ) - (r : ℝ) * m) ^ 2) +
                ENNReal.ofReal (m₂ + m ^ 2) := by
          intro x
          rw [ENNReal.ofReal_add (sq_nonneg _)
            (by linarith [leafSecondMoment_nonneg hsecond, sq_nonneg m])]
        simp_rw [hpt]
        have hmeas : Measurable fun x : ℕ → UrnState × ℕ =>
            ENNReal.ofReal (((colorC x r : ℝ) - (r : ℝ) * m) ^ 2) :=
          (measurable_of_countable (fun n : ℕ =>
            ENNReal.ofReal (((n : ℝ) - (r : ℝ) * m) ^ 2))).comp (measurable_colorC r)
        rw [lintegral_add_left (g := fun _ => ENNReal.ofReal (m₂ + m ^ 2)) hmeas]
        simp [lintegral_const, measure_univ]
    _ = (∫⁻ x, ENNReal.ofReal
          (((colorC x r : ℝ) - (r : ℝ) * m) ^ 2) ∂μ) +
          ENNReal.ofReal (m₂ + m ^ 2) := by
        rw [← htraj]


private lemma lintegral_colorC_dev_sq_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤) :
    ∀ r : ℕ,
      ∫⁻ x, ENNReal.ofReal
          (((colorC x r : ℝ) - (r : ℝ) * m) ^ 2) ∂(urnTrajectory ρ hρ ν)
        ≤ ENNReal.ofReal ((r : ℝ) * (m₂ + m ^ 2)) := by
  have hC_nonneg : 0 ≤ m₂ + m ^ 2 :=
    add_nonneg (leafSecondMoment_nonneg hsecond) (sq_nonneg m)
  intro r
  induction r with
  | zero =>
      have hae : ∀ᵐ x ∂(urnTrajectory ρ hρ ν),
          ENNReal.ofReal (((colorC x 0 : ℝ) - ((0 : ℕ) : ℝ) * m) ^ 2) = 0 := by
        filter_upwards [urnTrajectory_ae_zero ρ hρ ν] with x hx
        have hC : colorC x 0 = 0 := by simp [colorC, hx, initialUrn]
        simp [hC]
      rw [lintegral_congr_ae hae, lintegral_zero]
      simp
  | succ r ih =>
      have hstep := lintegral_colorC_dev_sq_succ_le ρ hρ ν hmean hsecond
        hmean_top hsecond_top r
      calc ∫⁻ x, ENNReal.ofReal
            (((colorC x (r + 1) : ℝ) - ((r + 1 : ℕ) : ℝ) * m) ^ 2)
              ∂(urnTrajectory ρ hρ ν)
          ≤ (∫⁻ x, ENNReal.ofReal
              (((colorC x r : ℝ) - (r : ℝ) * m) ^ 2)
                ∂(urnTrajectory ρ hρ ν)) + ENNReal.ofReal (m₂ + m ^ 2) := hstep
        _ ≤ ENNReal.ofReal ((r : ℝ) * (m₂ + m ^ 2)) + ENNReal.ofReal (m₂ + m ^ 2) :=
            add_le_add_left ih _
        _ = ENNReal.ofReal (((r + 1 : ℕ) : ℝ) * (m₂ + m ^ 2)) := by
            rw [← ENNReal.ofReal_add
              (mul_nonneg (Nat.cast_nonneg r) hC_nonneg) hC_nonneg]
            congr 1
            push_cast
            ring


private lemma colorC_exceed_checkpoint_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (N : ℕ) (hN : 0 < N) :
    (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ |
          (3 / 2 : ℝ) * m * (N : ℝ) < (colorC x N : ℝ)}
      ≤ 4 * (m₂ + m ^ 2) / (m ^ 2 * (N : ℝ)) := by
  classical
  let μ := urnTrajectory ρ hρ ν
  let E : Set (ℕ → UrnState × ℕ) :=
    {x | (3 / 2 : ℝ) * m * (N : ℝ) < (colorC x N : ℝ)}
  let C : ℝ := m₂ + m ^ 2
  have hC_nonneg : 0 ≤ C :=
    add_nonneg (leafSecondMoment_nonneg hsecond) (sq_nonneg m)
  let a : ℝ := (1 / 2) * m * (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha2_nonneg : 0 ≤ a ^ 2 := sq_nonneg a
  have hEmeas : MeasurableSet E := by
    have hset : E = (fun x : ℕ → UrnState × ℕ => colorC x N) ⁻¹'
        {n : ℕ | (3 / 2 : ℝ) * m * (N : ℝ) < (n : ℝ)} := rfl
    rw [hset]
    exact (measurable_colorC N) (MeasurableSet.of_discrete)
  have hpoint : ∀ x : ℕ → UrnState × ℕ,
      E.indicator (fun _ => ENNReal.ofReal (a ^ 2)) x ≤
        ENNReal.ofReal (((colorC x N : ℝ) - (N : ℝ) * m) ^ 2) := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdev : a < (colorC x N : ℝ) - (N : ℝ) * m := by
        have hx' : (3 / 2 : ℝ) * m * (N : ℝ) < (colorC x N : ℝ) := hx
        dsimp [a]
        linarith
      have hdev_pos : 0 ≤ (colorC x N : ℝ) - (N : ℝ) * m := le_of_lt (lt_trans ha_pos hdev)
      have hsq := pow_le_pow_left₀ ha_pos.le (le_of_lt hdev) 2
      simpa [pow_two] using hsq
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hconst_le : ENNReal.ofReal (a ^ 2) * μ E ≤
      ∫⁻ x, ENNReal.ofReal (((colorC x N : ℝ) - (N : ℝ) * m) ^ 2) ∂μ := by
    calc ENNReal.ofReal (a ^ 2) * μ E
        = ∫⁻ x, E.indicator (fun _ => ENNReal.ofReal (a ^ 2)) x ∂μ := by
          rw [lintegral_indicator_const hEmeas (ENNReal.ofReal (a ^ 2)), mul_comm]
      _ ≤ _ := lintegral_mono hpoint
  have hvar := lintegral_colorC_dev_sq_le ρ hρ ν hmean hsecond hmean_top hsecond_top N
  have hcomb : ENNReal.ofReal (a ^ 2) * μ E ≤
      ENNReal.ofReal ((N : ℝ) * C) := by
    calc ENNReal.ofReal (a ^ 2) * μ E
        ≤ ∫⁻ x, ENNReal.ofReal (((colorC x N : ℝ) - (N : ℝ) * m) ^ 2) ∂μ := hconst_le
      _ ≤ ENNReal.ofReal ((N : ℝ) * (m₂ + m ^ 2)) := hvar
      _ = ENNReal.ofReal ((N : ℝ) * C) := rfl
  have hrhs_nonneg : 0 ≤ (N : ℝ) * C := mul_nonneg hNpos.le hC_nonneg
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha2_nonneg,
    ENNReal.toReal_ofReal hrhs_nonneg] at hto
  have hmul : a ^ 2 * (μ E).toReal ≤ (N : ℝ) * C := hto
  have ha2pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
  have hbound : (μ E).toReal ≤ ((N : ℝ) * C) / a ^ 2 := by
    rw [le_div_iff₀ ha2pos]
    linarith
  have hdiv : ((N : ℝ) * C) / a ^ 2 =
      4 * (m₂ + m ^ 2) / (m ^ 2 * (N : ℝ)) := by
    dsimp [a, C]
    field_simp [hm.ne', hNpos.ne']
    ring
  have hres : (μ E).toReal ≤ 4 * (m₂ + m ^ 2) / (m ^ 2 * (N : ℝ)) :=
    hbound.trans_eq hdiv
  simpa [measureReal_def, μ, E] using hres


private lemma sum_fin_pow_half_le (K : ℕ) :
    (∑ j : Fin (K + 1), (1 / 2 : ℝ) ^ (j : ℕ)) ≤ 2 := by
  have hsumm : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hfin : (∑ j : Fin (K + 1), (1 / 2 : ℝ) ^ (j : ℕ)) =
      ∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ j := by
    simpa using (Fin.sum_univ_eq_sum_range (fun j : ℕ => (1 / 2 : ℝ) ^ j) (K + 1))
  rw [hfin]
  calc (∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ j)
      ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
        hsumm.sum_le_tsum (Finset.range (K + 1))
          (fun j _ => pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)
    _ = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)]
        norm_num


private lemma colorC_upper_tail_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) {R R2 : ℕ} (hR : 1 ≤ R) :
    (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ |
          ∃ r : ℕ, R ≤ r ∧ r ≤ R2 ∧ 3 * m * (r : ℝ) < (colorC x r : ℝ)}
      ≤ 8 * (m₂ + m ^ 2) / (m ^ 2 * (R : ℝ)) := by
  classical
  let μ := urnTrajectory ρ hρ ν
  let E : Set (ℕ → UrnState × ℕ) :=
    {x | ∃ r : ℕ, R ≤ r ∧ r ≤ R2 ∧ 3 * m * (r : ℝ) < (colorC x r : ℝ)}
  let MonoSet : Set (ℕ → UrnState × ℕ) :=
    {x | Monotone fun n : ℕ => colorC x n}
  have hae_mono : ∀ᵐ x ∂μ, x ∈ MonoSet := by
    filter_upwards [urnTrajectory_ae_step ρ hρ ν] with x hx
    refine monotone_nat_of_le_succ fun n => ?_
    dsimp [colorC]
    have hmono : (x n).1.colors ≤ (x (n + 1)).1.colors := (hx n).1
    have h1 : 1 ≤ (x n).1.colors := (x n).1.one_le
    omega
  have hmono_null : μ MonoSetᶜ = 0 := by
    change μ {x : ℕ → UrnState × ℕ | ¬ x ∈ MonoSet} = 0
    rw [← ae_iff]
    exact hae_mono
  have hpow_tend : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨K, hKreal⟩ :=
    (hpow_tend.eventually (eventually_gt_atTop (R2 : ℝ))).exists
  have hK : R2 < 2 ^ K := by exact_mod_cast hKreal
  let N : ℕ → ℕ := fun j => R * 2 ^ j
  let U : ℕ → Set (ℕ → UrnState × ℕ) := fun j =>
    {x | (3 / 2 : ℝ) * m * (N j : ℝ) < (colorC x (N j) : ℝ)}
  have hUmeas : ∀ j : ℕ, MeasurableSet (U j) := by
    intro j
    have hset : U j = (fun x : ℕ → UrnState × ℕ => colorC x (N j)) ⁻¹'
        {n : ℕ | (3 / 2 : ℝ) * m * (N j : ℝ) < (n : ℝ)} := rfl
    rw [hset]
    exact (measurable_colorC (N j)) (MeasurableSet.of_discrete)
  have hcover : E ⊆ (⋃ j : Fin (K + 1), U (j : ℕ)) ∪ MonoSetᶜ := by
    intro x hx
    by_cases hmono : x ∈ MonoSet
    · left
      rcases hx with ⟨r, hRr, hrR2, hcr⟩
      have hpow_le : 2 ^ K ≤ R * 2 ^ K := by
        calc 2 ^ K = 1 * 2 ^ K := (one_mul _).symm
          _ ≤ R * 2 ^ K := Nat.mul_le_mul_right (2 ^ K) hR
      have hKmem : r ≤ N K := by
        dsimp [N]
        exact le_trans (le_trans hrR2 (le_of_lt hK)) hpow_le
      have hex : ∃ j : ℕ, r ≤ N j := ⟨K, hKmem⟩
      let j := Nat.find hex
      have hjle : j ≤ K := Nat.find_le hKmem
      have hjlt : j < K + 1 := Nat.lt_succ_of_le hjle
      refine Set.mem_iUnion.mpr ⟨⟨j, hjlt⟩, ?_⟩
      have hspec : r ≤ N j := Nat.find_spec hex
      have hNle2r : N j ≤ 2 * r := by
        by_cases hj0 : j = 0
        · rw [hj0]
          have hN0 : N 0 = R := by simp [N]
          omega
        · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
          have hprevnot : ¬ r ≤ N (j - 1) :=
            Nat.find_min hex (Nat.sub_one_lt hjpos.ne')
          have hprevlt : N (j - 1) < r := Nat.lt_of_not_ge hprevnot
          have hNeq : N j = 2 * N (j - 1) := by
            dsimp [N]
            have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
              conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
              ring
            rw [hpow]
            ring
          rw [hNeq]
          omega
      have hNreal : (N j : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hNle2r
      have hhalf : (3 / 2 : ℝ) * m * (N j : ℝ) ≤ 3 * m * (r : ℝ) := by
        calc (3 / 2 : ℝ) * m * (N j : ℝ)
            = (3 * m / 2) * (N j : ℝ) := by ring
          _ ≤ (3 * m / 2) * (2 * (r : ℝ)) := by
              refine mul_le_mul_of_nonneg_left hNreal ?_
              positivity
          _ = 3 * m * (r : ℝ) := by ring
      have hmono_le : colorC x r ≤ colorC x (N j) := hmono hspec
      have hcolor_le : (colorC x r : ℝ) ≤ (colorC x (N j) : ℝ) := by exact_mod_cast hmono_le
      change (3 / 2 : ℝ) * m * (N j : ℝ) < (colorC x (N j) : ℝ)
      exact lt_of_le_of_lt hhalf (lt_of_lt_of_le hcr hcolor_le)
    · exact Or.inr hmono
  have hE_le_union : μ E ≤ μ (⋃ j : Fin (K + 1), U (j : ℕ)) := by
    have h1 : μ E ≤ μ ((⋃ j : Fin (K + 1), U (j : ℕ)) ∪ MonoSetᶜ) :=
      measure_mono hcover
    have h2 : μ ((⋃ j : Fin (K + 1), U (j : ℕ)) ∪ MonoSetᶜ) ≤
        μ (⋃ j : Fin (K + 1), U (j : ℕ)) + μ MonoSetᶜ := measure_union_le _ _
    simpa [hmono_null] using h1.trans h2
  let C : ℝ := m₂ + m ^ 2
  have hC_nonneg : 0 ≤ C :=
    add_nonneg (leafSecondMoment_nonneg hsecond) (sq_nonneg m)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hsumU : μ (⋃ j : Fin (K + 1), U (j : ℕ)) ≤
      ENNReal.ofReal (8 * (m₂ + m ^ 2) / (m ^ 2 * (R : ℝ))) := by
    have hstep1 : μ (⋃ j : Fin (K + 1), U (j : ℕ)) ≤
        ∑ j : Fin (K + 1), ENNReal.ofReal
          (4 * (m₂ + m ^ 2) / (m ^ 2 * ((N (j : ℕ) : ℕ) : ℝ))) := by
      calc μ (⋃ j : Fin (K + 1), U (j : ℕ))
          ≤ ∑' j : Fin (K + 1), μ (U (j : ℕ)) := measure_iUnion_le _
        _ = ∑ j : Fin (K + 1), μ (U (j : ℕ)) := by rw [tsum_fintype]
        _ ≤ ∑ j : Fin (K + 1), ENNReal.ofReal
              (4 * (m₂ + m ^ 2) / (m ^ 2 * ((N (j : ℕ) : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hNpos : 0 < N (j : ℕ) := by
              dsimp [N]
              positivity
            have hreal := colorC_exceed_checkpoint_le ρ hρ ν hmean hsecond
              hmean_top hsecond_top hm (N (j : ℕ)) hNpos
            have hreal' : μ.real (U (j : ℕ)) ≤
                4 * (m₂ + m ^ 2) / (m ^ 2 * ((N (j : ℕ) : ℕ) : ℝ)) := by
              simpa [U, μ] using hreal
            have hfin : μ (U (j : ℕ)) ≠ ⊤ := measure_ne_top _ _
            rw [← ENNReal.ofReal_toReal hfin]
            exact ENNReal.ofReal_le_ofReal hreal'
    refine hstep1.trans ?_
    have hsum_nonneg : ∀ j : Fin (K + 1),
        0 ≤ 4 * (m₂ + m ^ 2) / (m ^ 2 * ((N (j : ℕ) : ℕ) : ℝ)) := by
      intro j
      have hNpos : (0 : ℝ) < ((N (j : ℕ) : ℕ) : ℝ) := by
        have : 0 < N (j : ℕ) := by dsimp [N]; positivity
        exact_mod_cast this
      have hm2pos : 0 < m ^ 2 := sq_pos_of_pos hm
      exact div_nonneg (mul_nonneg (by norm_num) hC_nonneg) (mul_pos hm2pos hNpos).le
    rw [show (∑ j : Fin (K + 1), ENNReal.ofReal
          (4 * (m₂ + m ^ 2) / (m ^ 2 * ((N (j : ℕ) : ℕ) : ℝ))))
        = ENNReal.ofReal (∑ j : Fin (K + 1),
            4 * (m₂ + m ^ 2) / (m ^ 2 * ((N (j : ℕ) : ℕ) : ℝ))) from
          (ENNReal.ofReal_sum_of_nonneg (fun j _ => hsum_nonneg j)).symm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgeom := sum_fin_pow_half_le K
    have hcalc : (∑ j : Fin (K + 1),
          4 * (m₂ + m ^ 2) / (m ^ 2 * ((N (j : ℕ) : ℕ) : ℝ)))
        = (4 * (m₂ + m ^ 2) / (m ^ 2 * (R : ℝ))) *
            ∑ j : Fin (K + 1), (1 / 2 : ℝ) ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [N]
      have hcast : ((R * 2 ^ (j : ℕ) : ℕ) : ℝ) =
          (R : ℝ) * (2 : ℝ) ^ (j : ℕ) := by
        push_cast
        rfl
      rw [hcast]
      have hpow : (2 : ℝ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hmne : m ≠ 0 := ne_of_gt hm
      calc 4 * (m₂ + m ^ 2) /
            (m ^ 2 * ((R : ℝ) * (2 : ℝ) ^ (j : ℕ)))
          = (4 * (m₂ + m ^ 2) / (m ^ 2 * (R : ℝ))) *
              ((2 : ℝ) ^ (j : ℕ))⁻¹ := by
              field_simp [hmne, hRpos.ne', hpow]
        _ = (4 * (m₂ + m ^ 2) / (m ^ 2 * (R : ℝ))) *
              (1 / 2 : ℝ) ^ (j : ℕ) := by
              congr 1
              rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
    rw [hcalc]
    have hfactor_nonneg : 0 ≤ 4 * (m₂ + m ^ 2) / (m ^ 2 * (R : ℝ)) := by
      apply div_nonneg (mul_nonneg (by norm_num) hC_nonneg)
      exact (mul_pos (sq_pos_of_pos hm) hRpos).le
    calc (4 * (m₂ + m ^ 2) / (m ^ 2 * (R : ℝ))) *
          ∑ j : Fin (K + 1), (1 / 2 : ℝ) ^ (j : ℕ)
        ≤ (4 * (m₂ + m ^ 2) / (m ^ 2 * (R : ℝ))) * 2 :=
          mul_le_mul_of_nonneg_left hgeom hfactor_nonneg
      _ = 8 * (m₂ + m ^ 2) / (m ^ 2 * (R : ℝ)) := by ring
  have hE_bound : μ E ≤ ENNReal.ofReal (8 * (m₂ + m ^ 2) / (m ^ 2 * (R : ℝ))) :=
    hE_le_union.trans hsumU
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_bound
  have hB_nonneg : 0 ≤ 8 * (m₂ + m ^ 2) / (m ^ 2 * (R : ℝ)) := by
    refine div_nonneg (mul_nonneg (by norm_num) hC_nonneg) ?_
    exact (mul_pos (sq_pos_of_pos hm) hRpos).le
  rw [ENNReal.toReal_ofReal hB_nonneg] at hto
  simpa [measureReal_def, μ, E] using hto


private def AvoidTR (R : ℕ → UrnState × ℕ → UrnState × ℕ → Prop)
    (start T : ℕ) (x : ℕ → UrnState × ℕ) : Prop :=
  ∀ t < T, ¬ R (start + t) (x t) (x (t + 1))

private lemma measurableSet_avoidTR (R : ℕ → UrnState × ℕ → UrnState × ℕ → Prop)
    (hR : ∀ t, MeasurableSet {p : (UrnState × ℕ) × (UrnState × ℕ) | R t p.1 p.2})
    (start T : ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ | AvoidTR R start T x} := by
  have hset : {x : ℕ → UrnState × ℕ | AvoidTR R start T x} =
      ⋂ t : Fin T, (fun x : ℕ → UrnState × ℕ => (x t.val, x (t.val + 1))) ⁻¹'
        {p : (UrnState × ℕ) × (UrnState × ℕ) | ¬ R (start + t.val) p.1 p.2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, AvoidTR]
    constructor
    · intro h i
      exact h i.val i.isLt
    · intro h t ht
      exact h ⟨t, ht⟩
  rw [hset]
  refine MeasurableSet.iInter fun t => ?_
  exact (measurable_pi_apply t.val).prodMk (measurable_pi_apply (t.val + 1))
    (hR (start + t.val)).compl

private lemma trajFrom_avoid_time_le_prod {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (R : ℕ → UrnState × ℕ → UrnState × ℕ → Prop) [∀ t, DecidableRel (R t)]
    (hR : ∀ t, MeasurableSet {p : (UrnState × ℕ) × (UrnState × ℕ) | R t p.1 p.2})
    (δ : ℕ → ℝ≥0∞) (hδtop : ∀ t, δ t ≠ ⊤)
    (hOne : ∀ (t : ℕ) (s : UrnState × ℕ), δ t ≤
      ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν s.1 s' *
        (if R t s s' then (1 : ℝ≥0∞) else 0)) :
    ∀ (T start : ℕ) (s₀ : UrnState × ℕ),
      (trajFrom (fun p : UrnState × ℕ => urnStepPMF ρ hρ ν p.1) s₀)
          {x : ℕ → UrnState × ℕ | AvoidTR R start T x}
        ≤ ∏ t ∈ Finset.range T, (1 - δ (start + t)) := by
  classical
  intro T
  induction T with
  | zero =>
      intro start s₀
      have hset : {x : ℕ → UrnState × ℕ | AvoidTR R start 0 x} = Set.univ := by
        ext x; simp [AvoidTR]
      rw [hset, measure_univ, Finset.prod_range_zero]
  | succ T ih =>
      intro start s₀
      let step : UrnState × ℕ → PMF (UrnState × ℕ) :=
        fun p => urnStepPMF ρ hρ ν p.1
      have hmeas : MeasurableSet
          {x : ℕ → UrnState × ℕ | AvoidTR R start (T + 1) x} :=
        measurableSet_avoidTR R hR start (T + 1)
      have hmeasT : MeasurableSet
          {x : ℕ → UrnState × ℕ | AvoidTR R (start + 1) T x} :=
        measurableSet_avoidTR R hR (start + 1) T
      have h1 : (trajFrom step s₀) {x : ℕ → UrnState × ℕ | AvoidTR R start (T + 1) x} =
          ∫⁻ x, ({x : ℕ → UrnState × ℕ | AvoidTR R start (T + 1) x}.indicator
            (fun _ => (1 : ℝ≥0∞))) x ∂(trajFrom step s₀) :=
        (lintegral_indicator_one hmeas).symm
      rw [h1]
      rw [lintegral_trajFrom step s₀ (Measurable.indicator measurable_const hmeas)]
      have hterm : ∀ s₁ : UrnState × ℕ,
          step s₀ s₁ *
            (∫⁻ y, ({x : ℕ → UrnState × ℕ | AvoidTR R start (T + 1) x}.indicator
              (fun _ => (1 : ℝ≥0∞))) (mcCons s₀ y) ∂(trajFrom step s₁)) ≤
          step s₀ s₁ * (if ¬ R start s₀ s₁ then
              (∏ t ∈ Finset.range T, (1 - δ (start + 1 + t))) else 0) := by
        intro s₁
        by_cases hsp : step s₀ s₁ = 0
        · simp only [hsp, zero_mul, le_refl]
        · have hae := trajFrom_ae_zero step s₁
          by_cases hRss : R start s₀ s₁
          · have hzero : ∀ᵐ y ∂(trajFrom step s₁),
                ({x : ℕ → UrnState × ℕ | AvoidTR R start (T + 1) x}.indicator
                  (fun _ => (1 : ℝ≥0∞))) (mcCons s₀ y) = 0 := by
              filter_upwards [hae] with y hy
              have hnot : mcCons s₀ y ∉
                  {x : ℕ → UrnState × ℕ | AvoidTR R start (T + 1) x} := by
                intro hA
                have h0 := hA 0 (Nat.zero_lt_succ T)
                apply h0
                rw [show mcCons s₀ y 0 = s₀ from rfl,
                  show mcCons s₀ y 1 = y 0 from rfl, hy]
                exact hRss
              rw [Set.indicator_of_notMem hnot]
            have hint0 : (∫⁻ y, ({x : ℕ → UrnState × ℕ |
                  AvoidTR R start (T + 1) x}.indicator
                  (fun _ => (1 : ℝ≥0∞))) (mcCons s₀ y) ∂(trajFrom step s₁)) = 0 := by
              rw [lintegral_congr_ae hzero, lintegral_zero]
            have hrhs0 : (if ¬ R start s₀ s₁ then
                (∏ t ∈ Finset.range T, (1 - δ (start + 1 + t))) else 0) = 0 := by
              rw [ite_eq_right (by simpa using hRss)]
            rw [hint0, hrhs0]
          · have hEq : (∫⁻ y, ({x : ℕ → UrnState × ℕ |
                  AvoidTR R start (T + 1) x}.indicator
                  (fun _ => (1 : ℝ≥0∞))) (mcCons s₀ y) ∂(trajFrom step s₁)) =
                  (trajFrom step s₁)
                    {y : ℕ → UrnState × ℕ | AvoidTR R (start + 1) T y} := by
              rw [← lintegral_indicator_one hmeasT]
              refine lintegral_congr_ae ?_
              filter_upwards [hae] with y hy
              have heq : AvoidTR R start (T + 1) (mcCons s₀ y) ↔
                    AvoidTR R (start + 1) T y := by
                constructor
                · intro hA t ht
                  have ht' : t + 1 < T + 1 := by omega
                  have hh := hA (t + 1) ht'
                  simpa [mcCons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
                · intro hT t ht
                  cases t with
                  | zero =>
                      change ¬ R (start + 0) s₀ (y 0)
                      rw [show y 0 = s₁ from hy]
                      simpa using hRss
                  | succ t =>
                      have htT : t < T := by omega
                      have hh := hT t htT
                      simpa [mcCons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
              by_cases hTry : AvoidTR R (start + 1) T y
              · have hmem1 : mcCons s₀ y ∈
                    {x : ℕ → UrnState × ℕ | AvoidTR R start (T + 1) x} :=
                  heq.mpr hTry
                have hmem2 : y ∈ {y : ℕ → UrnState × ℕ | AvoidTR R (start + 1) T y} :=
                  hTry
                rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
                simp
              · have hnotmem1 : mcCons s₀ y ∉
                    {x : ℕ → UrnState × ℕ | AvoidTR R start (T + 1) x} :=
                  fun h => hTry (heq.mp h)
                have hnotmem2 : y ∉ {y : ℕ → UrnState × ℕ | AvoidTR R (start + 1) T y} :=
                  hTry
                rw [Set.indicator_of_notMem hnotmem1,
                  Set.indicator_of_notMem hnotmem2]
            have hrhs : (if ¬ R start s₀ s₁ then
                (∏ t ∈ Finset.range T, (1 - δ (start + 1 + t))) else 0) =
                (∏ t ∈ Finset.range T, (1 - δ (start + 1 + t))) := by
              rw [ite_eq_left (by simpa using hRss)]
            rw [hEq, hrhs]
            exact mul_le_mul_right (ih (start + 1) s₁) (step s₀ s₁)
      have hsum_le : (∑' s₁ : UrnState × ℕ,
            step s₀ s₁ *
              (∫⁻ y, ({x : ℕ → UrnState × ℕ | AvoidTR R start (T + 1) x}.indicator
                (fun _ => (1 : ℝ≥0∞))) (mcCons s₀ y) ∂(trajFrom step s₁))) ≤
          ∑' s₁ : UrnState × ℕ,
            step s₀ s₁ * (if ¬ R start s₀ s₁ then
              (∏ t ∈ Finset.range T, (1 - δ (start + 1 + t))) else 0) :=
        tsum_le_tsum hterm
      refine hsum_le.trans ?_
      let P : ℝ≥0∞ := ∏ t ∈ Finset.range T, (1 - δ (start + 1 + t))
      have hstep : ∀ s₁ : UrnState × ℕ,
          step s₀ s₁ * (if ¬ R start s₀ s₁ then P else 0) =
            (step s₀ s₁ * (if ¬ R start s₀ s₁ then (1 : ℝ≥0∞) else 0)) * P := by
        intro s₁
        by_cases hRss : R start s₀ s₁
        · rw [ite_eq_right (by simpa using hRss), ite_eq_right (by simpa using hRss),
            mul_zero, zero_mul]
        · have hnot : ¬ R start s₀ s₁ := hRss
          rw [ite_eq_left hnot, ite_eq_left hnot, mul_one]
      rw [tsum_congr hstep, ENNReal.tsum_mul_right]
      have hA := hOne start s₀
      have hsplit : (1 : ℝ≥0∞) =
          (∑' s₁ : UrnState × ℕ,
            step s₀ s₁ * (if R start s₀ s₁ then (1 : ℝ≥0∞) else 0)) +
          (∑' s₁ : UrnState × ℕ,
            step s₀ s₁ * (if ¬ R start s₀ s₁ then (1 : ℝ≥0∞) else 0)) := by
        rw [← tsum_add]
        have hstep_all : (∑' s₁ : UrnState × ℕ, step s₀ s₁) = 1 :=
          (step s₀).tsum_coe
        rw [← hstep_all]
        refine tsum_congr fun s₁ => ?_
        by_cases h : R start s₀ s₁ <;> simp [h]
      have hB_le : (∑' s₁ : UrnState × ℕ,
            step s₀ s₁ * (if ¬ R start s₀ s₁ then (1 : ℝ≥0∞) else 0)) ≤ 1 - δ start := by
        refine ENNReal.le_sub_of_add_le_right (hδtop start) ?_
        calc (∑' s₁ : UrnState × ℕ,
              step s₀ s₁ * (if ¬ R start s₀ s₁ then (1 : ℝ≥0∞) else 0)) + δ start
            = δ start + (∑' s₁ : UrnState × ℕ,
              step s₀ s₁ * (if ¬ R start s₀ s₁ then (1 : ℝ≥0∞) else 0)) := add_comm _ _
          _ ≤ (∑' s₁ : UrnState × ℕ,
              step s₀ s₁ * (if R start s₀ s₁ then (1 : ℝ≥0∞) else 0)) +
              (∑' s₁ : UrnState × ℕ,
                step s₀ s₁ * (if ¬ R start s₀ s₁ then (1 : ℝ≥0∞) else 0)) :=
              add_le_add_left hA _
          _ = 1 := hsplit.symm
      have hprod : (1 - δ start) * P =
          ∏ t ∈ Finset.range (T + 1), (1 - δ (start + t)) := by
        rw [Finset.prod_range_succ']
        have hP : (∏ t ∈ Finset.range T, (1 - δ (start + (t + 1)))) = P := by
          refine Finset.prod_congr rfl fun t ht => ?_
          have harg : start + (t + 1) = start + 1 + t := by omega
          rw [harg]
        rw [hP]
        have h0 : (1 - δ (start + 0)) = 1 - δ start := by simp
        rw [h0, mul_comm]
      calc (∑' s₁ : UrnState × ℕ,
            step s₀ s₁ * (if ¬ R start s₀ s₁ then (1 : ℝ≥0∞) else 0)) * P
          ≤ (1 - δ start) * P := mul_le_mul_left hB_le P
        _ = ∏ t ∈ Finset.range (T + 1), (1 - δ (start + t)) := hprod


private lemma urnStepPMF_badStep_ge (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {m : ℝ} (hm : 0 ≤ m) (t : ℕ) (s : UrnState × ℕ) :
    ENNReal.ofReal (ρ / (ρ + 3 * m * ((t + 1 : ℕ) : ℝ))) ≤
      ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν s.1 s' *
        (if s'.2 = 0 ∨ 3 * m * ((t + 1 : ℕ) : ℝ) <
            (((s'.1.colors - 1 : ℕ) : ℝ)) then (1 : ℝ≥0∞) else 0) := by
  classical
  let B : ℝ := 3 * m * ((t + 1 : ℕ) : ℝ)
  have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
  have hdenB : 0 < ρ + B := by linarith
  rw [tsum_urnStepPMF_mul]
  have hinner_ge : ∀ j : ℕ,
      ENNReal.ofReal (ρ / (ρ + B)) ≤
        ∑ c : Fin (addColors j s.1).colors,
          urnDraw ρ hρ (addColors j s.1) c *
            (if c.val = 0 ∨ B < (((addColors j s.1).colors - 1 : ℕ) : ℝ)
              then (1 : ℝ≥0∞) else 0) := by
    intro j
    let Cj : ℕ := (addColors j s.1).colors - 1
    have hnum_le_one : ρ / (ρ + B) ≤ 1 := by
      rw [div_le_one hdenB]
      linarith
    by_cases hBlt : B < (Cj : ℝ)
    · have hsum_one : (∑ c : Fin (addColors j s.1).colors,
          urnDraw ρ hρ (addColors j s.1) c *
            (if c.val = 0 ∨ B < (((addColors j s.1).colors - 1 : ℕ) : ℝ)
              then (1 : ℝ≥0∞) else 0)) = 1 := by
        have hterm : ∀ c : Fin (addColors j s.1).colors,
            urnDraw ρ hρ (addColors j s.1) c *
              (if c.val = 0 ∨ B < (((addColors j s.1).colors - 1 : ℕ) : ℝ)
                then (1 : ℝ≥0∞) else 0) = urnDraw ρ hρ (addColors j s.1) c := by
          intro c
          have hcond : c.val = 0 ∨ B < (((addColors j s.1).colors - 1 : ℕ) : ℝ) :=
            Or.inr (by simpa [Cj] using hBlt)
          rw [ite_eq_left hcond, mul_one]
        rw [Finset.sum_congr rfl fun c _ => hterm c]
        have hts := (urnDraw ρ hρ (addColors j s.1)).tsum_coe
        rwa [tsum_fintype] at hts
      rw [hsum_one, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hnum_le_one
    · have hCj_le_B : (Cj : ℝ) ≤ B := le_of_not_gt hBlt
      have hsize : 0 < (addColors j s.1).colors := (addColors j s.1).one_le
      let c0 : Fin (addColors j s.1).colors := ⟨0, hsize⟩
      have hsum_zero : (∑ c : Fin (addColors j s.1).colors,
          urnDraw ρ hρ (addColors j s.1) c *
            (if c.val = 0 ∨ B < (((addColors j s.1).colors - 1 : ℕ) : ℝ)
              then (1 : ℝ≥0∞) else 0)) =
          urnDraw ρ hρ (addColors j s.1) c0 := by
        rw [Finset.sum_eq_single c0]
        · have hcond : c0.val = 0 ∨ B < (((addColors j s.1).colors - 1 : ℕ) : ℝ) :=
            Or.inl rfl
          rw [ite_eq_left hcond, mul_one]
        · intro c _ hc
          have hcval : c.val ≠ 0 := by
            intro h0
            apply hc
            exact Fin.ext (by simpa [c0] using h0)
          have hnot : ¬ (c.val = 0 ∨ B < (((addColors j s.1).colors - 1 : ℕ) : ℝ)) := by
            rintro (h | h)
            · exact hcval h
            · exact hBlt (by simpa [Cj] using h)
          rw [ite_eq_right hnot, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_univ c0) hnot
      rw [hsum_zero]
      have hdenCj : 0 < ρ + (Cj : ℝ) := by
        have hCjnonneg : (0 : ℝ) ≤ (Cj : ℝ) := Nat.cast_nonneg _
        linarith
      rw [urnDraw_zero, urnTotal_eq_ofReal ρ hρ (addColors j s.1)]
      change ENNReal.ofReal (ρ / (ρ + B)) ≤
        ENNReal.ofReal ρ / ENNReal.ofReal (ρ + (Cj : ℝ))
      rw [← ENNReal.ofReal_div_of_pos hdenCj]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdenle : ρ + (Cj : ℝ) ≤ ρ + B := by linarith
      exact div_le_div_of_nonneg_left hρ.le hdenCj hdenle
  have htsum := tsum_le_tsum (fun j : ℕ =>
    mul_le_mul_right (hinner_ge j) (ν j))
  calc ENNReal.ofReal (ρ / (ρ + B))
      = ∑' j : ℕ, ν j * ENNReal.ofReal (ρ / (ρ + B)) := by
        rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
    _ ≤ ∑' j : ℕ, ν j *
          ∑ c : Fin (addColors j s.1).colors,
            urnDraw ρ hρ (addColors j s.1) c *
              (if c.val = 0 ∨ B < (((addColors j s.1).colors - 1 : ℕ) : ℝ)
                then (1 : ℝ≥0∞) else 0) := htsum


private lemma one_sub_div_le_exp {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x)
    (hcx : c / x < 1) :
    1 - c / x ≤ Real.exp (c * Real.log x - c * Real.log (x + 1)) := by
  have hpos : 0 < 1 - c / x := by
    have : 0 < 1 - c / x := sub_pos.mpr hcx
    exact this
  have hlog1 : Real.log (1 - c / x) ≤ -(c / x) := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlog2 : Real.log (1 + 1 / x) ≤ 1 / x := by
    have hx2 : 0 < 1 + 1 / x := by positivity
    have h := Real.log_le_sub_one_of_pos hx2
    linarith
  have hclog2 : c * Real.log (1 + 1 / x) ≤ c * (1 / x) :=
    mul_le_mul_of_nonneg_left hlog2 hc
  have hdivlog : Real.log (1 + 1 / x) = Real.log (x + 1) - Real.log x := by
    rw [show 1 + 1 / x = (x + 1) / x by field_simp [hx.ne']]
    exact Real.log_div (by linarith) hx.ne'
  have hlogle : Real.log (1 - c / x) ≤ c * Real.log x - c * Real.log (x + 1) := by
    rw [hdivlog] at hclog2
    have hdiv_eq : c / x = c * (1 / x) := by ring
    have hlog1' : Real.log (1 - c * (1 / x)) ≤ -(c * (1 / x)) := by
      simpa [hdiv_eq] using hlog1
    have hneg : -(c * (1 / x)) ≤ -(c * (Real.log (x + 1) - Real.log x)) :=
      neg_le_neg hclog2
    have htarget : -(c * (Real.log (x + 1) - Real.log x)) =
        c * Real.log x - c * Real.log (x + 1) := by ring
    rw [htarget] at hneg
    have hchain := le_trans hlog1' hneg
    simpa [hdiv_eq] using hchain
  calc 1 - c / x = Real.exp (Real.log (1 - c / x)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (c * Real.log x - c * Real.log (x + 1)) :=
        Real.exp_le_exp.mpr hlogle

private lemma prod_one_sub_div_le_exp {c : ℝ} (hc : 0 ≤ c) {R T : ℕ}
    (hsmall : c / ((R + 1 : ℕ) : ℝ) < 1) :
    (∏ q ∈ Finset.range T, (1 - c / ((R + q + 1 : ℕ) : ℝ)))
      ≤ Real.exp (-c * Real.log (((R + T + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ))) := by
  have hstep_all : ∀ q : ℕ,
      (1 - c / ((R + q + 1 : ℕ) : ℝ)) ≤
        Real.exp (c * Real.log ((R + q + 1 : ℕ) : ℝ) -
          c * Real.log ((R + q + 2 : ℕ) : ℝ)) := by
    intro q
    have hRpos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
    have hRle : ((R + 1 : ℕ) : ℝ) ≤ ((R + q + 1 : ℕ) : ℝ) := by
      push_cast
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      linarith
    have hxpos : (0 : ℝ) < ((R + q + 1 : ℕ) : ℝ) := lt_of_lt_of_le hRpos hRle
    have hcx : c / ((R + q + 1 : ℕ) : ℝ) < 1 := by
      calc c / ((R + q + 1 : ℕ) : ℝ)
          ≤ c / ((R + 1 : ℕ) : ℝ) := by
            exact div_le_div_of_nonneg_left hc hRpos hRle
        _ < 1 := hsmall
    have hcast : ((R + q + 2 : ℕ) : ℝ) = ((R + q + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    have hstepx := one_sub_div_le_exp hc hxpos hcx
    rw [hcast]
    exact hstepx
  have hf_nonneg : ∀ q : ℕ, 0 ≤ 1 - c / ((R + q + 1 : ℕ) : ℝ) := by
    intro q
    have hRpos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
    have hRle : ((R + 1 : ℕ) : ℝ) ≤ ((R + q + 1 : ℕ) : ℝ) := by
      push_cast
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      linarith
    have hxpos : (0 : ℝ) < ((R + q + 1 : ℕ) : ℝ) := lt_of_lt_of_le hRpos hRle
    have hcx : c / ((R + q + 1 : ℕ) : ℝ) < 1 := by
      calc c / ((R + q + 1 : ℕ) : ℝ) ≤ c / ((R + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hc hRpos hRle
        _ < 1 := hsmall
    exact sub_nonneg.mpr (le_of_lt hcx)
  have hprod_le : (∏ q ∈ Finset.range T, (1 - c / ((R + q + 1 : ℕ) : ℝ)))
      ≤ ∏ q ∈ Finset.range T,
          Real.exp (c * Real.log ((R + q + 1 : ℕ) : ℝ) -
            c * Real.log ((R + q + 2 : ℕ) : ℝ)) := by
    induction T with
    | zero => simp
    | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hgm : 0 ≤ ∏ q ∈ Finset.range m,
            Real.exp (c * Real.log ((R + q + 1 : ℕ) : ℝ) -
              c * Real.log ((R + q + 2 : ℕ) : ℝ)) :=
          Finset.prod_nonneg fun q _ => (Real.exp_pos _).le
        exact mul_le_mul ih (hstep_all m) (hf_nonneg m) hgm
  refine hprod_le.trans ?_
  rw [← Real.exp_sum]
  have htele : (∑ q ∈ Finset.range T,
      (c * Real.log ((R + q + 1 : ℕ) : ℝ) -
        c * Real.log ((R + q + 2 : ℕ) : ℝ)))
      = -c * Real.log (((R + T + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ)) := by
    let f : ℕ → ℝ := fun n => c * Real.log (((R + 1 + n : ℕ) : ℝ))
    have hterm : ∀ q : ℕ,
        c * Real.log ((R + q + 1 : ℕ) : ℝ) -
          c * Real.log ((R + q + 2 : ℕ) : ℝ) = f q - f (q + 1) := by
      intro q
      dsimp [f]
      have h1 : R + 1 + q = R + q + 1 := by omega
      have h2 : R + 1 + (q + 1) = R + q + 2 := by omega
      rw [h1, h2]
    calc (∑ q ∈ Finset.range T,
          (c * Real.log ((R + q + 1 : ℕ) : ℝ) -
            c * Real.log ((R + q + 2 : ℕ) : ℝ)))
        = ∑ q ∈ Finset.range T, (f q - f (q + 1)) :=
          Finset.sum_congr rfl fun q _ => hterm q
      _ = f 0 - f T := Finset.sum_range_sub' f T
      _ = c * Real.log ((R + 1 : ℕ) : ℝ) -
            c * Real.log ((R + T + 1 : ℕ) : ℝ) := by
          dsimp [f]
          have h0 : R + 1 + 0 = R + 1 := by omega
          have hT : R + 1 + T = R + T + 1 := by omega
          rw [h0, hT]
      _ = -c * Real.log (((R + T + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ)) := by
          have hpos1 : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
          have hpos2 : (0 : ℝ) < ((R + T + 1 : ℕ) : ℝ) := by positivity
          rw [Real.log_div hpos2.ne' hpos1.ne']
          ring
  rw [htele]


private lemma prod_range_le_of_nonneg_le {f g : ℕ → ℝ}
    (hf0 : ∀ q, 0 ≤ f q) (hfg : ∀ q, f q ≤ g q) :
    ∀ T : ℕ, (∏ q ∈ Finset.range T, f q) ≤ ∏ q ∈ Finset.range T, g q := by
  intro T
  induction T with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hgm : 0 ≤ ∏ q ∈ Finset.range m, g q :=
        Finset.prod_nonneg fun q _ => le_trans (hf0 q) (hfg q)
      exact mul_le_mul ih (hfg m) (hf0 m) hgm

private lemma nozero_color_avoid_tail_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {m : ℝ} (hm : 0 < m) {R R2 : ℕ} (hR : 1 ≤ R) (hRR2 : R ≤ R2)
    (hRbig : ρ / (3 * m) ≤ (R : ℝ)) :
    (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ |
          AvoidTR (fun t _s s' =>
            s'.2 = 0 ∨ 3 * m * ((t + 1 : ℕ) : ℝ) <
              (((s'.1.colors - 1 : ℕ) : ℝ))) R (R2 - R) (mcDrop R x)}
      ≤ Real.exp (-(ρ / (6 * m)) *
          Real.log (((R2 + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ))) := by
  classical
  let μ := urnTrajectory ρ hρ ν
  let Rrel : ℕ → UrnState × ℕ → UrnState × ℕ → Prop := fun t _s s' =>
    s'.2 = 0 ∨ 3 * m * ((t + 1 : ℕ) : ℝ) < (((s'.1.colors - 1 : ℕ) : ℝ))
  let δ : ℕ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (ρ / (ρ + 3 * m * ((t + 1 : ℕ) : ℝ)))
  have hRmeas : ∀ t : ℕ,
      MeasurableSet {p : (UrnState × ℕ) × (UrnState × ℕ) | Rrel t p.1 p.2} := by
    intro t
    exact MeasurableSet.of_discrete
  have hδtop : ∀ t : ℕ, δ t ≠ ⊤ := fun t => ENNReal.ofReal_ne_top
  have hOne : ∀ (t : ℕ) (s : UrnState × ℕ), δ t ≤
      ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν s.1 s' *
        (if Rrel t s s' then (1 : ℝ≥0∞) else 0) := by
    intro t s
    exact urnStepPMF_badStep_ge ρ hρ ν hm.le t s
  let A : Set (ℕ → UrnState × ℕ) := {y | AvoidTR Rrel R (R2 - R) y}
  have hA_meas : MeasurableSet A := measurableSet_avoidTR Rrel hRmeas R (R2 - R)
  let g : (ℕ → UrnState × ℕ) → ℝ≥0∞ := A.indicator 1
  have hg : Measurable g := Measurable.indicator measurable_const hA_meas
  let step : UrnState × ℕ → PMF (UrnState × ℕ) :=
    fun p => urnStepPMF ρ hρ ν p.1
  let s0 : UrnState × ℕ := (initialUrn, 0)
  let Event : Set (ℕ → UrnState × ℕ) :=
    {x | AvoidTR Rrel R (R2 - R) (mcDrop R x)}
  have hpre_meas : MeasurableSet Event := hA_meas.preimage (measurable_mcDrop R)
  have hleft : μ Event = ∫⁻ x, g (mcDrop R x) ∂(trajFrom step s0) := by
    have htraj := urnTrajectory_eq_trajFrom' hρ ν
    have h1 : μ Event = ∫⁻ x, Event.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ :=
      (lintegral_indicator_one hpre_meas).symm
    rw [h1]
    dsimp [Event, μ]
    rw [htraj]
    refine lintegral_congr fun x => ?_
    by_cases hx : AvoidTR Rrel R (R2 - R) (mcDrop R x)
    · have hmem : mcDrop R x ∈ A := hx
      have hx' : x ∈ {x : ℕ → UrnState × ℕ |
          AvoidTR Rrel R (R2 - R) (mcDrop R x)} := hx
      rw [Set.indicator_of_mem hx']
      simp [g, hmem]
    · have hnot : mcDrop R x ∉ A := hx
      have hx' : x ∉ {x : ℕ → UrnState × ℕ |
          AvoidTR Rrel R (R2 - R) (mcDrop R x)} := hx
      rw [Set.indicator_of_notMem hx']
      simp [g, hnot]
  have hshift := lintegral_trajFrom_shift_det step R s0
    (h := fun _ => (1 : ℝ≥0∞)) measurable_const (g := g) hg
  have hshift' : (∫⁻ x, g (mcDrop R x) ∂(trajFrom step s0)) =
      ∫⁻ x, (∫⁻ y, g y ∂(trajFrom step (x R))) ∂(trajFrom step s0) := by
    simpa only [one_mul] using hshift
  have hinner : ∀ x : ℕ → UrnState × ℕ,
      (∫⁻ y, g y ∂(trajFrom step (x R))) ≤
        ∏ q ∈ Finset.range (R2 - R), (1 - δ (R + q)) := by
    intro x
    have hgint : (∫⁻ y, g y ∂(trajFrom step (x R))) =
        (trajFrom step (x R)) A := by
      simpa [g] using lintegral_indicator_one hA_meas
    rw [hgint]
    exact trajFrom_avoid_time_le_prod hρ ν Rrel hRmeas δ hδtop hOne
      (R2 - R) R (x R)
  have havoid' : μ Event ≤
      ∏ q ∈ Finset.range (R2 - R), (1 - δ (R + q)) := by
    calc μ Event = ∫⁻ x, g (mcDrop R x) ∂(trajFrom step s0) := hleft
      _ = ∫⁻ x, (∫⁻ y, g y ∂(trajFrom step (x R))) ∂(trajFrom step s0) := hshift'
      _ ≤ ∫⁻ _x, (∏ q ∈ Finset.range (R2 - R), (1 - δ (R + q)))
            ∂(trajFrom step s0) := lintegral_mono hinner
      _ = ∏ q ∈ Finset.range (R2 - R), (1 - δ (R + q)) := by
            rw [lintegral_const, measure_univ, mul_one]
  let Prod : ℝ≥0∞ := ∏ q ∈ Finset.range (R2 - R), (1 - δ (R + q))
  have hProd_ne_top : Prod ≠ ⊤ := by
    apply ENNReal.prod_ne_top
    intro q _
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self)
  have hto := ENNReal.toReal_mono hProd_ne_top havoid'
  have hprod_real : Prod.toReal =
      ∏ q ∈ Finset.range (R2 - R),
        (1 - ρ / (ρ + 3 * m * ((R + q + 1 : ℕ) : ℝ))) := by
    dsimp [Prod]
    rw [ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun q _ => ?_
    dsimp [δ]
    have hB_nonneg : 0 ≤ 3 * m * (((R + q) + 1 : ℕ) : ℝ) := by positivity
    have hden_pos : 0 < ρ + 3 * m * (((R + q) + 1 : ℕ) : ℝ) := by linarith
    have hfrac_nonneg : 0 ≤ ρ / (ρ + 3 * m * (((R + q) + 1 : ℕ) : ℝ)) :=
      div_nonneg hρ.le hden_pos.le
    have hfrac_le_one : ρ / (ρ + 3 * m * (((R + q) + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one hden_pos]
      linarith
    rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hfrac_le_one)
      ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_ofReal hfrac_nonneg]
  have hμ_real : μ.real Event ≤
      ∏ q ∈ Finset.range (R2 - R),
        (1 - ρ / (ρ + 3 * m * ((R + q + 1 : ℕ) : ℝ))) := by
    change (μ Event).toReal ≤ _
    rw [← hprod_real]
    exact hto
  let c : ℝ := ρ / (6 * m)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_ge : 0 ≤ c := hc_pos.le
  have hp_ge : ∀ q : ℕ,
      c / ((R + q + 1 : ℕ) : ℝ) ≤
        ρ / (ρ + 3 * m * ((R + q + 1 : ℕ) : ℝ)) := by
    intro q
    let r : ℝ := ((R + q + 1 : ℕ) : ℝ)
    have hr_ge_R : (R : ℝ) ≤ r := by
      dsimp [r]
      push_cast
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      linarith
    have hr_pos : 0 < r := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < R)) hr_ge_R
    have hden_rac : 0 < ρ + 3 * m * r := by positivity
    rw [div_le_div_iff₀ hr_pos hden_rac]
    have hρ_le_3mr : ρ ≤ 3 * m * r := by
      have h1 : ρ ≤ 3 * m * (R : ℝ) := by
        have := mul_le_mul_of_nonneg_left hRbig (by positivity : (0 : ℝ) ≤ 3 * m)
        field_simp [show (3 * m : ℝ) ≠ 0 by positivity] at this ⊢
        linarith
      nlinarith [hm, hr_ge_R]
    dsimp [c]
    field_simp [show (6 * m : ℝ) ≠ 0 by positivity]
    nlinarith [hρ_le_3mr, hm, hr_ge_R]
  have hp_le_one : ∀ q : ℕ,
      ρ / (ρ + 3 * m * ((R + q + 1 : ℕ) : ℝ)) ≤ 1 := by
    intro q
    have hpos : 0 < ρ + 3 * m * ((R + q + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_one hpos]
    have : 0 ≤ 3 * m * ((R + q + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hprod_le_div : (∏ q ∈ Finset.range (R2 - R),
        (1 - ρ / (ρ + 3 * m * ((R + q + 1 : ℕ) : ℝ))))
      ≤ ∏ q ∈ Finset.range (R2 - R),
        (1 - c / ((R + q + 1 : ℕ) : ℝ)) := by
    refine prod_range_le_of_nonneg_le ?_ ?_ (R2 - R)
    · intro q
      exact sub_nonneg.mpr (hp_le_one q)
    · intro q
      linarith [hp_ge q]
  have hsmall : c / ((R + 1 : ℕ) : ℝ) < 1 := by
    have hRpos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_one hRpos]
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hc_le_R : c ≤ (R : ℝ) := by
      dsimp [c]
      have hρ_le : ρ / (6 * m) ≤ ρ / (3 * m) := by
        apply div_le_div_of_nonneg_left hρ.le (by positivity) (by nlinarith [hm])
      linarith
    have hRplus : ((R + 1 : ℕ) : ℝ) = (R : ℝ) + 1 := by push_cast; ring
    rw [hRplus]
    linarith
  have hprod_exp := prod_one_sub_div_le_exp hc_ge hsmall (R := R) (T := R2 - R)
  have hbound : μ.real Event ≤
      Real.exp (-c * Real.log (((R + (R2 - R) + 1 : ℕ) : ℝ) /
        ((R + 1 : ℕ) : ℝ))) :=
    hμ_real.trans (hprod_le_div.trans hprod_exp)
  have hindex : R + (R2 - R) + 1 = R2 + 1 := by omega
  simpa [Event, Rrel, c, hindex] using hbound


private lemma exists_urnZeroCount_eq_of_le {x : ℕ → UrnState × ℕ} {k N : ℕ}
    (hk : 1 ≤ k) (hle : k ≤ urnZeroCount x N) :
    ∃ n ≤ N, urnZeroCount x n = k := by
  induction N with
  | zero =>
      simp [urnZeroCount] at hle
      omega
  | succ N ih =>
      by_cases h : k ≤ urnZeroCount x N
      · obtain ⟨n, hn, hcnt⟩ := ih h
        exact ⟨n, le_trans hn (Nat.le_succ N), hcnt⟩
      · have hlt : urnZeroCount x N < k := Nat.lt_of_not_ge h
        have hsucc := urnZeroCount_succ x N
        by_cases hd : (x (N + 1)).2 = 0
        · refine ⟨N + 1, le_rfl, ?_⟩
          rw [hsucc, ite_eq_left hd] at hle ⊢
          omega
        · rw [hsucc, ite_eq_right hd, add_zero] at hle
          omega

private lemma urnZeroTime_rootStopIndex_tail_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) {R0 S R R2 M : ℕ} {c1 : ℝ}
    (hM : 0 < M) (hR0S : R0 ≤ S) (hSR : S ≤ R) (hR : 1 ≤ R) (hRlt : R < R2)
    (h2M : ∀ r : ℕ, S ≤ r → r < R → (2 * (M : ℝ)) ≤ c1 * (r : ℝ))
    (hρc : ∀ r : ℕ, S ≤ r → r < R → ρ ≤ c1 * (r : ℝ))
    (hRbig : ρ / (3 * m) ≤ (R : ℝ)) :
    (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ |
          goodColor x R0 c1 R2 ∧
            ¬ urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ)}
      ≤ (2 : ℝ) ^ (M - 1) * (7 / 8 : ℝ) ^ (R - S) +
          8 * (m₂ + m ^ 2) / (m ^ 2 * (R : ℝ)) +
          Real.exp (-(ρ / (6 * m)) *
            Real.log (((R2 + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ))) := by
  classical
  let μ := urnTrajectory ρ hρ ν
  let E : Set (ℕ → UrnState × ℕ) :=
    {x | goodColor x R0 c1 R2 ∧
      ¬ urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ)}
  let E1 : Set (ℕ → UrnState × ℕ) :=
    {x | goodColor x R0 c1 R ∧ (urnSeenNonzero x R).card < M}
  let Ec : Set (ℕ → UrnState × ℕ) :=
    {x | ∃ r : ℕ, R ≤ r ∧ r ≤ R2 ∧ 3 * m * (r : ℝ) < (colorC x r : ℝ)}
  let Rrel : ℕ → UrnState × ℕ → UrnState × ℕ → Prop := fun t _s s' =>
    s'.2 = 0 ∨ 3 * m * ((t + 1 : ℕ) : ℝ) < (((s'.1.colors - 1 : ℕ) : ℝ))
  let Ez : Set (ℕ → UrnState × ℕ) :=
    {x | AvoidTR Rrel R (R2 - R) (mcDrop R x)}
  let Bad : Set (ℕ → UrnState × ℕ) := {x | ¬ UrnGood x}
  have hsub : E ⊆ ((E1 ∪ Ec) ∪ Ez) ∪ Bad := by
    intro x hx
    by_cases hbad : x ∈ Bad
    · exact Or.inr hbad
    · have hgoodpath : UrnGood x := by
        by_contra hnot
        exact hbad hnot
      rcases hx with ⟨hG, hTail⟩
      have hRR2 : R ≤ R2 := le_of_lt hRlt
      have hG_R : goodColor x R0 c1 R := by
        intro s hR0s hsR
        exact hG s hR0s (le_trans hsR hRR2)
      by_cases hseen : (urnSeenNonzero x R).card < M
      · exact Or.inl (Or.inl (Or.inl ⟨hG_R, hseen⟩))
      · have hseenM : M ≤ (urnSeenNonzero x R).card := Nat.le_of_not_gt hseen
        have hKle : urnStopIndex x M ≤ urnZeroCount x R + 1 :=
          urnStopIndex_le_of
            (card_seen_le_urnPosCount_of_good hgoodpath.2.1 hgoodpath.2.2 hseenM)
        have hKpos : 1 ≤ urnStopIndex x M := by
          by_contra hnot
          have hK0 : urnStopIndex x M = 0 := by omega
          apply hTail
          rw [hK0, urnZeroTime_zero]
          exact zero_le
        have hnozero : ∀ r : ℕ, R < r → r ≤ R2 → (x r).2 ≠ 0 := by
          intro r hRr hrR2 hdraw0
          have hrpred : R ≤ r - 1 := by omega
          have hmono1 : urnZeroCount x R ≤ urnZeroCount x (r - 1) :=
            urnZeroCount_mono x hrpred
          have hr_eq : (r - 1) + 1 = r := by omega
          have hsucc := urnZeroCount_succ x (r - 1)
          rw [hr_eq, ite_eq_left hdraw0] at hsucc
          have hle_r : urnZeroCount x R + 1 ≤ urnZeroCount x r := by omega
          have hmono2 : urnZeroCount x r ≤ urnZeroCount x R2 :=
            urnZeroCount_mono x hrR2
          have hKleR2 : urnStopIndex x M ≤ urnZeroCount x R2 := by omega
          obtain ⟨n, hnR2, hncnt⟩ :=
            exists_urnZeroCount_eq_of_le hKpos hKleR2
          apply hTail
          rw [urnZeroTime_le_coe_iff x hKpos]
          exact ⟨n, hnR2, hncnt⟩
        by_cases hEc : x ∈ Ec
        · exact Or.inl (Or.inl (Or.inr hEc))
        · have hEz : x ∈ Ez := by
            change ∀ q < R2 - R, ¬ Rrel (R + q) (mcDrop R x q) (mcDrop R x (q + 1))
            intro q hq
            have hRq2 : R + q + 1 ≤ R2 := by omega
            have hRqR : R < R + q + 1 := by omega
            have hdrawne : (x (R + q + 1)).2 ≠ 0 :=
              hnozero (R + q + 1) hRqR hRq2
            have hcol : ¬ 3 * m * ((R + q + 1 : ℕ) : ℝ) <
                (colorC x (R + q + 1) : ℝ) := by
              intro hcon
              exact hEc ⟨R + q + 1, by omega, hRq2, hcon⟩
            intro hrel
            rcases hrel with hd | hc
            · apply hdrawne
              simpa [mcDrop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd
            · apply hcol
              simpa [mcDrop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
                colorC] using hc
          exact Or.inl (Or.inr hEz)
  have hgood_ae := urnTrajectory_ae_good hρ hν_summ hρν
  have hbad_meas_zero : μ Bad = 0 := by
    rw [ae_iff] at hgood_ae
    simpa [Bad, μ] using hgood_ae
  have hbad_real : μ.real Bad = 0 := by
    rw [measureReal_def, hbad_meas_zero]
    simp
  have hE_union : μ.real E ≤ μ.real E1 + μ.real Ec + μ.real Ez := by
    have hsubm : μ.real E ≤ μ.real (((E1 ∪ Ec) ∪ Ez) ∪ Bad) :=
      measureReal_mono hsub
    have h1234 : μ.real (((E1 ∪ Ec) ∪ Ez) ∪ Bad) ≤
        μ.real ((E1 ∪ Ec) ∪ Ez) + μ.real Bad :=
      measureReal_union_le ((E1 ∪ Ec) ∪ Ez) Bad
    have h123 : μ.real ((E1 ∪ Ec) ∪ Ez) ≤ μ.real (E1 ∪ Ec) + μ.real Ez :=
      measureReal_union_le (E1 ∪ Ec) Ez
    have h12 : μ.real (E1 ∪ Ec) ≤ μ.real E1 + μ.real Ec :=
      measureReal_union_le E1 Ec
    linarith
  have hE1_bound := urnSeenNonzero_lt_tail_le ρ hρ ν R0 M S R c1 hM hSR
    (fun r hr _ => le_trans hR0S hr) h2M hρc
  have hEc_bound := colorC_upper_tail_le (R2 := R2) ρ hρ ν hmean hsecond
    hmean_top hsecond_top hm hR
  have hEz_bound := nozero_color_avoid_tail_le ρ hρ ν hm hR (le_of_lt hRlt) hRbig
  dsimp [μ, E, E1, Ec, Ez] at hE_union hE1_bound hEc_bound hEz_bound ⊢
  linarith


private lemma offspringList_map_pow_eq_colorA (x : ℕ → UrnState × ℕ) (t : ℝ) (k : ℕ) :
    ((offspringList x k).map fun y => t ^ y).sum =
      colorA t x ((urnZeroTime x k).untopD 0) := by
  rw [offspringList_map_sum_pow]
  simp [urnWeightedA, urnDrawCountAtZeroTime, urnColorsAtZeroTime, colorA, colorC]

private lemma colorA_mono_of_step {x : ℕ → UrnState × ℕ}
    (hstep : ∀ m : ℕ, (x m).1.colors ≤ (x (m + 1)).1.colors)
    {t : ℝ} (ht : 1 ≤ t) : Monotone fun r : ℕ => colorA t x r := by
  apply monotone_nat_of_le_succ
  intro r
  let C := colorC x r
  let C' := colorC x (r + 1)
  have hC' : C ≤ C' := by
    dsimp [C, C']
    unfold colorC
    have h1 := hstep r
    have h0 := (x r).1.one_le
    omega
  have hsubset : Finset.Icc 1 C ⊆ Finset.Icc 1 C' := by
    intro c hc
    simp only [Finset.mem_Icc] at hc ⊢
    omega
  have hnonneg : ∀ c ∈ Finset.Icc 1 C', c ∉ Finset.Icc 1 C →
      0 ≤ t ^ urnColorCount x (r + 1) c := fun c _ _ =>
    pow_nonneg (by linarith) _
  have hold_le_new : (∑ c ∈ Finset.Icc 1 C, t ^ urnColorCount x r c) ≤
      ∑ c ∈ Finset.Icc 1 C, t ^ urnColorCount x (r + 1) c := by
    refine Finset.sum_le_sum fun c _ => ?_
    refine pow_le_pow_right₀ ht ?_
    rw [urnColorCount_succ]
    omega
  have hsum_subset : (∑ c ∈ Finset.Icc 1 C, t ^ urnColorCount x (r + 1) c) ≤
      ∑ c ∈ Finset.Icc 1 C', t ^ urnColorCount x (r + 1) c :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg
  calc colorA t x r
      = ∑ c ∈ Finset.Icc 1 C, t ^ urnColorCount x r c := rfl
    _ ≤ ∑ c ∈ Finset.Icc 1 C, t ^ urnColorCount x (r + 1) c := hold_le_new
    _ ≤ ∑ c ∈ Finset.Icc 1 C', t ^ urnColorCount x (r + 1) c := hsum_subset
    _ = colorA t x (r + 1) := rfl


private lemma measurableSet_urnZeroTime_le_coe (k T : ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ | urnZeroTime x k ≤ (T : WithTop ℕ)} := by
  have hset : {x : ℕ → UrnState × ℕ | urnZeroTime x k ≤ (T : WithTop ℕ)} =
      ⋃ n ∈ Finset.range (T + 1), {x : ℕ → UrnState × ℕ |
        urnZeroTime x k = (n : WithTop ℕ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro hle
      have hne : urnZeroTime x k ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
      have hle' : n ≤ T := WithTop.coe_le_coe.mp (by rw [hn]; exact hle)
      exact ⟨n, Nat.lt_succ_of_le hle', hn.symm⟩
    · rintro ⟨n, hnlt, hτ⟩
      rw [hτ]
      exact WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp hnlt)
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun n _ => measurableSet_urnZeroTime_eq k n

private lemma measurableSet_urnZeroTime_urnStopIndex_le (M T : ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ |
      urnZeroTime x (urnStopIndex x M) ≤ (T : WithTop ℕ)} := by
  have hset : {x : ℕ → UrnState × ℕ |
      urnZeroTime x (urnStopIndex x M) ≤ (T : WithTop ℕ)} =
      ⋃ k : ℕ, ({x : ℕ → UrnState × ℕ | urnStopIndex x M = k} ∩
        {x : ℕ → UrnState × ℕ | urnZeroTime x k ≤ (T : WithTop ℕ)}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hle
      exact ⟨urnStopIndex x M, rfl, hle⟩
    · rintro ⟨k, hk, hle⟩
      rw [hk]
      exact hle
  rw [hset]
  exact MeasurableSet.iUnion fun k =>
    ((measurable_urnStopIndex M) (measurableSet_singleton k)).inter
      (measurableSet_urnZeroTime_le_coe k T)

private lemma measurableSet_simBP_ne_nil (k H : ℕ) :
    MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ | simBP U k H ≠ []} := by
  have hZ : MeasurableSet {Z : ℕ → List ℕ | Z H ≠ []} := by
    have hsingle : MeasurableSet {L : List ℕ | L ≠ []} := by
      have hset : {L : List ℕ | L ≠ []} = ({[]} : Set (List ℕ))ᶜ := by
        ext L
        simp
      rw [hset]
      exact (measurableSet_singleton []).compl
    exact (measurable_pi_apply (H : ℕ) (X := fun _ : ℕ => List ℕ)) hsingle
  have hpre : MeasurableSet ((fun U : List ℕ → ℕ → UrnState × ℕ => simBP U k) ⁻¹'
      {Z : ℕ → List ℕ | Z H ≠ []}) := (measurable_simBP k) hZ
  simpa [Set.mem_ofPred_eq] using hpre

private lemma measurableSet_simBP_rootStopIndex_ne_nil (M H : ℕ) :
    MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ |
      simBP U (rootStopIndex U M) H ≠ []} := by
  have hset : {U : List ℕ → ℕ → UrnState × ℕ |
      simBP U (rootStopIndex U M) H ≠ []} =
      ⋃ k : ℕ, ({U : List ℕ → ℕ → UrnState × ℕ | rootStopIndex U M = k} ∩
        {U : List ℕ → ℕ → UrnState × ℕ | simBP U k H ≠ []}) := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨rootStopIndex U M, rfl, h⟩
    · rintro ⟨k, hk, h⟩
      rw [hk]
      exact h
  rw [hset]
  exact MeasurableSet.iUnion fun k =>
    ((measurable_rootStopIndex M) (measurableSet_singleton k)).inter
      (measurableSet_simBP_ne_nil k H)


private lemma urnZeroTime_untopD_le_coe {x : ℕ → UrnState × ℕ} {r v : ℕ}
    (hfin : urnZeroTime x r ≠ ⊤)
    (hle : urnZeroTime x r ≤ (v : WithTop ℕ)) :
    (urnZeroTime x r).untopD 0 ≤ v := by
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hT' : urnZeroTime x r = (T : WithTop ℕ) := hT.symm
  rw [hT'] at hle ⊢
  exact WithTop.coe_le_coe.mp hle

private lemma urnArrayMeasure_simBP_rootStopIndex_nonempty_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) {t Ct : ℝ} (ht1 : 1 ≤ t) (hCt : 0 < Ct)
    (hsurv : ∀ (D k : ℕ), 2 ≤ D →
      survReal ρ hρ ν D k ≤ Ct * t ^ k * Real.log (D : ℝ) / (D : ℝ))
    {R0 S R R2 M H : ℕ} {c1 Cmass : ℝ}
    (hM : 0 < M) (hH : 3 ≤ H)
    (hR0S : R0 ≤ S) (hSR : S ≤ R) (hR : 1 ≤ R) (hRlt : R < R2)
    (h2M : ∀ r : ℕ, S ≤ r → r < R → (2 * (M : ℝ)) ≤ c1 * (r : ℝ))
    (hρc : ∀ r : ℕ, S ≤ r → r < R → ρ ≤ c1 * (r : ℝ))
    (hRbig : ρ / (3 * m) ≤ (R : ℝ))
    (hR0_1 : 1 ≤ R0) (hc1 : 0 < c1) (hη : (t - 1) / c1 < 1)
    (hCmass_nonneg : 0 ≤ Cmass)
    (hCmass_big : 2 * m ≤ (1 - (t - 1) / c1) * Cmass)
    (hCmass_base : (R0 : ℝ) * m * (1 + (t - 1) / ρ) ^ R0 ≤ Cmass * (R0 : ℝ)) :
    (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          simBP U (rootStopIndex U M) H ≠ []}
      ≤ Ct * Real.log ((H - 1 : ℕ) : ℝ) / ((H - 1 : ℕ) : ℝ) *
            (Cmass * (R2 : ℝ)) +
          (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
            ¬ goodColor x R0 c1 R2} +
          ((2 : ℝ) ^ (M - 1) * (7 / 8 : ℝ) ^ (R - S) +
            8 * (m₂ + m ^ 2) / (m ^ 2 * (R : ℝ)) +
            Real.exp (-(ρ / (6 * m)) *
              Real.log (((R2 + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ)))) := by
  classical
  let μU := urnArrayMeasure ρ hρ ν
  let μroot := urnTrajectory ρ hρ ν
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  have : IsProbabilityMeasure μroot := by dsimp [μroot]; infer_instance
  have : IsProbabilityMeasure μnr := by dsimp [μnr]; infer_instance
  let H' : ℕ := H - 1
  have hH_eq : H = H' + 1 := by dsimp [H']; omega
  have hH'_ge : 2 ≤ H' := by dsimp [H']; omega
  let E2 : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | simBP U (rootStopIndex U M) H ≠ []}
  have hE2_meas : MeasurableSet E2 := measurableSet_simBP_rootStopIndex_ne_nil M H
  let Sset : Set ((ℕ → UrnState × ℕ) ×
      ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ)) :=
    (fun p => joinRoot p.1 p.2) ⁻¹' E2
  have hSset_meas : MeasurableSet Sset := measurable_joinRoot hE2_meas
  have hμE : μU E2 = (μroot.prod μnr) Sset := by
    have hpre_split : splitRoot ⁻¹' Sset = E2 := by
      ext U
      simp only [Set.mem_preimage, Sset]
      rw [joinRoot_splitRoot U]
    calc μU E2 = μU (splitRoot ⁻¹' Sset) := by rw [hpre_split]
      _ = (μU.map splitRoot) Sset :=
          (Measure.map_apply measurable_splitRoot hSset_meas).symm
      _ = (μroot.prod μnr) Sset := by
          have hmap : μU.map splitRoot = μroot.prod μnr := by
            dsimp [μU, μroot, μnr, splitRoot]
            exact urnArrayMeasure_map_split_root (ρ := ρ) hρ ν
          rw [hmap]
  let Good : Set (ℕ → UrnState × ℕ) := {x | goodColor x R0 c1 R2}
  let LeSet : Set (ℕ → UrnState × ℕ) :=
    {x | urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ)}
  let Qual : Set (ℕ → UrnState × ℕ) := {x | x ∈ Good ∧ x ∈ LeSet}
  have hGood_meas : MeasurableSet Good := measurableSet_goodColor R0 c1 R2
  have hLe_meas : MeasurableSet LeSet := measurableSet_urnZeroTime_urnStopIndex_le M R2
  have hQual_meas : MeasurableSet Qual := hGood_meas.inter hLe_meas
  let Squal : Set ((ℕ → UrnState × ℕ) ×
      ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ)) :=
    {p | p.1 ∈ Qual ∧ p ∈ Sset}
  let Sbad : Set ((ℕ → UrnState × ℕ) ×
      ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ)) :=
    {p | p.1 ∉ Qual ∧ p ∈ Sset}
  have hSqual_meas : MeasurableSet Squal :=
    (measurable_fst hQual_meas).inter hSset_meas
  have hSbad_meas : MeasurableSet Sbad :=
    (measurable_fst hQual_meas.compl).inter hSset_meas
  have hSbad_bound : (μroot.prod μnr) Sbad ≤ μroot Qualᶜ := by
    rw [Measure.prod_apply hSbad_meas]
    calc (∫⁻ x, μnr (Prod.mk x ⁻¹' Sbad) ∂μroot)
        ≤ ∫⁻ x, Qualᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μroot := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Qual
          · have hempty : Prod.mk x ⁻¹' Sbad = ∅ := by
              rw [Set.eq_empty_iff_forall_notMem]
              intro p hp
              exact hp.1 hx
            rw [hempty, measure_empty]
            rw [Set.indicator_of_notMem (show x ∉ Qualᶜ from fun hmem => hmem hx)]
          · have hle := measure_mono (μ := μnr) (Set.subset_univ (Prod.mk x ⁻¹' Sbad))
            rw [measure_univ] at hle
            rw [Set.indicator_of_mem (show x ∈ Qualᶜ from hx)]
            exact hle
      _ = μroot Qualᶜ := lintegral_indicator_one hQual_meas.compl
  let Clog : ℝ := Ct * Real.log (H' : ℝ) / (H' : ℝ)
  have hH'pos : (0 : ℝ) < (H' : ℝ) := by exact_mod_cast (by omega : 0 < H')
  have hH'ge1 : (1 : ℝ) ≤ (H' : ℝ) := by exact_mod_cast (by omega : 1 ≤ H')
  have hClog_nonneg : 0 ≤ Clog := by
    dsimp [Clog]
    exact div_nonneg (mul_nonneg hCt.le (Real.log_nonneg hH'ge1)) hH'pos.le
  have hcond_x : ∀ x : ℕ → UrnState × ℕ,
      μnr {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
          simBP (joinRoot x V) (urnStopIndex x M) H ≠ []}
        ≤ ENNReal.ofReal (Clog *
            ((offspringList x (urnStopIndex x M)).map fun y => t ^ y).sum) := by
    intro x
    have h := nonroot_joinRoot_simBP_succ_tail_le ρ hρ ν
      (le_trans zero_le_one ht1) hCt.le hsurv x (urnStopIndex x M) H' hH'_ge
    simpa [Clog, hH_eq] using h
  let Bfun : (ℕ → UrnState × ℕ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal Clog *
      (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x)
  have hBfun_meas : Measurable Bfun := by
    refine measurable_const.mul ?_
    exact (measurable_colorA_prod t R2).mul (measurable_goodInd R0 c1 R2)
  have hsecSqual : ∀ x : ℕ → UrnState × ℕ,
      Prod.mk x ⁻¹' Squal =
        if x ∈ Qual then
          {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
            simBP (joinRoot x V) (urnStopIndex x M) H ≠ []}
        else ∅ := by
    intro x
    by_cases hx : x ∈ Qual
    · rw [ite_eq_left hx]
      ext V
      simp only [Set.mem_preimage, Squal, Set.mem_ofPred_eq, Sset, E2, hx, true_and]
      have hk : rootStopIndex (joinRoot x V) M = urnStopIndex x M := by
        simp [rootStopIndex, joinRoot]
      simp [hk]
    · rw [ite_eq_right hx]
      rw [Set.eq_empty_iff_forall_notMem]
      intro p hp
      exact hx hp.1
  have hSqual_bound : (μroot.prod μnr) Squal ≤ ∫⁻ x, Bfun x ∂μroot := by
    rw [Measure.prod_apply hSqual_meas]
    refine lintegral_mono_ae ?_
    filter_upwards [urnTrajectory_ae_good hρ hν_summ hρν] with x hxgood
    by_cases hxQual : x ∈ Qual
    · rw [hsecSqual x, ite_eq_left hxQual]
      refine (hcond_x x).trans ?_
      have hxG : goodColor x R0 c1 R2 := hxQual.1
      have hxLe : urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ) := hxQual.2
      let k := urnStopIndex x M
      have hsum_eq : ((offspringList x k).map fun y => t ^ y).sum =
          colorA t x ((urnZeroTime x k).untopD 0) :=
        offspringList_map_pow_eq_colorA x t k
      have hτle : (urnZeroTime x k).untopD 0 ≤ R2 := by
        have hfin : urnZeroTime x k ≠ ⊤ :=
          ne_top_of_le_ne_top WithTop.coe_ne_top hxLe
        exact urnZeroTime_untopD_le_coe hfin hxLe
      have hAmono : colorA t x ((urnZeroTime x k).untopD 0) ≤ colorA t x R2 :=
        colorA_mono_of_step (fun m => (hxgood.2.1 m).1) ht1 hτle
      have hsum_le : ((offspringList x k).map fun y => t ^ y).sum ≤ colorA t x R2 := by
        rw [hsum_eq]
        exact hAmono
      have hof_le : ENNReal.ofReal (Clog *
            ((offspringList x k).map fun y => t ^ y).sum)
          ≤ ENNReal.ofReal (Clog * colorA t x R2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul_of_nonneg_left hsum_le hClog_nonneg
      refine hof_le.trans_eq ?_
      have hA_nonneg : 0 ≤ colorA t x R2 := by
        unfold colorA
        refine Finset.sum_nonneg fun c _ => pow_nonneg (by linarith) _
      have hgoodInd : goodInd R0 c1 R2 x = 1 := by
        unfold goodInd goodSet
        exact Set.indicator_of_mem (show goodColor x R0 c1 R2 from hxG) _
      show ENNReal.ofReal (Clog * colorA t x R2) =
        ENNReal.ofReal Clog *
          (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x)
      rw [ENNReal.ofReal_mul hClog_nonneg, hgoodInd, mul_one]
    · rw [hsecSqual x, ite_eq_right hxQual, measure_empty]
      exact bot_le
  have hInt_eq : (∫⁻ x, Bfun x ∂μroot) =
      ENNReal.ofReal Clog *
        ∫⁻ x, ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x ∂μroot := by
    dsimp [Bfun]
    rw [lintegral_const_mul (r := ENNReal.ofReal Clog)
      (f := fun x => ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x)
      ((measurable_colorA_prod t R2).mul (measurable_goodInd R0 c1 R2))]
  have hR0R2 : R0 ≤ R2 := le_trans hR0S (le_trans hSR (le_of_lt hRlt))
  have hbase := goodMass_base_le hρ ν hmean hmean_top (le_of_lt hm) ht1 R0 c1
  have hbase_bound : (∫⁻ x, ENNReal.ofReal (colorA t x R0) * goodInd R0 c1 R0 x
      ∂μroot) ≤ ENNReal.ofReal (Cmass * (R0 : ℝ)) :=
    hbase.trans (ENNReal.ofReal_le_ofReal hCmass_base)
  have hlinear := goodMass_le_linear hρ ν hmean hmean_top (le_of_lt hm) ht1
    hR0_1 hc1 hη hCmass_nonneg hCmass_big hbase_bound
  have hR2_bound := hlinear R2 hR0R2
  have hSqual_le : (μroot.prod μnr) Squal ≤
      ENNReal.ofReal (Clog * (Cmass * (R2 : ℝ))) := by
    calc (μroot.prod μnr) Squal
        ≤ ∫⁻ x, Bfun x ∂μroot := hSqual_bound
      _ = ENNReal.ofReal Clog *
            ∫⁻ x, ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x ∂μroot := hInt_eq
      _ ≤ ENNReal.ofReal Clog * ENNReal.ofReal (Cmass * (R2 : ℝ)) :=
            mul_le_mul_right hR2_bound _
      _ = ENNReal.ofReal (Clog * (Cmass * (R2 : ℝ))) := by
            rw [← ENNReal.ofReal_mul hClog_nonneg]
  let TailSet : Set (ℕ → UrnState × ℕ) :=
    {x | goodColor x R0 c1 R2 ∧
      ¬ urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ)}
  let Tbound : ℝ := (2 : ℝ) ^ (M - 1) * (7 / 8 : ℝ) ^ (R - S) +
      8 * (m₂ + m ^ 2) / (m ^ 2 * (R : ℝ)) +
      Real.exp (-(ρ / (6 * m)) *
        Real.log (((R2 + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ)))
  have hTail_real := urnZeroTime_rootStopIndex_tail_le ρ hρ ν hν_summ hρν
    hmean hsecond hmean_top hsecond_top hm hM hR0S hSR hR hRlt h2M hρc hRbig
  have hTail_ENN : μroot TailSet ≤ ENNReal.ofReal Tbound := by
    have hfin : μroot TailSet ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal
      (by simpa [TailSet, Tbound, μroot, measureReal_def] using hTail_real)
  have hQualc_bound : μroot Qualᶜ ≤
      ENNReal.ofReal (μroot.real Goodᶜ) + ENNReal.ofReal Tbound := by
    have hsubQ : Qualᶜ ⊆ Goodᶜ ∪ TailSet := by
      intro x hx
      by_cases hG : x ∈ Good
      · right
        refine ⟨hG, ?_⟩
        exact fun hLe => hx ⟨hG, hLe⟩
      · exact Or.inl hG
    have h1 : μroot Qualᶜ ≤ μroot (Goodᶜ ∪ TailSet) := measure_mono hsubQ
    have h2 : μroot (Goodᶜ ∪ TailSet) ≤ μroot Goodᶜ + μroot TailSet :=
      measure_union_le _ _
    have hGoodENN : μroot Goodᶜ = ENNReal.ofReal (μroot.real Goodᶜ) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    calc μroot Qualᶜ ≤ μroot Goodᶜ + μroot TailSet := h1.trans h2
      _ ≤ ENNReal.ofReal (μroot.real Goodᶜ) + ENNReal.ofReal Tbound := by
          rw [hGoodENN]
          exact add_le_add le_rfl hTail_ENN
  have hS_union : (μroot.prod μnr) Sset ≤
      (μroot.prod μnr) Squal + (μroot.prod μnr) Sbad := by
    have hsubS : Sset ⊆ Squal ∪ Sbad := by
      intro p hp
      by_cases hx : p.1 ∈ Qual
      · exact Or.inl ⟨hx, hp⟩
      · exact Or.inr ⟨hx, hp⟩
    exact (measure_mono hsubS).trans (measure_union_le _ _)
  have hENN : μU E2 ≤ ENNReal.ofReal (Clog * (Cmass * (R2 : ℝ))) +
      (ENNReal.ofReal (μroot.real Goodᶜ) + ENNReal.ofReal Tbound) := by
    calc μU E2 = (μroot.prod μnr) Sset := hμE
      _ ≤ (μroot.prod μnr) Squal + (μroot.prod μnr) Sbad := hS_union
      _ ≤ ENNReal.ofReal (Clog * (Cmass * (R2 : ℝ))) +
            (ENNReal.ofReal (μroot.real Goodᶜ) + ENNReal.ofReal Tbound) :=
          add_le_add hSqual_le (hSbad_bound.trans hQualc_bound)
  have hC_nonneg : 0 ≤ m₂ + m ^ 2 :=
    add_nonneg (leafSecondMoment_nonneg hsecond) (sq_nonneg m)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hA_nonneg : 0 ≤ Clog * (Cmass * (R2 : ℝ)) :=
    mul_nonneg hClog_nonneg (mul_nonneg hCmass_nonneg (Nat.cast_nonneg R2))
  have hT_nonneg : 0 ≤ Tbound := by
    dsimp [Tbound]
    have hpow1 : (0 : ℝ) ≤ (2 : ℝ) ^ (M - 1) := pow_nonneg (by norm_num) _
    have hpow2 : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ (R - S) := pow_nonneg (by norm_num) _
    have hfrac : 0 ≤ 8 * (m₂ + m ^ 2) / (m ^ 2 * (R : ℝ)) := by
      refine div_nonneg (mul_nonneg (by norm_num) hC_nonneg) ?_
      exact mul_nonneg (sq_nonneg m) hRpos.le
    have hexp : 0 ≤ Real.exp (-(ρ / (6 * m)) *
        Real.log (((R2 + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ))) := (Real.exp_pos _).le
    have hmul := mul_nonneg hpow1 hpow2
    linarith
  have hG_nonneg : 0 ≤ μroot.real Goodᶜ := ENNReal.toReal_nonneg
  have hfin1 : ENNReal.ofReal (Clog * (Cmass * (R2 : ℝ))) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin2 : ENNReal.ofReal (μroot.real Goodᶜ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin3 : ENNReal.ofReal Tbound ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin23 : ENNReal.ofReal (μroot.real Goodᶜ) + ENNReal.ofReal Tbound ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfin2, hfin3⟩
  have hfinAll : ENNReal.ofReal (Clog * (Cmass * (R2 : ℝ))) +
      (ENNReal.ofReal (μroot.real Goodᶜ) + ENNReal.ofReal Tbound) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfin1, hfin23⟩
  have hto := ENNReal.toReal_mono hfinAll hENN
  rw [ENNReal.toReal_add hfin1 hfin23, ENNReal.toReal_add hfin2 hfin3,
    ENNReal.toReal_ofReal hA_nonneg, ENNReal.toReal_ofReal hG_nonneg,
    ENNReal.toReal_ofReal hT_nonneg] at hto
  change (μU E2).toReal ≤ _
  have hgoodset : {x : ℕ → UrnState × ℕ | goodColor x R0 c1 R2}ᶜ =
      {x : ℕ → UrnState × ℕ | ¬ goodColor x R0 c1 R2} := by
    ext x
    simp
  rw [hgoodset] at hto
  dsimp [μU, E2, μroot, Good, H', Clog, Tbound] at hto ⊢
  linarith


private lemma exists_pmfTruncMean_gt {ν : PMF ℕ} {m c : ℝ}
    (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤) (hc : c < m) :
    ∃ B : ℕ, 0 < B ∧ c < pmfTruncMean ν B := by
  have hsumm : Summable fun j : ℕ => (ν j).toReal * (j : ℝ) :=
    summable_pmf_mul_natCast ν hmean_top
  have hsum : HasSum (fun j : ℕ => (ν j).toReal * (j : ℝ)) m := by
    have h := hsumm.hasSum
    rwa [tsum_pmf_mul_natCast_eq ν hmean] at h
  have htend : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.range N, (ν j).toReal * (j : ℝ)) atTop (𝓝 m) :=
    hsum.tendsto_sum_nat
  have hev : ∀ᶠ N : ℕ in atTop,
      c < ∑ j ∈ Finset.range N, (ν j).toReal * (j : ℝ) :=
    htend.eventually (isOpen_Ioi.mem_nhds hc)
  obtain ⟨N, hN⟩ := hev.exists
  refine ⟨N + 1, Nat.succ_pos N, ?_⟩
  have htrunc_summ := summable_pmfTruncMean ν (N + 1)
  have hpartial_le : (∑ j ∈ Finset.range N, (ν j).toReal * (j : ℝ))
      ≤ pmfTruncMean ν (N + 1) := by
    calc (∑ j ∈ Finset.range N, (ν j).toReal * (j : ℝ))
        = ∑ j ∈ Finset.range N, (ν j).toReal * truncInc (N + 1) j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjN : j < N := Finset.mem_range.mp hj
          have hmin : min j (N + 1) = j := Nat.min_eq_left (by omega)
          simp [truncInc, hmin]
      _ ≤ ∑' j : ℕ, (ν j).toReal * truncInc (N + 1) j :=
          htrunc_summ.sum_le_tsum (Finset.range N)
            (fun j _ => mul_nonneg ENNReal.toReal_nonneg (truncInc_nonneg _ _))
      _ = pmfTruncMean ν (N + 1) := rfl
  exact lt_of_lt_of_le hN hpartial_le

private lemma summable_of_eventually_le_of_eventually_nonneg {f g : ℕ → ℝ}
    (hg : Summable g) (hle : ∀ᶠ j in atTop, f j ≤ g j)
    (hnn : ∀ᶠ j in atTop, 0 ≤ f j) : Summable f := by
  rcases eventually_atTop.mp hle with ⟨N1, h1⟩
  rcases eventually_atTop.mp hnn with ⟨N2, h2⟩
  let N : ℕ := max N1 N2
  have hgshift : Summable fun k : ℕ => g (k + N) :=
    (summable_nat_add_iff N).mpr hg
  have hfshift : Summable fun k : ℕ => f (k + N) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgshift
    · exact h2 (k + N) (by omega)
    · exact h1 (k + N) (by omega)
  exact (summable_nat_add_iff N).mp hfshift

private lemma eventually_floor_add_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      Nat.floor (a * (j : ℝ)) + k ≤ Nat.floor (b * (j : ℝ)) := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have htend : Tendsto (fun j : ℕ => (b - a) * (j : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hd tendsto_natCast_atTop_atTop
  have hev := htend.eventually (eventually_ge_atTop ((k : ℝ) + 2))
  filter_upwards [hev] with j hj
  have ha_floor : (Nat.floor (a * (j : ℝ)) : ℝ) ≤ a * (j : ℝ) :=
    Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg j))
  have hb_floor : b * (j : ℝ) - 1 < (Nat.floor (b * (j : ℝ)) : ℝ) :=
    Nat.sub_one_lt_floor _
  have hdiff : a * (j : ℝ) + (k : ℝ) ≤ b * (j : ℝ) - 2 := by
    nlinarith
  have hreal : ((Nat.floor (a * (j : ℝ)) + k : ℕ) : ℝ) ≤
      (Nat.floor (b * (j : ℝ)) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal

private lemma summable_of_eventually_le {f g : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j)
    (hg : Summable g) (hev : ∀ᶠ j in atTop, f j ≤ g j) : Summable f := by
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  have hgshift : Summable fun k : ℕ => g (k + N) :=
    (summable_nat_add_iff N).mpr hg
  have hfshift : Summable fun k : ℕ => f (k + N) :=
    Summable.of_nonneg_of_le (fun k => hf (k + N))
      (fun k => hN (k + N) (Nat.le_add_left N k)) hgshift
  exact (summable_nat_add_iff N).mp hfshift


private lemma two_mul_add_one_le_two_pow (k : ℕ) (hk : 3 ≤ k) :
    2 * k + 1 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hpow2 : (2 : ℕ) ≤ 2 ^ k := by
        exact le_trans (by norm_num : (2 : ℕ) ≤ 2 ^ 3)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      calc 2 * (k + 1) + 1 = (2 * k + 1) + 2 := hstep
        _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih hpow2
        _ = 2 ^ (k + 1) := by ring

private lemma sq_le_two_pow (k : ℕ) (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hlin : 2 * k + 1 ≤ 2 ^ k := two_mul_add_one_le_two_pow k (by omega)
      have hstep : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := hstep
        _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih hlin
        _ = 2 ^ (k + 1) := by ring

private lemma eventually_mul_nat_le_pow2_floor {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∀ᶠ j : ℕ in atTop, C * (j : ℝ) ≤ (2 : ℝ) ^ (Nat.floor (a * (j : ℝ))) := by
  obtain ⟨N0, hN0⟩ := exists_nat_ge (1 / a)
  let N : ℕ := max N0 1
  have hNpos : 0 < N := by dsimp [N]; omega
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hle_a : (1 : ℝ) / (N : ℝ) ≤ a := by
    have hpos1 : (0 : ℝ) < 1 / a := by positivity
    have h1 : (1 : ℝ) / a ≤ (N : ℝ) := by
      have hNle : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N0 1
      exact le_trans hN0 hNle
    have hinv : (1 : ℝ) / (N : ℝ) ≤ 1 / (1 / a) :=
      one_div_le_one_div_of_le hpos1 h1
    simpa [one_div, inv_inv] using hinv
  have hfloor_le : ∀ᶠ j : ℕ in atTop,
      Nat.floor (((1 : ℝ) / (N : ℝ)) * (j : ℝ)) ≤ Nat.floor (a * (j : ℝ)) := by
    rcases lt_or_eq_of_le hle_a with hlt | heq
    · have h := eventually_floor_add_le (a := (1 : ℝ) / (N : ℝ)) (b := a)
        (by positivity) hlt 0
      filter_upwards [h] with j hj
      omega
    · filter_upwards with j
      rw [heq]
  let D : ℝ := 2 * C * (N : ℝ)
  have hDpos : 0 < D := by dsimp [D]; positivity
  let K : ℕ := max 4 (max 1 (Nat.ceil D))
  filter_upwards [hfloor_le, eventually_ge_atTop (N * K + N)] with j hfj hj
  let k : ℕ := j / N
  let r : ℕ := j % N
  have hj_eq : j = N * k + r := by
    dsimp [k, r]
    exact (Nat.div_add_mod j N).symm
  have hr_lt : r < N := Nat.mod_lt j hNpos
  have hk_ge_K : K ≤ k := by
    have hNKle : N * K ≤ N * k := by
      have hle1 : N * K + N ≤ N * k + r := by rw [hj_eq] at hj; exact hj
      have hrle : r ≤ N := le_of_lt hr_lt
      omega
    exact Nat.le_of_mul_le_mul_left hNKle hNpos
  have hk4 : 4 ≤ k := le_trans (le_max_left _ _) hk_ge_K
  have hk1 : 1 ≤ k := by omega
  have hDle_k : D ≤ (k : ℝ) := by
    have hceil_le : Nat.ceil D ≤ k := by
      have : Nat.ceil D ≤ max 1 (Nat.ceil D) := le_max_right _ _
      exact le_trans this (le_trans (le_max_right 4 _) hk_ge_K)
    exact le_trans (Nat.le_ceil D) (by exact_mod_cast hceil_le)
  have hfloor_eq : Nat.floor (((1 : ℝ) / (N : ℝ)) * (j : ℝ)) = k := by
    have hx0 : 0 ≤ ((1 : ℝ) / (N : ℝ)) * (j : ℝ) := by positivity
    rw [Nat.floor_eq_iff hx0]
    have hj_cast : (j : ℝ) = (N : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast hj_eq
    constructor
    · rw [hj_cast]
      field_simp [hNreal.ne']
      have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith
    · rw [hj_cast]
      field_simp [hNreal.ne']
      have hrN : (r : ℝ) < (N : ℝ) := by exact_mod_cast hr_lt
      nlinarith
  have hk_le_floor : k ≤ Nat.floor (a * (j : ℝ)) := by
    rw [← hfloor_eq]
    exact hfj
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_le_floor
  have hj_le : j ≤ N * (k + 1) := by
    rw [hj_eq]
    calc N * k + r ≤ N * k + N := Nat.add_le_add_left (le_of_lt hr_lt) _
      _ = N * (k + 1) := by ring
  have hj_le2 : j ≤ 2 * N * k := by
    calc j ≤ N * (k + 1) := hj_le
      _ ≤ N * (2 * k) := Nat.mul_le_mul_left N (by omega)
      _ = 2 * N * k := by ring
  have hj_leR : (j : ℝ) ≤ 2 * (N : ℝ) * (k : ℝ) := by exact_mod_cast hj_le2
  have hCj : C * (j : ℝ) ≤ D * (k : ℝ) := by
    calc C * (j : ℝ) ≤ C * (2 * (N : ℝ) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hj_leR hC.le
      _ = D * (k : ℝ) := by dsimp [D]; ring
  have hDk : D * (k : ℝ) ≤ (2 : ℝ) ^ k := by
    have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : D * (k : ℝ) ≤ (k : ℝ) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hDle_k hknn
    have h2 : (k : ℝ) * (k : ℝ) ≤ (2 : ℝ) ^ k := by
      have h2nat : k * k ≤ 2 ^ k := by simpa [sq] using sq_le_two_pow k hk4
      exact_mod_cast h2nat
    exact h1.trans h2
  exact hCj.trans (hDk.trans hpow)

private lemma real_pow_eq_exp_log_mul {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x ^ n = Real.exp (Real.log x * (n : ℝ)) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hx]

private noncomputable def dyadicPow (a : ℝ) (j : ℕ) : ℕ :=
  2 ^ Nat.floor (a * (j : ℝ))

private lemma dyadicPow_pos (a : ℝ) (j : ℕ) : 0 < dyadicPow a j :=
  pow_pos (by norm_num) _

private lemma dyadicPow_cast (a : ℝ) (j : ℕ) :
    (dyadicPow a j : ℝ) = (2 : ℝ) ^ Nat.floor (a * (j : ℝ)) := by
  simp [dyadicPow]

private lemma dyadicPow_ge_exp_pred {a : ℝ} (_ha : 0 ≤ a) (j : ℕ) :
    Real.exp (Real.log 2 * (a * (j : ℝ) - 1)) ≤ (dyadicPow a j : ℝ) := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfloor : a * (j : ℝ) - 1 < (Nat.floor (a * (j : ℝ)) : ℝ) :=
    Nat.sub_one_lt_floor _
  rw [dyadicPow_cast, real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfloor.le hlog)

private lemma inv_dyadicPow_le_exp_log {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    ((dyadicPow a j : ℕ) : ℝ)⁻¹ ≤
      Real.exp (Real.log 2) * Real.exp (-(Real.log 2 * a) * (j : ℝ)) := by
  have hlow := dyadicPow_ge_exp_pred ha j
  have hinv := inv_anti₀ (Real.exp_pos (Real.log 2 * (a * (j : ℝ) - 1))) hlow
  rw [← Real.exp_neg] at hinv
  have harg : -(Real.log 2 * (a * (j : ℝ) - 1)) =
      Real.log 2 + (-(Real.log 2 * a) * (j : ℝ)) := by ring
  rw [harg, Real.exp_add] at hinv
  exact hinv

private lemma summable_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Summable fun j : ℕ => Real.exp (-c * (j : ℝ)) := by
  have hq0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hq1 : Real.exp (-c) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have h := summable_geometric_of_lt_one hq0 hq1
  refine h.congr fun j => ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma summable_nat_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Summable fun j : ℕ => (j : ℝ) * Real.exp (-c * (j : ℝ)) := by
  have hq0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hq1 : Real.exp (-c) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hnorm : ‖Real.exp (-c)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
  refine h.congr fun j => ?_
  have hqpow : (Real.exp (-c)) ^ j = Real.exp ((j : ℝ) * (-c)) := by
    rw [Real.exp_nat_mul]
  rw [hqpow, pow_one, mul_comm (j : ℝ) (-c)]

private lemma summable_inv_dyadicPow {a : ℝ} (ha : 0 < a) :
    Summable fun j : ℕ => ((dyadicPow a j : ℕ) : ℝ)⁻¹ := by
  let q : ℝ := Real.exp (-(Real.log 2 * a))
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_nonneg : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt_one : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    have : 0 < Real.log 2 * a := mul_pos hlog2pos ha
    linarith
  have hsum_base : Summable fun j : ℕ => Real.exp (Real.log 2) * q ^ j :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left _
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hsum_base
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · have hlow := dyadicPow_ge_exp_pred ha.le j
    have hinv := inv_anti₀
      (Real.exp_pos (Real.log 2 * (a * (j : ℝ) - 1))) hlow
    refine hinv.trans_eq ?_
    rw [← Real.exp_neg]
    have harg : -(Real.log 2 * (a * (j : ℝ) - 1)) =
        Real.log 2 + (j : ℝ) * (-(Real.log 2 * a)) := by ring
    rw [harg, Real.exp_add, Real.exp_nat_mul]

private lemma summable_nat_mul_inv_dyadicPow {a : ℝ} (ha : 0 < a) :
    Summable fun j : ℕ => (j : ℝ) * ((dyadicPow a j : ℕ) : ℝ)⁻¹ := by
  let q : ℝ := Real.exp (-(Real.log 2 * a))
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_nonneg : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt_one : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    have : 0 < Real.log 2 * a := mul_pos hlog2pos ha
    linarith
  have hsum_base : Summable fun j : ℕ => Real.exp (Real.log 2) * ((j : ℝ) * q ^ j) := by
    have hnorm : ‖q‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hq_nonneg]
      exact hq_lt_one
    have hpow := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
    have hsum_jq : Summable fun j : ℕ => (j : ℝ) * q ^ j := by
      refine hpow.congr fun j => ?_
      simp [pow_one]
    exact hsum_jq.mul_left _
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (Nat.cast_nonneg j) (inv_nonneg.mpr (Nat.cast_nonneg _)))
    (fun j => ?_) hsum_base
  have hlow := dyadicPow_ge_exp_pred ha.le j
  have hinv := inv_anti₀
    (Real.exp_pos (Real.log 2 * (a * (j : ℝ) - 1))) hlow
  have hinv_eq : (Real.exp (Real.log 2 * (a * (j : ℝ) - 1)))⁻¹ =
      Real.exp (Real.log 2) * q ^ j := by
    rw [← Real.exp_neg]
    have harg : -(Real.log 2 * (a * (j : ℝ) - 1)) =
        Real.log 2 + (j : ℝ) * (-(Real.log 2 * a)) := by ring
    rw [harg, Real.exp_add, Real.exp_nat_mul]

  have hstep : (j : ℝ) * ((dyadicPow a j : ℕ) : ℝ)⁻¹ ≤
      (j : ℝ) * (Real.exp (Real.log 2) * q ^ j) :=
    mul_le_mul_of_nonneg_left (hinv.trans_eq hinv_eq) (Nat.cast_nonneg j)
  calc (j : ℝ) * ((dyadicPow a j : ℕ) : ℝ)⁻¹
      ≤ (j : ℝ) * (Real.exp (Real.log 2) * q ^ j) := hstep
    _ = Real.exp (Real.log 2) * ((j : ℝ) * q ^ j) := by ring

private lemma eventually_dyadicPow_ge_mul_dyadicPow {a b C : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ j : ℕ in atTop,
      C * (dyadicPow a j : ℝ) ≤ (dyadicPow b j : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_ge C
  have hKpow : C ≤ (2 : ℝ) ^ K := by
    refine hK.trans ?_
    exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
  have hev := eventually_floor_add_le ha hab K
  filter_upwards [hev] with j hj
  have hpow : (2 : ℝ) ^ (Nat.floor (a * (j : ℝ)) + K) ≤
      (2 : ℝ) ^ Nat.floor (b * (j : ℝ)) :=
    pow_le_pow_right₀ (by norm_num) hj
  rw [dyadicPow_cast b j]
  calc C * (dyadicPow a j : ℝ)
      ≤ (2 : ℝ) ^ K * (dyadicPow a j : ℝ) :=
        mul_le_mul_of_nonneg_right hKpow (by positivity)
    _ = (2 : ℝ) ^ (Nat.floor (a * (j : ℝ)) + K) := by
        rw [dyadicPow_cast, pow_add, mul_comm]
    _ ≤ (2 : ℝ) ^ Nat.floor (b * (j : ℝ)) := hpow

private lemma summable_two_pow_dyadicPow_mul_rpow {a b r : ℝ}
    (ha : 0 < a) (hab : a < b) (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun j : ℕ =>
      (2 : ℝ) ^ (dyadicPow a j) * r ^ (dyadicPow b j) := by
  let L : ℝ := -Real.log r
  have hLpos : 0 < L := by
    dsimp [L]
    have : Real.log r < 0 := Real.log_neg hr0 hr1
    linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C0 : ℝ := max 1 (2 * Real.log 2 / L)
  have hC0log : 2 * Real.log 2 ≤ C0 * L := by
    have hle : 2 * Real.log 2 / L ≤ C0 := le_max_right _ _
    have := mul_le_mul_of_nonneg_right hle hLpos.le
    field_simp [hLpos.ne'] at this
    linarith
  have hevC := eventually_dyadicPow_ge_mul_dyadicPow (a := a) (b := b) (C := C0)
    ha.le hab
  have hbpos : 0 < b := lt_trans ha hab
  have hevR := eventually_mul_nat_le_pow2_floor (a := b) (C := Real.log 2 / (L / 2)) hbpos
    (by positivity)
  have hev_bound : ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (dyadicPow a j) * r ^ (dyadicPow b j) ≤
        (1 / 2 : ℝ) ^ j := by
    filter_upwards [hevC, hevR] with j hCj hRj
    let M := dyadicPow a j
    let R := dyadicPow b j
    have hterm_eq :
        (2 : ℝ) ^ M * r ^ R =
          Real.exp (Real.log 2 * (M : ℝ) - L * (R : ℝ)) := by
      rw [real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2),
        real_pow_eq_exp_log_mul hr0]
      dsimp [L]
      rw [← Real.exp_add]
      congr 1
      ring
    have hExp_le : Real.log 2 * (M : ℝ) - L * (R : ℝ) ≤
        -(L / 2) * (R : ℝ) := by
      have h1 : Real.log 2 * (M : ℝ) ≤ (L / 2) * (R : ℝ) := by
        have := mul_le_mul_of_nonneg_left hCj hLpos.le
        nlinarith
      nlinarith
    have hRlin : (Real.log 2 / (L / 2)) * (j : ℝ) ≤ (R : ℝ) := by
      simpa [R, dyadicPow] using hRj
    have hExp_lin : -(L / 2) * (R : ℝ) ≤ -(Real.log 2) * (j : ℝ) := by
      have hmul : (L / 2) * ((Real.log 2 / (L / 2)) * (j : ℝ)) ≤ (L / 2) * (R : ℝ) :=
        mul_le_mul_of_nonneg_left hRlin (by positivity)
      have hcancel : (L / 2) * ((Real.log 2 / (L / 2)) * (j : ℝ)) =
          Real.log 2 * (j : ℝ) := by
        field_simp [show (L / 2) ≠ 0 by positivity]
      rw [hcancel] at hmul
      linarith
    calc (2 : ℝ) ^ M * r ^ R
        = Real.exp (Real.log 2 * (M : ℝ) - L * (R : ℝ)) := hterm_eq
      _ ≤ Real.exp (-(L / 2) * (R : ℝ)) := Real.exp_le_exp.mpr hExp_le
      _ ≤ Real.exp (-(Real.log 2) * (j : ℝ)) := Real.exp_le_exp.mpr hExp_lin
      _ = (1 / 2 : ℝ) ^ j := by
          have hhalf : Real.exp (-(Real.log 2)) = (1 / 2 : ℝ) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
            norm_num
          rw [show -(Real.log 2) * (j : ℝ) = (j : ℝ) * (-(Real.log 2)) by ring,
            Real.exp_nat_mul, hhalf]
  have hgeom := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  exact summable_of_eventually_le
    (fun j => mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hr0.le _))
    hgeom hev_bound

private lemma summable_exp_neg_const_mul_log_ratio_dyadic {c a b : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hab : a < b) :
    Summable fun j : ℕ =>
      Real.exp (-c * Real.log
        (((dyadicPow b j + 1 : ℕ) : ℝ) / ((dyadicPow a j + 1 : ℕ) : ℝ))) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := (b - a) * Real.log 2 / 2
  have hKpos : 0 < K := by
    dsimp [K]
    have hba : 0 < b - a := sub_pos.mpr hab
    positivity
  have hev_lin : ∀ᶠ j : ℕ in atTop, 2 * Real.log 2 ≤ K * (j : ℝ) := by
    have htend : Tendsto (fun j : ℕ => K * (j : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hKpos tendsto_natCast_atTop_atTop
    exact htend.eventually (eventually_ge_atTop (2 * Real.log 2))
  have hev_bound : ∀ᶠ j : ℕ in atTop,
      Real.exp (-c * Real.log
          (((dyadicPow b j + 1 : ℕ) : ℝ) / ((dyadicPow a j + 1 : ℕ) : ℝ))) ≤
        Real.exp (-(c * K) * (j : ℝ)) := by
    filter_upwards [hev_lin] with j hj
    let R := dyadicPow a j
    let R2 := dyadicPow b j
    let e1 := Nat.floor (a * (j : ℝ))
    let e2 := Nat.floor (b * (j : ℝ))
    have hRpos : 0 < (R : ℝ) := by exact_mod_cast dyadicPow_pos a j
    have hR2pos : 0 < (R2 : ℝ) := by exact_mod_cast dyadicPow_pos b j
    have hRge1 : (1 : ℝ) ≤ (R : ℝ) := by
      have hRnat : 1 ≤ R := Nat.succ_le_of_lt (dyadicPow_pos a j)
      exact_mod_cast hRnat
    have hRcast : (R : ℝ) = (2 : ℝ) ^ e1 := dyadicPow_cast a j
    have hR2cast : (R2 : ℝ) = (2 : ℝ) ^ e2 := dyadicPow_cast b j
    have hratio_lower :
        ((R2 : ℝ) + 1) / ((R : ℝ) + 1) ≥ (R2 : ℝ) / (2 * (R : ℝ)) := by
      have hnum : (R2 : ℝ) ≤ (R2 : ℝ) + 1 := by linarith
      have hden : (R : ℝ) + 1 ≤ 2 * (R : ℝ) := by linarith
      have h2Rpos : 0 < 2 * (R : ℝ) := by positivity
      calc (R2 : ℝ) / (2 * (R : ℝ))
          ≤ ((R2 : ℝ) + 1) / (2 * (R : ℝ)) :=
            div_le_div_of_nonneg_right hnum h2Rpos.le
        _ ≤ ((R2 : ℝ) + 1) / ((R : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by linarith) (by linarith) hden
    have hratio_eq : (((dyadicPow b j + 1 : ℕ) : ℝ) /
        ((dyadicPow a j + 1 : ℕ) : ℝ)) = ((R2 : ℝ) + 1) / ((R : ℝ) + 1) := by
      dsimp [R, R2]
      push_cast
      ring
    have hlog_ge : Real.log ((R2 : ℝ) / (2 * (R : ℝ))) ≤
        Real.log (((R2 : ℝ) + 1) / ((R : ℝ) + 1)) := by
      have hpos_small : 0 < (R2 : ℝ) / (2 * (R : ℝ)) := by positivity
      exact Real.log_le_log hpos_small hratio_lower
    have hlog_split : Real.log ((R2 : ℝ) / (2 * (R : ℝ))) =
        Real.log (R2 : ℝ) - Real.log (R : ℝ) - Real.log 2 := by
      rw [Real.log_div (by positivity) (by positivity)]
      have hlog2R : Real.log (2 * (R : ℝ)) = Real.log 2 + Real.log (R : ℝ) :=
        Real.log_mul (by norm_num) hRpos.ne'
      rw [hlog2R]
      ring
    have hlogR : Real.log (R : ℝ) = (e1 : ℝ) * Real.log 2 := by
      rw [hRcast, Real.log_pow]
    have hlogR2 : Real.log (R2 : ℝ) = (e2 : ℝ) * Real.log 2 := by
      rw [hR2cast, Real.log_pow]
    have he1_le : (e1 : ℝ) ≤ a * (j : ℝ) :=
      Nat.floor_le (mul_nonneg ha.le (Nat.cast_nonneg j))
    have he2_gt : b * (j : ℝ) - 1 < (e2 : ℝ) := Nat.sub_one_lt_floor _
    have hlog_diff_ge :
        ((b - a) * (j : ℝ) - 1) * Real.log 2 ≤
          Real.log (R2 : ℝ) - Real.log (R : ℝ) := by
      rw [hlogR, hlogR2]
      have hdiff : (b - a) * (j : ℝ) - 1 ≤ (e2 : ℝ) - (e1 : ℝ) := by
        nlinarith
      have := mul_le_mul_of_nonneg_right hdiff hlog2pos.le
      nlinarith
    have hlog_ratio_ge :
        ((b - a) * (j : ℝ)) * Real.log 2 - 2 * Real.log 2 ≤
          Real.log (((R2 : ℝ) + 1) / ((R : ℝ) + 1)) := by
      calc ((b - a) * (j : ℝ)) * Real.log 2 - 2 * Real.log 2
          = ((b - a) * (j : ℝ) - 1) * Real.log 2 - Real.log 2 := by ring
        _ ≤ (Real.log (R2 : ℝ) - Real.log (R : ℝ)) - Real.log 2 := by
            have := hlog_diff_ge
            linarith
        _ = Real.log (R2 : ℝ) - Real.log (R : ℝ) - Real.log 2 := by ring
        _ ≤ Real.log (((R2 : ℝ) + 1) / ((R : ℝ) + 1)) := by
            calc Real.log (R2 : ℝ) - Real.log (R : ℝ) - Real.log 2
                = Real.log ((R2 : ℝ) / (2 * (R : ℝ))) := hlog_split.symm
              _ ≤ Real.log (((R2 : ℝ) + 1) / ((R : ℝ) + 1)) := hlog_ge
    have hKj_le : K * (j : ℝ) ≤
        ((b - a) * (j : ℝ)) * Real.log 2 - 2 * Real.log 2 := by
      have h2K : ((b - a) * (j : ℝ)) * Real.log 2 = 2 * (K * (j : ℝ)) := by
        dsimp [K]
        ring
      rw [h2K]
      linarith
    have hlog_final : K * (j : ℝ) ≤
        Real.log (((dyadicPow b j + 1 : ℕ) : ℝ) /
          ((dyadicPow a j + 1 : ℕ) : ℝ)) := by
      rw [hratio_eq]
      exact hKj_le.trans hlog_ratio_ge
    have harg : -c * Real.log (((dyadicPow b j + 1 : ℕ) : ℝ) /
        ((dyadicPow a j + 1 : ℕ) : ℝ)) ≤ -(c * K) * (j : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_final hc.le
      nlinarith
    exact Real.exp_le_exp.mpr harg
  exact summable_of_eventually_le (fun j => (Real.exp_pos _).le)
    (summable_exp_neg_mul (mul_pos hc hKpos)) hev_bound

private lemma eventually_mul_dyadicPow_le_dyadicPow {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (habc : a + b < c) :
    ∀ᶠ j : ℕ in atTop,
      dyadicPow a j * dyadicPow b j ≤ dyadicPow c j := by
  have hev := eventually_floor_add_le (a := a + b) (b := c) (by positivity) habc 0
  filter_upwards [hev] with j hj
  have hsum_floor : Nat.floor (a * (j : ℝ)) + Nat.floor (b * (j : ℝ)) ≤
      Nat.floor ((a + b) * (j : ℝ)) := by
    apply Nat.le_floor
    have hx : (Nat.floor (a * (j : ℝ)) : ℝ) ≤ a * (j : ℝ) :=
      Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg j))
    have hy : (Nat.floor (b * (j : ℝ)) : ℝ) ≤ b * (j : ℝ) :=
      Nat.floor_le (mul_nonneg hb (Nat.cast_nonneg j))
    push_cast
    nlinarith
  have hle := Nat.pow_le_pow_right (by norm_num : 0 < 2) (hsum_floor.trans hj)
  simpa [dyadicPow, pow_add] using hle

private lemma eventually_const_mul_dyadicPow_le_mul_of_gt {a b c C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hC : 0 < C) (hc : c < a + b) :
    ∀ᶠ j : ℕ in atTop,
      C * (dyadicPow c j : ℝ) ≤ (dyadicPow a j : ℝ) * (dyadicPow b j : ℝ) := by
  let eps : ℝ := a + b - c
  have heps : 0 < eps := by dsimp [eps]; linarith
  let L2 : ℝ := Real.log 2
  have hL2pos : 0 < L2 := Real.log_pos (by norm_num)
  have hlin : Tendsto (fun j : ℕ => (L2 * eps) * (j : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos hL2pos heps) tendsto_natCast_atTop_atTop
  have hevlin := hlin.eventually (eventually_ge_atTop (Real.log C + 2 * L2))
  filter_upwards [hevlin] with j hj
  have hlowA := dyadicPow_ge_exp_pred ha j
  have hlowB := dyadicPow_ge_exp_pred hb j
  have hup : (dyadicPow c j : ℝ) ≤ Real.exp (L2 * (c * (j : ℝ))) := by
    rw [dyadicPow_cast, real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.mpr ?_
    have hfloor : (Nat.floor (c * (j : ℝ)) : ℝ) ≤ c * (j : ℝ) :=
      Nat.floor_le (mul_nonneg hc0 (Nat.cast_nonneg j))
    nlinarith [hL2pos]
  have hCup : C * (dyadicPow c j : ℝ) ≤
      Real.exp (Real.log C + L2 * (c * (j : ℝ))) := by
    calc C * (dyadicPow c j : ℝ)
        = Real.exp (Real.log C) * (dyadicPow c j : ℝ) := by
            rw [Real.exp_log hC]
      _ ≤ Real.exp (Real.log C) * Real.exp (L2 * (c * (j : ℝ))) :=
            mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le
      _ = Real.exp (Real.log C + L2 * (c * (j : ℝ))) :=
            (Real.exp_add _ _).symm
  have hexp_le : Real.log C + L2 * (c * (j : ℝ)) ≤
      L2 * ((a + b) * (j : ℝ)) - 2 * L2 := by
    dsimp [eps] at hj
    nlinarith
  have hprod_eq :
      Real.exp (L2 * (a * (j : ℝ) - 1)) * Real.exp (L2 * (b * (j : ℝ) - 1)) =
        Real.exp (L2 * ((a + b) * (j : ℝ)) - 2 * L2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hlower : Real.exp (L2 * ((a + b) * (j : ℝ)) - 2 * L2) ≤
      (dyadicPow a j : ℝ) * (dyadicPow b j : ℝ) := by
    rw [← hprod_eq]
    exact mul_le_mul hlowA hlowB (Real.exp_pos _).le (by positivity)
  calc C * (dyadicPow c j : ℝ)
      ≤ Real.exp (Real.log C + L2 * (c * (j : ℝ))) := hCup
    _ ≤ Real.exp (L2 * ((a + b) * (j : ℝ)) - 2 * L2) := Real.exp_le_exp.mpr hexp_le
    _ ≤ (dyadicPow a j : ℝ) * (dyadicPow b j : ℝ) := hlower

private lemma exists_critical_height_parameters {m ρ : ℝ}
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m) :
    ∃ t c1 : ℝ,
      ρ / (1 + m) < t ∧ t < 1 + m ∧ t ^ 2 < ρ ∧ 1 ≤ t ∧
        0 < c1 ∧ t - 1 < c1 ∧ c1 < m := by
  have hρpos : 0 < ρ := by rw [hcrit]; linarith
  have hdenpos : 0 < 1 + m := by linarith
  let α : ℝ := ρ / (1 + m)
  have hα_lt : α < 1 + m := by
    dsimp [α]
    rw [div_lt_iff₀ hdenpos]
    rw [hcrit]
    nlinarith [sq_nonneg m]
  have hα_sq : α ^ 2 < ρ := by
    dsimp [α]
    have hp : (0 : ℝ) < (1 + m) ^ 2 := by positivity
    rw [div_pow, div_lt_iff₀ hp]
    rw [hcrit]
    nlinarith [sq_nonneg m]
  have hα_sqrt : α < Real.sqrt ρ := Real.lt_sqrt_of_sq_lt hα_sq
  have hα_min : α < min (Real.sqrt ρ) (1 + m) := lt_min hα_sqrt hα_lt
  obtain ⟨t, hαt, htmin⟩ := exists_between hα_min
  have ht1m : t < 1 + m := lt_of_lt_of_le htmin (min_le_right _ _)
  have htsqrt : t < Real.sqrt ρ := lt_of_lt_of_le htmin (min_le_left _ _)
  have hα_nonneg : 0 ≤ α := div_nonneg hρpos.le hdenpos.le
  have ht_nonneg : 0 ≤ t := le_trans hα_nonneg hαt.le
  have htsq : t ^ 2 < ρ := (Real.lt_sqrt ht_nonneg).mp htsqrt
  have hα_gt_one : 1 < α := by
    dsimp [α]
    rw [lt_div_iff₀ hdenpos]
    rw [hcrit]
    linarith
  have ht_gt_one : 1 < t := lt_trans hα_gt_one hαt
  let c1 : ℝ := (t - 1 + m) / 2
  have htminus_pos : 0 < t - 1 := by linarith
  have htminus_lt : t - 1 < m := by linarith
  have hc1pos : 0 < c1 := by dsimp [c1]; linarith
  have htc1 : t - 1 < c1 := by dsimp [c1]; linarith
  have hc1m : c1 < m := by dsimp [c1]; linarith
  exact ⟨t, c1, hαt, ht1m, htsq, le_of_lt ht_gt_one, hc1pos, htc1, hc1m⟩

private theorem dyadic_rootLoopCount_tail_summable
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t δ : ℝ} (hαt : ρ / (1 + m) < t) (ht1m : t < 1 + m)
    (htsq : t ^ 2 < ρ) (htge1 : 1 ≤ t) (hδ : 0 < δ) :
    Summable fun j : ℕ =>
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          rootStopIndex U (dyadicPow (1 / 2 + δ) j) ≤
            rootLoopCount (simTBRW U) (2 ^ j)} := by
  classical
  have htsum_eq : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) = m := by
    simpa [mul_comm] using tsum_pmf_mul_natCast_eq ν hmean
  have hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal := by
    rw [htsum_eq]
    exact hm
  have hcrit' : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) := by
    rw [htsum_eq]
    exact hcrit
  have hαt' : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t := by
    rw [htsum_eq]
    exact hαt
  have hα_gt1 : 1 < ρ / (1 + m) := by
    rw [hcrit, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + m)]
    linarith
  have ht1 : 1 < t := lt_trans hα_gt1 hαt
  obtain ⟨C, _hCpos, _hCge1, hrow⟩ :=
    critical_tsum_urnMatrixPow_le_geom (ρ := ρ) (t := t) hρ hν_summ hm_pos hcrit'
      ht1 htsq hαt'
  have hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤ := by
    intro d i k
    have hsum : (∑' k' : ℕ, urnMatrixPow ρ hρ ν d i k') ≤
        ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) :=
      critical_tsum_urnMatrixPow_le hρ hν_summ hm_pos hcrit' d i
    have hterm : urnMatrixPow ρ hρ ν d i k ≤
        ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) :=
      (le_tsum (fun k' => urnMatrixPow ρ hρ ν d i k') k).trans hsum
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hterm
  let κ : ℝ := m / (1 + m - t)
  let k1 : ℝ := (t - 1) ^ 2 / (ρ - t ^ 2)
  let Cphi : ℝ := ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t))
  let a0 : ℝ := ((1 + (1 - κ) ^ 2) * m₂
      + (k1 + 2 * (t - 1) * κ * (1 - κ) - 2 * m) * m
      + Cphi + 2 * m * ρ) / (2 * m)
  let a : ℝ := max 0 a0
  have ha : 0 ≤ a := le_max_left _ _
  have hconst :
      (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0 := by
    have hzero := lyapunovPhi_const_eq_zero (m := m) (m₂ := m₂) (t := t) (ρ := ρ)
      (κ := κ) (k1 := k1) hm
    dsimp only at hzero
    have hzero' :
        (1 + (1 - κ) ^ 2) * m₂
          + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a0 - 2 * m) * m
          + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a0 + 2 * m * ρ = 0 := by
      simpa [a0, Cphi] using hzero
    have hdiff :
        (1 + (1 - κ) ^ 2) * m₂
          + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
          + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ =
        ((1 + (1 - κ) ^ 2) * m₂
          + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a0 - 2 * m) * m
          + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a0 + 2 * m * ρ)
          - 2 * m * (a - a0) := by ring
    have ha_ge : 0 ≤ a - a0 := by
      dsimp [a]
      linarith [le_max_right (0 : ℝ) a0]
    nlinarith [hzero', hdiff, ha_ge, hm]
  have htρ : t < ρ := by nlinarith [ht1, htsq]
  have htpos : 0 < t := by linarith
  have hratio_pos : 0 < Real.log (ρ / t) := by
    apply Real.log_pos
    rw [lt_div_iff₀ htpos]
    linarith
  let cA : ℝ := 2 / Real.log (ρ / t)
  have hcApos : 0 < cA := by dsimp [cA]; positivity
  have hclog : 1 < cA * Real.log (ρ / t) := by
    have heq : cA * Real.log (ρ / t) = 2 := by
      dsimp [cA]
      field_simp [hratio_pos.ne']
    linarith
  obtain ⟨c0, C0, hc0pos, hC0pos, hEv⟩ :=
    eventually_rootLoopCount_ge_rootStopIndex_le (m := m) (m₂ := m₂) (t := t)
      (ρ := ρ) (κ := κ) (k1 := k1) (a := a) (C := C) (c := cA)
      ν hν0 hm hcrit hρ ht1m htge1 htsq rfl rfl hmean hsecond hmean_top hsecond_top
      hconst ha (le_of_lt _hCpos) hcApos hclog hrow hfin hν_summ hρν hm_pos hcrit'
  let aM : ℝ := 1 / 2 + δ
  let aD : ℝ := 1 / 2 + δ / 2
  let g : ℝ := δ / 4
  let M : ℕ → ℕ := fun j => dyadicPow aM j
  let D : ℕ → ℕ := fun j => dyadicPow aD j
  let n : ℕ → ℕ := fun j => 2 ^ j
  have haM0 : 0 ≤ aM := by dsimp [aM]; linarith
  have haD0 : 0 ≤ aD := by dsimp [aD]; linarith
  have hgpos : 0 < g := by dsimp [g]; linarith
  have haDg_lt_aM : aD + g < aM := by dsimp [aD, g, aM]; linarith
  have hMD_gt : ∀ᶠ j : ℕ in atTop,
      (4 / c0) * ((dyadicPow 1 j : ℕ) : ℝ) ≤ (M j : ℝ) * (D j : ℝ) := by
    have h := eventually_const_mul_dyadicPow_le_mul_of_gt
      (a := aM) (b := aD) (c := 1) (C := 4 / c0) haM0 haD0 (by norm_num)
      (by positivity) (by dsimp [aM, aD]; linarith)
    simpa [M, D] using h
  have hn_cond : ∀ᶠ j : ℕ in atTop,
      (n j : ℝ) < c0 * (M j : ℝ) * (D j : ℝ) / 2 := by
    filter_upwards [hMD_gt] with j hj
    have hn_eq : (n j : ℝ) = ((dyadicPow 1 j : ℕ) : ℝ) := by
      simp [n, dyadicPow]
    have hc0pos' : 0 < c0 := hc0pos
    have hmul : 2 * ((dyadicPow 1 j : ℕ) : ℝ) ≤
        c0 * (M j : ℝ) * (D j : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_left hj (show 0 ≤ c0 / 2 by positivity)
      field_simp [hc0pos'.ne'] at this
      linarith
    have hdpos : 0 < ((dyadicPow 1 j : ℕ) : ℝ) := by
      exact_mod_cast dyadicPow_pos 1 j
    rw [hn_eq]
    nlinarith
  rcases eventually_atTop.mp hEv with ⟨ND, hND⟩
  have hD_ge_N : ∀ᶠ j : ℕ in atTop, ND ≤ D j := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aD)
      (C := ((ND + 1 : ℕ) : ℝ)) (by dsimp [aD]; linarith) (by positivity)
    filter_upwards [hlin, eventually_ge_atTop (1 : ℕ)] with j hj hj1
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hcoefnn : (0 : ℝ) ≤ ((ND + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hDcast : (D j : ℝ) = (2 : ℝ) ^ Nat.floor (aD * (j : ℝ)) := by
      simp [D, dyadicPow]
    have hreal : ((ND + 1 : ℕ) : ℝ) ≤ (D j : ℝ) := by
      calc ((ND + 1 : ℕ) : ℝ)
          = ((ND + 1 : ℕ) : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((ND + 1 : ℕ) : ℝ) * (j : ℝ) :=
            mul_le_mul_of_nonneg_left hj1R hcoefnn
        _ ≤ (2 : ℝ) ^ Nat.floor (aD * (j : ℝ)) := hj
        _ = (D j : ℝ) := hDcast.symm
    exact_mod_cast (show ND ≤ D j by
      have hNat : ND + 1 ≤ D j := by exact_mod_cast hreal
      omega)
  have hDMg : ∀ᶠ j : ℕ in atTop,
      dyadicPow aD j * dyadicPow g j ≤ dyadicPow aM j :=
    eventually_mul_dyadicPow_le_dyadicPow haD0 hgpos.le haDg_lt_aM
  have hlogD_le : ∀ j : ℕ,
      Real.log (D j : ℝ) ≤ Real.log 2 * (aD * (j : ℝ)) := by
    intro j
    have hcast : (D j : ℝ) = (2 : ℝ) ^ Nat.floor (aD * (j : ℝ)) := by
      simp [D, dyadicPow]
    rw [hcast, Real.log_pow]
    have hfloor : (Nat.floor (aD * (j : ℝ)) : ℝ) ≤ aD * (j : ℝ) :=
      Nat.floor_le (mul_nonneg haD0 (Nat.cast_nonneg j))
    have hlog2nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hmul := mul_le_mul_of_nonneg_right hfloor hlog2nn
    linarith
  have hD_ge_one : ∀ j : ℕ, (1 : ℝ) ≤ (D j : ℝ) := by
    intro j
    have : 1 ≤ D j := Nat.succ_le_of_lt (dyadicPow_pos aD j)
    exact_mod_cast this
  let coeff : ℕ → ℝ := fun j =>
    4 * C0 * (D j : ℝ) * Real.log (D j : ℝ) / (c0 ^ 2 * (M j : ℝ))
  have hcoeff_nonneg : ∀ j : ℕ, 0 ≤ coeff j := by
    intro j
    have hDpos : 0 < (D j : ℝ) := by exact_mod_cast dyadicPow_pos aD j
    have hMpos : 0 < (M j : ℝ) := by exact_mod_cast dyadicPow_pos aM j
    have hlogDnn : 0 ≤ Real.log (D j : ℝ) := Real.log_nonneg (hD_ge_one j)
    have hc0sq : 0 < c0 ^ 2 := sq_pos_of_pos hc0pos
    dsimp [coeff]
    positivity
  let Kcoeff : ℝ := (4 * C0 / c0 ^ 2) * (aD * Real.log 2)
  have hcoeff_eventually : ∀ᶠ j : ℕ in atTop,
      coeff j ≤ Kcoeff * ((j : ℝ) * ((dyadicPow g j : ℕ) : ℝ)⁻¹) := by
    filter_upwards [hDMg] with j hj
    let G : ℕ := dyadicPow g j
    have hGpos_nat : 0 < G := dyadicPow_pos g j
    have hGpos : 0 < (G : ℝ) := by exact_mod_cast hGpos_nat
    have hMpos_nat : 0 < M j := dyadicPow_pos aM j
    have hMpos : 0 < (M j : ℝ) := by exact_mod_cast hMpos_nat
    have hDMgR : (D j : ℝ) * (G : ℝ) ≤ (M j : ℝ) := by
      have hnat : D j * G ≤ M j := by simpa [D, M, G] using hj
      exact_mod_cast hnat
    have hD_le : (D j : ℝ) ≤ (M j : ℝ) / (G : ℝ) :=
      (le_div_iff₀ hGpos).mpr hDMgR
    have hratio_le : (D j : ℝ) / (M j : ℝ) ≤ (G : ℝ)⁻¹ := by
      calc (D j : ℝ) / (M j : ℝ)
          ≤ ((M j : ℝ) / (G : ℝ)) / (M j : ℝ) :=
            div_le_div_of_nonneg_right hD_le hMpos.le
        _ = (G : ℝ)⁻¹ := by
            field_simp [hMpos.ne', hGpos.ne']
    have hlogDnn : 0 ≤ Real.log (D j : ℝ) := Real.log_nonneg (hD_ge_one j)
    have hlogUppernn : 0 ≤ Real.log 2 * (aD * (j : ℝ)) := by
      have : 0 ≤ aD * (j : ℝ) := mul_nonneg haD0 (Nat.cast_nonneg j)
      positivity
    have hmul_le : ((D j : ℝ) / (M j : ℝ)) * Real.log (D j : ℝ) ≤
        (G : ℝ)⁻¹ * (Real.log 2 * (aD * (j : ℝ))) :=
      mul_le_mul hratio_le (hlogD_le j) hlogDnn (inv_nonneg.mpr hGpos.le)
    have hconst_nn : 0 ≤ 4 * C0 / c0 ^ 2 := by positivity
    have hcoeff_eq : coeff j =
        (4 * C0 / c0 ^ 2) * (((D j : ℝ) / (M j : ℝ)) * Real.log (D j : ℝ)) := by
      dsimp [coeff]
      have hc0sqne : c0 ^ 2 ≠ 0 := by positivity
      have hMne : (M j : ℝ) ≠ 0 := hMpos.ne'
      field_simp [hc0sqne, hMne]
    calc coeff j
        = (4 * C0 / c0 ^ 2) * (((D j : ℝ) / (M j : ℝ)) * Real.log (D j : ℝ)) := hcoeff_eq
      _ ≤ (4 * C0 / c0 ^ 2) * ((G : ℝ)⁻¹ * (Real.log 2 * (aD * (j : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmul_le hconst_nn
      _ = Kcoeff * ((j : ℝ) * (G : ℝ)⁻¹) := by
          dsimp [Kcoeff]
          ring
  have hcoeff_summable : Summable coeff := by
    have hbound_summ : Summable fun j : ℕ =>
        Kcoeff * ((j : ℝ) * ((dyadicPow g j : ℕ) : ℝ)⁻¹) :=
      (summable_nat_mul_inv_dyadicPow hgpos).mul_left Kcoeff
    exact summable_of_eventually_le hcoeff_nonneg hbound_summ hcoeff_eventually
  have htarget_le : ∀ᶠ j : ℕ in atTop,
      (urnArrayMeasure ρ hρ ν).real
          {U : List ℕ → ℕ → UrnState × ℕ |
            rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (n j)} ≤ coeff j := by
    filter_upwards [hD_ge_N, hn_cond] with j hDj hncond
    have hMpos : 0 < M j := dyadicPow_pos aM j
    exact hND (D j) hDj hMpos hncond
  exact summable_of_eventually_le
    (fun j => measureReal_nonneg) hcoeff_summable htarget_le

set_option maxHeartbeats 2000000 in
private theorem dyadic_simBP_rootStopIndex_nonempty_summable
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (_hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t c1 aM aR aR2 aH : ℝ} (hαt : ρ / (1 + m) < t) (_ht1m : t < 1 + m)
    (htsq : t ^ 2 < ρ) (htge1 : 1 ≤ t)
    (hc1pos : 0 < c1) (htc1 : t - 1 < c1) (hc1m : c1 < m)
    (haMpos : 0 < aM) (haM_lt_aR : aM < aR) (haR_lt_aR2 : aR < aR2)
    (haR2_lt_aH : aR2 < aH) :
    Summable fun j : ℕ =>
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          simBP U (rootStopIndex U (dyadicPow aM j))
            (dyadicPow aH j) ≠ []} := by
  classical
  let gap : ℝ := aH - aR2
  have hgappos : 0 < gap := by dsimp [gap]; linarith
  have htsum_eq : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) = m := by
    simpa [mul_comm] using tsum_pmf_mul_natCast_eq ν hmean
  have hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal := by
    rw [htsum_eq]
    exact hm
  have hcrit' : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) := by
    rw [htsum_eq]
    exact hcrit
  have hαt' : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t := by
    rw [htsum_eq]
    exact hαt
  have hα_gt1 : 1 < ρ / (1 + m) := by
    rw [hcrit, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + m)]
    linarith
  have ht1 : 1 < t := lt_trans hα_gt1 hαt
  obtain ⟨Ct, hCtpos, hsurv⟩ :=
    survReal_le_pow_mul_log_div (ρ := ρ) (ν := ν) (t := t)
      hρ hν_summ hm_pos hcrit' ht1 htsq hαt'
  let qtail : ℝ := 1 + (t - 1) / ρ
  have hqtail_gt1 : 1 < qtail := by
    dsimp [qtail]
    have : 0 < (t - 1) / ρ := div_pos (by linarith) hρ
    linarith
  have hqtail_pos : 0 < qtail := lt_trans zero_lt_one hqtail_gt1
  let qcol : ℝ := (1 + m / c1) / 2
  have hmc1_gt1 : 1 < m / c1 := by
    rw [lt_div_iff₀ hc1pos]
    linarith
  have hqcol_gt1 : 1 < qcol := by dsimp [qcol]; linarith
  have hqcol_pos : 0 < qcol := lt_trans zero_lt_one hqcol_gt1
  have hqcolc1_lt_m : qcol * c1 < m := by
    dsimp [qcol]
    field_simp [hc1pos.ne']
    linarith
  obtain ⟨B, hBpos, hμB_gt⟩ :=
    exists_pmfTruncMean_gt (ν := ν) (m := m) (c := qcol * c1) hmean hmean_top hqcolc1_lt_m
  have hμdiff_pos : 0 < pmfTruncMean ν B - qcol * c1 := by linarith
  let κc : ℝ := 2 * (pmfTruncMean ν B - qcol * c1) ^ 2 / ((B : ℝ) ^ 2)
  have hBposR : 0 < (B : ℝ) := by exact_mod_cast hBpos
  have hκcpos : 0 < κc := by
    dsimp [κc]
    positivity
  have hLqtailpos : 0 < Real.log qtail := Real.log_pos hqtail_gt1
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let kexp : ℝ := Real.log 2 * gap / 8
  have hkexp_nonneg : 0 ≤ kexp := by dsimp [kexp]; positivity
  let c0 : ℝ := min 1 (Real.log 2 * gap / (8 * Real.log qtail))
  have hc0pos : 0 < c0 := by
    dsimp [c0]
    exact lt_min zero_lt_one (by positivity)
  have hc0_le1 : c0 ≤ 1 := min_le_left _ _
  have hLc0_le_k : Real.log qtail * c0 ≤ kexp := by
    have hle : c0 ≤ Real.log 2 * gap / (8 * Real.log qtail) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hLqtailpos.le
    have heq : Real.log qtail * (Real.log 2 * gap / (8 * Real.log qtail)) = kexp := by
      dsimp [kexp]
      field_simp [hLqtailpos.ne']
    linarith
  have haM0 : 0 ≤ aM := haMpos.le
  have haRpos : 0 < aR := lt_trans haMpos haM_lt_aR
  have haR0 : 0 ≤ aR := haRpos.le
  have haR2pos : 0 < aR2 := lt_trans haRpos haR_lt_aR2
  have haHpos : 0 < aH := lt_trans haR2pos haR2_lt_aH
  let M : ℕ → ℕ := fun j => dyadicPow aM j
  let R : ℕ → ℕ := fun j => dyadicPow aR j
  let R2 : ℕ → ℕ := fun j => dyadicPow aR2 j
  let H : ℕ → ℕ := fun j => dyadicPow aH j
  let S : ℕ → ℕ := fun j => R j / 2
  let R0 : ℕ → ℕ := fun j => Nat.floor (c0 * (j : ℝ)) + 1
  let η : ℝ := (t - 1) / c1
  have hηlt1 : η < 1 := by
    dsimp [η]
    exact (div_lt_one hc1pos).mpr htc1
  have h1ηpos : 0 < 1 - η := by linarith
  have hRexp_ge1 : ∀ᶠ j : ℕ in atTop, 1 ≤ Nat.floor (aR * (j : ℝ)) := by
    have hlin : Tendsto (fun j : ℕ => aR * (j : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop haRpos tendsto_natCast_atTop_atTop
    filter_upwards [hlin.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    exact Nat.le_floor (by simpa using hj)
  have hS_real : ∀ᶠ j : ℕ in atTop, 2 * (S j : ℝ) = (R j : ℝ) := by
    filter_upwards [hRexp_ge1] with j hj
    let e : ℕ := Nat.floor (aR * (j : ℝ))
    have he : e = (e - 1) + 1 := by omega
    have hRpow : R j = 2 * 2 ^ (e - 1) := by
      change (2 : ℕ) ^ e = 2 * 2 ^ (e - 1)
      calc (2 : ℕ) ^ e = 2 ^ ((e - 1) + 1) := congrArg (fun k : ℕ => (2 : ℕ) ^ k) he
        _ = 2 ^ (e - 1) * 2 := pow_succ _ _
        _ = 2 * 2 ^ (e - 1) := by ring
    have hnat : 2 * S j = R j := by
      dsimp [S]
      rw [hRpow, Nat.mul_div_right _ (by norm_num : 0 < 2)]
    exact_mod_cast hnat
  have hR0_ge_c0 : ∀ j : ℕ, c0 * (j : ℝ) ≤ (R0 j : ℝ) := by
    intro j
    have hfloor : c0 * (j : ℝ) - 1 < (Nat.floor (c0 * (j : ℝ)) : ℝ) :=
      Nat.sub_one_lt_floor _
    dsimp [R0]
    push_cast
    linarith
  have hR0S_ev : ∀ᶠ j : ℕ in atTop, R0 j ≤ S j := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aR) (C := 4 * (c0 + 1))
      haRpos (by positivity)
    filter_upwards [hlin, hS_real, eventually_ge_atTop (1 : ℕ)] with j hlinj hSj hj1
    have hlinR : 4 * (c0 + 1) * (j : ℝ) ≤ (R j : ℝ) := by
      simpa [R, dyadicPow] using hlinj
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hR0le : (R0 j : ℝ) ≤ c0 * (j : ℝ) + 1 := by
      have hfloor : (Nat.floor (c0 * (j : ℝ)) : ℝ) ≤ c0 * (j : ℝ) :=
        Nat.floor_le (mul_nonneg hc0pos.le (Nat.cast_nonneg j))
      dsimp [R0]
      push_cast
      linarith
    have hbig : (R0 j : ℝ) ≤ (S j : ℝ) := by
      nlinarith [hlinR, hSj, hR0le, hj1R, hc0pos]
    exact_mod_cast hbig
  have hRlt_ev : ∀ᶠ j : ℕ in atTop, R j < R2 j := by
    have hgrow := eventually_dyadicPow_ge_mul_dyadicPow (a := aR) (b := aR2) (C := 2)
      haR0 haR_lt_aR2
    filter_upwards [hgrow] with j hj
    have hnat : 2 * R j ≤ R2 j := by
      have hR' := dyadicPow_cast aR j
      have hR2' := dyadicPow_cast aR2 j
      have hj' := hj
      dsimp [R, R2]
      exact_mod_cast hj'
    have hRpos : 0 < R j := dyadicPow_pos aR j
    omega
  have h2M_ev : ∀ᶠ j : ℕ in atTop,
      ∀ r : ℕ, S j ≤ r → r < R j → 2 * (M j : ℝ) ≤ c1 * (r : ℝ) := by
    have hgrow := eventually_dyadicPow_ge_mul_dyadicPow (a := aM) (b := aR) (C := 4 / c1)
      haM0 haM_lt_aR
    filter_upwards [hgrow, hS_real] with j hj hSj r hrS _
    have hj' : (4 / c1) * (M j : ℝ) ≤ (R j : ℝ) := by
      simpa [M, R] using hj
    have h4c : 4 * (M j : ℝ) ≤ c1 * (R j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hj' hc1pos.le
      field_simp [hc1pos.ne'] at hmul
      linarith
    have hRsc : c1 * (R j : ℝ) = 2 * (c1 * (S j : ℝ)) := by
      rw [← hSj]
      ring
    have hS_bound : 2 * (M j : ℝ) ≤ c1 * (S j : ℝ) := by
      nlinarith [h4c, hRsc]
    have hrS_R : (S j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrS
    have := mul_le_mul_of_nonneg_left hrS_R hc1pos.le
    linarith
  have hρc_ev : ∀ᶠ j : ℕ in atTop,
      ∀ r : ℕ, S j ≤ r → r < R j → ρ ≤ c1 * (r : ℝ) := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aR) (C := 4 * (ρ + 1) / c1)
      haRpos (by positivity)
    filter_upwards [hlin, hS_real, eventually_ge_atTop (1 : ℕ)] with j hlinj hSj hj1 r hrS _
    have hlinR : (4 * (ρ + 1) / c1) * (j : ℝ) ≤ (R j : ℝ) := by
      simpa [R, dyadicPow] using hlinj
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hCnn : 0 ≤ 4 * (ρ + 1) / c1 := by positivity
    have hRgeC : 4 * (ρ + 1) / c1 ≤ (R j : ℝ) := by
      calc 4 * (ρ + 1) / c1 = (4 * (ρ + 1) / c1) * 1 := (mul_one _).symm
        _ ≤ (4 * (ρ + 1) / c1) * (j : ℝ) :=
            mul_le_mul_of_nonneg_left hj1R hCnn
        _ ≤ (R j : ℝ) := hlinR
    have hRsc : (R j : ℝ) = 2 * (S j : ℝ) := hSj.symm
    have hrho_le : ρ ≤ c1 * (S j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hRgeC hc1pos.le
      have hcancel : c1 * (4 * (ρ + 1) / c1) = 4 * (ρ + 1) :=
        mul_div_cancel₀ (4 * (ρ + 1)) hc1pos.ne'
      rw [hcancel, hRsc] at hmul
      rw [show c1 * (2 * (S j : ℝ)) = 2 * (c1 * (S j : ℝ)) by ring] at hmul
      have hhalf := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      have hhalf' : 2 * (ρ + 1) ≤ c1 * (S j : ℝ) := by
        calc 2 * (ρ + 1) = (1 / 2 : ℝ) * (4 * (ρ + 1)) := by ring
          _ ≤ (1 / 2 : ℝ) * (2 * (c1 * (S j : ℝ))) := hhalf
          _ = c1 * (S j : ℝ) := by ring
      have hρle2 : ρ ≤ 2 * (ρ + 1) := by linarith only [hρ]
      exact hρle2.trans hhalf'
    have hrS_R : (S j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrS
    exact le_trans hrho_le (mul_le_mul_of_nonneg_left hrS_R hc1pos.le)
  have hRbig_ev : ∀ᶠ j : ℕ in atTop, ρ / (3 * m) ≤ (R j : ℝ) := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aR) (C := ρ / (3 * m))
      haRpos (by positivity)
    filter_upwards [hlin, eventually_ge_atTop (1 : ℕ)] with j hlinj hj1
    have hRline : (ρ / (3 * m)) * (j : ℝ) ≤ (R j : ℝ) := by
      simpa [R, dyadicPow] using hlinj
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hCnn : 0 ≤ ρ / (3 * m) := by positivity
    calc ρ / (3 * m) = (ρ / (3 * m)) * 1 := (mul_one _).symm
      _ ≤ (ρ / (3 * m)) * (j : ℝ) := mul_le_mul_of_nonneg_left hj1R hCnn
      _ ≤ (R j : ℝ) := hRline
  have hH_ev : ∀ᶠ j : ℕ in atTop, 3 ≤ H j := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aH) (C := 4)
      haHpos (by norm_num)
    filter_upwards [hlin, eventually_ge_atTop (1 : ℕ)] with j hlinj hj1
    have hHline : (4 : ℝ) * (j : ℝ) ≤ (H j : ℝ) := by
      simpa [H, dyadicPow] using hlinj
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hge : (4 : ℝ) ≤ (H j : ℝ) := by
      calc (4 : ℝ) = 4 * 1 := (mul_one 4).symm
        _ ≤ 4 * (j : ℝ) := mul_le_mul_of_nonneg_left hj1R (by norm_num)
        _ ≤ (H j : ℝ) := hHline
    have hNat : 4 ≤ H j := by exact_mod_cast hge
    omega
  let Cmass : ℕ → ℝ := fun j =>
    max (2 * m / (1 - η)) (max 1 (m * qtail ^ (R0 j)))
  have hCmass_nonneg : ∀ j : ℕ, 0 ≤ Cmass j := by
    intro j
    have hA : 0 ≤ 2 * m / (1 - η) := by positivity
    have hmax : 2 * m / (1 - η) ≤ Cmass j := by
      dsimp [Cmass]
      exact le_max_left _ _
    exact le_trans hA hmax
  have hCmass_big : ∀ j : ℕ, 2 * m ≤ (1 - η) * Cmass j := by
    intro j
    have hfirst : 2 * m / (1 - η) ≤ Cmass j := by
      dsimp [Cmass]
      exact le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_left hfirst h1ηpos.le
    have hcancel : (1 - η) * (2 * m / (1 - η)) = 2 * m :=
      mul_div_cancel₀ (2 * m) h1ηpos.ne'
    rw [hcancel] at hmul
    exact hmul
  have hCmass_base : ∀ j : ℕ,
      (R0 j : ℝ) * m * qtail ^ (R0 j) ≤ Cmass j * (R0 j : ℝ) := by
    intro j
    have hinner : m * qtail ^ (R0 j) ≤ max 1 (m * qtail ^ (R0 j)) :=
      le_max_right _ _
    have hle : m * qtail ^ (R0 j) ≤ Cmass j := by
      refine le_trans hinner ?_
      dsimp [Cmass]
      exact le_max_right _ _
    have hR0nn : 0 ≤ (R0 j : ℝ) := Nat.cast_nonneg _
    have hleft : (R0 j : ℝ) * m * qtail ^ (R0 j) =
        (m * qtail ^ (R0 j)) * (R0 j : ℝ) := by ring
    rw [hleft]
    exact mul_le_mul_of_nonneg_right hle hR0nn
  have hR0_1 : ∀ j : ℕ, 1 ≤ R0 j := by
    intro j
    dsimp [R0]
    omega
  have hN0big_ev : ∀ᶠ j : ℕ in atTop,
      1 ≤ (R0 j : ℝ) * (qcol - (1 + qcol) / 2) := by
    let coef : ℝ := qcol - (1 + qcol) / 2
    have hcoef : 0 < coef := by dsimp [coef]; linarith only [hqcol_gt1]
    have hten : Tendsto (fun j : ℕ => (c0 * coef) * (j : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos hc0pos hcoef) tendsto_natCast_atTop_atTop
    filter_upwards [hten.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    have hmul : (c0 * coef) * (j : ℝ) ≤ (R0 j : ℝ) * coef := by
      have h1 := mul_le_mul_of_nonneg_right (hR0_ge_c0 j) hcoef.le
      have hleft : (c0 * coef) * (j : ℝ) = (c0 * (j : ℝ)) * coef := by ring
      rw [hleft]
      exact h1
    dsimp [coef] at hmul hj ⊢
    linarith only [hmul, hj]
  have hN0rate_ev : ∀ᶠ j : ℕ in atTop,
      1 ≤ (2 * (pmfTruncMean ν B - qcol * c1) ^ 2 / ((B : ℝ) ^ 2)) *
        (R0 j : ℝ) * ((1 + qcol) / 2 - 1) := by
    let coef2 : ℝ := (1 + qcol) / 2 - 1
    have hcoef2 : 0 < coef2 := by dsimp [coef2]; linarith
    let coeflin : ℝ := κc * c0 * coef2
    have hcoeflin : 0 < coeflin := by dsimp [coeflin]; positivity
    have hten : Tendsto (fun j : ℕ => coeflin * (j : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hcoeflin tendsto_natCast_atTop_atTop
    filter_upwards [hten.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    have h1 : κc * (c0 * (j : ℝ)) ≤ κc * (R0 j : ℝ) :=
      mul_le_mul_of_nonneg_left (hR0_ge_c0 j) hκcpos.le
    have h2 : κc * (c0 * (j : ℝ)) * coef2 ≤ κc * (R0 j : ℝ) * coef2 :=
      mul_le_mul_of_nonneg_right h1 hcoef2.le
    have hrearr : coeflin * (j : ℝ) = κc * (c0 * (j : ℝ)) * coef2 := by
      dsimp [coeflin]
      ring
    rw [hrearr] at hj
    have hgoal : 1 ≤ κc * (R0 j : ℝ) * coef2 := le_trans hj h2
    simpa [κc, coef2] using hgoal
  have hE2_bound_ev : ∀ᶠ j : ℕ in atTop,
      (urnArrayMeasure ρ hρ ν).real
          {U : List ℕ → ℕ → UrnState × ℕ |
            simBP U (rootStopIndex U (M j)) (H j) ≠ []} ≤
        Ct * Real.log (((H j - 1 : ℕ)) : ℝ) / (((H j - 1 : ℕ)) : ℝ) *
            (Cmass j * (R2 j : ℝ)) +
          (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
            ¬ goodColor x (R0 j) c1 (R2 j)} +
          ((2 : ℝ) ^ (M j - 1) * (7 / 8 : ℝ) ^ (R j - S j) +
            8 * (m₂ + m ^ 2) / (m ^ 2 * (R j : ℝ)) +
            Real.exp (-(ρ / (6 * m)) *
              Real.log (((R2 j + 1 : ℕ) : ℝ) / ((R j + 1 : ℕ) : ℝ)))) := by
    filter_upwards [hH_ev, hR0S_ev, hRlt_ev, h2M_ev, hρc_ev, hRbig_ev]
      with j hHj hR0Sj hRltj h2Mj hρcj hRbigj
    have hcall := urnArrayMeasure_simBP_rootStopIndex_nonempty_le
      ρ hρ ν hν_summ hρν hmean hsecond hmean_top hsecond_top hm htge1 hCtpos hsurv
      (M := M j) (H := H j) (R0 := R0 j) (S := S j) (R := R j) (R2 := R2 j)
      (c1 := c1) (Cmass := Cmass j)
      (dyadicPow_pos aM j) hHj hR0Sj (Nat.div_le_self (R j) 2)
      (Nat.succ_le_of_lt (dyadicPow_pos aR j)) hRltj h2Mj hρcj hRbigj
      (hR0_1 j) hc1pos hηlt1 (hCmass_nonneg j) (hCmass_big j) (hCmass_base j)
    simpa [M, H, R0, S, R, R2, Cmass, qtail] using hcall
  let g : ℝ := gap / 2
  have hgpos : 0 < g := by dsimp [g]; linarith
  have hg0 : 0 ≤ g := hgpos.le
  have haR2_0 : 0 ≤ aR2 := haR2pos.le
  have haR2g_lt_aH : aR2 + g < aH := by dsimp [g, gap]; linarith
  have hR2H_mul_ev : ∀ᶠ j : ℕ in atTop, R2 j * dyadicPow g j ≤ H j := by
    have h := eventually_mul_dyadicPow_le_dyadicPow (a := aR2) (b := g) (c := aH)
      haR2_0 hg0 haR2g_lt_aH
    simpa [R2, H] using h
  have hR0_le_real : ∀ j : ℕ, (R0 j : ℝ) ≤ c0 * (j : ℝ) + 1 := by
    intro j
    have hfloor : (Nat.floor (c0 * (j : ℝ)) : ℝ) ≤ c0 * (j : ℝ) :=
      Nat.floor_le (mul_nonneg hc0pos.le (Nat.cast_nonneg j))
    dsimp [R0]
    push_cast
    linarith only [hfloor]
  let Bmass : ℝ := max (2 * m / (1 - η)) (max 1 (m * qtail))
  have hBmass_ge_A : 2 * m / (1 - η) ≤ Bmass := le_max_left _ _
  have hBmass_ge_one : 1 ≤ Bmass :=
    le_trans (le_max_left 1 (m * qtail)) (le_max_right _ _)
  have hBmass_pos : 0 < Bmass := lt_of_lt_of_le zero_lt_one hBmass_ge_one
  have hBmass_nonneg : 0 ≤ Bmass := hBmass_pos.le
  have hCmass_bound : ∀ j : ℕ, Cmass j ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
    intro j
    have hExp_ge_one : 1 ≤ Real.exp (kexp * (j : ℝ)) := by
      have h0 : 0 ≤ kexp * (j : ℝ) := mul_nonneg hkexp_nonneg (Nat.cast_nonneg j)
      simpa [Real.exp_zero] using Real.exp_le_exp.mpr h0
    have hqpow_le : qtail ^ (R0 j) ≤ qtail * Real.exp (kexp * (j : ℝ)) := by
      calc qtail ^ (R0 j) = Real.exp (Real.log qtail * (R0 j : ℝ)) :=
            real_pow_eq_exp_log_mul hqtail_pos (R0 j)
        _ ≤ Real.exp (Real.log qtail * (c0 * (j : ℝ) + 1)) := by
            refine Real.exp_le_exp.mpr ?_
            exact mul_le_mul_of_nonneg_left (hR0_le_real j) hLqtailpos.le
        _ ≤ Real.exp (Real.log qtail + kexp * (j : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hrew : Real.log qtail * (c0 * (j : ℝ) + 1) =
                (Real.log qtail * c0) * (j : ℝ) + Real.log qtail := by ring
            have hmul := mul_le_mul_of_nonneg_right hLc0_le_k (Nat.cast_nonneg j)
            linarith only [hrew, hmul]
        _ = qtail * Real.exp (kexp * (j : ℝ)) := by
            rw [Real.exp_add, Real.exp_log hqtail_pos]
    have hmulq : m * qtail ^ (R0 j) ≤ m * (qtail * Real.exp (kexp * (j : ℝ))) :=
      mul_le_mul_of_nonneg_left hqpow_le hm.le
    have hmulq' : m * (qtail * Real.exp (kexp * (j : ℝ))) =
        (m * qtail) * Real.exp (kexp * (j : ℝ)) := by ring
    have hmaxq : m * qtail ≤ Bmass := by
      have hinner : m * qtail ≤ max 1 (m * qtail) := le_max_right _ _
      have hmiddle : max 1 (m * qtail) ≤ Bmass := by
        dsimp [Bmass]
        exact le_max_right _ _
      exact le_trans hinner hmiddle
    have hqm_le : m * qtail ^ (R0 j) ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
      rw [hmulq'] at hmulq
      exact hmulq.trans (mul_le_mul_of_nonneg_right hmaxq (Real.exp_pos _).le)
    have h1_le : 1 ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ Bmass * Real.exp (kexp * (j : ℝ)) :=
            mul_le_mul hBmass_ge_one hExp_ge_one zero_le_one hBmass_nonneg
    have hA_le : 2 * m / (1 - η) ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
      calc 2 * m / (1 - η) ≤ Bmass := hBmass_ge_A
        _ = Bmass * 1 := (mul_one Bmass).symm
        _ ≤ Bmass * Real.exp (kexp * (j : ℝ)) :=
            mul_le_mul_of_nonneg_left hExp_ge_one hBmass_nonneg
    have hinner_le : max 1 (m * qtail ^ (R0 j)) ≤
        Bmass * Real.exp (kexp * (j : ℝ)) := max_le h1_le hqm_le
    dsimp [Cmass]
    exact max_le hA_le hinner_le
  have hR2divH_le_ev : ∀ᶠ j : ℕ in atTop,
      (R2 j : ℝ) / (H j : ℝ) ≤
        Real.exp (Real.log 2) * Real.exp (-(Real.log 2 * g) * (j : ℝ)) := by
    filter_upwards [hR2H_mul_ev] with j hprod
    have hGpos : 0 < (dyadicPow g j : ℝ) := by
      exact_mod_cast dyadicPow_pos g j
    have hHpos : 0 < (H j : ℝ) := by
      exact_mod_cast dyadicPow_pos aH j
    have hprodR : (R2 j : ℝ) * (dyadicPow g j : ℝ) ≤ (H j : ℝ) := by
      have hnat : R2 j * dyadicPow g j ≤ H j := by simpa [R2, H] using hprod
      exact_mod_cast hnat
    have hR2_le : (R2 j : ℝ) ≤ (H j : ℝ) / (dyadicPow g j : ℝ) :=
      (le_div_iff₀ hGpos).mpr hprodR
    have hR2div : (R2 j : ℝ) / (H j : ℝ) ≤ (dyadicPow g j : ℝ)⁻¹ := by
      calc (R2 j : ℝ) / (H j : ℝ)
          ≤ ((H j : ℝ) / (dyadicPow g j : ℝ)) / (H j : ℝ) :=
            div_le_div_of_nonneg_right hR2_le hHpos.le
        _ = (dyadicPow g j : ℝ)⁻¹ := by
            field_simp [hHpos.ne', hGpos.ne']
    exact hR2div.trans (inv_dyadicPow_le_exp_log hg0 j)
  let cdecay : ℝ := Real.log 2 * gap / 4
  have hcdecaypos : 0 < cdecay := by dsimp [cdecay]; positivity
  let const1 : ℝ := 2 * Ct * Real.log 2 * aH * Bmass * Real.exp (Real.log 2)
  let g1 : ℕ → ℝ := fun j => const1 * ((j : ℝ) * Real.exp (-cdecay * (j : ℝ)))
  have hg1_summ : Summable g1 :=
    (summable_nat_mul_exp_neg hcdecaypos).mul_left const1
  have haH0 : 0 ≤ aH := haHpos.le
  have hf1_ev : ∀ᶠ j : ℕ in atTop,
      Ct * Real.log (((H j - 1 : ℕ)) : ℝ) / (((H j - 1 : ℕ)) : ℝ) *
          (Cmass j * (R2 j : ℝ)) ≤ g1 j := by
    filter_upwards [hH_ev, hR2divH_le_ev] with j hHj hR2divj
    have hHpos : 0 < (H j : ℝ) := by
      exact_mod_cast (by omega : 0 < H j)
    have hHm1pos : 0 < (((H j - 1 : ℕ)) : ℝ) := by
      exact_mod_cast (by omega : 0 < H j - 1)
    have hlog_le : Real.log (((H j - 1 : ℕ)) : ℝ) ≤ Real.log (H j : ℝ) :=
      Real.log_le_log hHm1pos (by exact_mod_cast Nat.sub_le (H j) 1)
    have hlogH_nonneg : 0 ≤ Real.log (H j : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H j))
    have hden_le : (H j : ℝ) / 2 ≤ (((H j - 1 : ℕ)) : ℝ) := by
      have hNat : H j ≤ 2 * (H j - 1) := by omega
      have hR : (H j : ℝ) ≤ 2 * (((H j - 1 : ℕ)) : ℝ) := by exact_mod_cast hNat
      linarith only [hR]
    have h1 : Real.log (((H j - 1 : ℕ)) : ℝ) / (((H j - 1 : ℕ)) : ℝ) ≤
        Real.log (H j : ℝ) / (((H j - 1 : ℕ)) : ℝ) :=
      div_le_div_of_nonneg_right hlog_le hHm1pos.le
    have h2 : Real.log (H j : ℝ) / (((H j - 1 : ℕ)) : ℝ) ≤
        Real.log (H j : ℝ) / ((H j : ℝ) / 2) :=
      div_le_div_of_nonneg_left hlogH_nonneg (by positivity) hden_le
    have hright : Real.log (H j : ℝ) / ((H j : ℝ) / 2) =
        2 * Real.log (H j : ℝ) / (H j : ℝ) := by
      field_simp [hHpos.ne']
    rw [hright] at h2
    have hratio_le : Real.log (((H j - 1 : ℕ)) : ℝ) / (((H j - 1 : ℕ)) : ℝ) ≤
        2 * Real.log (H j : ℝ) / (H j : ℝ) := h1.trans h2
    have hlogH_le : Real.log (H j : ℝ) ≤ Real.log 2 * (aH * (j : ℝ)) := by
      have hHcast : (H j : ℝ) = (2 : ℝ) ^ Nat.floor (aH * (j : ℝ)) := by
        simp [H, dyadicPow]
      rw [hHcast, Real.log_pow]
      have hfloor : (Nat.floor (aH * (j : ℝ)) : ℝ) ≤ aH * (j : ℝ) :=
        Nat.floor_le (mul_nonneg haHpos.le (Nat.cast_nonneg j))
      have hmul := mul_le_mul_of_nonneg_right hfloor hlog2pos.le
      simpa [mul_comm] using hmul
    have hright1 : (H j : ℝ) * (2 * Real.log (H j : ℝ) / (H j : ℝ)) =
        2 * Real.log (H j : ℝ) := by
      field_simp [hHpos.ne']
    have hQ_le : (H j : ℝ) *
        (Real.log (((H j - 1 : ℕ)) : ℝ) / (((H j - 1 : ℕ)) : ℝ)) ≤
        2 * Real.log 2 * (aH * (j : ℝ)) := by
      calc (H j : ℝ) * (Real.log (((H j - 1 : ℕ)) : ℝ) / (((H j - 1 : ℕ)) : ℝ))
          ≤ (H j : ℝ) * (2 * Real.log (H j : ℝ) / (H j : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio_le hHpos.le
        _ = 2 * Real.log (H j : ℝ) := hright1
        _ ≤ 2 * (Real.log 2 * (aH * (j : ℝ))) := by
            have hmul := mul_le_mul_of_nonneg_left hlogH_le (by norm_num : (0 : ℝ) ≤ 2)
            linarith only [hmul]
        _ = 2 * Real.log 2 * (aH * (j : ℝ)) := by ring
    have hExp_prod_le :
        Real.exp (kexp * (j : ℝ)) * Real.exp (-(Real.log 2 * g) * (j : ℝ)) ≤
          Real.exp (-cdecay * (j : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiff : kexp + (-(Real.log 2 * g)) =
          -cdecay - (Real.log 2 * gap / 8) := by
        dsimp [kexp, g, cdecay]
        ring
      have hnn : 0 ≤ Real.log 2 * gap / 8 := by positivity
      have hcoeff : kexp + (-(Real.log 2 * g)) ≤ -cdecay := by
        linarith only [hdiff, hnn]
      have hmul := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg j)
      calc kexp * (j : ℝ) + (-(Real.log 2 * g)) * (j : ℝ)
          = (kexp + (-(Real.log 2 * g))) * (j : ℝ) := by ring
        _ ≤ -cdecay * (j : ℝ) := hmul
    have hProd_le :
        Cmass j * ((R2 j : ℝ) / (H j : ℝ)) ≤
          (Bmass * Real.exp (Real.log 2)) * Real.exp (-cdecay * (j : ℝ)) := by
      have hBexp_nn : 0 ≤ Bmass * Real.exp (Real.log 2) :=
        mul_nonneg hBmass_nonneg (Real.exp_pos _).le
      calc Cmass j * ((R2 j : ℝ) / (H j : ℝ))
          ≤ (Bmass * Real.exp (kexp * (j : ℝ))) *
              (Real.exp (Real.log 2) * Real.exp (-(Real.log 2 * g) * (j : ℝ))) :=
            mul_le_mul (hCmass_bound j) hR2divj
              (div_nonneg (Nat.cast_nonneg _) hHpos.le)
              (mul_nonneg hBmass_nonneg (Real.exp_pos _).le)
        _ = (Bmass * Real.exp (Real.log 2)) *
              (Real.exp (kexp * (j : ℝ)) * Real.exp (-(Real.log 2 * g) * (j : ℝ))) := by
            ring
        _ ≤ (Bmass * Real.exp (Real.log 2)) * Real.exp (-cdecay * (j : ℝ)) :=
            mul_le_mul_of_nonneg_left hExp_prod_le hBexp_nn
    have hf1_eq :
        Ct * Real.log (((H j - 1 : ℕ)) : ℝ) / (((H j - 1 : ℕ)) : ℝ) *
            (Cmass j * (R2 j : ℝ)) =
          Ct * ((H j : ℝ) *
              (Real.log (((H j - 1 : ℕ)) : ℝ) / (((H j - 1 : ℕ)) : ℝ))) *
            (Cmass j * ((R2 j : ℝ) / (H j : ℝ))) := by
      field_simp [hHpos.ne', hHm1pos.ne']
    have h2log_nn : 0 ≤ 2 * Real.log 2 := by linarith only [hlog2pos]
    have haHj_nn : 0 ≤ aH * (j : ℝ) := mul_nonneg haHpos.le (Nat.cast_nonneg j)
    have hQup_nn : 0 ≤ 2 * Real.log 2 * (aH * (j : ℝ)) :=
      mul_nonneg h2log_nn haHj_nn
    have hCtQup_nn : 0 ≤ Ct * (2 * Real.log 2 * (aH * (j : ℝ))) :=
      mul_nonneg hCtpos.le hQup_nn
    have hProd_nn : 0 ≤ Cmass j * ((R2 j : ℝ) / (H j : ℝ)) :=
      mul_nonneg (hCmass_nonneg j) (div_nonneg (Nat.cast_nonneg _) hHpos.le)
    have hCtQ_le : Ct * ((H j : ℝ) *
        (Real.log (((H j - 1 : ℕ)) : ℝ) / (((H j - 1 : ℕ)) : ℝ))) ≤
        Ct * (2 * Real.log 2 * (aH * (j : ℝ))) :=
      mul_le_mul_of_nonneg_left hQ_le hCtpos.le
    calc Ct * Real.log (((H j - 1 : ℕ)) : ℝ) / (((H j - 1 : ℕ)) : ℝ) *
          (Cmass j * (R2 j : ℝ))
        = Ct * ((H j : ℝ) *
              (Real.log (((H j - 1 : ℕ)) : ℝ) / (((H j - 1 : ℕ)) : ℝ))) *
            (Cmass j * ((R2 j : ℝ) / (H j : ℝ))) := hf1_eq
      _ ≤ Ct * (2 * Real.log 2 * (aH * (j : ℝ))) *
            ((Bmass * Real.exp (Real.log 2)) * Real.exp (-cdecay * (j : ℝ))) :=
          mul_le_mul hCtQ_le hProd_le hProd_nn hCtQup_nn
      _ = g1 j := by
          dsimp [g1, const1]
          ring
  let g2 : ℕ → ℝ := fun j => 2 * Real.exp (-(κc * c0) * (j : ℝ))
  have hg2_summ : Summable g2 :=
    (summable_exp_neg_mul (mul_pos hκcpos hc0pos)).mul_left 2
  have hGoodC_ev : ∀ᶠ j : ℕ in atTop,
      (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
        ¬ goodColor x (R0 j) c1 (R2 j)} ≤ g2 j := by
    filter_upwards [hN0big_ev, hN0rate_ev] with j hbig hrate
    have hbound := colorC_lower_envelope_tail (ρ := ρ) hρ ν (B := B) hBpos
      (c₁ := c1) (q := qcol) hc1pos hqcol_gt1 hμB_gt (N0 := R0 j) (R2 := R2 j)
      (hR0_1 j) hbig hrate
    have hset : {x : ℕ → UrnState × ℕ | ¬ goodColor x (R0 j) c1 (R2 j)} =
        {x : ℕ → UrnState × ℕ | ∃ r : ℕ,
          R0 j ≤ r ∧ r ≤ R2 j ∧ colorC x r < c1 * (r : ℝ)} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      unfold goodColor
      push Not
      constructor
      · rintro ⟨s, h1, h2, h3⟩
        exact ⟨s, h1, h2, h3⟩
      · rintro ⟨s, h1, h2, h3⟩
        exact ⟨s, h1, h2, h3⟩
    have hbound' : (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | ∃ r : ℕ,
          R0 j ≤ r ∧ r ≤ R2 j ∧ colorC x r < c1 * (r : ℝ)} ≤
        2 * Real.exp (-(κc) * (R0 j : ℝ)) := by
      simpa [κc] using hbound
    have hgood_le : (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
        ¬ goodColor x (R0 j) c1 (R2 j)} ≤
        2 * Real.exp (-(κc) * (R0 j : ℝ)) := by
      rw [hset]
      exact hbound'
    have hge : (κc * c0) * (j : ℝ) ≤ κc * (R0 j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (hR0_ge_c0 j) hκcpos.le
      have hleft : κc * (c0 * (j : ℝ)) = (κc * c0) * (j : ℝ) := by ring
      rw [hleft] at hmul
      exact hmul
    have harg : -κc * (R0 j : ℝ) ≤ -(κc * c0) * (j : ℝ) := by
      linarith only [hge]
    have hexp_le : Real.exp (-(κc) * (R0 j : ℝ)) ≤
        Real.exp (-(κc * c0) * (j : ℝ)) := Real.exp_le_exp.mpr harg
    calc (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
          ¬ goodColor x (R0 j) c1 (R2 j)}
        ≤ 2 * Real.exp (-(κc) * (R0 j : ℝ)) := hgood_le
      _ ≤ 2 * Real.exp (-(κc * c0) * (j : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  let g3 : ℕ → ℝ := fun j => (2 : ℝ) ^ (M j) * (15 / 16 : ℝ) ^ (R j)
  have hg3_summ : Summable g3 := by
    have h := summable_two_pow_dyadicPow_mul_rpow (a := aM) (b := aR)
      (r := 15 / 16) haMpos haM_lt_aR (by norm_num) (by norm_num)
    simpa [g3, M, R] using h
  have hf3_ev : ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (M j - 1) * (7 / 8 : ℝ) ^ (R j - S j) ≤ g3 j := by
    filter_upwards [hS_real] with j hSj
    have hnatR : R j = 2 * S j := by exact_mod_cast hSj.symm
    have hRS : R j - S j = S j := by omega
    have hpowS : (7 / 8 : ℝ) ^ (S j) ≤ (15 / 16 : ℝ) ^ (R j) := by
      have hRrewrite : (15 / 16 : ℝ) ^ (R j) =
          ((15 / 16 : ℝ) ^ 2) ^ (S j) := by
        rw [hnatR, pow_mul]
      rw [hRrewrite]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) (S j)
    have hMpow : (2 : ℝ) ^ (M j - 1) ≤ (2 : ℝ) ^ (M j) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le (M j) 1)
    rw [hRS]
    exact mul_le_mul hMpow hpowS (pow_nonneg (by norm_num) _)
      (pow_nonneg (by norm_num) _)
  let g4 : ℕ → ℝ := fun j => (8 * (m₂ + m ^ 2) / m ^ 2) * ((R j : ℝ)⁻¹)
  have hg4_summ : Summable g4 := by
    have h := (summable_inv_dyadicPow haRpos).mul_left (8 * (m₂ + m ^ 2) / m ^ 2)
    simpa [g4, R] using h
  have hf4_eq : ∀ j : ℕ,
      8 * (m₂ + m ^ 2) / (m ^ 2 * (R j : ℝ)) = g4 j := by
    intro j
    have hRne : (R j : ℝ) ≠ 0 := by
      exact_mod_cast (dyadicPow_pos aR j).ne'
    have hmne : m ^ 2 ≠ 0 := by positivity
    dsimp [g4]
    field_simp [hRne, hmne]
  let g5 : ℕ → ℝ := fun j =>
    Real.exp (-(ρ / (6 * m)) *
      Real.log (((R2 j + 1 : ℕ) : ℝ) / ((R j + 1 : ℕ) : ℝ)))
  have hg5_summ : Summable g5 := by
    have hρ6m : 0 < ρ / (6 * m) := by positivity
    have h := summable_exp_neg_const_mul_log_ratio_dyadic
      (c := ρ / (6 * m)) (a := aR) (b := aR2) hρ6m haRpos haR_lt_aR2
    simpa [g5, R, R2] using h
  have hE2_major_ev : ∀ᶠ j : ℕ in atTop,
      (urnArrayMeasure ρ hρ ν).real {U : List ℕ → ℕ → UrnState × ℕ |
        simBP U (rootStopIndex U (M j)) (H j) ≠ []} ≤
        g1 j + g2 j + g3 j + g4 j + g5 j := by
    filter_upwards [hE2_bound_ev, hf1_ev, hGoodC_ev, hf3_ev] with j hE2 hf1 hgc hf3
    let f1 : ℝ := Ct * Real.log (((H j - 1 : ℕ)) : ℝ) /
      (((H j - 1 : ℕ)) : ℝ) * (Cmass j * (R2 j : ℝ))
    let hc : ℝ := (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
      ¬ goodColor x (R0 j) c1 (R2 j)}
    let f3 : ℝ := (2 : ℝ) ^ (M j - 1) * (7 / 8 : ℝ) ^ (R j - S j)
    let f4 : ℝ := 8 * (m₂ + m ^ 2) / (m ^ 2 * (R j : ℝ))
    let f5 : ℝ := Real.exp (-(ρ / (6 * m)) *
      Real.log (((R2 j + 1 : ℕ) : ℝ) / ((R j + 1 : ℕ) : ℝ)))
    have hE2' : (urnArrayMeasure ρ hρ ν).real {U : List ℕ → ℕ → UrnState × ℕ |
        simBP U (rootStopIndex U (M j)) (H j) ≠ []} ≤ f1 + hc + (f3 + f4 + f5) := by
      simpa [f1, hc, f3, f4, f5] using hE2
    have hf1' : f1 ≤ g1 j := by simpa [f1] using hf1
    have hgc' : hc ≤ g2 j := by simpa [hc] using hgc
    have hf3' : f3 ≤ g3 j := by simpa [f3] using hf3
    have hf4' : f4 ≤ g4 j := by
      have := hf4_eq j
      dsimp [f4, g4] at this ⊢
      exact le_of_eq this
    have hf5' : f5 ≤ g5 j := by
      dsimp [f5, g5]
      exact le_rfl
    have hle1 : f1 + hc ≤ g1 j + g2 j := add_le_add hf1' hgc'
    have hle2 : f3 + f4 + f5 ≤ g3 j + g4 j + g5 j :=
      add_le_add (add_le_add hf3' hf4') hf5'
    calc (urnArrayMeasure ρ hρ ν).real {U : List ℕ → ℕ → UrnState × ℕ |
          simBP U (rootStopIndex U (M j)) (H j) ≠ []}
        ≤ f1 + hc + (f3 + f4 + f5) := hE2'
      _ = (f1 + hc) + (f3 + f4 + f5) := rfl
      _ ≤ (g1 j + g2 j) + (g3 j + g4 j + g5 j) := add_le_add hle1 hle2
      _ = g1 j + g2 j + g3 j + g4 j + g5 j := by ring
  have hg12 : Summable fun j : ℕ => g1 j + g2 j := hg1_summ.add hg2_summ
  have hg123 : Summable fun j : ℕ => g1 j + g2 j + g3 j := hg12.add hg3_summ
  have hg1234 : Summable fun j : ℕ => g1 j + g2 j + g3 j + g4 j :=
    hg123.add hg4_summ
  have hg12345 : Summable fun j : ℕ =>
      g1 j + g2 j + g3 j + g4 j + g5 j := hg1234.add hg5_summ
  refine summable_of_eventually_le (fun j => measureReal_nonneg) hg12345 ?_
  simpa [M, H] using hE2_major_ev

set_option maxHeartbeats 2000000 in
private theorem dyadic_simBP_rootStopIndex_tail_summable
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t c1 δ : ℝ} (hαt : ρ / (1 + m) < t) (ht1m : t < 1 + m)
    (htsq : t ^ 2 < ρ) (htge1 : 1 ≤ t)
    (hc1pos : 0 < c1) (htc1 : t - 1 < c1) (hc1m : c1 < m) (hδ : 0 < δ) :
    Summable fun j : ℕ =>
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          simBP U (rootStopIndex U (dyadicPow (1 / 2 + δ) j))
            (dyadicPow (1 / 2 + 4 * δ) j) ≠ []} := by
  have haMpos : 0 < (1 / 2 + δ : ℝ) := by linarith
  have haM_lt_aR : (1 / 2 + δ : ℝ) < 1 / 2 + 2 * δ := by linarith
  have haR_lt_aR2 : (1 / 2 + 2 * δ : ℝ) < 1 / 2 + 3 * δ := by linarith
  have haR2_lt_aH : (1 / 2 + 3 * δ : ℝ) < 1 / 2 + 4 * δ := by linarith
  exact dyadic_simBP_rootStopIndex_nonempty_summable ρ hρ ν hν0 hmean hsecond
    hmean_top hsecond_top hm hcrit hν_summ hρν hαt ht1m htsq htge1 hc1pos htc1 hc1m
    haMpos haM_lt_aR haR_lt_aR2 haR2_lt_aH

set_option maxHeartbeats 2000000 in
private theorem dyadic_height_tail_summable
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t c1 δ : ℝ} (hαt : ρ / (1 + m) < t) (ht1m : t < 1 + m)
    (htsq : t ^ 2 < ρ) (htge1 : 1 ≤ t)
    (hc1pos : 0 < c1) (htc1 : t - 1 < c1) (hc1m : c1 < m) (hδ : 0 < δ) :
    Summable fun j : ℕ =>
      (tbrwTrajectory ρ ν).real
        {x : ℕ → TBRWState |
          dyadicPow (1 / 2 + 4 * δ) j ≤ treeHeight (x (2 ^ j))} := by
  classical
  let μU := urnArrayMeasure ρ hρ ν
  let E1 : ℕ → Set (List ℕ → ℕ → UrnState × ℕ) := fun j =>
    {U | rootStopIndex U (dyadicPow (1 / 2 + δ) j) ≤
      rootLoopCount (simTBRW U) (2 ^ j)}
  let E2 : ℕ → Set (List ℕ → ℕ → UrnState × ℕ) := fun j =>
    {U | simBP U (rootStopIndex U (dyadicPow (1 / 2 + δ) j))
      (dyadicPow (1 / 2 + 4 * δ) j) ≠ []}
  let Bad : Set (List ℕ → ℕ → UrnState × ℕ) := {U | ¬ ValidUrnArray U}
  have hsum1 : Summable fun j : ℕ => μU.real (E1 j) := by
    simpa [μU, E1] using
      dyadic_rootLoopCount_tail_summable ρ hρ ν hν0 hmean hsecond hmean_top
        hsecond_top hm hcrit hν_summ hρν hαt ht1m htsq htge1 hδ
  have hsum2 : Summable fun j : ℕ => μU.real (E2 j) :=
    dyadic_simBP_rootStopIndex_tail_summable ρ hρ ν hν0 hmean hsecond hmean_top
      hsecond_top hm hcrit hν_summ hρν hαt ht1m htsq htge1 hc1pos htc1 hc1m hδ
  have hBad_zero_meas : μU Bad = 0 := by
    have hvalid := ae_validUrnArray (ρ := ρ) hρ (ν := ν) hν_summ hρν
    rw [ae_iff] at hvalid
    simpa [Bad, μU] using hvalid
  have hBad_real : μU.real Bad = 0 := by
    rw [measureReal_def, hBad_zero_meas]
    simp
  have hpre_meas : ∀ j : ℕ,
      MeasurableSet {x : ℕ → TBRWState |
        dyadicPow (1 / 2 + 4 * δ) j ≤ treeHeight (x (2 ^ j))} := by
    intro j
    have hheight : Measurable fun x : ℕ → TBRWState => treeHeight (x (2 ^ j)) :=
      (measurable_from_top (f := fun s : TBRWState => treeHeight s)).comp
        (measurable_pi_apply (2 ^ j))
    exact measurableSet_le measurable_const hheight
  have hreal_map : ∀ j : ℕ,
      (tbrwTrajectory ρ ν).real {x : ℕ → TBRWState |
          dyadicPow (1 / 2 + 4 * δ) j ≤ treeHeight (x (2 ^ j))} =
        μU.real (simTBRW ⁻¹' {x : ℕ → TBRWState |
          dyadicPow (1 / 2 + 4 * δ) j ≤ treeHeight (x (2 ^ j))}) := by
    intro j
    rw [measureReal_def, measureReal_def]
    congr 1
    rw [← simTBRW_law ρ hρ ν]
    exact Measure.map_apply measurable_simTBRW (hpre_meas j)
  have hsub : ∀ j : ℕ,
      simTBRW ⁻¹' {x : ℕ → TBRWState |
          dyadicPow (1 / 2 + 4 * δ) j ≤ treeHeight (x (2 ^ j))} ⊆
        E1 j ∪ E2 j ∪ Bad := by
    intro j U hU
    by_cases hbad : U ∈ Bad
    · exact Or.inr hbad
    · have hvalid : ValidUrnArray U := by
        by_contra hnot
        exact hbad hnot
      by_cases h1 : U ∈ E1 j
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : U ∈ E2 j
        · exact Or.inl (Or.inr h2)
        · have hnil : simBP U (rootStopIndex U (dyadicPow (1 / 2 + δ) j))
              (dyadicPow (1 / 2 + 4 * δ) j) = [] := by
            by_contra hne
            exact h2 hne
          have hlt : rootLoopCount (simTBRW U) (2 ^ j) <
              rootStopIndex U (dyadicPow (1 / 2 + δ) j) := by
            have hnotle : ¬ rootStopIndex U (dyadicPow (1 / 2 + δ) j) ≤
                rootLoopCount (simTBRW U) (2 ^ j) := h1
            exact Nat.lt_of_not_ge hnotle
          have hheight_lt := simTBRW_height_lt_of_simBP_eq_nil hvalid hnil hlt
          have hU' : dyadicPow (1 / 2 + 4 * δ) j ≤
              treeHeight (simTBRW U (2 ^ j)) := hU
          omega
  have hpoint_le : ∀ j : ℕ,
      (tbrwTrajectory ρ ν).real {x : ℕ → TBRWState |
          dyadicPow (1 / 2 + 4 * δ) j ≤ treeHeight (x (2 ^ j))} ≤
        μU.real (E1 j) + μU.real (E2 j) := by
    intro j
    rw [hreal_map j]
    have h1 : μU.real (simTBRW ⁻¹' {x : ℕ → TBRWState |
          dyadicPow (1 / 2 + 4 * δ) j ≤ treeHeight (x (2 ^ j))}) ≤
        μU.real (E1 j ∪ E2 j ∪ Bad) := measureReal_mono (hsub j)
    have h2 : μU.real (E1 j ∪ E2 j ∪ Bad) ≤
        μU.real (E1 j ∪ E2 j) + μU.real Bad := measureReal_union_le _ _
    have h3 : μU.real (E1 j ∪ E2 j) ≤ μU.real (E1 j) + μU.real (E2 j) :=
      measureReal_union_le _ _
    have h4 : μU.real (E1 j ∪ E2 j) + μU.real Bad =
        μU.real (E1 j ∪ E2 j) := by rw [hBad_real, add_zero]
    calc μU.real (simTBRW ⁻¹' {x : ℕ → TBRWState |
            dyadicPow (1 / 2 + 4 * δ) j ≤ treeHeight (x (2 ^ j))})
        ≤ μU.real (E1 j ∪ E2 j ∪ Bad) := h1
      _ ≤ μU.real (E1 j ∪ E2 j) + μU.real Bad := h2
      _ = μU.real (E1 j ∪ E2 j) := h4
      _ ≤ μU.real (E1 j) + μU.real (E2 j) := h3
  refine summable_of_eventually_le (fun j => ?_) (hsum1.add hsum2) ?_
  · exact measureReal_nonneg
  · exact Eventually.of_forall hpoint_le

private lemma eventually_heightLogRatio_le_of_dyadic
    {h : ℕ → ℕ} (hmono : Monotone h)
    {a : ℝ} (ha : 0 < a)
    (hdyad : ∀ᶠ j : ℕ in atTop, h (2 ^ j) < dyadicPow a j)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (max 1 (h n : ℝ)) / Real.log (n : ℝ) ≤ a + η := by
  rcases eventually_atTop.mp hdyad with ⟨J0, hJ0⟩
  obtain ⟨J, hJge⟩ := exists_nat_ge (max (a / η) (J0 : ℝ))
  let K : ℕ := max J 1
  have hKpos : 1 ≤ K := le_max_right _ _
  have hKgeJ : J ≤ K := le_max_left _ _
  have hKge_aη : a / η ≤ (K : ℝ) := by
    have hmax : a / η ≤ max (a / η) (J0 : ℝ) := le_max_left _ _
    have hle := le_trans hmax hJge
    exact le_trans hle (by exact_mod_cast hKgeJ)
  have hKgeJ0 : J0 ≤ K := by
    have hmax : (J0 : ℝ) ≤ max (a / η) (J0 : ℝ) := le_max_right _ _
    have hle : (J0 : ℝ) ≤ (J : ℝ) := le_trans hmax hJge
    have hleNat : J0 ≤ J := by exact_mod_cast hle
    exact le_trans hleNat hKgeJ
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2nn : 0 ≤ Real.log 2 := hlog2pos.le
  filter_upwards [eventually_ge_atTop (2 ^ (K + 1))] with n hn
  have hn_ge_two : 2 ≤ n := by
    have hpow_ge : 2 ≤ 2 ^ (K + 1) := by
      have hpos : 0 < K + 1 := by omega
      have h2 : (2 : ℕ) ^ 1 ≤ 2 ^ (K + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using h2
    omega
  have hnpos : n ≠ 0 := by omega
  let j : ℕ := Nat.log2 n
  have hpow_le : 2 ^ j ≤ n := Nat.log2_self_le hnpos
  have hbound_pow : n < 2 ^ (j + 1) := ((Nat.log2_eq_iff hnpos).mp rfl).2
  have hj_ge_K : K ≤ j := (Nat.le_log2 hnpos).mpr (by
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)) hn)
  have hj1_ge_J0 : J0 ≤ j + 1 := le_trans hKgeJ0 (by omega)
  have hhn_lt : h n < dyadicPow a (j + 1) := by
    have hle_pow : n ≤ 2 ^ (j + 1) := le_of_lt hbound_pow
    have hle_h : h n ≤ h (2 ^ (j + 1)) := hmono hle_pow
    exact lt_of_le_of_lt hle_h (hJ0 (j + 1) hj1_ge_J0)
  have hmax_le : max 1 (h n : ℝ) ≤ (dyadicPow a (j + 1) : ℝ) := by
    have h1 : (1 : ℝ) ≤ (dyadicPow a (j + 1) : ℝ) := by
      have : 1 ≤ dyadicPow a (j + 1) := Nat.succ_le_of_lt (dyadicPow_pos a (j + 1))
      exact_mod_cast this
    have h2 : (h n : ℝ) ≤ (dyadicPow a (j + 1) : ℝ) := by
      exact_mod_cast (le_of_lt hhn_lt)
    exact max_le h1 h2
  have hmax_pos : 0 < max 1 (h n : ℝ) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog_max_le :
      Real.log (max 1 (h n : ℝ)) ≤ Real.log (dyadicPow a (j + 1) : ℝ) :=
    Real.log_le_log hmax_pos hmax_le
  have hlog_dyadic_le :
      Real.log (dyadicPow a (j + 1) : ℝ) ≤
        Real.log 2 * (a * ((j + 1 : ℕ) : ℝ)) := by
    have hcast : (dyadicPow a (j + 1) : ℝ) =
        (2 : ℝ) ^ Nat.floor (a * ((j + 1 : ℕ) : ℝ)) := dyadicPow_cast a (j + 1)
    rw [hcast, Real.log_pow]
    have hfloor : (Nat.floor (a * ((j + 1 : ℕ) : ℝ)) : ℝ) ≤
        a * ((j + 1 : ℕ) : ℝ) :=
      Nat.floor_le (mul_nonneg ha.le (Nat.cast_nonneg _))
    have hmul := mul_le_mul_of_nonneg_right hfloor hlog2nn
    simpa [mul_comm] using hmul
  have hlog_max_nn : 0 ≤ Real.log (max 1 (h n : ℝ)) :=
    Real.log_nonneg (le_max_left _ _)
  have hlog_n_ge : ((j : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hpos_pow : 0 < ((2 : ℝ) ^ j) := by positivity
    have hpow_leR : ((2 : ℝ) ^ j) ≤ (n : ℝ) := by
      have hnat : (2 ^ j : ℕ) ≤ n := hpow_le
      exact_mod_cast hnat
    have hlog_le := Real.log_le_log hpos_pow hpow_leR
    rw [Real.log_pow] at hlog_le
    simpa [mul_comm] using hlog_le
  have hjpos : 0 < j := lt_of_lt_of_le (by omega : 0 < K) hj_ge_K
  have hlog_n_pos : 0 < Real.log (n : ℝ) := by
    have : 0 < (j : ℝ) * Real.log 2 := by
      exact mul_pos (by exact_mod_cast hjpos) hlog2pos
    linarith only [hlog_n_ge, this]
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := hlog_n_pos.le
  let U : ℝ := Real.log 2 * (a * ((j + 1 : ℕ) : ℝ))
  have hU_nn : 0 ≤ U := by
    dsimp [U]
    have h1 : 0 ≤ a * ((j + 1 : ℕ) : ℝ) :=
      mul_nonneg ha.le (Nat.cast_nonneg _)
    exact mul_nonneg hlog2nn h1
  have h1 : Real.log (max 1 (h n : ℝ)) / Real.log (n : ℝ) ≤
      U / Real.log (n : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hlog_n_nn
    exact hlog_max_le.trans hlog_dyadic_le
  let Dlow : ℝ := (j : ℝ) * Real.log 2
  have hDlow_pos : 0 < Dlow := by
    dsimp [Dlow]
    exact mul_pos (by exact_mod_cast hjpos) hlog2pos
  have h2 : U / Real.log (n : ℝ) ≤ U / Dlow :=
    div_le_div_of_nonneg_left hU_nn hDlow_pos hlog_n_ge
  have hjne : (j : ℝ) ≠ 0 := by positivity
  have h3 : U / Dlow = a + a / (j : ℝ) := by
    dsimp [U, Dlow]
    field_simp [hlog2pos.ne', hjne]
    norm_num
  have hj_real_pos : 0 < (j : ℝ) := by exact_mod_cast hjpos
  have hKlej_real : (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge_K
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have hdiv_le_eta : a / (j : ℝ) ≤ η := by
    have hmul := mul_le_mul_of_nonneg_right hKge_aη hη.le
    have hcancel : (a / η) * η = a := by field_simp [hη.ne']
    rw [hcancel] at hmul
    have hle : a ≤ η * (j : ℝ) := by
      calc a ≤ (K : ℝ) * η := hmul
        _ = η * (K : ℝ) := by ring
        _ ≤ η * (j : ℝ) := mul_le_mul_of_nonneg_left hKlej_real hη.le
    rw [div_le_iff₀ hj_real_pos]
    simpa [mul_comm] using hle
  have h4 : a + a / (j : ℝ) ≤ a + η := by
    linarith only [hdiv_le_eta]
  calc Real.log (max 1 (h n : ℝ)) / Real.log (n : ℝ)
      ≤ U / Real.log (n : ℝ) := h1
    _ ≤ U / Dlow := h2
    _ = a + a / (j : ℝ) := h3
    _ ≤ a + η := h4

/-- **Upper half of the critical tree-height exponent.** At criticality, with finite mean
and second moment of `ν`, for every `ε > 0`, almost surely
`heightLogRatio (x n) n ≤ 1/2 + ε` eventually. This proves the limsup half of
Question 1.5 of Blanc-Renaudie–Cazaux–Conchon-Kerjan–Lions–Singh (EJP 31 (2026), art. 23). -/
theorem tbrwTrajectory_ae_heightLogRatio_upper
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hcrit : ρ = 1 + 2 * (leafMean ν).toReal)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν),
      ∀ᶠ n : ℕ in atTop,
        heightLogRatio (x n) n ≤ 1 / 2 + ε := by
  classical
  let m : ℝ := (leafMean ν).toReal
  let m₂ : ℝ := (leafSecondMoment ν).toReal
  have hmean : (leafMean ν).toReal = m := rfl
  have hsecond : (leafSecondMoment ν).toReal = m₂ := rfl
  have hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal :=
    (summable_pmf_mul_natCast ν hmean_top).congr fun j => mul_comm _ _
  have htsum_eq : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) = m := by
    simpa [mul_comm] using tsum_pmf_mul_natCast_eq ν hmean
  have hm_pos : 0 < m := by
    obtain ⟨j0, hj0ne, hνj0⟩ := exists_pos_apply_of_ne_one hν0
    have hνj0R : 0 < (ν j0).toReal :=
      ENNReal.toReal_pos hνj0.ne' (PMF.apply_ne_top _ _)
    have hj0R : 0 < (j0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0ne
    have hterm : 0 < (ν j0).toReal * (j0 : ℝ) := mul_pos hνj0R hj0R
    have hsum_pos : 0 < (∑' j : ℕ, (ν j).toReal * (j : ℝ)) :=
      (summable_pmf_mul_natCast ν hmean_top).tsum_pos
        (fun j => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg j)) j0 hterm
    have hsum_eq : (∑' j : ℕ, (ν j).toReal * (j : ℝ)) = m := by
      simpa [m] using tsum_pmf_mul_natCast_eq ν hmean
    linarith
  have hcritm : ρ = 1 + 2 * m := hcrit
  have hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ := by
    rw [htsum_eq, hcritm]
    linarith
  obtain ⟨t, c1, hαt, ht1m, htsq, htge1, hc1pos, htc1, hc1m⟩ :=
    exists_critical_height_parameters hm_pos hcritm
  let δ : ℝ := ε / 8
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  have htail_summ : Summable fun j : ℕ =>
      (tbrwTrajectory ρ ν).real
        {x : ℕ → TBRWState |
          dyadicPow (1 / 2 + 4 * δ) j ≤ treeHeight (x (2 ^ j))} :=
    dyadic_height_tail_summable ρ hρ ν hν0 hmean hsecond hmean_top hsecond_top
      hm_pos hcritm hν_summ hρν hαt ht1m htsq htge1 hc1pos htc1 hc1m hδpos
  let μ := tbrwTrajectory ρ ν
  let S : ℕ → Set (ℕ → TBRWState) := fun j =>
    {x | dyadicPow (1 / 2 + 4 * δ) j ≤ treeHeight (x (2 ^ j))}
  have hENN_sum : (∑' j : ℕ, μ (S j)) ≠ ⊤ := by
    have hcongr : (fun j : ℕ => μ (S j)) =
        fun j => ENNReal.ofReal (μ.real (S j)) := by
      funext j
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hcongr]
    have hof : (∑' j : ℕ, ENNReal.ofReal (μ.real (S j))) =
        ENNReal.ofReal (∑' j : ℕ, μ.real (S j)) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun j => measureReal_nonneg) htail_summ).symm
    rw [hof]
    exact ENNReal.ofReal_ne_top
  have hae_not : ∀ᵐ x ∂μ, ∀ᶠ j : ℕ in atTop, x ∉ S j :=
    ae_eventually_notMem hENN_sum
  have hdyad : ∀ᵐ x ∂μ, ∀ᶠ j : ℕ in atTop,
      treeHeight (x (2 ^ j)) < dyadicPow (1 / 2 + 4 * δ) j := by
    filter_upwards [hae_not] with x hx
    filter_upwards [hx] with j hj
    exact Nat.lt_of_not_ge hj
  have hmono_ae := tbrwTrajectory_ae_treeHeight_mono ρ ν
  filter_upwards [hdyad, hmono_ae] with x hdyadx hmonox
  have ha_pos : 0 < 1 / 2 + 4 * δ := by linarith only [hδpos]
  have hη_pos : 0 < ε / 2 := by linarith only [hε]
  have hbound := eventually_heightLogRatio_le_of_dyadic hmonox ha_pos hdyadx hη_pos
  have hval : (1 / 2 + 4 * δ) + ε / 2 = 1 / 2 + ε := by
    dsimp [δ]
    ring
  rw [hval] at hbound
  exact hbound


private lemma list_sum_flatMap_nat {α : Type*} (L : List α) (f : α → List ℕ) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [ih]

private lemma list_range_map_sum {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ((List.range N).map f).sum = ∑ m ∈ Finset.range N, f m := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [Finset.sum_range_succ]

private lemma lintegral_nonrootShift_simBP_sum (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (c y d : ℕ) :
    ∫⁻ V, (((simBP (nonrootShift c V) y d).sum : ℕ) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν)
      = ∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d y k := by
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  have hmeasZ : Measurable fun Z : ℕ → List ℕ => ((Z d).sum : ℝ≥0∞) :=
    (Measurable.of_discrete (f := fun L : List ℕ => ((L.sum : ℕ) : ℝ≥0∞))).comp
      (measurable_pi_apply d)
  have hmeasG : Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      simBP (nonrootShift c V) y :=
    (measurable_simBP y).comp (measurable_nonrootShift_map c)
  have hmap : μnr.map (fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      simBP (nonrootShift c V) y) = bpTrajectory ρ hρ ν y :=
    nonrootShift_simBP_law ρ hρ ν c y
  calc ∫⁻ V, ((simBP (nonrootShift c V) y d).sum : ℝ≥0∞) ∂μnr
      = ∫⁻ Z, ((Z d).sum : ℝ≥0∞)
          ∂(μnr.map (fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
            simBP (nonrootShift c V) y)) :=
          (lintegral_map hmeasZ hmeasG).symm
    _ = ∫⁻ Z, ((Z d).sum : ℝ≥0∞) ∂(bpTrajectory ρ hρ ν y) := by rw [hmap]
    _ = ∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d y k :=
          bpTrajectory_sum_expectation ρ hρ ν d y

private lemma lintegral_simBP_joinRoot_range_sum_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {t C' : ℝ} (ht : 1 ≤ t) (hC' : 0 ≤ C')
    (hrow : ∀ (d i : ℕ),
      (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d i k) ≤
        ENNReal.ofReal (C' * t ^ i))
    (x : ℕ → UrnState × ℕ) (k D : ℕ) (hD : 1 ≤ D) :
    ∫⁻ V, (((∑ d ∈ Finset.range D,
        (simBP (joinRoot x V) k d).sum : ℕ)) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν)
      ≤ ENNReal.ofReal ((k : ℝ) + ((D - 1 : ℕ) : ℝ) * C' *
          ((offspringList x k).map fun y => t ^ y).sum) := by
  classical
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  let N := urnColorsAtZeroTime x k
  let y : ℕ → ℕ := fun m => urnDrawCountAtZeroTime x k (m + 1)
  have hsim : ∀ (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) (d : ℕ),
      simBP (joinRoot x V) k (d + 1) =
        (List.range N).flatMap fun m =>
          simBP (nonrootShift (m + 1) V) (y m) d := by
    intro V d
    have h := simBP_succ_eq_flatMap_root (joinRoot x V) k d
    simpa [N, y, joinRoot, shiftUrnArray_joinRoot] using h
  have hsum_eq : ∀ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
      (∑ d ∈ Finset.range D, (simBP (joinRoot x V) k d).sum) =
        k + ∑ m ∈ Finset.range N, ∑ d' ∈ Finset.range (D - 1),
          (simBP (nonrootShift (m + 1) V) (y m) d').sum := by
    intro V
    have hDeq : D = (D - 1) + 1 := by omega
    rw [hDeq, Finset.sum_range_succ']
    have h0 : (simBP (joinRoot x V) k 0).sum = k := by
      simp [simBP, simBPTree]
    rw [h0, add_comm]
    congr 1
    have hstep : (∑ d' ∈ Finset.range (D - 1),
          (simBP (joinRoot x V) k (d' + 1)).sum) =
        ∑ d' ∈ Finset.range (D - 1),
          ∑ m ∈ Finset.range N,
            (simBP (nonrootShift (m + 1) V) (y m) d').sum := by
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [hsim V d', list_sum_flatMap_nat, list_range_map_sum]
    rw [hstep, Finset.sum_comm]
    simp
  have hmeasTerm : ∀ (m d' : ℕ),
      Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
        (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞) := by
    intro m d'
    have hmeasZ : Measurable fun Z : ℕ → List ℕ => ((Z d').sum : ℝ≥0∞) :=
      (Measurable.of_discrete (f := fun L : List ℕ => ((L.sum : ℕ) : ℝ≥0∞))).comp
        (measurable_pi_apply d')
    exact hmeasZ.comp ((measurable_simBP (y m)).comp (measurable_nonrootShift_map (m + 1)))
  have hpoint : ∀ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
      (((∑ d ∈ Finset.range D, (simBP (joinRoot x V) k d).sum : ℕ)) : ℝ≥0∞) =
        (k : ℝ≥0∞) + ∑ m ∈ Finset.range N, ∑ d' ∈ Finset.range (D - 1),
          (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞) := by
    intro V
    rw [hsum_eq V]
    simp only [Nat.cast_add, Nat.cast_sum]
  rw [lintegral_congr hpoint]
  have hInt_add :
      ∫⁻ V, ((k : ℝ≥0∞) + ∑ m ∈ Finset.range N, ∑ d' ∈ Finset.range (D - 1),
          (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞)) ∂μnr =
      ∫⁻ V, (k : ℝ≥0∞) ∂μnr +
        ∫⁻ V, (∑ m ∈ Finset.range N, ∑ d' ∈ Finset.range (D - 1),
          (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞)) ∂μnr := by
    rw [lintegral_add_left measurable_const]
  rw [hInt_add, lintegral_const, measure_univ, mul_one]
  have hsingle : ∀ (m d' : ℕ),
      ∫⁻ V, (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞) ∂μnr
        ≤ ENNReal.ofReal (C' * t ^ y m) := by
    intro m d'
    rw [lintegral_nonrootShift_simBP_sum ρ hρ ν (m + 1) (y m) d']
    exact hrow d' (y m)
  have hd_sum : ∀ m : ℕ,
      ∫⁻ V, (∑ d' ∈ Finset.range (D - 1),
          (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞)) ∂μnr
        ≤ ENNReal.ofReal (((D - 1 : ℕ) : ℝ) * (C' * t ^ y m)) := by
    intro m
    rw [lintegral_finsetSum (Finset.range (D - 1)) (fun d' _ => hmeasTerm m d')]
    calc (∑ d' ∈ Finset.range (D - 1),
            ∫⁻ V, (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞) ∂μnr)
          ≤ ∑ _d' ∈ Finset.range (D - 1), ENNReal.ofReal (C' * t ^ y m) :=
            Finset.sum_le_sum fun d' _ => hsingle m d'
        _ = ((D - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C' * t ^ y m) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ENNReal.ofReal (((D - 1 : ℕ) : ℝ) * (C' * t ^ y m)) := by
            rw [← ENNReal.ofReal_natCast (D - 1),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hm_sum : ∫⁻ V, (∑ m ∈ Finset.range N, ∑ d' ∈ Finset.range (D - 1),
        (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞)) ∂μnr
      ≤ ENNReal.ofReal (((D - 1 : ℕ) : ℝ) * C' *
          ∑ m ∈ Finset.range N, t ^ y m) := by
    rw [lintegral_finsetSum (Finset.range N)
      (fun m _ => Finset.measurable_sum _ fun d' _ => hmeasTerm m d')]
    calc (∑ m ∈ Finset.range N,
            ∫⁻ V, (∑ d' ∈ Finset.range (D - 1),
              (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞)) ∂μnr)
          ≤ ∑ m ∈ Finset.range N,
              ENNReal.ofReal (((D - 1 : ℕ) : ℝ) * (C' * t ^ y m)) :=
            Finset.sum_le_sum fun m _ => hd_sum m
        _ = ENNReal.ofReal (∑ m ∈ Finset.range N,
              ((D - 1 : ℕ) : ℝ) * (C' * t ^ y m)) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro m _
            exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC' (pow_nonneg (by linarith) _))
        _ = ENNReal.ofReal (((D - 1 : ℕ) : ℝ) * C' *
              ∑ m ∈ Finset.range N, t ^ y m) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
  have hlist_sum : (∑ m ∈ Finset.range N, t ^ y m) =
      ((offspringList x k).map fun y' => t ^ y').sum := by
    have hlist : (offspringList x k).map (fun y' : ℕ => t ^ y') =
        (List.range N).map (fun m => t ^ y m) := by
      simp [offspringList, N, y, List.map_map, Function.comp_def]
    rw [hlist]
    exact (list_range_map_sum N (fun m => t ^ y m)).symm
  have hD1_nonneg : 0 ≤ (((D - 1 : ℕ) : ℝ) * C' *
      ((offspringList x k).map fun y' => t ^ y').sum) := by
    have hsum_nn : 0 ≤ ((offspringList x k).map fun y' => t ^ y').sum := by
      rw [← hlist_sum]
      exact Finset.sum_nonneg fun m _ => pow_nonneg (by linarith) _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC') hsum_nn
  calc (k : ℝ≥0∞) + ∫⁻ V, (∑ m ∈ Finset.range N, ∑ d' ∈ Finset.range (D - 1),
        (((simBP (nonrootShift (m + 1) V) (y m) d').sum : ℕ) : ℝ≥0∞)) ∂μnr
      ≤ (k : ℝ≥0∞) + ENNReal.ofReal (((D - 1 : ℕ) : ℝ) * C' *
          ∑ m ∈ Finset.range N, t ^ y m) := add_le_add le_rfl hm_sum
    _ = (k : ℝ≥0∞) + ENNReal.ofReal (((D - 1 : ℕ) : ℝ) * C' *
          ((offspringList x k).map fun y' => t ^ y').sum) := by rw [hlist_sum]
    _ = ENNReal.ofReal ((k : ℝ) + ((D - 1 : ℕ) : ℝ) * C' *
          ((offspringList x k).map fun y' => t ^ y').sum) := by
        rw [← ENNReal.ofReal_natCast k,
          ← ENNReal.ofReal_add (Nat.cast_nonneg k) hD1_nonneg]


private lemma F2_shifted_extinct {U : List ℕ → ℕ → UrnState × ℕ}
    {M H n : ℕ} (hM : 0 < M) (hvalid : ValidUrnArray U)
    (hroot_unb : ∀ M' : ℕ, ∃ k, M' ≤ urnPosCount (U []) k)
    (hF2 : rootStopIndex U M ≤ rootLoopCount (simTBRW U) n ∧
      treeHeight (simTBRW U n) < H) :
    ∀ j : Fin M,
      simBP (shiftUrnArray [activeChildAt (U []) (rootStopIndex U M) j.val] U)
        1 (H + 1) = [] := by
  classical
  let x := U []
  let k := rootStopIndex U M
  have hk_eq : k = urnStopIndex x M := rfl
  have hroot_ex : ∃ k', M ≤ urnPosCount x k' := hroot_unb M
  have hk1 : 1 ≤ k := by
    refine urnStopIndex_pos_of_pos hM ?_ hroot_ex
    simpa [x] using (hvalid []).1
  have hspec : M ≤ urnPosCount x k := by
    rw [hk_eq]
    exact urnStopIndex_spec (x := x) (M := M) hroot_ex
  have hlen : M ≤ (activeChildList x k).length := by
    rw [length_activeChildList]
    exact hspec
  have hτle := rootLoopTime_le_of_le_rootLoopCount hF2.1
  let n0 := (rootLoopTime (simTBRW U) (rootStopIndex U M)).untopD 0
  have hτeq : rootLoopTime (simTBRW U) k = (n0 : WithTop ℕ) := by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hτle.1
    change rootLoopTime (simTBRW U) (rootStopIndex U M) = (n0 : WithTop ℕ)
    have hnt : n0 = t := by
      dsimp [n0]
      rw [← ht]
      exact WithTop.untopD_coe 0 t
    rw [hnt]
    exact ht.symm
  intro j
  by_contra hne
  let c := activeChildAt x k j.val
  have hcprops := activeChildAt_props hlen j
  have hc1 : 1 ≤ c := hcprops.1
  have hcN : c ≤ urnColorsAtZeroTime x k := hcprops.2.1
  have hcy : 1 ≤ urnDrawCountAtZeroTime x k c := hcprops.2.2
  let y := urnDrawCountAtZeroTime (U []) k c
  have hy1 : 1 ≤ y := hcy
  have hvalidShift : ValidUrnArray (shiftUrnArray [c] U) := by
    intro w
    exact hvalid ([c] ++ w)
  have hne_y : simBP (shiftUrnArray [c] U) y (H + 1) ≠ [] := by
    exact simBP_nonempty_mono_type hvalidShift hy1 (by simpa [c, y, x] using hne)
  have htree_ne : simBPTree (shiftUrnArray [c] U) y (H + 1) ≠ [] := by
    intro hnil
    apply hne_y
    unfold simBP
    rw [hnil]
    simp
  obtain ⟨p0, hp0, hp0pos⟩ :=
    exists_pos_type_of_simBPTree_succ_nonempty hvalidShift y H (by simpa using htree_ne)
  have hp' : ([c] ++ p0.1, p0.2) ∈ simBPTree U k (H + 1) := by
    refine simBPTree_mem_prefix_root_child (U := U) (k := k) (c := c) (d := H)
      hc1 ?_ hp0
    simpa [x] using hcN
  have hpos' : 1 ≤ ([c] ++ p0.1, p0.2).2 := by simpa using hp0pos
  have hheight_ge : H + 1 ≤ treeHeight (simTBRW U n0) := by
    simpa [k] using simBPTree_pos_type_treeHeight_ge hvalid hk1 hτeq hp' hpos'
  have hn0le : n0 ≤ n := hτle.2
  have hmono := (simTBRW_treeHeight_mono U) hn0le
  have : H + 1 ≤ treeHeight (simTBRW U n) := le_trans hheight_ge hmono
  omega


set_option maxHeartbeats 1000000 in
private lemma exists_critical_survReal_type_one_lower
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℕ in atTop,
      c / ((D : ℝ) * Real.log (D : ℝ)) ≤ survReal ρ hρ ν D 1 := by
  classical
  have htsum_eq : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) = m := by
    simpa [mul_comm] using tsum_pmf_mul_natCast_eq ν hmean
  have hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal := by
    rw [htsum_eq]; exact hm
  have hcrit' : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) := by
    rw [htsum_eq]; exact hcrit
  obtain ⟨t, c1, hαt, ht1m, htsq, htge1, hc1pos, htc1, hc1m⟩ :=
    exists_critical_height_parameters hm hcrit
  have hρgt1 : 1 < ρ := by rw [hcrit]; linarith
  have hα_gt1 : 1 < ρ / (1 + m) := by
    rw [hcrit, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + m)]
    linarith
  have ht_gt1 : 1 < t := lt_trans hα_gt1 hαt
  have hαt' : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t := by
    rw [htsum_eq]; exact hαt
  obtain ⟨C, hCpos, hCge1, hrow⟩ :=
    critical_tsum_urnMatrixPow_le_geom (ρ := ρ) (t := t) hρ hν_summ hm_pos hcrit'
      ht_gt1 htsq hαt'
  have hfin : ∀ (d i k : ℕ), urnMatrixPow ρ hρ ν d i k ≠ ⊤ := by
    intro d i k
    have hsum : (∑' k' : ℕ, urnMatrixPow ρ hρ ν d i k') ≤
        ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) :=
      critical_tsum_urnMatrixPow_le hρ hν_summ hm_pos hcrit' d i
    have hterm : urnMatrixPow ρ hρ ν d i k ≤
        ENNReal.ofReal (ρ ^ (i + 1) / (ρ - 1)) :=
      (le_tsum (fun k' => urnMatrixPow ρ hρ ν d i k') k).trans hsum
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hterm
  let κ : ℝ := m / (1 + m - t)
  let k1 : ℝ := (t - 1) ^ 2 / (ρ - t ^ 2)
  let Cphi : ℝ := ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t))
  let a0 : ℝ := ((1 + (1 - κ) ^ 2) * m₂
      + (k1 + 2 * (t - 1) * κ * (1 - κ) - 2 * m) * m
      + Cphi + 2 * m * ρ) / (2 * m)
  let a : ℝ := max 0 a0
  have ha : 0 ≤ a := le_max_left _ _
  have hconst :
      (1 + (1 - κ) ^ 2) * m₂
        + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
        + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ ≤ 0 := by
    have hzero := lyapunovPhi_const_eq_zero (m := m) (m₂ := m₂) (t := t) (ρ := ρ)
      (κ := κ) (k1 := k1) hm
    dsimp only at hzero
    have hzero' :
        (1 + (1 - κ) ^ 2) * m₂
          + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a0 - 2 * m) * m
          + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a0 + 2 * m * ρ = 0 := by
      simpa [a0, Cphi] using hzero
    have hdiff :
        (1 + (1 - κ) ^ 2) * m₂
          + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a - 2 * m) * m
          + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a + 2 * m * ρ =
        ((1 + (1 - κ) ^ 2) * m₂
          + (k1 + 2 * (t - 1) * κ * (1 - κ) + 2 * a0 - 2 * m) * m
          + ((t - 1) * κ) ^ 2 * ρ / (2 * (1 + m - t)) - 4 * m * a0 + 2 * m * ρ)
          - 2 * m * (a - a0) := by ring
    have ha_ge : 0 ≤ a - a0 := by
      dsimp [a]
      linarith [le_max_right (0 : ℝ) a0]
    nlinarith [hzero', hdiff, ha_ge, hm]
  have htρ : t < ρ := by nlinarith [ht_gt1, htsq]
  have htpos : 0 < t := by linarith
  have hratio_pos : 0 < Real.log (ρ / t) := by
    apply Real.log_pos
    rw [lt_div_iff₀ htpos]
    linarith
  let cA : ℝ := 2 / Real.log (ρ / t)
  have hcApos : 0 < cA := by dsimp [cA]; positivity
  have hclog : 1 < cA * Real.log (ρ / t) := by
    have heq : cA * Real.log (ρ / t) = 2 := by
      dsimp [cA]
      field_simp [hratio_pos.ne']
    linarith
  obtain ⟨c, hcpos, hc⟩ :=
    eventually_survReal_type_one_ge (m := m) (m₂ := m₂) (t := t) (ρ := ρ)
      (κ := κ) (k1 := k1) (a := a) (C := C) (c := cA)
      ν hm hcrit hρ ht1m htge1 htsq rfl rfl hmean hsecond hmean_top hsecond_top
      hconst ha (le_of_lt hCpos) hcApos hclog hrow hfin hν_summ hρν hm_pos hcrit'
  exact ⟨c, hcpos, hc⟩


private lemma real_nonrootShifts_all_extinct_eq (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {M : ℕ} (c : Fin M → ℕ) (hc : Function.Injective c) (D : ℕ) :
    (Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν).real
        {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
          ∀ j : Fin M, simBP (nonrootShift (c j) V) 1 D = []}
      = (1 - survReal ρ hρ ν D 1) ^ M := by
  classical
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  let μ1 := bpTrajectory ρ hρ ν 1
  let F : ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) →
      (Fin M → (ℕ → List ℕ)) :=
    fun V j => simBP (nonrootShift (c j) V) 1
  let S : Set (ℕ → List ℕ) := {Z | Z D = []}
  let Event : Set (Fin M → (ℕ → List ℕ)) := {ω | ∀ j : Fin M, ω j ∈ S}
  have hSmeas : MeasurableSet S := by
    have h := measurableSet_eq_fun
      (f := fun Z : ℕ → List ℕ => Z D) (g := fun _ => ([] : List ℕ))
      (measurable_pi_apply D) measurable_const
    simpa [S] using h
  have hFmeas : Measurable F := by
    refine Measurable.of_eval fun j => ?_
    exact (measurable_simBP 1).comp (measurable_nonrootShift_map (c j))
  have hEvent_eq : Event = Set.univ.pi (fun _ : Fin M => S) := by
    ext ω
    simp [Event]
  have hEvent_meas : MeasurableSet Event := by
    rw [hEvent_eq]
    exact MeasurableSet.univ_pi fun _ => hSmeas
  have hpre : {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
      ∀ j : Fin M, simBP (nonrootShift (c j) V) 1 D = []} = F ⁻¹' Event := rfl
  have hmeas_eq : μnr (F ⁻¹' Event) = (Measure.pi fun _ : Fin M => μ1) Event := by
    rw [← Measure.map_apply hFmeas hEvent_meas, nonroot_shifts_simBP_pi_law ρ hρ ν c hc 1]
  have hpi : (Measure.pi fun _ : Fin M => μ1) Event =
      (μ1 S) ^ M := by
    rw [hEvent_eq, Measure.pi_pi]
    simp [Finset.prod_const, Fintype.card_fin]
  have hSreal : μ1.real S = 1 - survReal ρ hρ ν D 1 := by
    have hcompl : Sᶜ = {Z : ℕ → List ℕ | Z D ≠ []} := by
      ext Z; simp [S]
    have hsurv : (bpTrajectory ρ hρ ν 1).real {Z : ℕ → List ℕ | Z D ≠ []}
        = survReal ρ hρ ν D 1 :=
      (survReal_eq_measureReal hρ ν D 1).symm
    have hc := measureReal_compl (μ := μ1) hSmeas
    rw [hcompl, hsurv, probReal_univ] at hc
    change μ1.real S = 1 - survReal ρ hρ ν D 1
    linarith
  rw [measureReal_def, hpre, hmeas_eq, hpi, ENNReal.toReal_pow]
  change (μ1 S).toReal ^ M = (1 - survReal ρ hρ ν D 1) ^ M
  rw [show (μ1 S).toReal = μ1.real S from rfl, hSreal]


set_option maxHeartbeats 1000000 in
private lemma measureReal_F2_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {M H n : ℕ} (hM : 0 < M) :
    (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          rootStopIndex U M ≤ rootLoopCount (simTBRW U) n ∧
            treeHeight (simTBRW U n) < H}
      ≤ (1 - survReal ρ hρ ν (H + 1) 1) ^ M := by
  classical
  let μU := urnArrayMeasure ρ hρ ν
  let μroot := urnTrajectory ρ hρ ν
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  have hprob_root : IsProbabilityMeasure μroot := by
    dsimp [μroot]; infer_instance
  have hprob_nr : IsProbabilityMeasure μnr := by
    dsimp [μnr]; infer_instance
  let F2 : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | rootStopIndex U M ≤ rootLoopCount (simTBRW U) n ∧
      treeHeight (simTBRW U n) < H}
  have hStopMeas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      rootStopIndex U M := measurable_rootStopIndex M
  have hLoopMeas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      rootLoopCount (simTBRW U) n :=
    (measurable_rootLoopCount n).comp measurable_simTBRW
  have hHeightMeas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      treeHeight (simTBRW U n) :=
    (measurable_from_top (f := fun s : TBRWState => treeHeight s)).comp
      ((measurable_pi_apply n).comp measurable_simTBRW)
  have hF2_meas : MeasurableSet F2 := by
    have h1 : MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ |
        rootStopIndex U M ≤ rootLoopCount (simTBRW U) n} :=
      measurableSet_le hStopMeas hLoopMeas
    have h2 : MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ |
        treeHeight (simTBRW U n) < H} :=
      measurableSet_lt hHeightMeas measurable_const
    have h12 := h1.inter h2
    convert h12 using 1
    ext U
    simp [F2]
  let S : Set ((ℕ → UrnState × ℕ) ×
      ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ)) :=
    {p | joinRoot p.1 p.2 ∈ F2}
  have hS_meas : MeasurableSet S := measurable_joinRoot hF2_meas
  have hμE : μU F2 = (μroot.prod μnr) S := by
    have hpre : splitRoot ⁻¹' S = F2 := by
      ext U
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq]
      rw [joinRoot_splitRoot U]
    calc μU F2 = μU (splitRoot ⁻¹' S) := by rw [hpre]
      _ = (μU.map splitRoot) S := (Measure.map_apply measurable_splitRoot hS_meas).symm
      _ = (μroot.prod μnr) S := by
          have hmap : μU.map splitRoot = μroot.prod μnr := by
            dsimp [μU, μroot, μnr, splitRoot]
            exact urnArrayMeasure_map_split_root (ρ := ρ) hρ ν
          rw [hmap]
  have hroot_ae : ∀ᵐ x ∂μroot, UrnGood x ∧
      (∀ M' : ℕ, ∃ k, M' ≤ urnPosCount x k) := by
    filter_upwards [urnTrajectory_ae_good hρ hν_summ hρν,
      urnTrajectory_ae_urnPosCount_unbounded hρ hν0 hν_summ hρν] with x hx hxu
    exact ⟨hx, hxu⟩
  have hnr_good := ae_nonroot_urnGood (ρ := ρ) hρ (ν := ν) hν_summ hρν
  have hnr_good_all : ∀ᵐ V ∂μnr, ∀ w : {w : List ℕ // w ≠ []}, UrnGood (V w) := by
    simpa [μnr, ae_all_iff] using hnr_good
  have hcond : ∀ᵐ x ∂μroot,
      μnr (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal ((1 - survReal ρ hρ ν (H + 1) 1) ^ M) := by
    filter_upwards [hroot_ae] with x hxgood
    rcases hxgood with ⟨hxgood, hxunb⟩
    let k := urnStopIndex x M
    have hkpos : 1 ≤ k := urnStopIndex_pos_of_pos hM hxgood.1 (hxunb M)
    have hkspec : M ≤ urnPosCount x k := urnStopIndex_spec (x := x) (M := M) (hxunb M)
    have hlen : M ≤ (activeChildList x k).length := by
      rw [length_activeChildList]; exact hkspec
    let c : Fin M → ℕ := fun j => activeChildAt x k j.val
    have hc_inj : Function.Injective c := activeChildAt_injective hlen
    let E : Set ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :=
      {V | ∀ j : Fin M, simBP (nonrootShift (c j) V) 1 (H + 1) = []}
    let BadV : Set ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :=
      {V | ¬ ValidUrnArray (joinRoot x V)}
    have hBadV_zero : μnr BadV = 0 := by
      have hnull : μnr {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
          ∃ w : {w : List ℕ // w ≠ []}, ¬ UrnGood (V w)} = 0 := by
        have h := ae_iff.mp hnr_good_all
        simpa only [not_forall] using h
      refine measure_mono_null ?_ hnull
      intro V hV
      by_contra hnot
      have hnot' : ∀ w : {w : List ℕ // w ≠ []}, UrnGood (V w) := by
        intro w
        by_contra hwbad
        exact hnot ⟨w, hwbad⟩
      apply hV
      refine validUrnArray_of_forall_urnGood ?_
      intro w
      by_cases hw : w = []
      · subst hw
        simpa [joinRoot] using hxgood
      · have hgood := hnot' ⟨w, hw⟩
        simpa [joinRoot, hw] using hgood
    have hsub : Prod.mk x ⁻¹' S ⊆ E ∪ BadV := by
      intro V hV
      by_cases hvalid : ValidUrnArray (joinRoot x V)
      · left
        have hjoinF2 : joinRoot x V ∈ F2 := hV
        have hall := F2_shifted_extinct (U := joinRoot x V) (M := M) (H := H) (n := n)
          hM hvalid (by simpa [joinRoot] using hxunb) hjoinF2
        intro j
        have hj := hall j
        have hshift : shiftUrnArray [activeChildAt (joinRoot x V []) (rootStopIndex (joinRoot x V) M) j.val]
            (joinRoot x V)
            = nonrootShift (c j) V := by
          have hrootval : (joinRoot x V []) = x := by simp [joinRoot]
          have hrootstop : rootStopIndex (joinRoot x V) M = k := by
            simp [rootStopIndex, joinRoot, k]
          rw [hrootval, hrootstop, shiftUrnArray_joinRoot]
        rw [hshift] at hj
        exact hj
      · exact Or.inr hvalid
    have hmeas_le : μnr (Prod.mk x ⁻¹' S) ≤ μnr E := by
      calc μnr (Prod.mk x ⁻¹' S) ≤ μnr (E ∪ BadV) := measure_mono hsub
        _ ≤ μnr E + μnr BadV := measure_union_le _ _
        _ = μnr E := by rw [hBadV_zero, add_zero]
    have hEeq := real_nonrootShifts_all_extinct_eq ρ hρ ν c hc_inj (H + 1)
    calc μnr (Prod.mk x ⁻¹' S) ≤ μnr E := hmeas_le
      _ = ENNReal.ofReal (μnr.real E) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ = ENNReal.ofReal ((1 - survReal ρ hρ ν (H + 1) 1) ^ M) := by
          rw [hEeq]
  have hprod_le : (μroot.prod μnr) S ≤ ENNReal.ofReal ((1 - survReal ρ hρ ν (H + 1) 1) ^ M) := by
    rw [Measure.prod_apply hS_meas]
    calc ∫⁻ x, μnr (Prod.mk x ⁻¹' S) ∂μroot
        ≤ ∫⁻ _x, ENNReal.ofReal ((1 - survReal ρ hρ ν (H + 1) 1) ^ M) ∂μroot :=
          lintegral_mono_ae hcond
      _ = ENNReal.ofReal ((1 - survReal ρ hρ ν (H + 1) 1) ^ M) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hreal_eq : (μroot.prod μnr).real S =
      ENNReal.toReal ((μroot.prod μnr) S) := rfl
  calc μU.real F2 = (μU F2).toReal := rfl
    _ = ((μroot.prod μnr) S).toReal := by rw [hμE]
    _ ≤ ENNReal.toReal (ENNReal.ofReal ((1 - survReal ρ hρ ν (H + 1) 1) ^ M)) :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le
    _ = (1 - survReal ρ hρ ν (H + 1) 1) ^ M := by
        refine ENNReal.toReal_ofReal (pow_nonneg ?_ M)
        have hle : survReal ρ hρ ν (H + 1) 1 ≤ 1 :=
          survReal_le_one ρ hρ ν (H + 1) 1
        linarith


private lemma measurableSet_F1b (M D n : ℕ) :
    MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ |
      n < rootStopIndex U M + 2 * ∑ d ∈ Finset.range D,
        (simBP U (rootStopIndex U M) d).sum} := by
  classical
  have hEq : {U : List ℕ → ℕ → UrnState × ℕ |
      n < rootStopIndex U M + 2 * ∑ d ∈ Finset.range D,
        (simBP U (rootStopIndex U M) d).sum} =
      ⋃ k : ℕ, ({U : List ℕ → ℕ → UrnState × ℕ | rootStopIndex U M = k} ∩
        {U | n < k + 2 * ∑ d ∈ Finset.range D, (simBP U k d).sum}) := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨rootStopIndex U M, rfl, h⟩
    · rintro ⟨k, hk, h⟩
      simpa [hk] using h
  rw [hEq]
  refine MeasurableSet.iUnion fun k => ?_
  refine (measurable_rootStopIndex M (measurableSet_singleton k)).inter ?_
  have hG : Measurable fun Z : ℕ → List ℕ =>
      ∑ d ∈ Finset.range D, (Z d).sum := by
    have hEq2 : (fun Z : ℕ → List ℕ => ∑ d ∈ Finset.range D, (Z d).sum) =
        fun Z => (Finset.range D).sum (fun d => (Z d).sum) := rfl
    rw [hEq2]
    exact Finset.measurable_sum _ fun d _ =>
      (Measurable.of_discrete (f := fun L : List ℕ => L.sum)).comp
        (measurable_pi_apply d)
  have hZmeas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      ∑ d ∈ Finset.range D, (simBP U k d).sum :=
    hG.comp (measurable_simBP k)
  have hset : {U : List ℕ → ℕ → UrnState × ℕ |
      n < k + 2 * ∑ d ∈ Finset.range D, (simBP U k d).sum} =
      (fun U => ∑ d ∈ Finset.range D, (simBP U k d).sum) ⁻¹'
        {z : ℕ | n < k + 2 * z} := rfl
  rw [hset]
  exact hZmeas (MeasurableSet.of_discrete)


set_option maxHeartbeats 1000000 in
private lemma measureReal_F1b_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t C' : ℝ} (ht : 1 ≤ t) (hCge1 : 1 ≤ C')
    (hrow : ∀ (d i : ℕ),
      (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d i k) ≤
        ENNReal.ofReal (C' * t ^ i))
    {m : ℝ} (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    (hm : 0 < m)
    {M R2 R0 D n : ℕ} {c1 Cmass : ℝ}
    (hR0R2 : R0 ≤ R2) (hR01 : 1 ≤ R0)
    (hc1 : 0 < c1) (hη : (t - 1) / c1 < 1)
    (hCmass_nn : 0 ≤ Cmass)
    (hCmass_big : 2 * m ≤ (1 - (t - 1) / c1) * Cmass)
    (hCmass_base : (R0 : ℝ) * m * (1 + (t - 1) / ρ) ^ R0 ≤ Cmass * (R0 : ℝ))
    (hD1 : 1 ≤ D) (hR2pos : 0 < R2) (hR2_n4 : R2 ≤ n / 4) :
    (urnArrayMeasure ρ hρ ν).real
      {U : List ℕ → ℕ → UrnState × ℕ |
        n < rootStopIndex U M + 2 * ∑ d ∈ Finset.range D,
          (simBP U (rootStopIndex U M) d).sum}
    ≤ (4 * C' * (1 + 1 / c1) * (D : ℝ) / (n : ℝ)) *
        (Cmass * (R2 : ℝ)) +
      (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | ¬ (goodColor x R0 c1 R2 ∧
          urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ))} := by
  classical
  let μU := urnArrayMeasure ρ hρ ν
  let μroot := urnTrajectory ρ hρ ν
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  have hprob_root : IsProbabilityMeasure μroot := by
    dsimp [μroot]; infer_instance
  have hprob_nr : IsProbabilityMeasure μnr := by
    dsimp [μnr]; infer_instance
  have hnpos_nat : 0 < n := by
    have hR2pos' : 0 < R2 := hR2pos
    omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos_nat
  have hCnonneg : 0 ≤ C' := le_trans zero_le_one hCge1
  let F : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | n < rootStopIndex U M + 2 * ∑ d ∈ Finset.range D,
      (simBP U (rootStopIndex U M) d).sum}
  have hF_meas : MeasurableSet F := measurableSet_F1b M D n
  let Sset : Set ((ℕ → UrnState × ℕ) ×
      ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ)) :=
    {p | joinRoot p.1 p.2 ∈ F}
  have hS_meas : MeasurableSet Sset := measurable_joinRoot hF_meas
  have hμF : μU F = (μroot.prod μnr) Sset := by
    have hpre : splitRoot ⁻¹' Sset = F := by
      ext U
      simp only [Set.mem_preimage, Sset, Set.mem_ofPred_eq]
      rw [joinRoot_splitRoot U]
    calc μU F = μU (splitRoot ⁻¹' Sset) := by rw [hpre]
      _ = (μU.map splitRoot) Sset := (Measure.map_apply measurable_splitRoot hS_meas).symm
      _ = (μroot.prod μnr) Sset := by
          have hmap : μU.map splitRoot = μroot.prod μnr := by
            dsimp [μU, μroot, μnr, splitRoot]
            exact urnArrayMeasure_map_split_root (ρ := ρ) hρ ν
          rw [hmap]
  let Q : Set (ℕ → UrnState × ℕ) :=
    {x | goodColor x R0 c1 R2 ∧
      urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ)}
  have hQ_meas : MeasurableSet Q :=
    (measurableSet_goodColor R0 c1 R2).inter
      (measurableSet_urnZeroTime_urnStopIndex_le M R2)
  let weight : ℝ := 4 * C' * (1 + 1 / c1) * (D : ℝ) / (n : ℝ)
  have hweight_nn : 0 ≤ weight := by
    have hc1inv : 0 ≤ 1 / c1 := by positivity
    have hDnn : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
    dsimp [weight]
    positivity
  have hgoodMass_bound :
      ∫⁻ x, ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x ∂μroot
        ≤ ENNReal.ofReal (Cmass * (R2 : ℝ)) := by
    have hbase := goodMass_base_le hρ ν hmean hmean_top hm.le ht R0 c1
    have hbase_bound :
        ∫⁻ x, ENNReal.ofReal (colorA t x R0) * goodInd R0 c1 R0 x ∂μroot
          ≤ ENNReal.ofReal (Cmass * (R0 : ℝ)) :=
      hbase.trans (ENNReal.ofReal_le_ofReal hCmass_base)
    exact goodMass_le_linear hρ ν hmean hmean_top hm.le ht hR01 hc1 hη
      hCmass_nn hCmass_big hbase_bound R2 hR0R2
  have hpoint_cond : ∀ᵐ x ∂μroot,
      μnr (Prod.mk x ⁻¹' Sset) ≤
        ENNReal.ofReal weight *
            (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) +
          Qᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    filter_upwards [urnTrajectory_ae_good hρ hν_summ hρν] with x hxgood
    by_cases hxQ : x ∈ Q
    · have hxG : goodColor x R0 c1 R2 := hxQ.1
      have hxLe : urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ) := hxQ.2
      let k := urnStopIndex x M
      have hpre_eq : Prod.mk x ⁻¹' Sset =
          {V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ |
            n < k + 2 * ∑ d ∈ Finset.range D,
              (simBP (joinRoot x V) k d).sum} := by
        ext V
        simp [Sset, F, rootStopIndex, joinRoot, k]
      have hfin : urnZeroTime x k ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top hxLe
      have hk_eq : k = urnZeroCount x ((urnZeroTime x k).untopD 0) :=
        (urnZeroCount_untopD_urnZeroTime x hfin).symm
      have hτle : (urnZeroTime x k).untopD 0 ≤ R2 :=
        urnZeroTime_untopD_le_coe hfin hxLe
      have hk_le_R2 : k ≤ R2 := by
        calc k = urnZeroCount x ((urnZeroTime x k).untopD 0) := hk_eq
          _ ≤ (urnZeroTime x k).untopD 0 := urnZeroCount_le_self x _
          _ ≤ R2 := hτle
      have hk_lt_n : k < n := by omega
      have hnk_ge : n / 2 ≤ n - k := by omega
      have hnk_pos_nat : 0 < n - k := Nat.sub_pos_of_lt hk_lt_n
      have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk_pos_nat
      have hA_nonneg : 0 ≤ colorA t x R2 := by
        unfold colorA
        exact Finset.sum_nonneg fun c _ => pow_nonneg (by linarith) _
      have hsum_eq : ((offspringList x k).map fun y => t ^ y).sum =
          colorA t x ((urnZeroTime x k).untopD 0) :=
        offspringList_map_pow_eq_colorA x t k
      have hAmono : colorA t x ((urnZeroTime x k).untopD 0) ≤ colorA t x R2 :=
        colorA_mono_of_step (fun m => (hxgood.2.1 m).1) ht hτle
      have hsum_k_le : ((offspringList x k).map fun y => t ^ y).sum ≤
          colorA t x R2 := hsum_eq ▸ hAmono
      have hA_ge_colorC : (colorC x R2 : ℝ) ≤ colorA t x R2 := by
        unfold colorA
        have hcard : (Finset.Icc 1 (colorC x R2)).card = colorC x R2 := by
          unfold colorC
          rw [Nat.card_Icc]
          omega
        calc (colorC x R2 : ℝ)
            = ((Finset.Icc 1 (colorC x R2)).card : ℝ) := by rw [hcard]
          _ = ∑ c ∈ Finset.Icc 1 (colorC x R2), (1 : ℝ) := by simp
          _ ≤ ∑ c ∈ Finset.Icc 1 (colorC x R2), t ^ urnColorCount x R2 c :=
              Finset.sum_le_sum fun c _ => one_le_pow₀ ht
      have hcolorC_ge : c1 * (R2 : ℝ) ≤ (colorC x R2 : ℝ) :=
        hxG R2 hR0R2 le_rfl
      have hkc1 : c1 * (k : ℝ) ≤ colorA t x R2 := by
        have hkR : (k : ℝ) ≤ (R2 : ℝ) := by exact_mod_cast hk_le_R2
        have h1 : c1 * (k : ℝ) ≤ c1 * (R2 : ℝ) :=
          mul_le_mul_of_nonneg_left hkR hc1.le
        linarith
      have hk_le_A : (k : ℝ) ≤ (1 / c1) * colorA t x R2 := by
        have hdiv : (k : ℝ) ≤ colorA t x R2 / c1 :=
          (le_div_iff₀ hc1).mpr (by simpa [mul_comm] using hkc1)
        calc (k : ℝ) ≤ colorA t x R2 / c1 := hdiv
          _ = (1 / c1) * colorA t x R2 := by ring
      have hDminus_le : (((D - 1 : ℕ)) : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast Nat.sub_le D 1
      have hDge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      have hDC_ge1 : (1 : ℝ) ≤ (D : ℝ) * C' := by nlinarith
      have hcoeff_le : (((D - 1 : ℕ)) : ℝ) * C' ≤ (D : ℝ) * C' :=
        mul_le_mul_of_nonneg_right hDminus_le hCnonneg
      have hkA_le : (k : ℝ) ≤ ((D : ℝ) * C' / c1) * colorA t x R2 := by
        calc (k : ℝ) ≤ (1 / c1) * colorA t x R2 := hk_le_A
          _ ≤ ((D : ℝ) * C' / c1) * colorA t x R2 := by
              refine mul_le_mul_of_nonneg_right ?_ hA_nonneg
              exact div_le_div_of_nonneg_right hDC_ge1 hc1.le
      have hnum_le :
          (k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2 ≤
            ((D : ℝ) * C' * (1 + 1 / c1)) * colorA t x R2 := by
        have h2 : (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2 ≤
            ((D : ℝ) * C') * colorA t x R2 :=
          mul_le_mul_of_nonneg_right hcoeff_le hA_nonneg
        have h3 : ((D : ℝ) * C' / c1) * colorA t x R2 =
            ((D : ℝ) * C') * (1 / c1) * colorA t x R2 := by ring
        rw [h3] at hkA_le
        nlinarith
      let event : Set ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) :=
        {V | n < k + 2 * ∑ d ∈ Finset.range D,
          (simBP (joinRoot x V) k d).sum}
      let Sfun : ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) → ℝ≥0∞ :=
        fun V => (((∑ d ∈ Finset.range D, (simBP (joinRoot x V) k d).sum : ℕ)) : ℝ≥0∞)
      have hjoin_meas : Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
          joinRoot x V :=
        measurable_joinRoot.comp (measurable_const.prodMk measurable_id)
      have hSfun_meas : Measurable Sfun := by
        have hZmeas : Measurable fun Z : ℕ → List ℕ =>
            (((∑ d ∈ Finset.range D, (Z d).sum : ℕ)) : ℝ≥0∞) := by
          have hEq : (fun Z : ℕ → List ℕ =>
              (((∑ d ∈ Finset.range D, (Z d).sum : ℕ)) : ℝ≥0∞)) =
              fun Z => ∑ d ∈ Finset.range D, (((Z d).sum : ℕ) : ℝ≥0∞) := by
            funext Z
            simp only [Nat.cast_sum]
          rw [hEq]
          exact Finset.measurable_sum _ fun d _ =>
            (Measurable.of_discrete
              (f := fun L : List ℕ => ((L.sum : ℕ) : ℝ≥0∞))).comp
              (measurable_pi_apply d)
        dsimp [Sfun]
        exact hZmeas.comp ((measurable_simBP k).comp hjoin_meas)
      have hInt := lintegral_simBP_joinRoot_range_sum_le ρ hρ ν ht hCnonneg hrow x k D hD1
      have hInt_le :
          ∫⁻ V, Sfun V ∂μnr ≤
            ENNReal.ofReal (k + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) := by
        refine hInt.trans (ENNReal.ofReal_le_ofReal ?_)
        have hmul_le : ((((D - 1 : ℕ)) : ℝ) * C') *
              ((offspringList x k).map fun y => t ^ y).sum ≤
            ((((D - 1 : ℕ)) : ℝ) * C') * colorA t x R2 :=
          mul_le_mul_of_nonneg_left hsum_k_le
            (mul_nonneg (Nat.cast_nonneg _) hCnonneg)
        linarith
      let ε : ℝ≥0∞ := ENNReal.ofReal (((n - k : ℕ) : ℝ) / 2)
      have hε_nonneg : 0 ≤ ((n - k : ℕ) : ℝ) / 2 := by positivity
      have hε_ne_zero : ε ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]
        push Not
        linarith
      have hε_ne_top : ε ≠ ⊤ := ENNReal.ofReal_ne_top
      have hsub_event : event ⊆ {V | ε ≤ Sfun V} := by
        intro V hV
        change n < k + 2 * ∑ d ∈ Finset.range D,
          (simBP (joinRoot x V) k d).sum at hV
        have hlt : n - k < 2 * (∑ d ∈ Finset.range D,
            (simBP (joinRoot x V) k d).sum) := by
          have h' : k + (n - k) < k + 2 * (∑ d ∈ Finset.range D,
              (simBP (joinRoot x V) k d).sum) := by
            simpa [Nat.add_sub_of_le hk_lt_n.le] using hV
          exact (Nat.add_lt_add_iff_left).mp h'
        have hlt_real : ((n - k : ℕ) : ℝ) / 2 <
            ((∑ d ∈ Finset.range D,
              (simBP (joinRoot x V) k d).sum : ℕ) : ℝ) := by
          have hcast : ((n - k : ℕ) : ℝ) <
              2 * ((∑ d ∈ Finset.range D,
                (simBP (joinRoot x V) k d).sum : ℕ) : ℝ) := by
            exact_mod_cast hlt
          linarith
        exact (ENNReal.ofReal_le_ofReal hlt_real.le).trans_eq
          (ENNReal.ofReal_natCast (∑ d ∈ Finset.range D,
            (simBP (joinRoot x V) k d).sum))
      have hmark : ε * μnr {V | ε ≤ Sfun V} ≤
          ENNReal.ofReal (k + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) :=
        (mul_meas_ge_le_lintegral hSfun_meas ε).trans hInt_le
      have hmul : ε * μnr event ≤
          ENNReal.ofReal (k + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) := by
        calc ε * μnr event ≤ ε * μnr {V | ε ≤ Sfun V} :=
              mul_le_mul' le_rfl (measure_mono hsub_event)
          _ ≤ _ := hmark
      have hrhs_nonneg :
          0 ≤ (k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2 := by
        have hcoef_nn : 0 ≤ ((((D - 1 : ℕ)) : ℝ) * C') :=
          mul_nonneg (Nat.cast_nonneg _) hCnonneg
        have hprod_nn : 0 ≤ ((((D - 1 : ℕ)) : ℝ) * C') * colorA t x R2 :=
          mul_nonneg hcoef_nn hA_nonneg
        have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε_nonneg,
        ENNReal.toReal_ofReal hrhs_nonneg] at hto
      have hreal_mul :
          (((n - k : ℕ) : ℝ) / 2) * μnr.real event ≤
            (k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2 := by
        simpa [measureReal_def] using hto
      have hreal_ev_le : μnr.real event ≤
          ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
            (((n - k : ℕ) : ℝ) / 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hnum_div_le :
          ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
              (((n - k : ℕ) : ℝ) / 2) ≤ weight * colorA t x R2 := by
        have hfrac :
            ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
                (((n - k : ℕ) : ℝ) / 2) =
              2 * ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
                ((n - k : ℕ) : ℝ) := by
          field_simp [hnk_pos.ne']
        have hden_ge : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
          have htwo_k_le_n : 2 * k ≤ n := by omega
          have htwo_cast : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast htwo_k_le_n
          rw [Nat.cast_sub hk_lt_n.le]
          linarith
        have h1 :
            2 * ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
                ((n - k : ℕ) : ℝ) ≤
              2 * ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
                ((n : ℝ) / 2) := by
          refine div_le_div_of_nonneg_left ?_ (by positivity) hden_ge
          positivity
        have h2 :
            2 * ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
                ((n : ℝ) / 2) =
              4 * ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
                (n : ℝ) := by
          field_simp [hnpos.ne']
          ring
        have h3 :
            4 * ((k : ℝ) + (((D - 1 : ℕ)) : ℝ) * C' * colorA t x R2) /
                (n : ℝ) ≤
              4 * (((D : ℝ) * C' * (1 + 1 / c1)) * colorA t x R2) /
                (n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hnpos.le
          nlinarith
        have h4 :
            4 * (((D : ℝ) * C' * (1 + 1 / c1)) * colorA t x R2) /
                (n : ℝ) = weight * colorA t x R2 := by
          dsimp [weight]
          ring
        calc _ = _ := hfrac
          _ ≤ _ := h1
          _ = _ := h2
          _ ≤ _ := h3
          _ = _ := h4
      have hreal_ev : μnr.real event ≤ weight * colorA t x R2 :=
        hreal_ev_le.trans hnum_div_le
      have hENN_ev : μnr event ≤ ENNReal.ofReal (weight * colorA t x R2) := by
        calc μnr event = ENNReal.ofReal (μnr.real event) := by
              rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          _ ≤ ENNReal.ofReal (weight * colorA t x R2) :=
              ENNReal.ofReal_le_ofReal hreal_ev
      have hgoodInd : goodInd R0 c1 R2 x = 1 := by
        unfold goodInd goodSet
        exact Set.indicator_of_mem (show goodColor x R0 c1 R2 from hxG) _
      have hnotQc : x ∉ Qᶜ := by simpa using hxQ
      calc μnr (Prod.mk x ⁻¹' Sset)
          = μnr event := by rw [hpre_eq]
        _ ≤ ENNReal.ofReal (weight * colorA t x R2) := hENN_ev
        _ = ENNReal.ofReal weight *
              (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) := by
              rw [hgoodInd, mul_one, ENNReal.ofReal_mul hweight_nn]
        _ = ENNReal.ofReal weight *
              (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) +
              Qᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x := by
              rw [Set.indicator_of_notMem hnotQc, add_zero]
    · have hmeasure_le_one : μnr (Prod.mk x ⁻¹' Sset) ≤ 1 := by
        calc μnr (Prod.mk x ⁻¹' Sset) ≤ μnr Set.univ :=
              measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      have hind : Qᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x = 1 :=
        Set.indicator_of_mem (show x ∈ Qᶜ from hxQ) _
      have hfirst_nn : 0 ≤ ENNReal.ofReal weight *
          (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) := bot_le
      calc μnr (Prod.mk x ⁻¹' Sset) ≤ 1 := hmeasure_le_one
        _ = 0 + 1 := (zero_add 1).symm
        _ ≤ ENNReal.ofReal weight *
              (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) + 1 :=
            add_le_add hfirst_nn le_rfl
        _ = ENNReal.ofReal weight *
              (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) +
            Qᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x := by rw [hind]
  have hprod_bound :
      (μroot.prod μnr) Sset ≤
        ENNReal.ofReal weight *
            (∫⁻ x, ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x ∂μroot) +
          μroot Qᶜ := by
    rw [Measure.prod_apply hS_meas]
    have hmeas_major : Measurable fun x : ℕ → UrnState × ℕ =>
        ENNReal.ofReal weight *
            (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) :=
      measurable_const.mul
        ((measurable_colorA_prod t R2).mul (measurable_goodInd R0 c1 R2))
    calc ∫⁻ x, μnr (Prod.mk x ⁻¹' Sset) ∂μroot
        ≤ ∫⁻ x, (ENNReal.ofReal weight *
              (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) +
            Qᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x) ∂μroot :=
            lintegral_mono_ae hpoint_cond
      _ = (∫⁻ x, ENNReal.ofReal weight *
              (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) ∂μroot) +
            ∫⁻ x, Qᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μroot :=
          lintegral_add_left hmeas_major _
      _ = ENNReal.ofReal weight *
            (∫⁻ x, ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x ∂μroot) +
          μroot Qᶜ := by
          rw [lintegral_const_mul (r := ENNReal.ofReal weight)
            (f := fun x => ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x)
            ((measurable_colorA_prod t R2).mul (measurable_goodInd R0 c1 R2))]
          congr 1
          exact lintegral_indicator_one hQ_meas.compl
  have hprod_bound' :
      (μroot.prod μnr) Sset ≤
        ENNReal.ofReal (weight * (Cmass * (R2 : ℝ))) + μroot Qᶜ := by
    calc (μroot.prod μnr) Sset
        ≤ ENNReal.ofReal weight *
            (∫⁻ x, ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x ∂μroot) +
          μroot Qᶜ := hprod_bound
      _ ≤ ENNReal.ofReal weight * ENNReal.ofReal (Cmass * (R2 : ℝ)) +
            μroot Qᶜ := add_le_add (mul_le_mul' le_rfl hgoodMass_bound) le_rfl
      _ = ENNReal.ofReal (weight * (Cmass * (R2 : ℝ))) + μroot Qᶜ := by
          rw [← ENNReal.ofReal_mul hweight_nn]
  have hreal_bound :
      ((μroot.prod μnr) Sset).toReal ≤
        weight * (Cmass * (R2 : ℝ)) + μroot.real Qᶜ := by
    have hterm_nn : 0 ≤ weight * (Cmass * (R2 : ℝ)) :=
      mul_nonneg hweight_nn (mul_nonneg hCmass_nn (Nat.cast_nonneg R2))
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩)
      hprod_bound'
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.toReal_ofReal hterm_nn] at hto
    simpa [measureReal_def] using hto
  calc μU.real F = (μU F).toReal := rfl
    _ = ((μroot.prod μnr) Sset).toReal := by rw [hμF]
    _ ≤ weight * (Cmass * (R2 : ℝ)) + μroot.real Qᶜ := hreal_bound
    _ = (4 * C' * (1 + 1 / c1) * (D : ℝ) / (n : ℝ)) *
          (Cmass * (R2 : ℝ)) +
        (urnTrajectory ρ hρ ν).real
          {x : ℕ → UrnState × ℕ | ¬ (goodColor x R0 c1 R2 ∧
            urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ))} := by
        rfl


private theorem dyadic_F1a_summable
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t c1 δ : ℝ} (hαt : ρ / (1 + m) < t) (ht1m : t < 1 + m)
    (htsq : t ^ 2 < ρ) (htge1 : 1 ≤ t)
    (hc1pos : 0 < c1) (htc1 : t - 1 < c1) (hc1m : c1 < m)
    (hδ : 0 < δ) (hδlt : δ < 1 / 4) :
    Summable fun j : ℕ =>
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          simBP U (rootStopIndex U (dyadicPow (1 / 2 - 2 * δ) j))
            (dyadicPow (1 / 2 - δ / 2) j) ≠ []} := by
  have haMpos : 0 < (1 / 2 - 2 * δ : ℝ) := by linarith
  have haM_lt_aR : (1 / 2 - 2 * δ : ℝ) < 1 / 2 - 3 * δ / 2 := by linarith
  have haR_lt_aR2 : (1 / 2 - 3 * δ / 2 : ℝ) < 1 / 2 - δ := by linarith
  have haR2_lt_aD : (1 / 2 - δ : ℝ) < 1 / 2 - δ / 2 := by linarith
  exact dyadic_simBP_rootStopIndex_nonempty_summable ρ hρ ν hν0 hmean hsecond
    hmean_top hsecond_top hm hcrit hν_summ hρν hαt ht1m htsq htge1
    hc1pos htc1 hc1m haMpos haM_lt_aR haR_lt_aR2 haR2_lt_aD

private lemma one_sub_pow_le_exp_neg_mul {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (M : ℕ) :
    (1 - x) ^ M ≤ Real.exp (-((M : ℝ) * x)) := by
  have hbase : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have hpow : (1 - x) ^ M ≤ (Real.exp (-x)) ^ M :=
    pow_le_pow_left₀ (by linarith) hbase M
  have hExp : (Real.exp (-x)) ^ M = Real.exp (-((M : ℝ) * x)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  linarith

private lemma eventually_const_mul_nat_sq_le_exp_mul {b C : ℝ} (hb : 0 < b) (_hC : 0 ≤ C) :
    ∀ᶠ j : ℕ in atTop,
      C * (j : ℝ) ^ 2 ≤ Real.exp (b * (j : ℝ)) := by
  have hb2 : 0 < b / 2 := by positivity
  have hlittle := isLittleO_pow_exp_pos_mul_atTop (k := 2) hb2
  have hbound := hlittle.bound (show (0 : ℝ) < 1 by norm_num)
  have hev_real : ∀ᶠ x : ℝ in atTop, x ^ 2 ≤ Real.exp ((b / 2) * x) := by
    filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    have hnorm := hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x),
      abs_of_pos (Real.exp_pos _), one_mul] at hnorm
    exact hnorm
  have hev_nat : ∀ᶠ j : ℕ in atTop,
      ((j : ℝ) ^ 2) ≤ Real.exp ((b / 2) * (j : ℝ)) :=
    (tendsto_natCast_atTop_atTop.eventually hev_real)
  let N : ℕ := max (Nat.ceil (max 1 C)) 1
  filter_upwards [hev_nat, eventually_ge_atTop N] with j hj hNj
  have hNge1 : 1 ≤ j := le_trans (le_max_right _ _) hNj
  have hNgeCceil : Nat.ceil (max 1 C) ≤ j := le_trans (le_max_left _ _) hNj
  have hCceil : max 1 C ≤ (Nat.ceil (max 1 C) : ℝ) := Nat.le_ceil _
  have hNgeCceilR : (Nat.ceil (max 1 C) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hNgeCceil
  have hmax_le_j : max 1 C ≤ (j : ℝ) := le_trans hCceil hNgeCceilR
  have hC_le_j : C ≤ (j : ℝ) := le_trans (le_max_right _ _) hmax_le_j
  have h1_le_j : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hNge1
  have hj_le_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  have hC_le_sq : C ≤ (j : ℝ) ^ 2 := le_trans hC_le_j hj_le_sq
  have hsq_nn : 0 ≤ (j : ℝ) ^ 2 := sq_nonneg _
  have h_exp_sq : Real.exp (b * (j : ℝ)) =
      Real.exp ((b / 2) * (j : ℝ)) * Real.exp ((b / 2) * (j : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc C * (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 * (j : ℝ) ^ 2 := by
        nlinarith
    _ ≤ Real.exp ((b / 2) * (j : ℝ)) * Real.exp ((b / 2) * (j : ℝ)) :=
        mul_le_mul hj hj hsq_nn (Real.exp_pos _).le
    _ = Real.exp (b * (j : ℝ)) := h_exp_sq.symm

set_option maxHeartbeats 3000000 in
private theorem dyadic_F2_summable
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {δ : ℝ} (hδ : 0 < δ) (hδlt : δ < 1 / 8) :
    Summable fun j : ℕ =>
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          rootStopIndex U (dyadicPow (1 / 2 - 2 * δ) j) ≤
              rootLoopCount (simTBRW U) (2 ^ j) ∧
            treeHeight (simTBRW U (2 ^ j)) < dyadicPow (1 / 2 - 4 * δ) j} := by
  classical
  let aM : ℝ := 1 / 2 - 2 * δ
  let aH : ℝ := 1 / 2 - 4 * δ
  have haMpos : 0 < aM := by dsimp [aM]; linarith
  have haHpos : 0 < aH := by dsimp [aH]; linarith
  have haH0 : 0 ≤ aH := haHpos.le
  have haM0 : 0 ≤ aM := haMpos.le
  have hAGapPos : 0 < aM - aH := by dsimp [aM, aH]; linarith
  obtain ⟨c, hcpos, hsurv⟩ :=
    exists_critical_survReal_type_one_lower ρ hρ ν hmean hsecond
      hmean_top hsecond_top hm hcrit hν_summ hρν
  let M : ℕ → ℕ := fun j => dyadicPow aM j
  let H : ℕ → ℕ := fun j => dyadicPow aH j
  let D : ℕ → ℕ := fun j => H j + 1
  have hD_ge2 : ∀ j : ℕ, 2 ≤ D j := by
    intro j
    have hHpos : 0 < H j := dyadicPow_pos aH j
    dsimp [D]
    omega
  have hD_pos : ∀ j : ℕ, (0 : ℝ) < (D j : ℝ) := by
    intro j
    have : 0 < D j := by have := hD_ge2 j; omega
    exact_mod_cast this
  rcases eventually_atTop.mp hsurv with ⟨Nsurv, hNsurv⟩
  have hD_unbounded : ∀ᶠ j : ℕ in atTop, Nsurv ≤ D j := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aH) (C := 1) haHpos (by norm_num)
    filter_upwards [hlin, eventually_ge_atTop Nsurv] with j hj hNj
    have hreal : (j : ℝ) ≤ (H j : ℝ) := by simpa [H, dyadicPow] using hj
    have hnat : j ≤ H j := by exact_mod_cast hreal
    dsimp [D]
    omega
  have hsurv_ev : ∀ᶠ j : ℕ in atTop,
      c / ((D j : ℝ) * Real.log (D j : ℝ)) ≤ survReal ρ hρ ν (D j) 1 := by
    filter_upwards [hD_unbounded] with j hNj
    exact hNsurv (D j) hNj
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let b : ℝ := Real.log 2 * (aM - aH)
  have hbpos : 0 < b := mul_pos hlog2pos hAGapPos
  let K : ℝ := c / (4 * Real.log 2)
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hexp_growth_ev : ∀ᶠ j : ℕ in atTop,
      2 * (j : ℝ) * (1 + aH * (j : ℝ)) ≤ K * Real.exp (b * (j : ℝ)) := by
    let C0 : ℝ := 2 * (1 + aH) / K
    have hC0nn : 0 ≤ C0 := by dsimp [C0]; positivity
    have hgrowth := eventually_const_mul_nat_sq_le_exp_mul (b := b) (C := C0) hbpos hC0nn
    filter_upwards [hgrowth, eventually_ge_atTop (1 : ℕ)] with j hgj hj1
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hlin_le : 1 + aH * (j : ℝ) ≤ (1 + aH) * (j : ℝ) := by nlinarith
    have hKmult : K * (C0 * (j : ℝ) ^ 2) ≤ K * Real.exp (b * (j : ℝ)) :=
      mul_le_mul_of_nonneg_left hgj hKpos.le
    have hKC : K * C0 = 2 * (1 + aH) := by
      dsimp [C0]
      field_simp [hKpos.ne']
    have hKC' : K * (C0 * (j : ℝ) ^ 2) = 2 * (1 + aH) * (j : ℝ) ^ 2 := by
      rw [← mul_assoc, hKC]
    rw [hKC'] at hKmult
    have hleft_le : 2 * (j : ℝ) * (1 + aH * (j : ℝ)) ≤
        2 * (1 + aH) * (j : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hlin_le (by positivity : 0 ≤ 2 * (j : ℝ))
      nlinarith
    exact le_trans hleft_le hKmult
  have hexp_bound_ev : ∀ᶠ j : ℕ in atTop,
      2 * (j : ℝ) ≤ c * (M j : ℝ) / ((D j : ℝ) * Real.log (D j : ℝ)) := by
    filter_upwards [hexp_growth_ev] with j hgj
    have hM_low : (1 / 2 : ℝ) * Real.exp (Real.log 2 * aM * (j : ℝ)) ≤ (M j : ℝ) := by
      have hlow := dyadicPow_ge_exp_pred haM0 j
      have hexp_eq : Real.exp (Real.log 2 * (aM * (j : ℝ) - 1)) =
          (1 / 2 : ℝ) * Real.exp (Real.log 2 * aM * (j : ℝ)) := by
        have harg : Real.log 2 * (aM * (j : ℝ) - 1) =
            Real.log 2 * aM * (j : ℝ) + (-Real.log 2) := by ring
        rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
      dsimp [M]
      linarith
    have hH_pos_nat : 0 < H j := dyadicPow_pos aH j
    have hD_le_twoH : (D j : ℝ) ≤ 2 * (H j : ℝ) := by
      have hNat : D j ≤ 2 * H j := by
        have hHge1 : 1 ≤ H j := hH_pos_nat
        dsimp [D]
        omega
      exact_mod_cast hNat
    have hH_upper_exp : (H j : ℝ) ≤
        Real.exp (Real.log 2 * aH * (j : ℝ)) := by
      have hfloor : (Nat.floor (aH * (j : ℝ)) : ℝ) ≤ aH * (j : ℝ) :=
        Nat.floor_le (mul_nonneg haH0 (Nat.cast_nonneg j))
      have hHcast : (H j : ℝ) = (2 : ℝ) ^ Nat.floor (aH * (j : ℝ)) :=
        dyadicPow_cast aH j
      rw [hHcast, real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hfloor hlog2pos.le
      calc Real.log 2 * (Nat.floor (aH * (j : ℝ)) : ℝ)
          ≤ Real.log 2 * (aH * (j : ℝ)) := hmul
        _ = Real.log 2 * aH * (j : ℝ) := by ring
    have hH_posR : 0 < (H j : ℝ) := by exact_mod_cast hH_pos_nat
    have hlogD_pos : 0 < Real.log (D j : ℝ) := Real.log_pos (by
      have h2 : (2 : ℝ) ≤ (D j : ℝ) := by exact_mod_cast hD_ge2 j
      linarith)
    have hlogD_le : Real.log (D j : ℝ) ≤
        Real.log 2 * (1 + aH * (j : ℝ)) := by
      have hlog_mono : Real.log (D j : ℝ) ≤ Real.log (2 * (H j : ℝ)) :=
        Real.log_le_log (hD_pos j) hD_le_twoH
      have hlog_mul : Real.log (2 * (H j : ℝ)) =
          Real.log 2 + Real.log (H j : ℝ) := by
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hH_posR)]
      have hlogH_le : Real.log (H j : ℝ) ≤ Real.log 2 * aH * (j : ℝ) := by
        have := Real.log_le_log hH_posR hH_upper_exp
        rw [Real.log_exp] at this
        exact this
      have hlog2_nn : 0 ≤ Real.log 2 := hlog2pos.le
      nlinarith
    have hden_le : (D j : ℝ) * Real.log (D j : ℝ) ≤
        2 * Real.log 2 * (1 + aH * (j : ℝ)) *
          Real.exp (Real.log 2 * aH * (j : ℝ)) := by
      have hlogD_nn : 0 ≤ Real.log (D j : ℝ) := hlogD_pos.le
      have hcoef_nn : 0 ≤ 2 * Real.log 2 * (1 + aH * (j : ℝ)) := by positivity
      have hmul1 : (D j : ℝ) * Real.log (D j : ℝ) ≤
          (2 * (H j : ℝ)) * (Real.log 2 * (1 + aH * (j : ℝ))) :=
        mul_le_mul hD_le_twoH hlogD_le hlogD_nn (by positivity)
      have hcombine : (2 * (H j : ℝ)) * (Real.log 2 * (1 + aH * (j : ℝ))) =
          (2 * Real.log 2 * (1 + aH * (j : ℝ))) * (H j : ℝ) := by ring
      have hH_le := mul_le_mul_of_nonneg_left hH_upper_exp hcoef_nn
      linarith
    have hden_pos : 0 < (D j : ℝ) * Real.log (D j : ℝ) :=
      mul_pos (hD_pos j) hlogD_pos
    let EA : ℝ := Real.exp (Real.log 2 * aM * (j : ℝ))
    let EH : ℝ := Real.exp (Real.log 2 * aH * (j : ℝ))
    have hEApos : 0 < EA := Real.exp_pos _
    have hEHpos : 0 < EH := Real.exp_pos _
    have h1aH_pos : 0 < 1 + aH * (j : ℝ) := by positivity
    have hden_le' : (D j : ℝ) * Real.log (D j : ℝ) ≤
        2 * Real.log 2 * (1 + aH * (j : ℝ)) * EH := by
      simpa [EH] using hden_le
    have hnum_low : c * ((1 / 2 : ℝ) * EA) ≤ c * (M j : ℝ) := by
      have := mul_le_mul_of_nonneg_left hM_low hcpos.le
      simpa [EA] using this
    have hratio1 : c * ((1 / 2 : ℝ) * EA) /
          (2 * Real.log 2 * (1 + aH * (j : ℝ)) * EH) ≤
        c * (M j : ℝ) / ((D j : ℝ) * Real.log (D j : ℝ)) := by
      have hLpos : 0 < 2 * Real.log 2 * (1 + aH * (j : ℝ)) * EH := by positivity
      have hnum_nn : 0 ≤ c * ((1 / 2 : ℝ) * EA) := by positivity
      have hdiv_le : c * ((1 / 2 : ℝ) * EA) /
            (2 * Real.log 2 * (1 + aH * (j : ℝ)) * EH) ≤
          c * ((1 / 2 : ℝ) * EA) / ((D j : ℝ) * Real.log (D j : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nn hden_pos hden_le'
      refine hdiv_le.trans ?_
      exact div_le_div_of_nonneg_right hnum_low hden_pos.le
    have hEA_div_EH : EA / EH = Real.exp (b * (j : ℝ)) := by
      dsimp [EA, EH, b]
      rw [← Real.exp_sub]
      congr 1
      dsimp [aM, aH]
      ring
    have hratio_eq : c * ((1 / 2 : ℝ) * EA) /
          (2 * Real.log 2 * (1 + aH * (j : ℝ)) * EH) =
        K * Real.exp (b * (j : ℝ)) / (1 + aH * (j : ℝ)) := by
      have hstep : c * ((1 / 2 : ℝ) * EA) /
            (2 * Real.log 2 * (1 + aH * (j : ℝ)) * EH) =
          (c / (4 * Real.log 2)) * (EA / EH) / (1 + aH * (j : ℝ)) := by
        field_simp [h1aH_pos.ne', hlog2pos.ne', hEHpos.ne']
        ring
      rw [hstep, hEA_div_EH]
    have hratio_ge : K * Real.exp (b * (j : ℝ)) / (1 + aH * (j : ℝ)) ≤
        c * (M j : ℝ) / ((D j : ℝ) * Real.log (D j : ℝ)) := by
      rw [← hratio_eq]
      exact hratio1
    have hleft : 2 * (j : ℝ) ≤ K * Real.exp (b * (j : ℝ)) / (1 + aH * (j : ℝ)) :=
      (le_div_iff₀ h1aH_pos).mpr hgj
    exact hleft.trans hratio_ge
  have hF2_bound_ev : ∀ᶠ j : ℕ in atTop,
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (2 ^ j) ∧
            treeHeight (simTBRW U (2 ^ j)) < H j} ≤
        Real.exp (-2 * (j : ℝ)) := by
    filter_upwards [hsurv_ev, hexp_bound_ev] with j hsurvj hexpj
    have hbase := measureReal_F2_le ρ hρ ν hν0 hν_summ hρν
      (M := M j) (H := H j) (n := 2 ^ j) (dyadicPow_pos aM j)
    have hsurv_nn : 0 ≤ survReal ρ hρ ν (H j + 1) 1 := survReal_nonneg ρ hρ ν (H j + 1) 1
    have hsurv_le1 : survReal ρ hρ ν (H j + 1) 1 ≤ 1 := survReal_le_one ρ hρ ν (H j + 1) 1
    have hpow_exp := one_sub_pow_le_exp_neg_mul hsurv_nn hsurv_le1 (M j)
    have hD_eq : H j + 1 = D j := rfl
    have hexp1 : Real.exp (-((M j : ℝ) * survReal ρ hρ ν (H j + 1) 1)) ≤
        Real.exp (-(c * (M j : ℝ) / ((D j : ℝ) * Real.log (D j : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      have hmul_le : (M j : ℝ) * (c / ((D j : ℝ) * Real.log (D j : ℝ))) ≤
          (M j : ℝ) * survReal ρ hρ ν (D j) 1 :=
        mul_le_mul_of_nonneg_left hsurvj (by exact_mod_cast (dyadicPow_pos aM j).le)
      have hEq : (M j : ℝ) * (c / ((D j : ℝ) * Real.log (D j : ℝ))) =
          c * (M j : ℝ) / ((D j : ℝ) * Real.log (D j : ℝ)) := by ring
      rw [hEq] at hmul_le
      rw [← hD_eq] at hmul_le
      linarith
    have hexp2 : Real.exp (-(c * (M j : ℝ) / ((D j : ℝ) * Real.log (D j : ℝ)))) ≤
        Real.exp (-2 * (j : ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith
    calc (urnArrayMeasure ρ hρ ν).real
          {U : List ℕ → ℕ → UrnState × ℕ |
            rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (2 ^ j) ∧
              treeHeight (simTBRW U (2 ^ j)) < H j}
        ≤ (1 - survReal ρ hρ ν (H j + 1) 1) ^ (M j) := hbase
      _ ≤ Real.exp (-((M j : ℝ) * survReal ρ hρ ν (H j + 1) 1)) := hpow_exp
      _ ≤ Real.exp (-(c * (M j : ℝ) / ((D j : ℝ) * Real.log (D j : ℝ)))) := hexp1
      _ ≤ Real.exp (-2 * (j : ℝ)) := hexp2
  have hsumm := summable_of_eventually_le
    (fun j => measureReal_nonneg)
    (summable_exp_neg_mul (by norm_num : (0 : ℝ) < 2)) hF2_bound_ev
  simpa [M, H, aM, aH] using hsumm



set_option maxHeartbeats 3000000 in
private theorem dyadic_F1b_summable
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (_hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t c1 δ : ℝ} (hαt : ρ / (1 + m) < t) (_ht1m : t < 1 + m)
    (htsq : t ^ 2 < ρ) (htge1 : 1 ≤ t)
    (hc1pos : 0 < c1) (htc1 : t - 1 < c1) (hc1m : c1 < m)
    (hδ : 0 < δ) (hδlt : δ < 1 / 4) :
    Summable fun j : ℕ =>
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          (2 : ℕ) ^ j < rootStopIndex U (dyadicPow (1 / 2 - 2 * δ) j) +
            2 * ∑ d ∈ Finset.range (dyadicPow (1 / 2 - δ / 2) j),
              (simBP U (rootStopIndex U (dyadicPow (1 / 2 - 2 * δ) j)) d).sum} := by
  classical
  let aM : ℝ := 1 / 2 - 2 * δ
  let aR : ℝ := 1 / 2 - 3 * δ / 2
  let aR2 : ℝ := 1 / 2 - δ
  let aD : ℝ := 1 / 2 - δ / 2
  have haMpos : 0 < aM := by dsimp [aM]; linarith
  have haM_lt_aR : aM < aR := by dsimp [aM, aR]; linarith
  have haR_lt_aR2 : aR < aR2 := by dsimp [aR, aR2]; linarith
  have hR2_lt_aD : aR2 < aD := by dsimp [aR2, aD]; linarith
  let gap : ℝ := aD - aR2
  have hgappos : 0 < gap := by dsimp [gap]; linarith
  have htsum_eq : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) = m := by
    simpa [mul_comm] using tsum_pmf_mul_natCast_eq ν hmean
  have hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal := by
    rw [htsum_eq]
    exact hm
  have hcrit' : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) := by
    rw [htsum_eq]
    exact hcrit
  have hαt' : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t := by
    rw [htsum_eq]
    exact hαt
  have hα_gt1 : 1 < ρ / (1 + m) := by
    rw [hcrit, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + m)]
    linarith
  have ht1 : 1 < t := lt_trans hα_gt1 hαt
  obtain ⟨C, hCpos, hCge1, hrow⟩ :=
    critical_tsum_mul_urnMatrixPow_le_geom (ρ := ρ) (t := t) hρ hν_summ hm_pos hcrit'
      ht1 htsq hαt'
  let qtail : ℝ := 1 + (t - 1) / ρ
  have hqtail_gt1 : 1 < qtail := by
    dsimp [qtail]
    have : 0 < (t - 1) / ρ := div_pos (by linarith) hρ
    linarith
  have hqtail_pos : 0 < qtail := lt_trans zero_lt_one hqtail_gt1
  let qcol : ℝ := (1 + m / c1) / 2
  have hmc1_gt1 : 1 < m / c1 := by
    rw [lt_div_iff₀ hc1pos]
    linarith
  have hqcol_gt1 : 1 < qcol := by dsimp [qcol]; linarith
  have hqcol_pos : 0 < qcol := lt_trans zero_lt_one hqcol_gt1
  have hqcolc1_lt_m : qcol * c1 < m := by
    dsimp [qcol]
    field_simp [hc1pos.ne']
    linarith
  obtain ⟨B, hBpos, hμB_gt⟩ :=
    exists_pmfTruncMean_gt (ν := ν) (m := m) (c := qcol * c1) hmean hmean_top hqcolc1_lt_m
  have hμdiff_pos : 0 < pmfTruncMean ν B - qcol * c1 := by linarith
  let κc : ℝ := 2 * (pmfTruncMean ν B - qcol * c1) ^ 2 / ((B : ℝ) ^ 2)
  have hBposR : 0 < (B : ℝ) := by exact_mod_cast hBpos
  have hκcpos : 0 < κc := by
    dsimp [κc]
    positivity
  have hLqtailpos : 0 < Real.log qtail := Real.log_pos hqtail_gt1
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let kexp : ℝ := Real.log 2 * gap / 8
  have hkexp_nonneg : 0 ≤ kexp := by dsimp [kexp]; positivity
  let c0 : ℝ := min 1 (Real.log 2 * gap / (8 * Real.log qtail))
  have hc0pos : 0 < c0 := by
    dsimp [c0]
    exact lt_min zero_lt_one (by positivity)
  have hc0_le1 : c0 ≤ 1 := min_le_left _ _
  have hLc0_le_k : Real.log qtail * c0 ≤ kexp := by
    have hle : c0 ≤ Real.log 2 * gap / (8 * Real.log qtail) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hLqtailpos.le
    have heq : Real.log qtail * (Real.log 2 * gap / (8 * Real.log qtail)) = kexp := by
      dsimp [kexp]
      field_simp [hLqtailpos.ne']
    linarith
  have haM0 : 0 ≤ aM := haMpos.le
  have haRpos : 0 < aR := lt_trans haMpos haM_lt_aR
  have haR0 : 0 ≤ aR := haRpos.le
  have haR2pos : 0 < aR2 := lt_trans haRpos haR_lt_aR2
  have haR2_0 : 0 ≤ aR2 := haR2pos.le
  have haDpos : 0 < aD := lt_trans haR2pos hR2_lt_aD
  have haD0 : 0 ≤ aD := haDpos.le
  let M : ℕ → ℕ := fun j => dyadicPow aM j
  let R : ℕ → ℕ := fun j => dyadicPow aR j
  let R2 : ℕ → ℕ := fun j => dyadicPow aR2 j
  let D : ℕ → ℕ := fun j => dyadicPow aD j
  let n : ℕ → ℕ := fun j => 2 ^ j
  let S : ℕ → ℕ := fun j => R j / 2
  let R0 : ℕ → ℕ := fun j => Nat.floor (c0 * (j : ℝ)) + 1
  let η : ℝ := (t - 1) / c1
  have hηlt1 : η < 1 := by
    dsimp [η]
    exact (div_lt_one hc1pos).mpr htc1
  have h1ηpos : 0 < 1 - η := by linarith
  have hRexp_ge1 : ∀ᶠ j : ℕ in atTop, 1 ≤ Nat.floor (aR * (j : ℝ)) := by
    have hlin : Tendsto (fun j : ℕ => aR * (j : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop haRpos tendsto_natCast_atTop_atTop
    filter_upwards [hlin.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    exact Nat.le_floor (by simpa using hj)
  have hS_real : ∀ᶠ j : ℕ in atTop, 2 * (S j : ℝ) = (R j : ℝ) := by
    filter_upwards [hRexp_ge1] with j hj
    let e : ℕ := Nat.floor (aR * (j : ℝ))
    have he : e = (e - 1) + 1 := by omega
    have hRpow : R j = 2 * 2 ^ (e - 1) := by
      change (2 : ℕ) ^ e = 2 * 2 ^ (e - 1)
      calc (2 : ℕ) ^ e = 2 ^ ((e - 1) + 1) := congrArg (fun k : ℕ => (2 : ℕ) ^ k) he
        _ = 2 ^ (e - 1) * 2 := pow_succ _ _
        _ = 2 * 2 ^ (e - 1) := by ring
    have hnat : 2 * S j = R j := by
      dsimp [S]
      rw [hRpow, Nat.mul_div_right _ (by norm_num : 0 < 2)]
    exact_mod_cast hnat
  have hR0_ge_c0 : ∀ j : ℕ, c0 * (j : ℝ) ≤ (R0 j : ℝ) := by
    intro j
    have hfloor : c0 * (j : ℝ) - 1 < (Nat.floor (c0 * (j : ℝ)) : ℝ) :=
      Nat.sub_one_lt_floor _
    dsimp [R0]
    push_cast
    linarith
  have hR0S_ev : ∀ᶠ j : ℕ in atTop, R0 j ≤ S j := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aR) (C := 4 * (c0 + 1))
      haRpos (by positivity)
    filter_upwards [hlin, hS_real, eventually_ge_atTop (1 : ℕ)] with j hlinj hSj hj1
    have hlinR : 4 * (c0 + 1) * (j : ℝ) ≤ (R j : ℝ) := by
      simpa [R, dyadicPow] using hlinj
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hR0le : (R0 j : ℝ) ≤ c0 * (j : ℝ) + 1 := by
      have hfloor : (Nat.floor (c0 * (j : ℝ)) : ℝ) ≤ c0 * (j : ℝ) :=
        Nat.floor_le (mul_nonneg hc0pos.le (Nat.cast_nonneg j))
      dsimp [R0]
      push_cast
      linarith
    have hbig : (R0 j : ℝ) ≤ (S j : ℝ) := by
      nlinarith [hlinR, hSj, hR0le, hj1R, hc0pos]
    exact_mod_cast hbig
  have hRlt_ev : ∀ᶠ j : ℕ in atTop, R j < R2 j := by
    have hgrow := eventually_dyadicPow_ge_mul_dyadicPow (a := aR) (b := aR2) (C := 2)
      haR0 haR_lt_aR2
    filter_upwards [hgrow] with j hj
    have hnat : 2 * R j ≤ R2 j := by
      have hR' := dyadicPow_cast aR j
      have hR2' := dyadicPow_cast aR2 j
      have hj' := hj
      dsimp [R, R2]
      exact_mod_cast hj'
    have hRpos : 0 < R j := dyadicPow_pos aR j
    omega
  have h2M_ev : ∀ᶠ j : ℕ in atTop,
      ∀ r : ℕ, S j ≤ r → r < R j → 2 * (M j : ℝ) ≤ c1 * (r : ℝ) := by
    have hgrow := eventually_dyadicPow_ge_mul_dyadicPow (a := aM) (b := aR) (C := 4 / c1)
      haM0 haM_lt_aR
    filter_upwards [hgrow, hS_real] with j hj hSj r hrS _
    have hj' : (4 / c1) * (M j : ℝ) ≤ (R j : ℝ) := by
      simpa [M, R] using hj
    have h4c : 4 * (M j : ℝ) ≤ c1 * (R j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hj' hc1pos.le
      field_simp [hc1pos.ne'] at hmul
      linarith
    have hRsc : c1 * (R j : ℝ) = 2 * (c1 * (S j : ℝ)) := by
      rw [← hSj]
      ring
    have hS_bound : 2 * (M j : ℝ) ≤ c1 * (S j : ℝ) := by
      nlinarith [h4c, hRsc]
    have hrS_R : (S j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrS
    have := mul_le_mul_of_nonneg_left hrS_R hc1pos.le
    linarith
  have hρc_ev : ∀ᶠ j : ℕ in atTop,
      ∀ r : ℕ, S j ≤ r → r < R j → ρ ≤ c1 * (r : ℝ) := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aR) (C := 4 * (ρ + 1) / c1)
      haRpos (by positivity)
    filter_upwards [hlin, hS_real, eventually_ge_atTop (1 : ℕ)] with j hlinj hSj hj1 r hrS _
    have hlinR : (4 * (ρ + 1) / c1) * (j : ℝ) ≤ (R j : ℝ) := by
      simpa [R, dyadicPow] using hlinj
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hCnn : 0 ≤ 4 * (ρ + 1) / c1 := by positivity
    have hRgeC : 4 * (ρ + 1) / c1 ≤ (R j : ℝ) := by
      calc 4 * (ρ + 1) / c1 = (4 * (ρ + 1) / c1) * 1 := (mul_one _).symm
        _ ≤ (4 * (ρ + 1) / c1) * (j : ℝ) :=
            mul_le_mul_of_nonneg_left hj1R hCnn
        _ ≤ (R j : ℝ) := hlinR
    have hRsc : (R j : ℝ) = 2 * (S j : ℝ) := hSj.symm
    have hrho_le : ρ ≤ c1 * (S j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hRgeC hc1pos.le
      have hcancel : c1 * (4 * (ρ + 1) / c1) = 4 * (ρ + 1) :=
        mul_div_cancel₀ (4 * (ρ + 1)) hc1pos.ne'
      rw [hcancel, hRsc] at hmul
      rw [show c1 * (2 * (S j : ℝ)) = 2 * (c1 * (S j : ℝ)) by ring] at hmul
      have hhalf := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      have hhalf' : 2 * (ρ + 1) ≤ c1 * (S j : ℝ) := by
        calc 2 * (ρ + 1) = (1 / 2 : ℝ) * (4 * (ρ + 1)) := by ring
          _ ≤ (1 / 2 : ℝ) * (2 * (c1 * (S j : ℝ))) := hhalf
          _ = c1 * (S j : ℝ) := by ring
      have hρle2 : ρ ≤ 2 * (ρ + 1) := by linarith only [hρ]
      exact hρle2.trans hhalf'
    have hrS_R : (S j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrS
    exact le_trans hrho_le (mul_le_mul_of_nonneg_left hrS_R hc1pos.le)
  have hRbig_ev : ∀ᶠ j : ℕ in atTop, ρ / (3 * m) ≤ (R j : ℝ) := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aR) (C := ρ / (3 * m))
      haRpos (by positivity)
    filter_upwards [hlin, eventually_ge_atTop (1 : ℕ)] with j hlinj hj1
    have hRline : (ρ / (3 * m)) * (j : ℝ) ≤ (R j : ℝ) := by
      simpa [R, dyadicPow] using hlinj
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hCnn : 0 ≤ ρ / (3 * m) := by positivity
    calc ρ / (3 * m) = (ρ / (3 * m)) * 1 := (mul_one _).symm
      _ ≤ (ρ / (3 * m)) * (j : ℝ) := mul_le_mul_of_nonneg_left hj1R hCnn
      _ ≤ (R j : ℝ) := hRline
  let Cmass : ℕ → ℝ := fun j =>
    max (2 * m / (1 - η)) (max 1 (m * qtail ^ (R0 j)))
  have hCmass_nonneg : ∀ j : ℕ, 0 ≤ Cmass j := by
    intro j
    have hA : 0 ≤ 2 * m / (1 - η) := by positivity
    have hmax : 2 * m / (1 - η) ≤ Cmass j := by
      dsimp [Cmass]
      exact le_max_left _ _
    exact le_trans hA hmax
  have hCmass_big : ∀ j : ℕ, 2 * m ≤ (1 - η) * Cmass j := by
    intro j
    have hfirst : 2 * m / (1 - η) ≤ Cmass j := by
      dsimp [Cmass]
      exact le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_left hfirst h1ηpos.le
    have hcancel : (1 - η) * (2 * m / (1 - η)) = 2 * m :=
      mul_div_cancel₀ (2 * m) h1ηpos.ne'
    rw [hcancel] at hmul
    exact hmul
  have hCmass_base : ∀ j : ℕ,
      (R0 j : ℝ) * m * qtail ^ (R0 j) ≤ Cmass j * (R0 j : ℝ) := by
    intro j
    have hinner : m * qtail ^ (R0 j) ≤ max 1 (m * qtail ^ (R0 j)) :=
      le_max_right _ _
    have hle : m * qtail ^ (R0 j) ≤ Cmass j := by
      refine le_trans hinner ?_
      dsimp [Cmass]
      exact le_max_right _ _
    have hR0nn : 0 ≤ (R0 j : ℝ) := Nat.cast_nonneg _
    have hleft : (R0 j : ℝ) * m * qtail ^ (R0 j) =
        (m * qtail ^ (R0 j)) * (R0 j : ℝ) := by ring
    rw [hleft]
    exact mul_le_mul_of_nonneg_right hle hR0nn
  have hR0_1 : ∀ j : ℕ, 1 ≤ R0 j := by
    intro j
    dsimp [R0]
    omega
  have hN0big_ev : ∀ᶠ j : ℕ in atTop,
      1 ≤ (R0 j : ℝ) * (qcol - (1 + qcol) / 2) := by
    let coef : ℝ := qcol - (1 + qcol) / 2
    have hcoef : 0 < coef := by dsimp [coef]; linarith only [hqcol_gt1]
    have hten : Tendsto (fun j : ℕ => (c0 * coef) * (j : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos hc0pos hcoef) tendsto_natCast_atTop_atTop
    filter_upwards [hten.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    have hmul : (c0 * coef) * (j : ℝ) ≤ (R0 j : ℝ) * coef := by
      have h1 := mul_le_mul_of_nonneg_right (hR0_ge_c0 j) hcoef.le
      have hleft : (c0 * coef) * (j : ℝ) = (c0 * (j : ℝ)) * coef := by ring
      rw [hleft]
      exact h1
    dsimp [coef] at hmul hj ⊢
    linarith only [hmul, hj]
  have hN0rate_ev : ∀ᶠ j : ℕ in atTop,
      1 ≤ (2 * (pmfTruncMean ν B - qcol * c1) ^ 2 / ((B : ℝ) ^ 2)) *
        (R0 j : ℝ) * ((1 + qcol) / 2 - 1) := by
    let coef2 : ℝ := (1 + qcol) / 2 - 1
    have hcoef2 : 0 < coef2 := by dsimp [coef2]; linarith
    let coeflin : ℝ := κc * c0 * coef2
    have hcoeflin : 0 < coeflin := by dsimp [coeflin]; positivity
    have hten : Tendsto (fun j : ℕ => coeflin * (j : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hcoeflin tendsto_natCast_atTop_atTop
    filter_upwards [hten.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    have h1 : κc * (c0 * (j : ℝ)) ≤ κc * (R0 j : ℝ) :=
      mul_le_mul_of_nonneg_left (hR0_ge_c0 j) hκcpos.le
    have h2 : κc * (c0 * (j : ℝ)) * coef2 ≤ κc * (R0 j : ℝ) * coef2 :=
      mul_le_mul_of_nonneg_right h1 hcoef2.le
    have hrearr : coeflin * (j : ℝ) = κc * (c0 * (j : ℝ)) * coef2 := by
      dsimp [coeflin]
      ring
    rw [hrearr] at hj
    have hgoal : 1 ≤ κc * (R0 j : ℝ) * coef2 := le_trans hj h2
    simpa [κc, coef2] using hgoal
  let g2 : ℕ → ℝ := fun j => 2 * Real.exp (-(κc * c0) * (j : ℝ))
  have hg2_summ : Summable g2 :=
    (summable_exp_neg_mul (mul_pos hκcpos hc0pos)).mul_left 2
  have hGoodC_ev : ∀ᶠ j : ℕ in atTop,
      (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
        ¬ goodColor x (R0 j) c1 (R2 j)} ≤ g2 j := by
    filter_upwards [hN0big_ev, hN0rate_ev] with j hbig hrate
    have hbound := colorC_lower_envelope_tail (ρ := ρ) hρ ν (B := B) hBpos
      (c₁ := c1) (q := qcol) hc1pos hqcol_gt1 hμB_gt (N0 := R0 j) (R2 := R2 j)
      (hR0_1 j) hbig hrate
    have hset : {x : ℕ → UrnState × ℕ | ¬ goodColor x (R0 j) c1 (R2 j)} =
        {x : ℕ → UrnState × ℕ | ∃ r : ℕ,
          R0 j ≤ r ∧ r ≤ R2 j ∧ colorC x r < c1 * (r : ℝ)} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      unfold goodColor
      push Not
      constructor
      · rintro ⟨s, h1, h2, h3⟩
        exact ⟨s, h1, h2, h3⟩
      · rintro ⟨s, h1, h2, h3⟩
        exact ⟨s, h1, h2, h3⟩
    have hbound' : (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | ∃ r : ℕ,
          R0 j ≤ r ∧ r ≤ R2 j ∧ colorC x r < c1 * (r : ℝ)} ≤
        2 * Real.exp (-(κc) * (R0 j : ℝ)) := by
      simpa [κc] using hbound
    have hgood_le : (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
        ¬ goodColor x (R0 j) c1 (R2 j)} ≤
        2 * Real.exp (-(κc) * (R0 j : ℝ)) := by
      rw [hset]
      exact hbound'
    have hge : (κc * c0) * (j : ℝ) ≤ κc * (R0 j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (hR0_ge_c0 j) hκcpos.le
      have hleft : κc * (c0 * (j : ℝ)) = (κc * c0) * (j : ℝ) := by ring
      rw [hleft] at hmul
      exact hmul
    have harg : -κc * (R0 j : ℝ) ≤ -(κc * c0) * (j : ℝ) := by
      linarith only [hge]
    have hexp_le : Real.exp (-(κc) * (R0 j : ℝ)) ≤
        Real.exp (-(κc * c0) * (j : ℝ)) := Real.exp_le_exp.mpr harg
    calc (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
          ¬ goodColor x (R0 j) c1 (R2 j)}
        ≤ 2 * Real.exp (-(κc) * (R0 j : ℝ)) := hgood_le
      _ ≤ 2 * Real.exp (-(κc * c0) * (j : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  let g3 : ℕ → ℝ := fun j => (2 : ℝ) ^ (M j) * (15 / 16 : ℝ) ^ (R j)
  have hg3_summ : Summable g3 := by
    have h := summable_two_pow_dyadicPow_mul_rpow (a := aM) (b := aR)
      (r := 15 / 16) haMpos haM_lt_aR (by norm_num) (by norm_num)
    simpa [g3, M, R] using h
  have hf3_ev : ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (M j - 1) * (7 / 8 : ℝ) ^ (R j - S j) ≤ g3 j := by
    filter_upwards [hS_real] with j hSj
    have hnatR : R j = 2 * S j := by exact_mod_cast hSj.symm
    have hRS : R j - S j = S j := by omega
    have hpowS : (7 / 8 : ℝ) ^ (S j) ≤ (15 / 16 : ℝ) ^ (R j) := by
      have hRrewrite : (15 / 16 : ℝ) ^ (R j) =
          ((15 / 16 : ℝ) ^ 2) ^ (S j) := by
        rw [hnatR, pow_mul]
      rw [hRrewrite]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) (S j)
    have hMpow : (2 : ℝ) ^ (M j - 1) ≤ (2 : ℝ) ^ (M j) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le (M j) 1)
    rw [hRS]
    exact mul_le_mul hMpow hpowS (pow_nonneg (by norm_num) _)
      (pow_nonneg (by norm_num) _)
  let g4 : ℕ → ℝ := fun j => (8 * (m₂ + m ^ 2) / m ^ 2) * ((R j : ℝ)⁻¹)
  have hg4_summ : Summable g4 := by
    have h := (summable_inv_dyadicPow haRpos).mul_left (8 * (m₂ + m ^ 2) / m ^ 2)
    simpa [g4, R] using h
  have hf4_eq : ∀ j : ℕ,
      8 * (m₂ + m ^ 2) / (m ^ 2 * (R j : ℝ)) = g4 j := by
    intro j
    have hRne : (R j : ℝ) ≠ 0 := by
      exact_mod_cast (dyadicPow_pos aR j).ne'
    have hmne : m ^ 2 ≠ 0 := by positivity
    dsimp [g4]
    field_simp [hRne, hmne]
  let g5 : ℕ → ℝ := fun j =>
    Real.exp (-(ρ / (6 * m)) *
      Real.log (((R2 j + 1 : ℕ) : ℝ) / ((R j + 1 : ℕ) : ℝ)))
  have hg5_summ : Summable g5 := by
    have hρ6m : 0 < ρ / (6 * m) := by positivity
    have h := summable_exp_neg_const_mul_log_ratio_dyadic
      (c := ρ / (6 * m)) (a := aR) (b := aR2) hρ6m haRpos haR_lt_aR2
    simpa [g5, R, R2] using h
  have hTail_ev : ∀ᶠ j : ℕ in atTop,
      (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | goodColor x (R0 j) c1 (R2 j) ∧
          ¬ urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ)} ≤
        (2 : ℝ) ^ (M j - 1) * (7 / 8 : ℝ) ^ (R j - S j) +
          8 * (m₂ + m ^ 2) / (m ^ 2 * (R j : ℝ)) +
          Real.exp (-(ρ / (6 * m)) *
            Real.log (((R2 j + 1 : ℕ) : ℝ) / ((R j + 1 : ℕ) : ℝ))) := by
    filter_upwards [hR0S_ev, hRlt_ev, h2M_ev, hρc_ev, hRbig_ev]
      with j hR0Sj hRltj h2Mj hρcj hRbigj
    exact urnZeroTime_rootStopIndex_tail_le ρ hρ ν hν_summ hρν
      hmean hsecond hmean_top hsecond_top hm
      (dyadicPow_pos aM j) hR0Sj (Nat.div_le_self (R j) 2)
      (Nat.succ_le_of_lt (dyadicPow_pos aR j)) hRltj h2Mj hρcj hRbigj
  have hQc_bound_ev : ∀ᶠ j : ℕ in atTop,
      (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
          urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} ≤
        g2 j + (g3 j + g4 j + g5 j) := by
    filter_upwards [hGoodC_ev, hTail_ev, hf3_ev] with j hgood htail hf3j
    let Good : Set (ℕ → UrnState × ℕ) := {x | goodColor x (R0 j) c1 (R2 j)}
    let Tail : Set (ℕ → UrnState × ℕ) :=
      {x | goodColor x (R0 j) c1 (R2 j) ∧
        ¬ urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ)}
    have hsub : {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
        urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} ⊆
        Goodᶜ ∪ Tail := by
      intro x hx
      by_cases hG : goodColor x (R0 j) c1 (R2 j)
      · exact Or.inr ⟨hG, fun hLe => hx ⟨hG, hLe⟩⟩
      · exact Or.inl hG
    have h1 : (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
          urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} ≤
        (urnTrajectory ρ hρ ν).real (Goodᶜ ∪ Tail) := measureReal_mono hsub
    have h2 : (urnTrajectory ρ hρ ν).real (Goodᶜ ∪ Tail) ≤
        (urnTrajectory ρ hρ ν).real Goodᶜ + (urnTrajectory ρ hρ ν).real Tail :=
      measureReal_union_le _ _
    have hgood' : (urnTrajectory ρ hρ ν).real Goodᶜ ≤ g2 j := by
      have hgoodset : Goodᶜ = {x : ℕ → UrnState × ℕ |
          ¬ goodColor x (R0 j) c1 (R2 j)} := by
        ext x
        simp [Good]
      rw [hgoodset]
      exact hgood
    have htail' : (urnTrajectory ρ hρ ν).real Tail ≤
        (2 : ℝ) ^ (M j - 1) * (7 / 8 : ℝ) ^ (R j - S j) +
          8 * (m₂ + m ^ 2) / (m ^ 2 * (R j : ℝ)) +
          Real.exp (-(ρ / (6 * m)) *
            Real.log (((R2 j + 1 : ℕ) : ℝ) / ((R j + 1 : ℕ) : ℝ))) := by
      simpa [Tail] using htail
    have htail_le : (urnTrajectory ρ hρ ν).real Tail ≤ g3 j + g4 j + g5 j := by
      have h4eq : 8 * (m₂ + m ^ 2) / (m ^ 2 * (R j : ℝ)) = g4 j := hf4_eq j
      have h5eq : Real.exp (-(ρ / (6 * m)) *
            Real.log (((R2 j + 1 : ℕ) : ℝ) / ((R j + 1 : ℕ) : ℝ))) = g5 j := rfl
      refine htail'.trans ?_
      rw [h4eq, h5eq]
      exact add_le_add (add_le_add hf3j le_rfl) le_rfl
    exact h1.trans (h2.trans (add_le_add hgood' htail_le))
  have hR2_n4_ev : ∀ᶠ j : ℕ in atTop, R2 j ≤ n j / 4 := by
    have hlefloor := eventually_floor_add_le (a := aR2) (b := 1) haR2_0 (by dsimp [aR2]; linarith) 2
    filter_upwards [hlefloor] with j hj
    have hNat : Nat.floor (aR2 * (j : ℝ)) + 2 ≤ j := by
      simpa using hj
    have h4 : 4 * R2 j ≤ n j := by
      have hpow : (2 : ℕ) ^ (Nat.floor (aR2 * (j : ℝ)) + 2) ≤ 2 ^ j :=
        Nat.pow_le_pow_right (by norm_num) hNat
      calc 4 * R2 j = (2 : ℕ) ^ (Nat.floor (aR2 * (j : ℝ)) + 2) := by
            dsimp [R2, dyadicPow]
            rw [pow_add]
            norm_num
            ring
        _ ≤ (2 : ℕ) ^ j := hpow
        _ = n j := rfl
    dsimp [n]
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
    simpa [mul_comm] using h4
  have hR0R2_ev : ∀ᶠ j : ℕ in atTop, R0 j ≤ R2 j := by
    filter_upwards [hR0S_ev, hRlt_ev] with j h1 h2
    exact le_trans h1 (le_trans (Nat.div_le_self (R j) 2) (le_of_lt h2))
  have hR0le_real : ∀ j : ℕ, (R0 j : ℝ) ≤ c0 * (j : ℝ) + 1 := by
    intro j
    have hfloor : (Nat.floor (c0 * (j : ℝ)) : ℝ) ≤ c0 * (j : ℝ) :=
      Nat.floor_le (mul_nonneg hc0pos.le (Nat.cast_nonneg j))
    dsimp [R0]
    push_cast
    linarith
  let Bmass : ℝ := max (2 * m / (1 - η)) (max 1 (m * qtail))
  have hBmass_ge_A : 2 * m / (1 - η) ≤ Bmass := le_max_left _ _
  have hBmass_ge_one : 1 ≤ Bmass :=
    le_trans (le_max_left 1 (m * qtail)) (le_max_right _ _)
  have hBmass_pos : 0 < Bmass := lt_of_lt_of_le zero_lt_one hBmass_ge_one
  have hBmass_nonneg : 0 ≤ Bmass := hBmass_pos.le
  have hCmass_bound : ∀ j : ℕ, Cmass j ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
    intro j
    have hExp_ge_one : 1 ≤ Real.exp (kexp * (j : ℝ)) := by
      have h0 : 0 ≤ kexp * (j : ℝ) := mul_nonneg hkexp_nonneg (Nat.cast_nonneg j)
      simpa [Real.exp_zero] using Real.exp_le_exp.mpr h0
    have hqpow_le : qtail ^ (R0 j) ≤ qtail * Real.exp (kexp * (j : ℝ)) := by
      calc qtail ^ (R0 j) = Real.exp (Real.log qtail * (R0 j : ℝ)) :=
            real_pow_eq_exp_log_mul hqtail_pos (R0 j)
        _ ≤ Real.exp (Real.log qtail * (c0 * (j : ℝ) + 1)) := by
            refine Real.exp_le_exp.mpr ?_
            exact mul_le_mul_of_nonneg_left (hR0le_real j) hLqtailpos.le
        _ ≤ Real.exp (Real.log qtail + kexp * (j : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hrew : Real.log qtail * (c0 * (j : ℝ) + 1) =
                (Real.log qtail * c0) * (j : ℝ) + Real.log qtail := by ring
            have hmul := mul_le_mul_of_nonneg_right hLc0_le_k (Nat.cast_nonneg j)
            linarith only [hrew, hmul]
        _ = qtail * Real.exp (kexp * (j : ℝ)) := by
            rw [Real.exp_add, Real.exp_log hqtail_pos]
    have hmulq : m * qtail ^ (R0 j) ≤ m * (qtail * Real.exp (kexp * (j : ℝ))) :=
      mul_le_mul_of_nonneg_left hqpow_le hm.le
    have hmulq' : m * (qtail * Real.exp (kexp * (j : ℝ))) =
        (m * qtail) * Real.exp (kexp * (j : ℝ)) := by ring
    have hmaxq : m * qtail ≤ Bmass := by
      have hinner : m * qtail ≤ max 1 (m * qtail) := le_max_right _ _
      have hmiddle : max 1 (m * qtail) ≤ Bmass := by
        dsimp [Bmass]
        exact le_max_right _ _
      exact le_trans hinner hmiddle
    have hqm_le : m * qtail ^ (R0 j) ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
      rw [hmulq'] at hmulq
      exact hmulq.trans (mul_le_mul_of_nonneg_right hmaxq (Real.exp_pos _).le)
    have h1_le : 1 ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ Bmass * Real.exp (kexp * (j : ℝ)) :=
            mul_le_mul hBmass_ge_one hExp_ge_one zero_le_one hBmass_nonneg
    have hA_le : 2 * m / (1 - η) ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
      calc 2 * m / (1 - η) ≤ Bmass := hBmass_ge_A
        _ = Bmass * 1 := (mul_one Bmass).symm
        _ ≤ Bmass * Real.exp (kexp * (j : ℝ)) :=
            mul_le_mul_of_nonneg_left hExp_ge_one hBmass_nonneg
    have hinner_le : max 1 (m * qtail ^ (R0 j)) ≤
        Bmass * Real.exp (kexp * (j : ℝ)) := max_le h1_le hqm_le
    dsimp [Cmass]
    exact max_le hA_le hinner_le
  let rc : ℝ := Real.log 2 * (3 * δ / 2)
  have hDR_le : ∀ j : ℕ,
      (D j : ℝ) * (R2 j : ℝ) / (n j : ℝ) ≤ Real.exp (-rc * (j : ℝ)) := by
    intro j
    let eD : ℕ := Nat.floor (aD * (j : ℝ))
    let eR : ℕ := Nat.floor (aR2 * (j : ℝ))
    have hDcast : (D j : ℝ) = Real.exp (Real.log 2 * (eD : ℝ)) := by
      have hnat : (D j : ℝ) = (2 : ℝ) ^ eD := by
        simpa [D, eD] using dyadicPow_cast aD j
      rw [hnat]
      exact real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2) eD
    have hRcast : (R2 j : ℝ) = Real.exp (Real.log 2 * (eR : ℝ)) := by
      have hnat : (R2 j : ℝ) = (2 : ℝ) ^ eR := by
        simpa [R2, eR] using dyadicPow_cast aR2 j
      rw [hnat]
      exact real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2) eR
    have hncast : (n j : ℝ) = Real.exp (Real.log 2 * (j : ℝ)) := by
      have hnat : (n j : ℝ) = (2 : ℝ) ^ j := by simp [n]
      rw [hnat]
      exact real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2) j
    have heD_le : (eD : ℝ) ≤ aD * (j : ℝ) :=
      Nat.floor_le (mul_nonneg haD0 (Nat.cast_nonneg j))
    have heR_le : (eR : ℝ) ≤ aR2 * (j : ℝ) :=
      Nat.floor_le (mul_nonneg haR2_0 (Nat.cast_nonneg j))
    calc (D j : ℝ) * (R2 j : ℝ) / (n j : ℝ)
        = (Real.exp (Real.log 2 * (eD : ℝ)) *
              Real.exp (Real.log 2 * (eR : ℝ))) /
            Real.exp (Real.log 2 * (j : ℝ)) := by
            rw [hDcast, hRcast, hncast]
      _ = Real.exp (Real.log 2 * ((eD : ℝ) + (eR : ℝ)) -
            Real.log 2 * (j : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_sub]
            congr 1
            ring
      _ ≤ Real.exp (-rc * (j : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hsum : (eD : ℝ) + (eR : ℝ) ≤ (aD + aR2) * (j : ℝ) := by
              nlinarith
            have hmul := mul_le_mul_of_nonneg_left hsum hlog2pos.le
            have hrc : rc = Real.log 2 * (1 - aD - aR2) := by
              dsimp [rc, aD, aR2]
              ring
            have hjmul : Real.log 2 * (aD + aR2) * (j : ℝ) -
                Real.log 2 * (j : ℝ) = Real.log 2 * (aD + aR2 - 1) * (j : ℝ) := by
              ring
            have hnn_j : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
            rw [hrc]
            nlinarith [hmul, hjmul, hnn_j]
  let constRate : ℝ := 4 * C * (1 + 1 / c1) * Bmass
  have hfirst_ev : ∀ j : ℕ,
      (4 * C * (1 + 1 / c1) * (D j : ℝ) / (n j : ℝ)) *
        (Cmass j * (R2 j : ℝ)) ≤
      constRate * Real.exp (-(rc - kexp) * (j : ℝ)) := by
    intro j
    have hCb := hCmass_bound j
    have hDr := hDR_le j
    have hw_nn : 0 ≤ 4 * C * (1 + 1 / c1) := by
      have hc1inv : 0 ≤ 1 / c1 := by positivity
      positivity
    have hCj_nn := hCmass_nonneg j
    have hprod_le : ((D j : ℝ) * (R2 j : ℝ) / (n j : ℝ)) * Cmass j ≤
        Real.exp (-rc * (j : ℝ)) * (Bmass * Real.exp (kexp * (j : ℝ))) :=
      mul_le_mul hDr hCb hCj_nn (Real.exp_pos _).le
    have h_exp_prod : Real.exp (-rc * (j : ℝ)) * Real.exp (kexp * (j : ℝ)) =
        Real.exp (-(rc - kexp) * (j : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (4 * C * (1 + 1 / c1) * (D j : ℝ) / (n j : ℝ)) *
          (Cmass j * (R2 j : ℝ))
        = (4 * C * (1 + 1 / c1)) *
            (((D j : ℝ) * (R2 j : ℝ) / (n j : ℝ)) * Cmass j) := by
            have hnne : (n j : ℝ) ≠ 0 := by positivity
            field_simp [hnne]
      _ ≤ (4 * C * (1 + 1 / c1)) *
            (Real.exp (-rc * (j : ℝ)) * (Bmass * Real.exp (kexp * (j : ℝ)))) :=
          mul_le_mul_of_nonneg_left hprod_le hw_nn
      _ = (4 * C * (1 + 1 / c1)) *
            (Bmass * (Real.exp (-rc * (j : ℝ)) * Real.exp (kexp * (j : ℝ)))) := by
            ring
      _ = constRate * Real.exp (-(rc - kexp) * (j : ℝ)) := by
          rw [h_exp_prod]
          dsimp [constRate]
          ring
  have hrc_kexp_eq : rc - kexp = Real.log 2 * (23 * δ / 16) := by
    dsimp [rc, kexp, gap, aD, aR2]
    ring
  have hratepos : 0 < rc - kexp := by
    rw [hrc_kexp_eq]
    exact mul_pos hlog2pos (by positivity)
  have hfirst_summ : Summable fun j : ℕ =>
      constRate * Real.exp (-(rc - kexp) * (j : ℝ)) :=
    (summable_exp_neg_mul hratepos).mul_left constRate
  have hg234 : Summable fun j : ℕ => g2 j + g3 j + g4 j + g5 j := by
    have h23 := hg2_summ.add hg3_summ
    have h234 := h23.add hg4_summ
    exact h234.add hg5_summ
  have hmajor_summ : Summable fun j : ℕ =>
      constRate * Real.exp (-(rc - kexp) * (j : ℝ)) +
        (g2 j + g3 j + g4 j + g5 j) :=
    hfirst_summ.add hg234
  have hF1b_bound_ev : ∀ᶠ j : ℕ in atTop,
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          n j < rootStopIndex U (M j) +
            2 * ∑ d ∈ Finset.range (D j),
              (simBP U (rootStopIndex U (M j)) d).sum} ≤
      constRate * Real.exp (-(rc - kexp) * (j : ℝ)) +
        (g2 j + g3 j + g4 j + g5 j) := by
    filter_upwards [hR0R2_ev, hR2_n4_ev, hQc_bound_ev] with j hR0R2j hR2n4j hQcj
    have hfixed := measureReal_F1b_le (ρ := ρ) hρ ν hν_summ hρν
      htge1 hCge1 hrow hmean hmean_top hm
      (M := M j) (R2 := R2 j) (R0 := R0 j) (D := D j) (n := n j)
      (c1 := c1) (Cmass := Cmass j)
      hR0R2j (hR0_1 j) hc1pos (by simpa [η] using hηlt1)
      (hCmass_nonneg j) (by simpa [η] using hCmass_big j)
      (by simpa [qtail] using hCmass_base j)
      (Nat.succ_le_of_lt (dyadicPow_pos aD j)) (dyadicPow_pos aR2 j) hR2n4j
    have hfirstj := hfirst_ev j
    have hbound := hfixed.trans (add_le_add hfirstj hQcj)
    simpa [M, R2, R0, D, n, S, R, add_assoc] using hbound
  have hsumm := summable_of_eventually_le
    (fun j => measureReal_nonneg) hmajor_summ hF1b_bound_ev
  simpa [M, D, n, aM, aD] using hsumm



set_option maxHeartbeats 3000000 in
private theorem dyadic_height_lower_tail_summable
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t c1 δ : ℝ} (hαt : ρ / (1 + m) < t) (ht1m : t < 1 + m)
    (htsq : t ^ 2 < ρ) (htge1 : 1 ≤ t)
    (hc1pos : 0 < c1) (htc1 : t - 1 < c1) (hc1m : c1 < m)
    (hδ : 0 < δ) (hδlt : δ < 1 / 8) :
    Summable fun j : ℕ =>
      (tbrwTrajectory ρ ν).real
        {x : ℕ → TBRWState |
          treeHeight (x (2 ^ j)) < dyadicPow (1 / 2 - 4 * δ) j} := by
  classical
  let μU := urnArrayMeasure ρ hρ ν
  let M : ℕ → ℕ := fun j => dyadicPow (1 / 2 - 2 * δ) j
  let D : ℕ → ℕ := fun j => dyadicPow (1 / 2 - δ / 2) j
  let H : ℕ → ℕ := fun j => dyadicPow (1 / 2 - 4 * δ) j
  let n : ℕ → ℕ := fun j => 2 ^ j
  let F1a : ℕ → Set (List ℕ → ℕ → UrnState × ℕ) := fun j =>
    {U | simBP U (rootStopIndex U (M j)) (D j) ≠ []}
  let F1b : ℕ → Set (List ℕ → ℕ → UrnState × ℕ) := fun j =>
    {U | n j < rootStopIndex U (M j) +
      2 * ∑ d ∈ Finset.range (D j),
        (simBP U (rootStopIndex U (M j)) d).sum}
  let F2 : ℕ → Set (List ℕ → ℕ → UrnState × ℕ) := fun j =>
    {U | rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (n j) ∧
      treeHeight (simTBRW U (n j)) < H j}
  let Bad : Set (List ℕ → ℕ → UrnState × ℕ) := {U | ¬ ValidUrnArray U}
  have hBad_real : μU.real Bad = 0 := by
    have hae := ae_validUrnArray hρ hν_summ hρν
    rw [ae_iff] at hae
    rw [measureReal_def, show μU Bad = 0 by simpa [μU, Bad] using hae]
    simp
  have hsub : ∀ j : ℕ,
      {U : List ℕ → ℕ → UrnState × ℕ |
          treeHeight (simTBRW U (n j)) < H j} ⊆
        (F1a j ∪ F1b j ∪ F2 j) ∪ Bad := by
    intro j U hU
    by_cases hvalid : ValidUrnArray U
    · by_cases hF2 : U ∈ F2 j
      · exact Or.inl (Or.inr hF2)
      · have hgt : rootLoopCount (simTBRW U) (n j) < rootStopIndex U (M j) := by
          by_contra hnot
          have hle : rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (n j) :=
            Nat.le_of_not_gt hnot
          exact hF2 ⟨hle, hU⟩
        let k := rootStopIndex U (M j)
        by_cases hF1a : U ∈ F1a j
        · exact Or.inl (Or.inl (Or.inl hF1a))
        · have hnil : simBP U k (D j) = [] := by
            by_contra hne
            exact hF1a hne
          by_cases hF1b : U ∈ F1b j
          · exact Or.inl (Or.inl (Or.inr hF1b))
          · exfalso
            have hle_sum : k + 2 * ∑ d ∈ Finset.range (D j), (simBP U k d).sum ≤ n j :=
              Nat.le_of_not_gt hF1b
            have htime := simTBRW_rootLoopTime_le_of_simBP_eq_nil hvalid k (D j) hnil
            obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htime.1
            have ht_untop : (rootLoopTime (simTBRW U) k).untopD 0 = t := by
              rw [← ht]; rfl
            have ht_le_sum : t ≤ k + 2 * ∑ d ∈ Finset.range (D j), (simBP U k d).sum := by
              rw [← ht_untop]
              exact htime.2
            have ht_le_n : t ≤ n j := le_trans ht_le_sum hle_sum
            have hτle : rootLoopTime (simTBRW U) k ≤ (n j : WithTop ℕ) := by
              rw [← ht]
              exact WithTop.coe_le_coe.mpr ht_le_n
            have hge : k ≤ rootLoopCount (simTBRW U) (n j) :=
              rootLoopCount_ge_of_rootLoopTime_le hτle
            exact absurd hgt (not_lt.mpr hge)
    · exact Or.inr hvalid
  have hEvent_meas : ∀ j : ℕ,
      MeasurableSet {x : ℕ → TBRWState |
        treeHeight (x (2 ^ j)) < dyadicPow (1 / 2 - 4 * δ) j} := by
    intro j
    have hheight : Measurable fun x : ℕ → TBRWState => treeHeight (x (2 ^ j)) :=
      (measurable_from_top (f := fun s : TBRWState => treeHeight s)).comp
        (measurable_pi_apply (2 ^ j))
    exact measurableSet_lt hheight measurable_const
  have hmap : ∀ j : ℕ,
      (tbrwTrajectory ρ ν).real {x : ℕ → TBRWState |
          treeHeight (x (2 ^ j)) < dyadicPow (1 / 2 - 4 * δ) j} =
        μU.real {U : List ℕ → ℕ → UrnState × ℕ |
          treeHeight (simTBRW U (n j)) < H j} := by
    intro j
    rw [measureReal_def, measureReal_def]
    congr 1
    rw [← simTBRW_law ρ hρ ν]
    have hpre : simTBRW ⁻¹' {x : ℕ → TBRWState |
        treeHeight (x (2 ^ j)) < dyadicPow (1 / 2 - 4 * δ) j} =
        {U : List ℕ → ℕ → UrnState × ℕ |
          treeHeight (simTBRW U (n j)) < H j} := by
      ext U
      simp [n, H]
    rw [Measure.map_apply measurable_simTBRW (by simpa [H] using hEvent_meas j)]
    rw [hpre]
  have hpoint_le : ∀ j : ℕ,
      (tbrwTrajectory ρ ν).real {x : ℕ → TBRWState |
          treeHeight (x (2 ^ j)) < dyadicPow (1 / 2 - 4 * δ) j} ≤
        μU.real (F1a j) + μU.real (F1b j) + μU.real (F2 j) := by
    intro j
    rw [hmap j]
    have h1 : μU.real {U : List ℕ → ℕ → UrnState × ℕ |
          treeHeight (simTBRW U (n j)) < H j} ≤
        μU.real ((F1a j ∪ F1b j ∪ F2 j) ∪ Bad) := measureReal_mono (hsub j)
    have h2 : μU.real ((F1a j ∪ F1b j ∪ F2 j) ∪ Bad) ≤
        μU.real (F1a j ∪ F1b j ∪ F2 j) + μU.real Bad := measureReal_union_le _ _
    have h3 : μU.real (F1a j ∪ F1b j ∪ F2 j) ≤
        μU.real (F1a j ∪ F1b j) + μU.real (F2 j) := measureReal_union_le _ _
    have h4 : μU.real (F1a j ∪ F1b j) ≤ μU.real (F1a j) + μU.real (F1b j) :=
      measureReal_union_le _ _
    have h2' : μU.real ((F1a j ∪ F1b j ∪ F2 j) ∪ Bad) ≤
        μU.real (F1a j ∪ F1b j ∪ F2 j) := by
      have htmp := h2
      rw [hBad_real, add_zero] at htmp
      exact htmp
    calc μU.real {U : List ℕ → ℕ → UrnState × ℕ |
          treeHeight (simTBRW U (n j)) < H j}
        ≤ μU.real ((F1a j ∪ F1b j ∪ F2 j) ∪ Bad) := h1
      _ ≤ μU.real (F1a j ∪ F1b j ∪ F2 j) := h2'
      _ ≤ μU.real (F1a j ∪ F1b j) + μU.real (F2 j) := h3
      _ ≤ (μU.real (F1a j) + μU.real (F1b j)) + μU.real (F2 j) :=
          add_le_add h4 le_rfl
  have hsum1 : Summable fun j : ℕ => μU.real (F1a j) :=
    dyadic_F1a_summable ρ hρ ν hν0 hmean hsecond hmean_top hsecond_top
      hm hcrit hν_summ hρν hαt ht1m htsq htge1 hc1pos htc1 hc1m
      hδ (by linarith)
  have hsum2 : Summable fun j : ℕ => μU.real (F1b j) :=
    dyadic_F1b_summable ρ hρ ν hν0 hmean hsecond hmean_top hsecond_top
      hm hcrit hν_summ hρν hαt ht1m htsq htge1 hc1pos htc1 hc1m
      hδ (by linarith)
  have hsum3 : Summable fun j : ℕ => μU.real (F2 j) :=
    dyadic_F2_summable ρ hρ ν hν0 hmean hsecond hmean_top hsecond_top
      hm hcrit hν_summ hρν hδ hδlt
  have hsum_all : Summable fun j : ℕ =>
      μU.real (F1a j) + μU.real (F1b j) + μU.real (F2 j) :=
    (hsum1.add hsum2).add hsum3
  exact summable_of_eventually_le
    (fun j => measureReal_nonneg) hsum_all (Eventually.of_forall hpoint_le)


private lemma eventually_heightLogRatio_ge_of_dyadic
    {h : ℕ → ℕ} (hmono : Monotone h)
    {a η : ℝ} (_ha : 0 < a) (hη : 0 < η)
    (hdyad : ∀ᶠ j : ℕ in atTop, dyadicPow a j ≤ h (2 ^ j)) :
    ∀ᶠ n : ℕ in atTop,
      a - η ≤ Real.log (max 1 (h n : ℝ)) / Real.log (n : ℝ) := by
  rcases eventually_atTop.mp hdyad with ⟨J0, hJ0⟩
  obtain ⟨J, hJge⟩ := exists_nat_ge (max ((a + 1) / η) (J0 : ℝ))
  let K : ℕ := max J 1
  have hKpos : 1 ≤ K := le_max_right _ _
  have hKgeJ : J ≤ K := le_max_left _ _
  have hKge_aη : (a + 1) / η ≤ (K : ℝ) := by
    have hmax : (a + 1) / η ≤ max ((a + 1) / η) (J0 : ℝ) := le_max_left _ _
    have hle : (a + 1) / η ≤ (J : ℝ) := le_trans hmax hJge
    have hJK : (J : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKgeJ
    exact le_trans hle hJK
  have hKgeJ0 : J0 ≤ K := by
    have hmax : (J0 : ℝ) ≤ max ((a + 1) / η) (J0 : ℝ) := le_max_right _ _
    have hle : (J0 : ℝ) ≤ (J : ℝ) := le_trans hmax hJge
    have hJ0J : J0 ≤ J := by exact_mod_cast hle
    exact le_trans hJ0J hKgeJ
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2nn : 0 ≤ Real.log 2 := hlog2pos.le
  filter_upwards [eventually_ge_atTop (2 ^ (K + 1))] with n hn
  have hn_ge_two : 2 ≤ n := by
    have hpow_ge : 2 ≤ 2 ^ (K + 1) := by
      have hpos : 0 < K + 1 := by omega
      have h2 : (2 : ℕ) ^ 1 ≤ 2 ^ (K + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using h2
    omega
  have hnpos : n ≠ 0 := by omega
  have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hnpos
  let j : ℕ := Nat.log2 n
  have hpow_le : 2 ^ j ≤ n := Nat.log2_self_le hnpos
  have hbound_pow : n < 2 ^ (j + 1) := ((Nat.log2_eq_iff hnpos).mp rfl).2
  have hj_ge_K : K ≤ j := (Nat.le_log2 hnpos).mpr (by
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)) hn)
  have hj_ge_J0 : J0 ≤ j := le_trans hKgeJ0 hj_ge_K
  have hj_ge_aη : (a + 1) / η ≤ (j : ℝ) := by
    have hKj : (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge_K
    exact le_trans hKge_aη hKj
  have hηj : a + 1 ≤ η * (j : ℝ) := by
    have hmul := (div_le_iff₀ hη).mp hj_ge_aη
    nlinarith
  have hineq : (a - η) * ((j : ℝ) + 1) ≤ a * (j : ℝ) - 1 := by
    nlinarith [hηj]
  have hdyadj : dyadicPow a j ≤ h (2 ^ j) := hJ0 j hj_ge_J0
  have hhn : h (2 ^ j) ≤ h n := hmono hpow_le
  have hdyad_le_hn : dyadicPow a j ≤ h n := le_trans hdyadj hhn
  have hdyad_pos_cast : (0 : ℝ) < (dyadicPow a j : ℝ) := by
    exact_mod_cast dyadicPow_pos a j
  have hcast_hn : (dyadicPow a j : ℝ) ≤ (h n : ℝ) := by exact_mod_cast hdyad_le_hn
  have hdyad_le_max : (dyadicPow a j : ℝ) ≤ max 1 (h n : ℝ) :=
    le_trans hcast_hn (le_max_right _ _)
  have hlog_dyad_le_max :
      Real.log (dyadicPow a j : ℝ) ≤ Real.log (max 1 (h n : ℝ)) :=
    Real.log_le_log hdyad_pos_cast hdyad_le_max
  have hlog_dyad_ge :
      (a * (j : ℝ) - 1) * Real.log 2 ≤ Real.log (dyadicPow a j : ℝ) := by
    have hfloor : a * (j : ℝ) - 1 ≤ (Nat.floor (a * (j : ℝ)) : ℝ) :=
      le_of_lt (Nat.sub_one_lt_floor _)
    rw [dyadicPow_cast a j, Real.log_pow]
    have hmul := mul_le_mul_of_nonneg_left hfloor hlog2nn
    simpa [mul_comm] using hmul
  have hlog_n_pos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact h1
  have hpow_ltR : (n : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    have hnat : n ≤ 2 ^ (j + 1) := le_of_lt hbound_pow
    have hcast : (n : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa using hcast
  have hlog_n_le : Real.log (n : ℝ) ≤ ((j : ℝ) + 1) * Real.log 2 := by
    have hlog_le := Real.log_le_log hnposR hpow_ltR
    rw [Real.log_pow] at hlog_le
    simpa [Nat.cast_add, Nat.cast_one] using hlog_le
  have hlog_max_nn : 0 ≤ Real.log (max 1 (h n : ℝ)) :=
    Real.log_nonneg (le_max_left 1 _)
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := hlog_n_pos.le
  have hstep_log :
      (a - η) * (((j : ℝ) + 1) * Real.log 2) ≤
        (a * (j : ℝ) - 1) * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_right hineq hlog2nn
    nlinarith [hmul]
  by_cases hnonneg : 0 ≤ a - η
  · rw [le_div_iff₀ hlog_n_pos]
    calc (a - η) * Real.log (n : ℝ)
        ≤ (a - η) * (((j : ℝ) + 1) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_n_le hnonneg
      _ ≤ (a * (j : ℝ) - 1) * Real.log 2 := hstep_log
      _ ≤ Real.log (dyadicPow a j : ℝ) := hlog_dyad_ge
      _ ≤ Real.log (max 1 (h n : ℝ)) := hlog_dyad_le_max
  · have hratio_nn : 0 ≤ Real.log (max 1 (h n : ℝ)) / Real.log (n : ℝ) :=
      div_nonneg hlog_max_nn hlog_n_nn
    linarith

set_option maxHeartbeats 3000000 in
private theorem tbrwTrajectory_ae_heightLogRatio_lower
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν),
      ∀ᶠ n : ℕ in atTop,
        1 / 2 - ε ≤ heightLogRatio (x n) n := by
  classical
  obtain ⟨t, c1, hαt, ht1m, htsq, htge1, hc1pos, htc1, hc1m⟩ :=
    exists_critical_height_parameters hm hcrit
  let δ : ℝ := min (ε / 8) (1 / 16)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by positivity) (by norm_num)
  have hδlt : δ < 1 / 8 := by
    have hle : δ ≤ 1 / 16 := min_le_right _ _
    linarith
  have h4δ_le : 4 * δ ≤ ε / 2 := by
    have hle : δ ≤ ε / 8 := min_le_left _ _
    linarith
  have htail_summ := dyadic_height_lower_tail_summable ρ hρ ν hν0 hmean hsecond
    hmean_top hsecond_top hm hcrit hν_summ hρν hαt ht1m htsq htge1
    hc1pos htc1 hc1m hδpos hδlt
  let μ := tbrwTrajectory ρ ν
  let S : ℕ → Set (ℕ → TBRWState) := fun j =>
    {x | treeHeight (x (2 ^ j)) < dyadicPow (1 / 2 - 4 * δ) j}
  have hENN_sum : (∑' j : ℕ, μ (S j)) ≠ ⊤ := by
    have hcongr : (fun j : ℕ => μ (S j)) =
        fun j => ENNReal.ofReal (μ.real (S j)) := by
      funext j
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hcongr]
    have hof : (∑' j : ℕ, ENNReal.ofReal (μ.real (S j))) =
        ENNReal.ofReal (∑' j : ℕ, μ.real (S j)) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun j => measureReal_nonneg) htail_summ).symm
    rw [hof]
    exact ENNReal.ofReal_ne_top
  have hae_not : ∀ᵐ x ∂μ, ∀ᶠ j : ℕ in atTop, x ∉ S j :=
    ae_eventually_notMem hENN_sum
  have hdyad : ∀ᵐ x ∂μ, ∀ᶠ j : ℕ in atTop,
      dyadicPow (1 / 2 - 4 * δ) j ≤ treeHeight (x (2 ^ j)) := by
    filter_upwards [hae_not] with x hx
    filter_upwards [hx] with j hj
    exact Nat.le_of_not_lt hj
  have hmono_ae := tbrwTrajectory_ae_treeHeight_mono ρ ν
  filter_upwards [hdyad, hmono_ae] with x hdyadx hmonox
  have ha_pos : 0 < 1 / 2 - 4 * δ := by
    have hδle : δ ≤ 1 / 16 := min_le_right _ _
    linarith
  have hηpos : 0 < ε / 2 := by linarith
  have hbound := eventually_heightLogRatio_ge_of_dyadic hmonox ha_pos hηpos hdyadx
  have hval : (1 / 2 - 4 * δ) - ε / 2 ≥ 1 / 2 - ε := by
    linarith
  filter_upwards [hbound] with n hn
  exact le_trans hval hn


/-- **Question 1.5, tree height (exponent form), almost-sure version.** The
almost-sure exponent of the critical tree height is `1/2`. -/
theorem question_1_5_tree_height_proved : Question_1_5_tree_height := by
  intro ν hν0 hmean_top hsecond_top ρ hρ hcrit
  classical
  let m : ℝ := (leafMean ν).toReal
  let m₂ : ℝ := (leafSecondMoment ν).toReal
  have hmean : (leafMean ν).toReal = m := rfl
  have hsecond : (leafSecondMoment ν).toReal = m₂ := rfl
  have hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal :=
    (summable_pmf_mul_natCast ν hmean_top).congr fun j => mul_comm _ _
  have htsum_eq : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) = m := by
    simpa [mul_comm] using tsum_pmf_mul_natCast_eq ν hmean
  have hm_pos : 0 < m := by
    obtain ⟨j0, hj0ne, hνj0⟩ := exists_pos_apply_of_ne_one hν0
    have hνj0R : 0 < (ν j0).toReal :=
      ENNReal.toReal_pos hνj0.ne' (PMF.apply_ne_top _ _)
    have hj0R : 0 < (j0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0ne
    have hterm : 0 < (ν j0).toReal * (j0 : ℝ) := mul_pos hνj0R hj0R
    have hsum_pos : 0 < (∑' j : ℕ, (ν j).toReal * (j : ℝ)) :=
      (summable_pmf_mul_natCast ν hmean_top).tsum_pos
        (fun j => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg j)) j0 hterm
    have hsum_eq : (∑' j : ℕ, (ν j).toReal * (j : ℝ)) = m := by
      simpa [m] using tsum_pmf_mul_natCast_eq ν hmean
    linarith
  have hcritm : ρ = 1 + 2 * m := hcrit
  have hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ := by
    rw [htsum_eq, hcritm]
    linarith
  let μ := tbrwTrajectory ρ ν
  have hupper : ∀ r : ℕ, ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      heightLogRatio (x n) n ≤ 1 / 2 + 1 / ((r : ℝ) + 1) := by
    intro r
    have hε : 0 < (1 : ℝ) / ((r : ℝ) + 1) := by positivity
    simpa [one_div] using
      tbrwTrajectory_ae_heightLogRatio_upper ρ hρ ν hν0 hmean_top hsecond_top hcrit hε
  have hlower : ∀ r : ℕ, ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      1 / 2 - 1 / ((r : ℝ) + 1) ≤ heightLogRatio (x n) n := by
    intro r
    have hε : 0 < (1 : ℝ) / ((r : ℝ) + 1) := by positivity
    simpa [one_div] using
      tbrwTrajectory_ae_heightLogRatio_lower ρ hρ ν hν0 hmean hsecond
        hmean_top hsecond_top hm_pos hcritm hν_summ hρν hε
  have hall : ∀ᵐ x ∂μ, ∀ r : ℕ,
      (∀ᶠ n : ℕ in atTop, heightLogRatio (x n) n ≤ 1 / 2 + 1 / ((r : ℝ) + 1)) ∧
      (∀ᶠ n : ℕ in atTop, 1 / 2 - 1 / ((r : ℝ) + 1) ≤ heightLogRatio (x n) n) := by
    rw [ae_all_iff]
    intro r
    exact (hupper r).and (hlower r)
  have hexists_inv_lt : ∀ {ε : ℝ}, 0 < ε → ∃ r : ℕ,
      (1 : ℝ) / ((r : ℝ) + 1) < ε := by
    intro ε hε
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
    refine ⟨r, ?_⟩
    have hlt : (1 : ℝ) < (r : ℝ) * ε := by
      have hmul := mul_lt_mul_of_pos_right hr hε
      have hcancel : (1 / ε) * ε = 1 := by field_simp [hε.ne']
      rwa [hcancel] at hmul
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) + 1)]
    nlinarith
  filter_upwards [hall] with x hx
  rw [tendsto_order]
  constructor
  · intro b hb
    have hε : 0 < 1 / 2 - b := by linarith
    obtain ⟨r, hr⟩ := hexists_inv_lt hε
    filter_upwards [(hx r).2] with n hn
    have hb_lt : b < 1 / 2 - 1 / ((r : ℝ) + 1) := by linarith
    linarith
  · intro b hb
    have hε : 0 < b - 1 / 2 := by linarith
    obtain ⟨r, hr⟩ := hexists_inv_lt hε
    filter_upwards [(hx r).1] with n hn
    have hlt : 1 / 2 + 1 / ((r : ℝ) + 1) < b := by linarith
    linarith


private lemma depthLogRatio_le_heightLogRatio (s : TBRWState) {n : ℕ} (hn : 1 < n) :
    depthLogRatio s n ≤ heightLogRatio s n := by
  unfold depthLogRatio heightLogRatio
  have hlogpos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact this
  have hwd : walkerDepth s ≤ treeHeight s := walkerDepth_le_treeHeight s
  have hmax_le : max 1 (walkerDepth s : ℝ) ≤ max 1 (treeHeight s : ℝ) := by
    have hcast : (walkerDepth s : ℝ) ≤ (treeHeight s : ℝ) := by exact_mod_cast hwd
    exact max_le (le_max_left _ _) (le_trans hcast (le_max_right _ _))
  have hmax_pos : 0 < max 1 (walkerDepth s : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog_le : Real.log (max 1 (walkerDepth s : ℝ)) ≤
      Real.log (max 1 (treeHeight s : ℝ)) :=
    Real.log_le_log hmax_pos hmax_le
  exact div_le_div_of_nonneg_right hlog_le hlogpos.le

/-- **Upper half of Question 1.5 for the walker depth (in probability).** At
criticality, the probability that `depthLogRatio (x n) n ≥ 1/2 + ε` tends to zero. -/
theorem tbrwTrajectory_tendsto_measureReal_depthLogRatio_upper
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hcrit : ρ = 1 + 2 * (leafMean ν).toReal)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (tbrwTrajectory ρ ν
        {x : ℕ → TBRWState | 1 / 2 + ε ≤ depthLogRatio (x n) n}).toReal)
      atTop (𝓝 0) := by
  classical
  let μ := tbrwTrajectory ρ ν
  let S : ℕ → Set (ℕ → TBRWState) := fun n =>
    {x | 1 / 2 + ε ≤ depthLogRatio (x n) n}
  have hheight := tbrwTrajectory_ae_heightLogRatio_upper ρ hρ ν hν0
    hmean_top hsecond_top hcrit (half_pos hε)
  have h_ae_not : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, x ∉ S n := by
    filter_upwards [hheight] with x hx
    filter_upwards [hx, eventually_ge_atTop (2 : ℕ)] with n hn hn2
    intro hmem
    have hle : depthLogRatio (x n) n ≤ heightLogRatio (x n) n :=
      depthLogRatio_le_heightLogRatio (x n) (by omega)
    have hε2 : 1 / 2 + ε / 2 < 1 / 2 + ε := by linarith
    have : 1 / 2 + ε ≤ 1 / 2 + ε / 2 := le_trans hmem (le_trans hle hn)
    linarith
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := by
    intro n
    have hd : Measurable fun x : ℕ → TBRWState => depthLogRatio (x n) n :=
      (measurable_from_top (f := fun s : TBRWState => depthLogRatio s n)).comp
        (measurable_pi_apply n)
    exact measurableSet_le measurable_const hd
  have hENN_tendsto : Tendsto (fun n : ℕ => μ (S n)) atTop (𝓝 (μ ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
      (L := atTop) (μ := μ) (A := (∅ : Set (ℕ → TBRWState)))
      (As := S) MeasurableSet.empty hS_meas ?_
    filter_upwards [h_ae_not] with x hx
    filter_upwards [hx] with n hn
    constructor
    · intro hmem
      exact (hn hmem).elim
    · intro hmem
      exact hmem.elim
  have hENN_zero : Tendsto (fun n : ℕ => μ (S n)) atTop (𝓝 0) := by
    simpa using hENN_tendsto
  have hfin : ∀ n : ℕ, μ (S n) ≠ ⊤ := fun n => measure_ne_top μ (S n)
  have hreal_iff := (ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top).mpr hENN_zero
  simpa [measureReal_def, μ, S] using hreal_iff


private lemma measurable_simBP_range_sum (k D : ℕ) :
    Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      ∑ d ∈ Finset.range D, (simBP U k d).sum := by
  have hG : Measurable fun Z : ℕ → List ℕ =>
      ∑ d ∈ Finset.range D, (Z d).sum := by
    have hEq : (fun Z : ℕ → List ℕ => ∑ d ∈ Finset.range D, (Z d).sum) =
        fun Z => (Finset.range D).sum (fun d => (Z d).sum) := rfl
    rw [hEq]
    exact Finset.measurable_sum _ fun d _ =>
      (Measurable.of_discrete (f := fun L : List ℕ => L.sum)).comp
        (measurable_pi_apply d)
  exact hG.comp (measurable_simBP k)

private lemma measurable_simBP_rootStopIndex_range_sum (M D : ℕ) :
    Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      ∑ d ∈ Finset.range D,
        (simBP U (rootStopIndex U M) d).sum := by
  classical
  let g : (List ℕ → ℕ → UrnState × ℕ) → ℕ := fun U =>
    ∑ d ∈ Finset.range D, (simBP U (rootStopIndex U M) d).sum
  have hg : Measurable g := by
    refine measurable_to_countable' (f := g) (fun m => ?_)
    have hset : {U : List ℕ → ℕ → UrnState × ℕ | g U = m} =
        ⋃ k : ℕ, ({U | rootStopIndex U M = k} ∩
          {U | ∑ d ∈ Finset.range D, (simBP U k d).sum = m}) := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨rootStopIndex U M, rfl, h⟩
      · rintro ⟨k, hk, h⟩
        simpa [g, hk] using h
    change MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ | g U = m}
    rw [hset]
    refine MeasurableSet.iUnion fun k => ?_
    exact (measurable_rootStopIndex M (measurableSet_singleton k)).inter
      ((measurable_simBP_range_sum k D) (measurableSet_singleton m))
  exact hg

private lemma measurable_natCast_ennreal : Measurable (fun n : ℕ => (n : ℝ≥0∞)) :=
  measurable_of_countable _

set_option maxHeartbeats 1000000 in
private lemma lintegral_occupation_cond_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {t C' : ℝ} (ht : 1 ≤ t) (hCge1 : 1 ≤ C')
    (hrow : ∀ (d i : ℕ),
      (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d i k) ≤
        ENNReal.ofReal (C' * t ^ i))
    (x : ℕ → UrnState × ℕ) {M R2 R0 H : ℕ} {c1 : ℝ}
    (hR0R2 : R0 ≤ R2) (hc1 : 0 < c1)
    (hxgood : UrnGood x) (hxG : goodColor x R0 c1 R2)
    (hxLe : urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ)) :
    ∫⁻ V, (((∑ d ∈ Finset.range (H + 1),
        (simBP (joinRoot x V) (urnStopIndex x M) d).sum : ℕ)) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} => urnTrajectory ρ hρ ν)
      ≤ ENNReal.ofReal ((((H + 1 : ℕ)) : ℝ) * C' * (1 + 1 / c1) *
          colorA t x R2) := by
  classical
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  let k := urnStopIndex x M
  have hCnonneg : 0 ≤ C' := le_trans zero_le_one hCge1
  have hA_nonneg : 0 ≤ colorA t x R2 := by
    unfold colorA
    exact Finset.sum_nonneg fun c _ => pow_nonneg (by linarith) _
  have hfin : urnZeroTime x k ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hxLe
  have hk_eq : k = urnZeroCount x ((urnZeroTime x k).untopD 0) :=
    (urnZeroCount_untopD_urnZeroTime x hfin).symm
  have hτle : (urnZeroTime x k).untopD 0 ≤ R2 :=
    urnZeroTime_untopD_le_coe hfin hxLe
  have hk_le_R2 : k ≤ R2 := by
    calc k = urnZeroCount x ((urnZeroTime x k).untopD 0) := hk_eq
      _ ≤ (urnZeroTime x k).untopD 0 := urnZeroCount_le_self x _
      _ ≤ R2 := hτle
  have hsum_eq : ((offspringList x k).map fun y => t ^ y).sum =
      colorA t x ((urnZeroTime x k).untopD 0) :=
    offspringList_map_pow_eq_colorA x t k
  have hAmono : colorA t x ((urnZeroTime x k).untopD 0) ≤ colorA t x R2 :=
    colorA_mono_of_step (fun m => (hxgood.2.1 m).1) ht hτle
  have hsum_k_le : ((offspringList x k).map fun y => t ^ y).sum ≤
      colorA t x R2 := hsum_eq ▸ hAmono
  have hA_ge_colorC : (colorC x R2 : ℝ) ≤ colorA t x R2 := by
    unfold colorA
    have hcard : (Finset.Icc 1 (colorC x R2)).card = colorC x R2 := by
      unfold colorC
      rw [Nat.card_Icc]
      omega
    calc (colorC x R2 : ℝ)
        = ((Finset.Icc 1 (colorC x R2)).card : ℝ) := by rw [hcard]
      _ = ∑ c ∈ Finset.Icc 1 (colorC x R2), (1 : ℝ) := by simp
      _ ≤ ∑ c ∈ Finset.Icc 1 (colorC x R2), t ^ urnColorCount x R2 c :=
          Finset.sum_le_sum fun c _ => one_le_pow₀ ht
  have hcolorC_ge : c1 * (R2 : ℝ) ≤ (colorC x R2 : ℝ) :=
    hxG R2 hR0R2 le_rfl
  have hkc1 : c1 * (k : ℝ) ≤ colorA t x R2 := by
    have hkR : (k : ℝ) ≤ (R2 : ℝ) := by exact_mod_cast hk_le_R2
    have h1 : c1 * (k : ℝ) ≤ c1 * (R2 : ℝ) :=
      mul_le_mul_of_nonneg_left hkR hc1.le
    linarith
  have hk_le_A : (k : ℝ) ≤ (1 / c1) * colorA t x R2 := by
    have hdiv : (k : ℝ) ≤ colorA t x R2 / c1 :=
      (le_div_iff₀ hc1).mpr (by simpa [mul_comm] using hkc1)
    calc (k : ℝ) ≤ colorA t x R2 / c1 := hdiv
      _ = (1 / c1) * colorA t x R2 := by ring
  have hInt := lintegral_simBP_joinRoot_range_sum_le
    (ρ := ρ) hρ ν (t := t) (C' := C') ht hCnonneg hrow x k (H + 1) (Nat.succ_pos H)
  have hInt' : ∫⁻ V, (((∑ d ∈ Finset.range (H + 1),
        (simBP (joinRoot x V) k d).sum : ℕ)) : ℝ≥0∞) ∂μnr
      ≤ ENNReal.ofReal ((k : ℝ) + (H : ℝ) * C' *
          ((offspringList x k).map fun y => t ^ y).sum) := by
    simpa [k, Nat.add_sub_cancel] using hInt
  refine hInt'.trans (ENNReal.ofReal_le_ofReal ?_)
  let A := colorA t x R2
  have hterm : (H : ℝ) * C' * ((offspringList x k).map fun y => t ^ y).sum ≤
      (H : ℝ) * C' * A :=
    mul_le_mul_of_nonneg_left hsum_k_le
      (mul_nonneg (Nat.cast_nonneg H) hCnonneg)
  have hsum_bound : (k : ℝ) + (H : ℝ) * C' *
        ((offspringList x k).map fun y => t ^ y).sum ≤
      ((H : ℝ) * C' + 1 / c1) * A := by
    have hkA' : (k : ℝ) ≤ (1 / c1) * A := hk_le_A
    nlinarith [hterm, hkA']
  have hcoeff_le : (H : ℝ) * C' + 1 / c1 ≤
      (((H + 1 : ℕ)) : ℝ) * C' * (1 + 1 / c1) := by
    have hHp : (((H + 1 : ℕ)) : ℝ) = (H : ℝ) + 1 := by push_cast; ring
    rw [hHp]
    have hHnn : 0 ≤ (H : ℝ) := Nat.cast_nonneg H
    have h1c_nn : 0 ≤ 1 / c1 := by positivity
    have h1 : (H : ℝ) * C' ≤ ((H : ℝ) + 1) * C' := by nlinarith
    have h2 : 1 / c1 ≤ (((H : ℝ) + 1) * C') * (1 / c1) := by
      have hge : (1 : ℝ) ≤ ((H : ℝ) + 1) * C' := by nlinarith
      calc (1 / c1 : ℝ) = 1 * (1 / c1) := (one_mul _).symm
        _ ≤ (((H : ℝ) + 1) * C') * (1 / c1) :=
            mul_le_mul_of_nonneg_right hge h1c_nn
    have hring : (((H : ℝ) + 1) * C' * (1 + 1 / c1)) =
        ((H : ℝ) + 1) * C' + (((H : ℝ) + 1) * C') * (1 / c1) := by ring
    rw [hring]
    linarith
  have hcoef_mul := mul_le_mul_of_nonneg_right hcoeff_le hA_nonneg
  calc (k : ℝ) + (H : ℝ) * C' *
        ((offspringList x k).map fun y => t ^ y).sum
      ≤ ((H : ℝ) * C' + 1 / c1) * A := hsum_bound
    _ ≤ ((((H + 1 : ℕ)) : ℝ) * C' * (1 + 1 / c1)) * A := hcoef_mul


set_option maxHeartbeats 2000000 in
private lemma lintegral_occupation_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t C' : ℝ} (ht : 1 ≤ t) (hCge1 : 1 ≤ C')
    (hrow : ∀ (d i : ℕ),
      (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d i k) ≤
        ENNReal.ofReal (C' * t ^ i))
    {m : ℝ} (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    (hm : 0 < m)
    {M R2 R0 H n : ℕ} {c1 Cmass : ℝ}
    (hR0R2 : R0 ≤ R2) (hR01 : 1 ≤ R0)
    (hc1 : 0 < c1) (hη : (t - 1) / c1 < 1)
    (hCmass_nn : 0 ≤ Cmass)
    (hCmass_big : 2 * m ≤ (1 - (t - 1) / c1) * Cmass)
    (hCmass_base : (R0 : ℝ) * m * (1 + (t - 1) / ρ) ^ R0 ≤ Cmass * (R0 : ℝ)) :
    ∫⁻ U, ((((Finset.range n).filter fun t =>
        walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞)
        ∂(urnArrayMeasure ρ hρ ν)
      ≤ ENNReal.ofReal
          (2 * C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) *
            (Cmass * (R2 : ℝ))) +
        ENNReal.ofReal (n : ℝ) *
          (urnTrajectory ρ hρ ν)
            {x : ℕ → UrnState × ℕ | ¬ (goodColor x R0 c1 R2 ∧
              urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ))} +
        ENNReal.ofReal (n : ℝ) *
          (urnArrayMeasure ρ hρ ν)
            {U : List ℕ → ℕ → UrnState × ℕ |
              rootStopIndex U M ≤ rootLoopCount (simTBRW U) n} := by
  classical
  let μU := urnArrayMeasure ρ hρ ν
  let μroot := urnTrajectory ρ hρ ν
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  have hprob_root : IsProbabilityMeasure μroot := by
    dsimp [μroot]; infer_instance
  have hprob_nr : IsProbabilityMeasure μnr := by
    dsimp [μnr]; infer_instance
  have hCnonneg : 0 ≤ C' := le_trans zero_le_one hCge1
  let Q : Set (ℕ → UrnState × ℕ) :=
    {x | goodColor x R0 c1 R2 ∧
      urnZeroTime x (urnStopIndex x M) ≤ (R2 : WithTop ℕ)}
  have hQ_meas : MeasurableSet Q :=
    (measurableSet_goodColor R0 c1 R2).inter
      (measurableSet_urnZeroTime_urnStopIndex_le M R2)
  let rootQ : Set (List ℕ → ℕ → UrnState × ℕ) := {U | U [] ∈ Q}
  have hrootQ_meas : MeasurableSet rootQ :=
    (measurable_pi_apply ([] : List ℕ)) hQ_meas
  let E1set : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | rootStopIndex U M ≤ rootLoopCount (simTBRW U) n}
  have hE1_meas : MeasurableSet E1set :=
    measurableSet_le (measurable_rootStopIndex M)
      ((measurable_rootLoopCount n).comp measurable_simTBRW)
  let A : (List ℕ → ℕ → UrnState × ℕ) → ℝ≥0∞ := fun U =>
    (((∑ d ∈ Finset.range (H + 1),
      (simBP U (rootStopIndex U M) d).sum : ℕ)) : ℝ≥0∞)
  have hA_meas : Measurable A :=
    measurable_natCast_ennreal.comp
      (measurable_simBP_rootStopIndex_range_sum M (H + 1))
  have hrootQ_ind_meas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U :=
    measurable_const.indicator hrootQ_meas
  have hrootQc_meas : MeasurableSet rootQᶜ := hrootQ_meas.compl
  have hrootQc_ind_meas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U :=
    measurable_const.indicator hrootQc_meas
  have hE1_ind_meas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      E1set.indicator (fun _ => (1 : ℝ≥0∞)) U :=
    measurable_const.indicator hE1_meas
  let major : (List ℕ → ℕ → UrnState × ℕ) → ℝ≥0∞ := fun U =>
    (2 : ℝ≥0∞) * (A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U) +
      ENNReal.ofReal (n : ℝ) * rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U +
      ENNReal.ofReal (n : ℝ) * E1set.indicator (fun _ => (1 : ℝ≥0∞)) U
  have hmajor_meas : Measurable major := by
    dsimp [major]
    exact ((measurable_const.mul (hA_meas.mul hrootQ_ind_meas)).add
      (measurable_const.mul hrootQc_ind_meas)).add
        (measurable_const.mul hE1_ind_meas)
  have hpoint : ∀ᵐ U ∂μU,
      ((((Finset.range n).filter fun t =>
          walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) ≤ major U := by
    filter_upwards [ae_validUrnArray (ρ := ρ) hρ (ν := ν) hν_summ hρν] with U hUvalid
    have hocc_n : ((((Finset.range n).filter fun t =>
        walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (n : ℝ) := by
      have hcard : ((Finset.range n).filter fun t =>
          walkerDepth (simTBRW U t) < H).card ≤ n := by
        calc ((Finset.range n).filter fun t =>
              walkerDepth (simTBRW U t) < H).card ≤ (Finset.range n).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = n := Finset.card_range n
      have hcast : (((Finset.range n).filter fun t =>
          walkerDepth (simTBRW U t) < H).card : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by
        exact_mod_cast hcard
      simpa using hcast
    by_cases hQroot : U ∈ rootQ
    · have hQind : rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U = 1 :=
        Set.indicator_of_mem hQroot _
      have hQcind : rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U = 0 :=
        Set.indicator_of_notMem (by simpa using hQroot) _
      by_cases hE1 : U ∈ E1set
      · have hE1ind : E1set.indicator (fun _ => (1 : ℝ≥0∞)) U = 1 :=
          Set.indicator_of_mem hE1 _
        have hmajor_eq : major U = (2 : ℝ≥0∞) * A U + ENNReal.ofReal (n : ℝ) := by
          dsimp [major]
          rw [hQind, hQcind, hE1ind]
          simp
        rw [hmajor_eq]
        calc ((((Finset.range n).filter fun t =>
              walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞)
            ≤ ENNReal.ofReal (n : ℝ) := hocc_n
          _ ≤ (2 : ℝ≥0∞) * A U + ENNReal.ofReal (n : ℝ) := le_add_left le_rfl
      · have hE1ind : E1set.indicator (fun _ => (1 : ℝ≥0∞)) U = 0 :=
          Set.indicator_of_notMem hE1 _
        have hlt : rootLoopCount (simTBRW U) n < rootStopIndex U M := by
          by_contra hnot
          exact hE1 (Nat.le_of_not_gt hnot)
        have hdet := simTBRW_occupation_depth_lt_le hUvalid
          (k := rootStopIndex U M) (H := H) hlt
        have hcast : ((((Finset.range n).filter fun t =>
              walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) ≤
            (((2 * ∑ d ∈ Finset.range (H + 1),
              (simBP U (rootStopIndex U M) d).sum : ℕ)) : ℝ≥0∞) := by
          exact_mod_cast hdet
        have hrhs : (((2 * ∑ d ∈ Finset.range (H + 1),
              (simBP U (rootStopIndex U M) d).sum : ℕ)) : ℝ≥0∞) =
            (2 : ℝ≥0∞) * A U := by
          dsimp [A]
          push_cast
          ring
        have hmajor_eq : major U = (2 : ℝ≥0∞) * A U := by
          dsimp [major]
          rw [hQind, hQcind, hE1ind]
          simp
        rw [hmajor_eq]
        exact hcast.trans_eq hrhs
    · have hQind : rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U = 0 :=
        Set.indicator_of_notMem hQroot _
      have hQcind : rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U = 1 :=
        Set.indicator_of_mem (by simpa using hQroot) _
      have hmajor_ge : ENNReal.ofReal (n : ℝ) ≤ major U := by
        dsimp [major]
        rw [hQind, hQcind]
        have hbase : ENNReal.ofReal (n : ℝ) ≤
            (2 : ℝ≥0∞) * (A U * 0) + ENNReal.ofReal (n : ℝ) * 1 := by
          simp only [mul_zero, mul_one]
          exact le_add_left le_rfl
        exact le_add_right hbase
      exact le_trans hocc_n hmajor_ge
  have hint_major : ∫⁻ U, ((((Finset.range n).filter fun t =>
        walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) ∂μU
      ≤ ∫⁻ U, major U ∂μU := lintegral_mono_ae hpoint
  have hroot_map : μU.map (fun U : List ℕ → ℕ → UrnState × ℕ => U []) = μroot := by
    dsimp [μU, μroot]
    unfold urnArrayMeasure
    exact Measure.infinitePi_map_eval (fun _ : List ℕ => urnTrajectory ρ hρ ν) []
  have hrootQc_measure : μU {U : List ℕ → ℕ → UrnState × ℕ | U [] ∈ Qᶜ} = μroot Qᶜ := by
    rw [← hroot_map, Measure.map_apply (measurable_pi_apply ([] : List ℕ)) hQ_meas.compl]
    rfl
  have hA_ind_meas : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
      A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U :=
    hA_meas.mul hrootQ_ind_meas
  let f1 : (List ℕ → ℕ → UrnState × ℕ) → ℝ≥0∞ := fun U =>
    (2 : ℝ≥0∞) * (A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U)
  let f2 : (List ℕ → ℕ → UrnState × ℕ) → ℝ≥0∞ := fun U =>
    ENNReal.ofReal (n : ℝ) * rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U
  let f3 : (List ℕ → ℕ → UrnState × ℕ) → ℝ≥0∞ := fun U =>
    ENNReal.ofReal (n : ℝ) * E1set.indicator (fun _ => (1 : ℝ≥0∞)) U
  have hf1_meas : Measurable f1 := measurable_const.mul (hA_meas.mul hrootQ_ind_meas)
  have hf2_meas : Measurable f2 := measurable_const.mul hrootQc_ind_meas
  have hf3_meas : Measurable f3 := measurable_const.mul hE1_ind_meas
  have hInt_major : ∫⁻ U, major U ∂μU =
      (2 : ℝ≥0∞) * ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU +
        ENNReal.ofReal (n : ℝ) * μroot Qᶜ +
        ENNReal.ofReal (n : ℝ) * μU E1set := by
    have hf1_int : ∫⁻ U, f1 U ∂μU =
        (2 : ℝ≥0∞) * ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU := by
      dsimp [f1]
      exact lintegral_const_mul (r := (2 : ℝ≥0∞))
        (f := fun U => A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U)
        hA_ind_meas
    have hf2_int : ∫⁻ U, f2 U ∂μU = ENNReal.ofReal (n : ℝ) * μroot Qᶜ := by
      dsimp [f2]
      calc ∫⁻ U, ENNReal.ofReal (n : ℝ) *
            rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU
          = ENNReal.ofReal (n : ℝ) *
              ∫⁻ U, rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU :=
              lintegral_const_mul (r := ENNReal.ofReal (n : ℝ))
                (f := fun U => rootQᶜ.indicator (fun _ => (1 : ℝ≥0∞)) U)
                hrootQc_ind_meas
        _ = ENNReal.ofReal (n : ℝ) * μU rootQᶜ := by
              congr 1
              exact lintegral_indicator_one hrootQc_meas
        _ = ENNReal.ofReal (n : ℝ) * μroot Qᶜ := by
              rw [show μU rootQᶜ = μroot Qᶜ from hrootQc_measure]
    have hf3_int : ∫⁻ U, f3 U ∂μU = ENNReal.ofReal (n : ℝ) * μU E1set := by
      dsimp [f3]
      calc ∫⁻ U, ENNReal.ofReal (n : ℝ) *
            E1set.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU
          = ENNReal.ofReal (n : ℝ) *
              ∫⁻ U, E1set.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU :=
              lintegral_const_mul (r := ENNReal.ofReal (n : ℝ))
                (f := fun U => E1set.indicator (fun _ => (1 : ℝ≥0∞)) U)
                hE1_ind_meas
        _ = ENNReal.ofReal (n : ℝ) * μU E1set := by
              congr 1
              exact lintegral_indicator_one hE1_meas
    have hmajor_eq : major = fun U => f1 U + f2 U + f3 U := rfl
    have h12 : ∫⁻ U, f1 U + f2 U ∂μU =
        ∫⁻ U, f1 U ∂μU + ∫⁻ U, f2 U ∂μU := by
      simpa only [Pi.add_apply] using lintegral_add_left hf1_meas f2
    have h123 : ∫⁻ U, f1 U + f2 U + f3 U ∂μU =
        ∫⁻ U, (f1 + f2) U + f3 U ∂μU := by
      exact lintegral_congr fun U => rfl
    rw [hmajor_eq]
    calc ∫⁻ U, f1 U + f2 U + f3 U ∂μU
        = ∫⁻ U, (f1 + f2) U + f3 U ∂μU := h123
      _ = ∫⁻ U, (f1 + f2) U ∂μU + ∫⁻ U, f3 U ∂μU := by
          simpa only [Pi.add_apply] using
            lintegral_add_left (hf1_meas.add hf2_meas) f3
      _ = (∫⁻ U, f1 U ∂μU + ∫⁻ U, f2 U ∂μU) + ∫⁻ U, f3 U ∂μU := by
          have h12' : ∫⁻ U, (f1 + f2) U ∂μU =
              ∫⁻ U, f1 U ∂μU + ∫⁻ U, f2 U ∂μU := by
            simpa only [Pi.add_apply] using lintegral_add_left hf1_meas f2
          rw [h12']
      _ = (2 : ℝ≥0∞) * ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU +
            ENNReal.ofReal (n : ℝ) * μroot Qᶜ +
            ENNReal.ofReal (n : ℝ) * μU E1set := by
          rw [hf1_int, hf2_int, hf3_int]
  let jp : ((ℕ → UrnState × ℕ) ×
      ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ)) →
        (List ℕ → ℕ → UrnState × ℕ) := fun p => joinRoot p.1 p.2
  have hjp_meas : Measurable jp := measurable_joinRoot
  have hjoin_prod : (μroot.prod μnr).map jp = μU := by
    have hsplit : μU.map splitRoot = μroot.prod μnr := by
      dsimp [μU, μroot, μnr]
      exact urnArrayMeasure_map_split_root (ρ := ρ) hρ ν
    calc (μroot.prod μnr).map jp
        = (μU.map splitRoot).map jp := by rw [hsplit]
      _ = μU.map (jp ∘ splitRoot) := by
          rw [Measure.map_map hjp_meas measurable_splitRoot]
      _ = μU := by
          have hcomp : jp ∘ splitRoot = id := by
            funext U
            dsimp [jp]
            exact joinRoot_splitRoot U
          rw [hcomp, Measure.map_id]
  have hprod_meas : Measurable fun p : (ℕ → UrnState × ℕ) ×
      ({w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) =>
      A (joinRoot p.1 p.2) * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot p.1 p.2) :=
    hA_ind_meas.comp hjp_meas
  have hI1_eq_prod :
      ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU =
        ∫⁻ p, A (joinRoot p.1 p.2) *
          rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot p.1 p.2)
          ∂(μroot.prod μnr) := by
    rw [← hjoin_prod]
    exact lintegral_map hA_ind_meas hjp_meas
  have hgoodMass_bound :
      ∫⁻ x, ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x ∂μroot
        ≤ ENNReal.ofReal (Cmass * (R2 : ℝ)) := by
    have hbase := goodMass_base_le hρ ν hmean hmean_top hm.le ht R0 c1
    have hbase_bound :
        ∫⁻ x, ENNReal.ofReal (colorA t x R0) * goodInd R0 c1 R0 x ∂μroot
          ≤ ENNReal.ofReal (Cmass * (R0 : ℝ)) :=
      hbase.trans (ENNReal.ofReal_le_ofReal hCmass_base)
    exact goodMass_le_linear hρ ν hmean hmean_top hm.le ht hR01 hc1 hη
      hCmass_nn hCmass_big hbase_bound R2 hR0R2
  let weightA : ℝ := (((H + 1 : ℕ)) : ℝ) * C' * (1 + 1 / c1)
  have hweightA_nn : 0 ≤ weightA := by
    have hHnn : 0 ≤ (((H + 1 : ℕ)) : ℝ) := Nat.cast_nonneg _
    have hc1inv : 0 ≤ 1 / c1 := by positivity
    dsimp [weightA]
    positivity
  have hInner_ae : ∀ᵐ x ∂μroot,
      ∫⁻ V, A (joinRoot x V) * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot x V) ∂μnr
        ≤ ENNReal.ofReal weightA *
            (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) := by
    filter_upwards [urnTrajectory_ae_good hρ hν_summ hρν] with x hxgood
    by_cases hxQ : x ∈ Q
    · have hcomp : ∀ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
          A (joinRoot x V) * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot x V) =
            A (joinRoot x V) := by
        intro V
        have hroot : (joinRoot x V []) = x := by simp [joinRoot]
        have hmem : joinRoot x V ∈ rootQ := by
          show (joinRoot x V []) ∈ Q
          rw [hroot]
          exact hxQ
        rw [Set.indicator_of_mem hmem, mul_one]
      have hcongrA : ∀ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
          A (joinRoot x V) =
            (((∑ d ∈ Finset.range (H + 1),
              (simBP (joinRoot x V) (urnStopIndex x M) d).sum : ℕ)) : ℝ≥0∞) := by
        intro V
        dsimp [A, rootStopIndex, joinRoot]
      calc ∫⁻ V, A (joinRoot x V) *
            rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot x V) ∂μnr
          = ∫⁻ V, A (joinRoot x V) ∂μnr := by
              refine lintegral_congr fun V => hcomp V
        _ = ∫⁻ V, (((∑ d ∈ Finset.range (H + 1),
              (simBP (joinRoot x V) (urnStopIndex x M) d).sum : ℕ)) : ℝ≥0∞) ∂μnr := by
              refine lintegral_congr fun V => hcongrA V
        _ ≤ ENNReal.ofReal (weightA * colorA t x R2) :=
              lintegral_occupation_cond_le ρ hρ ν ht hCge1 hrow x hR0R2 hc1
                hxgood hxQ.1 hxQ.2
        _ = ENNReal.ofReal weightA *
              (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) := by
              have hgoodInd : goodInd R0 c1 R2 x = 1 := by
                unfold goodInd goodSet
                exact Set.indicator_of_mem (show goodColor x R0 c1 R2 from hxQ.1) _
              rw [hgoodInd, mul_one, ENNReal.ofReal_mul hweightA_nn]
    · have hcomp : ∀ V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ,
          A (joinRoot x V) * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot x V) = 0 := by
        intro V
        have hroot : (joinRoot x V []) = x := by simp [joinRoot]
        have hnot : joinRoot x V ∉ rootQ := by
          intro hmem
          have hmem' : (joinRoot x V []) ∈ Q := hmem
          rw [hroot] at hmem'
          exact hxQ hmem'
        rw [Set.indicator_of_notMem hnot, mul_zero]
      have hzero :
          ∫⁻ V, A (joinRoot x V) *
            rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot x V) ∂μnr = 0 := by
        have hfun : (fun V => A (joinRoot x V) *
            rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot x V)) = fun _ => 0 := by
          funext V
          exact hcomp V
        rw [hfun]
        simp
      rw [hzero]
      exact bot_le
  have hI1_bound :
      ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU ≤
        ENNReal.ofReal (C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) *
          (Cmass * (R2 : ℝ))) := by
    calc ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU
        = ∫⁻ p, A (joinRoot p.1 p.2) *
            rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot p.1 p.2)
            ∂(μroot.prod μnr) := hI1_eq_prod
      _ = ∫⁻ x, ∫⁻ V, A (joinRoot x V) *
            rootQ.indicator (fun _ => (1 : ℝ≥0∞)) (joinRoot x V) ∂μnr ∂μroot :=
          lintegral_prod _ hprod_meas.aemeasurable
      _ ≤ ∫⁻ x, ENNReal.ofReal weightA *
            (ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x) ∂μroot :=
          lintegral_mono_ae hInner_ae
      _ = ENNReal.ofReal weightA *
            ∫⁻ x, ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x ∂μroot := by
          rw [lintegral_const_mul (r := ENNReal.ofReal weightA)
            (f := fun x => ENNReal.ofReal (colorA t x R2) * goodInd R0 c1 R2 x)
            ((measurable_colorA_prod t R2).mul (measurable_goodInd R0 c1 R2))]
      _ ≤ ENNReal.ofReal weightA * ENNReal.ofReal (Cmass * (R2 : ℝ)) :=
          mul_le_mul' le_rfl hgoodMass_bound
      _ = ENNReal.ofReal (weightA * (Cmass * (R2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul hweightA_nn]
      _ = ENNReal.ofReal (C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) *
            (Cmass * (R2 : ℝ))) := by
          dsimp [weightA]
          congr 1
          ring
  have hfirst_bound :
      (2 : ℝ≥0∞) * ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU ≤
        ENNReal.ofReal
          (2 * C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) *
            (Cmass * (R2 : ℝ))) := by
    have hmul := mul_le_mul' (le_rfl : (2 : ℝ≥0∞) ≤ 2) hI1_bound
    calc (2 : ℝ≥0∞) * ∫⁻ U, A U * rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU
        ≤ (2 : ℝ≥0∞) * ENNReal.ofReal
            (C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) * (Cmass * (R2 : ℝ))) := hmul
      _ = ENNReal.ofReal
            (2 * C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) * (Cmass * (R2 : ℝ))) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring
  calc ∫⁻ U, ((((Finset.range n).filter fun t =>
        walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) ∂μU
      ≤ ∫⁻ U, major U ∂μU := hint_major
    _ = (2 : ℝ≥0∞) * ∫⁻ U, A U *
          rootQ.indicator (fun _ => (1 : ℝ≥0∞)) U ∂μU +
        ENNReal.ofReal (n : ℝ) * μroot Qᶜ +
        ENNReal.ofReal (n : ℝ) * μU E1set := hInt_major
    _ ≤ ENNReal.ofReal
          (2 * C' * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) * (Cmass * (R2 : ℝ))) +
        ENNReal.ofReal (n : ℝ) * μroot Qᶜ +
        ENNReal.ofReal (n : ℝ) * μU E1set := by
        exact add_le_add (add_le_add hfirst_bound le_rfl) le_rfl
set_option maxHeartbeats 3000000 in
private theorem dyadic_upper_qual_measure_tendsto_zero
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (_hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {t c1 δ : ℝ} (hαt : ρ / (1 + m) < t) (_ht1m : t < 1 + m)
    (htsq : t ^ 2 < ρ) (_htge1 : 1 ≤ t)
    (hc1pos : 0 < c1) (htc1 : t - 1 < c1) (hc1m : c1 < m)
    (hδ : 0 < δ) (hδlt : δ < 1 / 4) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧
      Real.log (1 + (t - 1) / ρ) * c0 ≤ Real.log 2 * δ / 8 ∧
      Tendsto (fun j : ℕ => (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | ¬ (goodColor x (Nat.floor (c0 * (j : ℝ)) + 1) c1
          (dyadicPow (1 / 2 + 3 * δ) j) ∧
          urnZeroTime x (urnStopIndex x (dyadicPow (1 / 2 + δ) j)) ≤
            (dyadicPow (1 / 2 + 3 * δ) j : WithTop ℕ))}) atTop (𝓝 0) := by
  classical
  let aM : ℝ := 1 / 2 + δ
  let aR : ℝ := 1 / 2 + 2 * δ
  let aR2 : ℝ := 1 / 2 + 3 * δ
  let aD : ℝ := 1 / 2 + 4 * δ
  have haMpos : 0 < aM := by dsimp [aM]; linarith
  have haM_lt_aR : aM < aR := by dsimp [aM, aR]; linarith
  have haR_lt_aR2 : aR < aR2 := by dsimp [aR, aR2]; linarith
  have hR2_lt_aD : aR2 < aD := by dsimp [aR2, aD]; linarith
  let gap : ℝ := aD - aR2
  have hgappos : 0 < gap := by dsimp [gap]; linarith
  have htsum_eq : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) = m := by
    simpa [mul_comm] using tsum_pmf_mul_natCast_eq ν hmean
  have hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal := by
    rw [htsum_eq]
    exact hm
  have hcrit' : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) := by
    rw [htsum_eq]
    exact hcrit
  have hαt' : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t := by
    rw [htsum_eq]
    exact hαt
  have hα_gt1 : 1 < ρ / (1 + m) := by
    rw [hcrit, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + m)]
    linarith
  have ht1 : 1 < t := lt_trans hα_gt1 hαt
  obtain ⟨C, hCpos, hCge1, hrow⟩ :=
    critical_tsum_mul_urnMatrixPow_le_geom (ρ := ρ) (t := t) hρ hν_summ hm_pos hcrit'
      ht1 htsq hαt'
  let qtail : ℝ := 1 + (t - 1) / ρ
  have hqtail_gt1 : 1 < qtail := by
    dsimp [qtail]
    have : 0 < (t - 1) / ρ := div_pos (by linarith) hρ
    linarith
  have hqtail_pos : 0 < qtail := lt_trans zero_lt_one hqtail_gt1
  let qcol : ℝ := (1 + m / c1) / 2
  have hmc1_gt1 : 1 < m / c1 := by
    rw [lt_div_iff₀ hc1pos]
    linarith
  have hqcol_gt1 : 1 < qcol := by dsimp [qcol]; linarith
  have hqcol_pos : 0 < qcol := lt_trans zero_lt_one hqcol_gt1
  have hqcolc1_lt_m : qcol * c1 < m := by
    dsimp [qcol]
    field_simp [hc1pos.ne']
    linarith
  obtain ⟨B, hBpos, hμB_gt⟩ :=
    exists_pmfTruncMean_gt (ν := ν) (m := m) (c := qcol * c1) hmean hmean_top hqcolc1_lt_m
  have hμdiff_pos : 0 < pmfTruncMean ν B - qcol * c1 := by linarith
  let κc : ℝ := 2 * (pmfTruncMean ν B - qcol * c1) ^ 2 / ((B : ℝ) ^ 2)
  have hBposR : 0 < (B : ℝ) := by exact_mod_cast hBpos
  have hκcpos : 0 < κc := by
    dsimp [κc]
    positivity
  have hLqtailpos : 0 < Real.log qtail := Real.log_pos hqtail_gt1
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let kexp : ℝ := Real.log 2 * gap / 8
  have hkexp_nonneg : 0 ≤ kexp := by dsimp [kexp]; positivity
  let c0 : ℝ := min 1 (Real.log 2 * gap / (8 * Real.log qtail))
  have hc0pos : 0 < c0 := by
    dsimp [c0]
    exact lt_min zero_lt_one (by positivity)
  have hc0_le1 : c0 ≤ 1 := min_le_left _ _
  have hLc0_le_k : Real.log qtail * c0 ≤ kexp := by
    have hle : c0 ≤ Real.log 2 * gap / (8 * Real.log qtail) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hLqtailpos.le
    have heq : Real.log qtail * (Real.log 2 * gap / (8 * Real.log qtail)) = kexp := by
      dsimp [kexp]
      field_simp [hLqtailpos.ne']
    linarith
  have haM0 : 0 ≤ aM := haMpos.le
  have haRpos : 0 < aR := lt_trans haMpos haM_lt_aR
  have haR0 : 0 ≤ aR := haRpos.le
  have haR2pos : 0 < aR2 := lt_trans haRpos haR_lt_aR2
  have haR2_0 : 0 ≤ aR2 := haR2pos.le
  have haDpos : 0 < aD := lt_trans haR2pos hR2_lt_aD
  have haD0 : 0 ≤ aD := haDpos.le
  let M : ℕ → ℕ := fun j => dyadicPow aM j
  let R : ℕ → ℕ := fun j => dyadicPow aR j
  let R2 : ℕ → ℕ := fun j => dyadicPow aR2 j
  let D : ℕ → ℕ := fun j => dyadicPow aD j
  let n : ℕ → ℕ := fun j => 2 ^ j
  let S : ℕ → ℕ := fun j => R j / 2
  let R0 : ℕ → ℕ := fun j => Nat.floor (c0 * (j : ℝ)) + 1
  let η : ℝ := (t - 1) / c1
  have hηlt1 : η < 1 := by
    dsimp [η]
    exact (div_lt_one hc1pos).mpr htc1
  have h1ηpos : 0 < 1 - η := by linarith
  have hRexp_ge1 : ∀ᶠ j : ℕ in atTop, 1 ≤ Nat.floor (aR * (j : ℝ)) := by
    have hlin : Tendsto (fun j : ℕ => aR * (j : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop haRpos tendsto_natCast_atTop_atTop
    filter_upwards [hlin.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    exact Nat.le_floor (by simpa using hj)
  have hS_real : ∀ᶠ j : ℕ in atTop, 2 * (S j : ℝ) = (R j : ℝ) := by
    filter_upwards [hRexp_ge1] with j hj
    let e : ℕ := Nat.floor (aR * (j : ℝ))
    have he : e = (e - 1) + 1 := by omega
    have hRpow : R j = 2 * 2 ^ (e - 1) := by
      change (2 : ℕ) ^ e = 2 * 2 ^ (e - 1)
      calc (2 : ℕ) ^ e = 2 ^ ((e - 1) + 1) := congrArg (fun k : ℕ => (2 : ℕ) ^ k) he
        _ = 2 ^ (e - 1) * 2 := pow_succ _ _
        _ = 2 * 2 ^ (e - 1) := by ring
    have hnat : 2 * S j = R j := by
      dsimp [S]
      rw [hRpow, Nat.mul_div_right _ (by norm_num : 0 < 2)]
    exact_mod_cast hnat
  have hR0_ge_c0 : ∀ j : ℕ, c0 * (j : ℝ) ≤ (R0 j : ℝ) := by
    intro j
    have hfloor : c0 * (j : ℝ) - 1 < (Nat.floor (c0 * (j : ℝ)) : ℝ) :=
      Nat.sub_one_lt_floor _
    dsimp [R0]
    push_cast
    linarith
  have hR0S_ev : ∀ᶠ j : ℕ in atTop, R0 j ≤ S j := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aR) (C := 4 * (c0 + 1))
      haRpos (by positivity)
    filter_upwards [hlin, hS_real, eventually_ge_atTop (1 : ℕ)] with j hlinj hSj hj1
    have hlinR : 4 * (c0 + 1) * (j : ℝ) ≤ (R j : ℝ) := by
      simpa [R, dyadicPow] using hlinj
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hR0le : (R0 j : ℝ) ≤ c0 * (j : ℝ) + 1 := by
      have hfloor : (Nat.floor (c0 * (j : ℝ)) : ℝ) ≤ c0 * (j : ℝ) :=
        Nat.floor_le (mul_nonneg hc0pos.le (Nat.cast_nonneg j))
      dsimp [R0]
      push_cast
      linarith
    have hbig : (R0 j : ℝ) ≤ (S j : ℝ) := by
      nlinarith [hlinR, hSj, hR0le, hj1R, hc0pos]
    exact_mod_cast hbig
  have hRlt_ev : ∀ᶠ j : ℕ in atTop, R j < R2 j := by
    have hgrow := eventually_dyadicPow_ge_mul_dyadicPow (a := aR) (b := aR2) (C := 2)
      haR0 haR_lt_aR2
    filter_upwards [hgrow] with j hj
    have hnat : 2 * R j ≤ R2 j := by
      have hR' := dyadicPow_cast aR j
      have hR2' := dyadicPow_cast aR2 j
      have hj' := hj
      dsimp [R, R2]
      exact_mod_cast hj'
    have hRpos : 0 < R j := dyadicPow_pos aR j
    omega
  have h2M_ev : ∀ᶠ j : ℕ in atTop,
      ∀ r : ℕ, S j ≤ r → r < R j → 2 * (M j : ℝ) ≤ c1 * (r : ℝ) := by
    have hgrow := eventually_dyadicPow_ge_mul_dyadicPow (a := aM) (b := aR) (C := 4 / c1)
      haM0 haM_lt_aR
    filter_upwards [hgrow, hS_real] with j hj hSj r hrS _
    have hj' : (4 / c1) * (M j : ℝ) ≤ (R j : ℝ) := by
      simpa [M, R] using hj
    have h4c : 4 * (M j : ℝ) ≤ c1 * (R j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hj' hc1pos.le
      field_simp [hc1pos.ne'] at hmul
      linarith
    have hRsc : c1 * (R j : ℝ) = 2 * (c1 * (S j : ℝ)) := by
      rw [← hSj]
      ring
    have hS_bound : 2 * (M j : ℝ) ≤ c1 * (S j : ℝ) := by
      nlinarith [h4c, hRsc]
    have hrS_R : (S j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrS
    have := mul_le_mul_of_nonneg_left hrS_R hc1pos.le
    linarith
  have hρc_ev : ∀ᶠ j : ℕ in atTop,
      ∀ r : ℕ, S j ≤ r → r < R j → ρ ≤ c1 * (r : ℝ) := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aR) (C := 4 * (ρ + 1) / c1)
      haRpos (by positivity)
    filter_upwards [hlin, hS_real, eventually_ge_atTop (1 : ℕ)] with j hlinj hSj hj1 r hrS _
    have hlinR : (4 * (ρ + 1) / c1) * (j : ℝ) ≤ (R j : ℝ) := by
      simpa [R, dyadicPow] using hlinj
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hCnn : 0 ≤ 4 * (ρ + 1) / c1 := by positivity
    have hRgeC : 4 * (ρ + 1) / c1 ≤ (R j : ℝ) := by
      calc 4 * (ρ + 1) / c1 = (4 * (ρ + 1) / c1) * 1 := (mul_one _).symm
        _ ≤ (4 * (ρ + 1) / c1) * (j : ℝ) :=
            mul_le_mul_of_nonneg_left hj1R hCnn
        _ ≤ (R j : ℝ) := hlinR
    have hRsc : (R j : ℝ) = 2 * (S j : ℝ) := hSj.symm
    have hrho_le : ρ ≤ c1 * (S j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hRgeC hc1pos.le
      have hcancel : c1 * (4 * (ρ + 1) / c1) = 4 * (ρ + 1) :=
        mul_div_cancel₀ (4 * (ρ + 1)) hc1pos.ne'
      rw [hcancel, hRsc] at hmul
      rw [show c1 * (2 * (S j : ℝ)) = 2 * (c1 * (S j : ℝ)) by ring] at hmul
      have hhalf := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      have hhalf' : 2 * (ρ + 1) ≤ c1 * (S j : ℝ) := by
        calc 2 * (ρ + 1) = (1 / 2 : ℝ) * (4 * (ρ + 1)) := by ring
          _ ≤ (1 / 2 : ℝ) * (2 * (c1 * (S j : ℝ))) := hhalf
          _ = c1 * (S j : ℝ) := by ring
      have hρle2 : ρ ≤ 2 * (ρ + 1) := by linarith only [hρ]
      exact hρle2.trans hhalf'
    have hrS_R : (S j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrS
    exact le_trans hrho_le (mul_le_mul_of_nonneg_left hrS_R hc1pos.le)
  have hRbig_ev : ∀ᶠ j : ℕ in atTop, ρ / (3 * m) ≤ (R j : ℝ) := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := aR) (C := ρ / (3 * m))
      haRpos (by positivity)
    filter_upwards [hlin, eventually_ge_atTop (1 : ℕ)] with j hlinj hj1
    have hRline : (ρ / (3 * m)) * (j : ℝ) ≤ (R j : ℝ) := by
      simpa [R, dyadicPow] using hlinj
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hCnn : 0 ≤ ρ / (3 * m) := by positivity
    calc ρ / (3 * m) = (ρ / (3 * m)) * 1 := (mul_one _).symm
      _ ≤ (ρ / (3 * m)) * (j : ℝ) := mul_le_mul_of_nonneg_left hj1R hCnn
      _ ≤ (R j : ℝ) := hRline
  let Cmass : ℕ → ℝ := fun j =>
    max (2 * m / (1 - η)) (max 1 (m * qtail ^ (R0 j)))
  have hCmass_nonneg : ∀ j : ℕ, 0 ≤ Cmass j := by
    intro j
    have hA : 0 ≤ 2 * m / (1 - η) := by positivity
    have hmax : 2 * m / (1 - η) ≤ Cmass j := by
      dsimp [Cmass]
      exact le_max_left _ _
    exact le_trans hA hmax
  have hCmass_big : ∀ j : ℕ, 2 * m ≤ (1 - η) * Cmass j := by
    intro j
    have hfirst : 2 * m / (1 - η) ≤ Cmass j := by
      dsimp [Cmass]
      exact le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_left hfirst h1ηpos.le
    have hcancel : (1 - η) * (2 * m / (1 - η)) = 2 * m :=
      mul_div_cancel₀ (2 * m) h1ηpos.ne'
    rw [hcancel] at hmul
    exact hmul
  have hCmass_base : ∀ j : ℕ,
      (R0 j : ℝ) * m * qtail ^ (R0 j) ≤ Cmass j * (R0 j : ℝ) := by
    intro j
    have hinner : m * qtail ^ (R0 j) ≤ max 1 (m * qtail ^ (R0 j)) :=
      le_max_right _ _
    have hle : m * qtail ^ (R0 j) ≤ Cmass j := by
      refine le_trans hinner ?_
      dsimp [Cmass]
      exact le_max_right _ _
    have hR0nn : 0 ≤ (R0 j : ℝ) := Nat.cast_nonneg _
    have hleft : (R0 j : ℝ) * m * qtail ^ (R0 j) =
        (m * qtail ^ (R0 j)) * (R0 j : ℝ) := by ring
    rw [hleft]
    exact mul_le_mul_of_nonneg_right hle hR0nn
  have hR0_1 : ∀ j : ℕ, 1 ≤ R0 j := by
    intro j
    dsimp [R0]
    omega
  have hN0big_ev : ∀ᶠ j : ℕ in atTop,
      1 ≤ (R0 j : ℝ) * (qcol - (1 + qcol) / 2) := by
    let coef : ℝ := qcol - (1 + qcol) / 2
    have hcoef : 0 < coef := by dsimp [coef]; linarith only [hqcol_gt1]
    have hten : Tendsto (fun j : ℕ => (c0 * coef) * (j : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos hc0pos hcoef) tendsto_natCast_atTop_atTop
    filter_upwards [hten.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    have hmul : (c0 * coef) * (j : ℝ) ≤ (R0 j : ℝ) * coef := by
      have h1 := mul_le_mul_of_nonneg_right (hR0_ge_c0 j) hcoef.le
      have hleft : (c0 * coef) * (j : ℝ) = (c0 * (j : ℝ)) * coef := by ring
      rw [hleft]
      exact h1
    dsimp [coef] at hmul hj ⊢
    linarith only [hmul, hj]
  have hN0rate_ev : ∀ᶠ j : ℕ in atTop,
      1 ≤ (2 * (pmfTruncMean ν B - qcol * c1) ^ 2 / ((B : ℝ) ^ 2)) *
        (R0 j : ℝ) * ((1 + qcol) / 2 - 1) := by
    let coef2 : ℝ := (1 + qcol) / 2 - 1
    have hcoef2 : 0 < coef2 := by dsimp [coef2]; linarith
    let coeflin : ℝ := κc * c0 * coef2
    have hcoeflin : 0 < coeflin := by dsimp [coeflin]; positivity
    have hten : Tendsto (fun j : ℕ => coeflin * (j : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hcoeflin tendsto_natCast_atTop_atTop
    filter_upwards [hten.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    have h1 : κc * (c0 * (j : ℝ)) ≤ κc * (R0 j : ℝ) :=
      mul_le_mul_of_nonneg_left (hR0_ge_c0 j) hκcpos.le
    have h2 : κc * (c0 * (j : ℝ)) * coef2 ≤ κc * (R0 j : ℝ) * coef2 :=
      mul_le_mul_of_nonneg_right h1 hcoef2.le
    have hrearr : coeflin * (j : ℝ) = κc * (c0 * (j : ℝ)) * coef2 := by
      dsimp [coeflin]
      ring
    rw [hrearr] at hj
    have hgoal : 1 ≤ κc * (R0 j : ℝ) * coef2 := le_trans hj h2
    simpa [κc, coef2] using hgoal
  let g2 : ℕ → ℝ := fun j => 2 * Real.exp (-(κc * c0) * (j : ℝ))
  have hg2_summ : Summable g2 :=
    (summable_exp_neg_mul (mul_pos hκcpos hc0pos)).mul_left 2
  have hGoodC_ev : ∀ᶠ j : ℕ in atTop,
      (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
        ¬ goodColor x (R0 j) c1 (R2 j)} ≤ g2 j := by
    filter_upwards [hN0big_ev, hN0rate_ev] with j hbig hrate
    have hbound := colorC_lower_envelope_tail (ρ := ρ) hρ ν (B := B) hBpos
      (c₁ := c1) (q := qcol) hc1pos hqcol_gt1 hμB_gt (N0 := R0 j) (R2 := R2 j)
      (hR0_1 j) hbig hrate
    have hset : {x : ℕ → UrnState × ℕ | ¬ goodColor x (R0 j) c1 (R2 j)} =
        {x : ℕ → UrnState × ℕ | ∃ r : ℕ,
          R0 j ≤ r ∧ r ≤ R2 j ∧ colorC x r < c1 * (r : ℝ)} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      unfold goodColor
      push Not
      constructor
      · rintro ⟨s, h1, h2, h3⟩
        exact ⟨s, h1, h2, h3⟩
      · rintro ⟨s, h1, h2, h3⟩
        exact ⟨s, h1, h2, h3⟩
    have hbound' : (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | ∃ r : ℕ,
          R0 j ≤ r ∧ r ≤ R2 j ∧ colorC x r < c1 * (r : ℝ)} ≤
        2 * Real.exp (-(κc) * (R0 j : ℝ)) := by
      simpa [κc] using hbound
    have hgood_le : (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
        ¬ goodColor x (R0 j) c1 (R2 j)} ≤
        2 * Real.exp (-(κc) * (R0 j : ℝ)) := by
      rw [hset]
      exact hbound'
    have hge : (κc * c0) * (j : ℝ) ≤ κc * (R0 j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (hR0_ge_c0 j) hκcpos.le
      have hleft : κc * (c0 * (j : ℝ)) = (κc * c0) * (j : ℝ) := by ring
      rw [hleft] at hmul
      exact hmul
    have harg : -κc * (R0 j : ℝ) ≤ -(κc * c0) * (j : ℝ) := by
      linarith only [hge]
    have hexp_le : Real.exp (-(κc) * (R0 j : ℝ)) ≤
        Real.exp (-(κc * c0) * (j : ℝ)) := Real.exp_le_exp.mpr harg
    calc (urnTrajectory ρ hρ ν).real {x : ℕ → UrnState × ℕ |
          ¬ goodColor x (R0 j) c1 (R2 j)}
        ≤ 2 * Real.exp (-(κc) * (R0 j : ℝ)) := hgood_le
      _ ≤ 2 * Real.exp (-(κc * c0) * (j : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  let g3 : ℕ → ℝ := fun j => (2 : ℝ) ^ (M j) * (15 / 16 : ℝ) ^ (R j)
  have hg3_summ : Summable g3 := by
    have h := summable_two_pow_dyadicPow_mul_rpow (a := aM) (b := aR)
      (r := 15 / 16) haMpos haM_lt_aR (by norm_num) (by norm_num)
    simpa [g3, M, R] using h
  have hf3_ev : ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (M j - 1) * (7 / 8 : ℝ) ^ (R j - S j) ≤ g3 j := by
    filter_upwards [hS_real] with j hSj
    have hnatR : R j = 2 * S j := by exact_mod_cast hSj.symm
    have hRS : R j - S j = S j := by omega
    have hpowS : (7 / 8 : ℝ) ^ (S j) ≤ (15 / 16 : ℝ) ^ (R j) := by
      have hRrewrite : (15 / 16 : ℝ) ^ (R j) =
          ((15 / 16 : ℝ) ^ 2) ^ (S j) := by
        rw [hnatR, pow_mul]
      rw [hRrewrite]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) (S j)
    have hMpow : (2 : ℝ) ^ (M j - 1) ≤ (2 : ℝ) ^ (M j) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le (M j) 1)
    rw [hRS]
    exact mul_le_mul hMpow hpowS (pow_nonneg (by norm_num) _)
      (pow_nonneg (by norm_num) _)
  let g4 : ℕ → ℝ := fun j => (8 * (m₂ + m ^ 2) / m ^ 2) * ((R j : ℝ)⁻¹)
  have hg4_summ : Summable g4 := by
    have h := (summable_inv_dyadicPow haRpos).mul_left (8 * (m₂ + m ^ 2) / m ^ 2)
    simpa [g4, R] using h
  have hf4_eq : ∀ j : ℕ,
      8 * (m₂ + m ^ 2) / (m ^ 2 * (R j : ℝ)) = g4 j := by
    intro j
    have hRne : (R j : ℝ) ≠ 0 := by
      exact_mod_cast (dyadicPow_pos aR j).ne'
    have hmne : m ^ 2 ≠ 0 := by positivity
    dsimp [g4]
    field_simp [hRne, hmne]
  let g5 : ℕ → ℝ := fun j =>
    Real.exp (-(ρ / (6 * m)) *
      Real.log (((R2 j + 1 : ℕ) : ℝ) / ((R j + 1 : ℕ) : ℝ)))
  have hg5_summ : Summable g5 := by
    have hρ6m : 0 < ρ / (6 * m) := by positivity
    have h := summable_exp_neg_const_mul_log_ratio_dyadic
      (c := ρ / (6 * m)) (a := aR) (b := aR2) hρ6m haRpos haR_lt_aR2
    simpa [g5, R, R2] using h
  have hTail_ev : ∀ᶠ j : ℕ in atTop,
      (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | goodColor x (R0 j) c1 (R2 j) ∧
          ¬ urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ)} ≤
        (2 : ℝ) ^ (M j - 1) * (7 / 8 : ℝ) ^ (R j - S j) +
          8 * (m₂ + m ^ 2) / (m ^ 2 * (R j : ℝ)) +
          Real.exp (-(ρ / (6 * m)) *
            Real.log (((R2 j + 1 : ℕ) : ℝ) / ((R j + 1 : ℕ) : ℝ))) := by
    filter_upwards [hR0S_ev, hRlt_ev, h2M_ev, hρc_ev, hRbig_ev]
      with j hR0Sj hRltj h2Mj hρcj hRbigj
    exact urnZeroTime_rootStopIndex_tail_le ρ hρ ν hν_summ hρν
      hmean hsecond hmean_top hsecond_top hm
      (dyadicPow_pos aM j) hR0Sj (Nat.div_le_self (R j) 2)
      (Nat.succ_le_of_lt (dyadicPow_pos aR j)) hRltj h2Mj hρcj hRbigj
  have hQc_bound_ev : ∀ᶠ j : ℕ in atTop,
      (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
          urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} ≤
        g2 j + (g3 j + g4 j + g5 j) := by
    filter_upwards [hGoodC_ev, hTail_ev, hf3_ev] with j hgood htail hf3j
    let Good : Set (ℕ → UrnState × ℕ) := {x | goodColor x (R0 j) c1 (R2 j)}
    let Tail : Set (ℕ → UrnState × ℕ) :=
      {x | goodColor x (R0 j) c1 (R2 j) ∧
        ¬ urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ)}
    have hsub : {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
        urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} ⊆
        Goodᶜ ∪ Tail := by
      intro x hx
      by_cases hG : goodColor x (R0 j) c1 (R2 j)
      · exact Or.inr ⟨hG, fun hLe => hx ⟨hG, hLe⟩⟩
      · exact Or.inl hG
    have h1 : (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
          urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} ≤
        (urnTrajectory ρ hρ ν).real (Goodᶜ ∪ Tail) := measureReal_mono hsub
    have h2 : (urnTrajectory ρ hρ ν).real (Goodᶜ ∪ Tail) ≤
        (urnTrajectory ρ hρ ν).real Goodᶜ + (urnTrajectory ρ hρ ν).real Tail :=
      measureReal_union_le _ _
    have hgood' : (urnTrajectory ρ hρ ν).real Goodᶜ ≤ g2 j := by
      have hgoodset : Goodᶜ = {x : ℕ → UrnState × ℕ |
          ¬ goodColor x (R0 j) c1 (R2 j)} := by
        ext x
        simp [Good]
      rw [hgoodset]
      exact hgood
    have htail' : (urnTrajectory ρ hρ ν).real Tail ≤
        (2 : ℝ) ^ (M j - 1) * (7 / 8 : ℝ) ^ (R j - S j) +
          8 * (m₂ + m ^ 2) / (m ^ 2 * (R j : ℝ)) +
          Real.exp (-(ρ / (6 * m)) *
            Real.log (((R2 j + 1 : ℕ) : ℝ) / ((R j + 1 : ℕ) : ℝ))) := by
      simpa [Tail] using htail
    have htail_le : (urnTrajectory ρ hρ ν).real Tail ≤ g3 j + g4 j + g5 j := by
      have h4eq : 8 * (m₂ + m ^ 2) / (m ^ 2 * (R j : ℝ)) = g4 j := hf4_eq j
      have h5eq : Real.exp (-(ρ / (6 * m)) *
            Real.log (((R2 j + 1 : ℕ) : ℝ) / ((R j + 1 : ℕ) : ℝ))) = g5 j := rfl
      refine htail'.trans ?_
      rw [h4eq, h5eq]
      exact add_le_add (add_le_add hf3j le_rfl) le_rfl
    exact h1.trans (h2.trans (add_le_add hgood' htail_le))

  have hc0_rate : Real.log qtail * c0 ≤ Real.log 2 * δ / 8 := by
    have h := hLc0_le_k
    dsimp [kexp, gap, aD, aR2] at h
    have hrhs : Real.log 2 * ((1 / 2 + 4 * δ) - (1 / 2 + 3 * δ)) / 8 =
        Real.log 2 * δ / 8 := by ring
    rw [hrhs] at h
    exact h
  refine ⟨c0, hc0pos, hc0_le1, hc0_rate, ?_⟩
  have hg_sum : Summable fun j : ℕ => g2 j + g3 j + g4 j + g5 j := by
    exact ((hg2_summ.add hg3_summ).add hg4_summ).add hg5_summ
  have hg_zero : Tendsto (fun j : ℕ => g2 j + g3 j + g4 j + g5 j) atTop (𝓝 0) :=
    hg_sum.tendsto_atTop_zero
  have hQc_zero : Tendsto (fun j : ℕ => (urnTrajectory ρ hρ ν).real
      {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
        urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun j => measureReal_nonneg) ?_ hg_zero
    filter_upwards [hQc_bound_ev] with j hj
    simpa [add_assoc] using hj
  simpa [M, R0, R2, aM, aR2] using hQc_zero


set_option maxHeartbeats 3000000 in
private theorem dyadic_occupation_expectation_tendsto_zero
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {δ : ℝ} (hδ : 0 < δ) (hδlt : δ < 1 / 16) :
    Tendsto (fun j : ℕ =>
      ((∫⁻ U, ((((Finset.range (2 ^ j)).filter fun t =>
          walkerDepth (simTBRW U t) < dyadicPow (1 / 2 - 8 * δ) j).card : ℕ) : ℝ≥0∞)
          ∂(urnArrayMeasure ρ hρ ν)).toReal / (((2 ^ j : ℕ)) : ℝ)))
      atTop (𝓝 0) := by
  classical
  obtain ⟨t, c1, hαt, ht1m, htsq, htge1, hc1pos, htc1, hc1m⟩ :=
    exists_critical_height_parameters hm hcrit
  have htsum_eq : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) = m := by
    simpa [mul_comm] using tsum_pmf_mul_natCast_eq ν hmean
  have hm_pos : 0 < ∑' j : ℕ, (j : ℝ) * (ν j).toReal := by
    rw [htsum_eq]; exact hm
  have hcrit' : ρ = 1 + 2 * (∑' j : ℕ, (j : ℝ) * (ν j).toReal) := by
    rw [htsum_eq]; exact hcrit
  have hαt' : ρ / (1 + (∑' j : ℕ, (j : ℝ) * (ν j).toReal)) < t := by
    rw [htsum_eq]; exact hαt
  have hα_gt1 : 1 < ρ / (1 + m) := by
    rw [hcrit, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + m)]
    linarith
  have ht1 : 1 < t := lt_trans hα_gt1 hαt
  obtain ⟨C, hCpos, hCge1, hrow⟩ :=
    critical_tsum_mul_urnMatrixPow_le_geom (ρ := ρ) (t := t) hρ hν_summ hm_pos hcrit'
      ht1 htsq hαt'
  obtain ⟨c0, hc0pos, hc0_le1, hc0_rate, hQc_zero⟩ :=
    dyadic_upper_qual_measure_tendsto_zero ρ hρ ν hν0 hmean hsecond hmean_top hsecond_top
      hm hcrit hν_summ hρν hαt ht1m htsq htge1 hc1pos htc1 hc1m hδ (by linarith)
  let M : ℕ → ℕ := fun j => dyadicPow (1 / 2 + δ) j
  let R2 : ℕ → ℕ := fun j => dyadicPow (1 / 2 + 3 * δ) j
  let H : ℕ → ℕ := fun j => dyadicPow (1 / 2 - 8 * δ) j
  let n : ℕ → ℕ := fun j => 2 ^ j
  let R0 : ℕ → ℕ := fun j => Nat.floor (c0 * (j : ℝ)) + 1
  let qtail : ℝ := 1 + (t - 1) / ρ
  let η : ℝ := (t - 1) / c1
  have hqtail_gt1 : 1 < qtail := by
    dsimp [qtail]
    have : 0 < (t - 1) / ρ := div_pos (by linarith) hρ
    linarith
  have hqtail_pos : 0 < qtail := lt_trans zero_lt_one hqtail_gt1
  have hηlt1 : η < 1 := by
    dsimp [η]
    exact (div_lt_one hc1pos).mpr htc1
  have h1ηpos : 0 < 1 - η := by linarith
  let Cmass : ℕ → ℝ := fun j =>
    max (2 * m / (1 - η)) (max 1 (m * qtail ^ (R0 j)))
  have hCmass_nonneg : ∀ j : ℕ, 0 ≤ Cmass j := by
    intro j
    have hA : 0 ≤ 2 * m / (1 - η) := by positivity
    exact le_trans hA (le_max_left _ _)
  have hCmass_big : ∀ j : ℕ, 2 * m ≤ (1 - η) * Cmass j := by
    intro j
    have hfirst : 2 * m / (1 - η) ≤ Cmass j := le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_left hfirst h1ηpos.le
    have hcancel : (1 - η) * (2 * m / (1 - η)) = 2 * m :=
      mul_div_cancel₀ (2 * m) h1ηpos.ne'
    rw [hcancel] at hmul
    exact hmul
  have hCmass_base : ∀ j : ℕ,
      (R0 j : ℝ) * m * qtail ^ (R0 j) ≤ Cmass j * (R0 j : ℝ) := by
    intro j
    have hinner : m * qtail ^ (R0 j) ≤ max 1 (m * qtail ^ (R0 j)) := le_max_right _ _
    have hle : m * qtail ^ (R0 j) ≤ Cmass j := by
      refine le_trans hinner ?_
      dsimp [Cmass]
      exact le_max_right _ _
    have hR0nn : 0 ≤ (R0 j : ℝ) := Nat.cast_nonneg _
    have hleft : (R0 j : ℝ) * m * qtail ^ (R0 j) =
        (m * qtail ^ (R0 j)) * (R0 j : ℝ) := by ring
    rw [hleft]
    exact mul_le_mul_of_nonneg_right hle hR0nn
  have hR01 : ∀ j : ℕ, 1 ≤ R0 j := by
    intro j
    dsimp [R0]
    omega
  have haR2pos : 0 < (1 / 2 + 3 * δ : ℝ) := by linarith
  have hR0le_real : ∀ j : ℕ, (R0 j : ℝ) ≤ c0 * (j : ℝ) + 1 := by
    intro j
    have hfloor : (Nat.floor (c0 * (j : ℝ)) : ℝ) ≤ c0 * (j : ℝ) :=
      Nat.floor_le (mul_nonneg hc0pos.le (Nat.cast_nonneg j))
    dsimp [R0]
    push_cast
    linarith
  have hR0R2_ev : ∀ᶠ j : ℕ in atTop, R0 j ≤ R2 j := by
    have hlin := eventually_mul_nat_le_pow2_floor (a := (1 / 2 + 3 * δ : ℝ))
      (C := c0 + 1) haR2pos (by positivity)
    filter_upwards [hlin, eventually_ge_atTop (1 : ℕ)] with j hj hj1
    have hR2line : (c0 + 1) * (j : ℝ) ≤ (R2 j : ℝ) := by
      simpa [R2, dyadicPow] using hj
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hR0le : (R0 j : ℝ) ≤ c0 * (j : ℝ) + 1 := hR0le_real j
    have hlin_le : c0 * (j : ℝ) + 1 ≤ (c0 + 1) * (j : ℝ) := by nlinarith
    have hreal : (R0 j : ℝ) ≤ (R2 j : ℝ) := le_trans hR0le (le_trans hlin_le hR2line)
    exact_mod_cast hreal
  let kexp : ℝ := Real.log 2 * δ / 8
  let Bmass : ℝ := max (2 * m / (1 - η)) (max 1 (m * qtail))
  have hBmass_ge_A : 2 * m / (1 - η) ≤ Bmass := le_max_left _ _
  have hBmass_ge_one : 1 ≤ Bmass :=
    le_trans (le_max_left 1 (m * qtail)) (le_max_right _ _)
  have hBmass_pos : 0 < Bmass := lt_of_lt_of_le zero_lt_one hBmass_ge_one
  have hBmass_nonneg : 0 ≤ Bmass := hBmass_pos.le
  have hkexp_nonneg : 0 ≤ kexp := by dsimp [kexp]; positivity
  have hCmass_bound : ∀ j : ℕ, Cmass j ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
    intro j
    have hExp_ge_one : 1 ≤ Real.exp (kexp * (j : ℝ)) := by
      have h0 : 0 ≤ kexp * (j : ℝ) := mul_nonneg hkexp_nonneg (Nat.cast_nonneg j)
      simpa [Real.exp_zero] using Real.exp_le_exp.mpr h0
    have hqpow_le : qtail ^ (R0 j) ≤ qtail * Real.exp (kexp * (j : ℝ)) := by
      calc qtail ^ (R0 j) = Real.exp (Real.log qtail * (R0 j : ℝ)) :=
            real_pow_eq_exp_log_mul hqtail_pos (R0 j)
        _ ≤ Real.exp (Real.log qtail * (c0 * (j : ℝ) + 1)) := by
            refine Real.exp_le_exp.mpr ?_
            exact mul_le_mul_of_nonneg_left (hR0le_real j) (Real.log_pos hqtail_gt1).le
        _ ≤ Real.exp (Real.log qtail + kexp * (j : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hrew : Real.log qtail * (c0 * (j : ℝ) + 1) =
                (Real.log qtail * c0) * (j : ℝ) + Real.log qtail := by ring
            have hmul := mul_le_mul_of_nonneg_right hc0_rate (Nat.cast_nonneg j)
            dsimp [kexp] at hmul ⊢
            linarith only [hrew, hmul]
        _ = qtail * Real.exp (kexp * (j : ℝ)) := by
            rw [Real.exp_add, Real.exp_log hqtail_pos]
    have hmulq : m * qtail ^ (R0 j) ≤ m * (qtail * Real.exp (kexp * (j : ℝ))) :=
      mul_le_mul_of_nonneg_left hqpow_le hm.le
    have hmulq' : m * (qtail * Real.exp (kexp * (j : ℝ))) =
        (m * qtail) * Real.exp (kexp * (j : ℝ)) := by ring
    have hmaxq : m * qtail ≤ Bmass := by
      have hinner : m * qtail ≤ max 1 (m * qtail) := le_max_right _ _
      have hmiddle : max 1 (m * qtail) ≤ Bmass := by
        dsimp [Bmass]
        exact le_max_right _ _
      exact le_trans hinner hmiddle
    have hqm_le : m * qtail ^ (R0 j) ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
      rw [hmulq'] at hmulq
      exact hmulq.trans (mul_le_mul_of_nonneg_right hmaxq (Real.exp_pos _).le)
    have h1_le : 1 ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ Bmass * Real.exp (kexp * (j : ℝ)) :=
            mul_le_mul hBmass_ge_one hExp_ge_one zero_le_one hBmass_nonneg
    have hA_le : 2 * m / (1 - η) ≤ Bmass * Real.exp (kexp * (j : ℝ)) := by
      calc 2 * m / (1 - η) ≤ Bmass := hBmass_ge_A
        _ = Bmass * 1 := (mul_one Bmass).symm
        _ ≤ Bmass * Real.exp (kexp * (j : ℝ)) :=
            mul_le_mul_of_nonneg_left hExp_ge_one hBmass_nonneg
    have hinner_le : max 1 (m * qtail ^ (R0 j)) ≤
        Bmass * Real.exp (kexp * (j : ℝ)) := max_le h1_le hqm_le
    dsimp [Cmass]
    exact max_le hA_le hinner_le
  have hQc_zero' : Tendsto (fun j : ℕ => (urnTrajectory ρ hρ ν).real
      {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
        urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))}) atTop (𝓝 0) := by
    simpa [M, R0, R2] using hQc_zero
  have hE1_summ : Summable fun j : ℕ =>
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (n j)} := by
    simpa [M, n] using
      dyadic_rootLoopCount_tail_summable ρ hρ ν hν0 hmean hsecond hmean_top hsecond_top
        hm hcrit hν_summ hρν hαt ht1m htsq htge1 hδ
  have hE1_zero : Tendsto (fun j : ℕ =>
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (n j)}) atTop (𝓝 0) :=
    hE1_summ.tendsto_atTop_zero
  have hHpos_nat : ∀ j : ℕ, 0 < H j := fun j => dyadicPow_pos (1 / 2 - 8 * δ) j
  have hR2pos_nat : ∀ j : ℕ, 0 < R2 j := fun j => dyadicPow_pos (1 / 2 + 3 * δ) j
  have hn_pos : ∀ j : ℕ, (0 : ℝ) < (n j : ℝ) := by
    intro j
    have : 0 < n j := by dsimp [n]; positivity
    exact_mod_cast this
  have hHR_bound : ∀ j : ℕ,
      ((((H j + 1 : ℕ)) : ℝ) * (R2 j : ℝ)) / (n j : ℝ) ≤
        2 * Real.exp (-((5 * δ * Real.log 2) * (j : ℝ))) := by
    intro j
    have hH_ge1 : (1 : ℝ) ≤ (H j : ℝ) := by
      have : 1 ≤ H j := hHpos_nat j
      exact_mod_cast this
    have hH_plus_le : (((H j + 1 : ℕ)) : ℝ) ≤ 2 * (H j : ℝ) := by
      have hnat : H j + 1 ≤ 2 * H j := by
        have := hHpos_nat j
        omega
      exact_mod_cast hnat
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hH_upper : (H j : ℝ) ≤ Real.exp (Real.log 2 * ((1 / 2 - 8 * δ) * (j : ℝ))) := by
      have hfloor : (Nat.floor ((1 / 2 - 8 * δ) * (j : ℝ)) : ℝ) ≤
          (1 / 2 - 8 * δ) * (j : ℝ) := by
        apply Nat.floor_le
        have : 0 ≤ (1 / 2 - 8 * δ : ℝ) := by linarith
        positivity
      have hcast : (H j : ℝ) =
          (2 : ℝ) ^ Nat.floor ((1 / 2 - 8 * δ) * (j : ℝ)) :=
        dyadicPow_cast (1 / 2 - 8 * δ) j
      rw [hcast]
      exact (real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2) _).trans_le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfloor hlog2pos.le))
    have hR2_upper : (R2 j : ℝ) ≤
        Real.exp (Real.log 2 * ((1 / 2 + 3 * δ) * (j : ℝ))) := by
      have hfloor : (Nat.floor ((1 / 2 + 3 * δ) * (j : ℝ)) : ℝ) ≤
          (1 / 2 + 3 * δ) * (j : ℝ) := by
        apply Nat.floor_le
        positivity
      have hcast : (R2 j : ℝ) =
          (2 : ℝ) ^ Nat.floor ((1 / 2 + 3 * δ) * (j : ℝ)) :=
        dyadicPow_cast (1 / 2 + 3 * δ) j
      rw [hcast]
      exact (real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2) _).trans_le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfloor hlog2pos.le))
    have hncast : (n j : ℝ) = Real.exp (Real.log 2 * (j : ℝ)) := by
      have : (n j : ℝ) = (2 : ℝ) ^ j := by simp [n]
      rw [this]
      exact real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2) j
    have hHposR : 0 < (H j : ℝ) := by exact_mod_cast hHpos_nat j
    have hR2posR : 0 < (R2 j : ℝ) := by exact_mod_cast hR2pos_nat j
    have hprod_bound : (H j : ℝ) * (R2 j : ℝ) / (n j : ℝ) ≤
        Real.exp (-((5 * δ * Real.log 2) * (j : ℝ))) := by
      calc (H j : ℝ) * (R2 j : ℝ) / (n j : ℝ)
          ≤ (Real.exp (Real.log 2 * ((1 / 2 - 8 * δ) * (j : ℝ))) *
              Real.exp (Real.log 2 * ((1 / 2 + 3 * δ) * (j : ℝ)))) /
              Real.exp (Real.log 2 * (j : ℝ)) := by
              rw [hncast]
              exact div_le_div_of_nonneg_right
                (mul_le_mul hH_upper hR2_upper hR2posR.le (Real.exp_pos _).le)
                (Real.exp_pos _).le
        _ = Real.exp (Real.log 2 * ((1 / 2 - 8 * δ) * (j : ℝ)) +
              Real.log 2 * ((1 / 2 + 3 * δ) * (j : ℝ)) -
              Real.log 2 * (j : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_sub]
        _ = Real.exp (-((5 * δ * Real.log 2) * (j : ℝ))) := by
              congr 1
              ring
    calc ((((H j + 1 : ℕ)) : ℝ) * (R2 j : ℝ)) / (n j : ℝ)
        = ((((H j + 1 : ℕ)) : ℝ) / (H j : ℝ)) *
            ((H j : ℝ) * (R2 j : ℝ) / (n j : ℝ)) := by
            field_simp [ne_of_gt hHposR, ne_of_gt (hn_pos j)]
      _ ≤ 2 * Real.exp (-((5 * δ * Real.log 2) * (j : ℝ))) := by
            have hratio : (((H j + 1 : ℕ)) : ℝ) / (H j : ℝ) ≤ 2 := by
              rw [div_le_iff₀ hHposR]
              exact hH_plus_le
            exact mul_le_mul hratio hprod_bound
              (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hR2posR.le) (hn_pos j).le)
              (by norm_num)
  let rrate : ℝ := (39 * δ / 8) * Real.log 2
  have hrrate_pos : 0 < rrate := by
    dsimp [rrate]
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let constRate : ℝ := 4 * C * (1 + 1 / c1) * Bmass
  have hfirst_zero : Tendsto (fun j : ℕ =>
      (2 * C * (1 + 1 / c1) * ((((H j + 1 : ℕ)) : ℝ)) *
        (Cmass j * (R2 j : ℝ))) / (n j : ℝ)) atTop (𝓝 0) := by
    have hbound_ev : ∀ᶠ j : ℕ in atTop,
        (2 * C * (1 + 1 / c1) * ((((H j + 1 : ℕ)) : ℝ)) *
          (Cmass j * (R2 j : ℝ))) / (n j : ℝ) ≤
          constRate * Real.exp (-(rrate * (j : ℝ))) := by
      filter_upwards with j
      have hCb := hCmass_bound j
      have hHR := hHR_bound j
      have hCnn := hCmass_nonneg j
      have hnonneg_const : 0 ≤ 2 * C * (1 + 1 / c1) := by
        have hc1inv : 0 ≤ 1 / c1 := by positivity
        positivity
      have hH1nn : 0 ≤ ((((H j + 1 : ℕ)) : ℝ)) := Nat.cast_nonneg _
      have hR2nn : 0 ≤ (R2 j : ℝ) := Nat.cast_nonneg _
      have hstep1 :
          (2 * C * (1 + 1 / c1) * ((((H j + 1 : ℕ)) : ℝ)) *
            (Cmass j * (R2 j : ℝ))) / (n j : ℝ) =
          (2 * C * (1 + 1 / c1)) *
            (((((H j + 1 : ℕ)) : ℝ) * (R2 j : ℝ)) / (n j : ℝ)) * Cmass j := by
        have hnne : (n j : ℝ) ≠ 0 := ne_of_gt (hn_pos j)
        field_simp [hnne]
      have hstep2 :
          (2 * C * (1 + 1 / c1)) *
            (((((H j + 1 : ℕ)) : ℝ) * (R2 j : ℝ)) / (n j : ℝ)) * Cmass j ≤
          (2 * C * (1 + 1 / c1)) *
            (2 * Real.exp (-((5 * δ * Real.log 2) * (j : ℝ)))) *
            (Bmass * Real.exp (kexp * (j : ℝ))) := by
        have hprod_nn : 0 ≤ ((((H j + 1 : ℕ)) : ℝ) * (R2 j : ℝ)) / (n j : ℝ) :=
          div_nonneg (mul_nonneg hH1nn hR2nn) (hn_pos j).le
        have h1 : (2 * C * (1 + 1 / c1)) *
              (((((H j + 1 : ℕ)) : ℝ) * (R2 j : ℝ)) / (n j : ℝ)) ≤
            (2 * C * (1 + 1 / c1)) *
              (2 * Real.exp (-((5 * δ * Real.log 2) * (j : ℝ)))) :=
          mul_le_mul_of_nonneg_left hHR hnonneg_const
        exact mul_le_mul h1 hCb hCnn (by positivity)
      have hexp_eq :
          Real.exp (-((5 * δ * Real.log 2) * (j : ℝ))) *
            Real.exp (kexp * (j : ℝ)) =
          Real.exp (-(rrate * (j : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [rrate, kexp]
        ring
      calc (2 * C * (1 + 1 / c1) * ((((H j + 1 : ℕ)) : ℝ)) *
            (Cmass j * (R2 j : ℝ))) / (n j : ℝ)
          = (2 * C * (1 + 1 / c1)) *
              (((((H j + 1 : ℕ)) : ℝ) * (R2 j : ℝ)) / (n j : ℝ)) * Cmass j := hstep1
        _ ≤ (2 * C * (1 + 1 / c1)) *
              (2 * Real.exp (-((5 * δ * Real.log 2) * (j : ℝ)))) *
              (Bmass * Real.exp (kexp * (j : ℝ))) := hstep2
        _ = constRate * Real.exp (-(rrate * (j : ℝ))) := by
            dsimp [constRate]
            calc (2 * C * (1 + 1 / c1)) *
                  (2 * Real.exp (-((5 * δ * Real.log 2) * (j : ℝ)))) *
                  (Bmass * Real.exp (kexp * (j : ℝ)))
                = (4 * C * (1 + 1 / c1) * Bmass) *
                    (Real.exp (-((5 * δ * Real.log 2) * (j : ℝ))) *
                      Real.exp (kexp * (j : ℝ))) := by ring
              _ = (4 * C * (1 + 1 / c1) * Bmass) *
                    Real.exp (-(rrate * (j : ℝ))) := by rw [hexp_eq]
    have hzero := (summable_exp_neg_mul hrrate_pos).mul_left constRate |>.tendsto_atTop_zero
    have hzero' : Tendsto (fun j : ℕ =>
        constRate * Real.exp (-(rrate * (j : ℝ)))) atTop (𝓝 0) := by
      simpa [neg_mul] using hzero
    have hnumnn : ∀ j : ℕ, 0 ≤
        (2 * C * (1 + 1 / c1) * ((((H j + 1 : ℕ)) : ℝ)) *
          (Cmass j * (R2 j : ℝ))) := by
      intro j
      have hc1inv : 0 ≤ 1 / c1 := by positivity
      have h1 : 0 ≤ 2 * C * (1 + 1 / c1) := by positivity
      have h2 : 0 ≤ ((((H j + 1 : ℕ)) : ℝ)) := Nat.cast_nonneg _
      have h3 : 0 ≤ Cmass j * (R2 j : ℝ) :=
        mul_nonneg (hCmass_nonneg j) (Nat.cast_nonneg _)
      exact mul_nonneg (mul_nonneg h1 h2) h3
    exact squeeze_zero'
      (Eventually.of_forall fun j => div_nonneg (hnumnn j) (hn_pos j).le)
      hbound_ev hzero'
  have hInt_bound_ev : ∀ᶠ j : ℕ in atTop,
      (∫⁻ U, ((((Finset.range (n j)).filter fun t =>
          walkerDepth (simTBRW U t) < H j).card : ℕ) : ℝ≥0∞)
          ∂(urnArrayMeasure ρ hρ ν)).toReal ≤
        (2 * C * (1 + 1 / c1) * ((((H j + 1 : ℕ)) : ℝ)) *
          (Cmass j * (R2 j : ℝ))) +
        (n j : ℝ) * (urnTrajectory ρ hρ ν).real
          {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
            urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} +
        (n j : ℝ) * (urnArrayMeasure ρ hρ ν).real
          {U : List ℕ → ℕ → UrnState × ℕ |
            rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (n j)} := by
    filter_upwards [hR0R2_ev] with j hR0R2j
    have hintegral := lintegral_occupation_le ρ hρ ν hν_summ hρν
      htge1 hCge1 hrow hmean hmean_top hm
      (M := M j) (R2 := R2 j) (R0 := R0 j) (H := H j) (n := n j)
      (c1 := c1) (Cmass := Cmass j)
      hR0R2j (hR01 j) hc1pos hηlt1 (hCmass_nonneg j) (hCmass_big j) (hCmass_base j)
    let A0 : ℝ := 2 * C * (1 + 1 / c1) * ((((H j + 1 : ℕ)) : ℝ)) *
      (Cmass j * (R2 j : ℝ))
    have hA0_nn : 0 ≤ A0 := by
      have hc1inv : 0 ≤ 1 / c1 := by positivity
      dsimp [A0]
      have hH1nn : 0 ≤ ((((H j + 1 : ℕ)) : ℝ)) := Nat.cast_nonneg _
      have hR2nn : 0 ≤ (R2 j : ℝ) := Nat.cast_nonneg _
      positivity
    let Qset : Set (ℕ → UrnState × ℕ) :=
      {x | goodColor x (R0 j) c1 (R2 j) ∧
        urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ)}
    let E1set : Set (List ℕ → ℕ → UrnState × ℕ) :=
      {U | rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (n j)}
    have hfin_rhs : ENNReal.ofReal A0 +
        ENNReal.ofReal (n j : ℝ) * (urnTrajectory ρ hρ ν) Qsetᶜ +
        ENNReal.ofReal (n j : ℝ) * (urnArrayMeasure ρ hρ ν) E1set ≠ ⊤ := by
      repeat rw [ENNReal.add_ne_top]
      refine ⟨⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _)⟩, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
    have hto := ENNReal.toReal_mono hfin_rhs hintegral
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
          ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_ofReal hA0_nn, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Nat.cast_nonneg _)] at hto
    have hQc_eq : (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
          urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} =
        ((urnTrajectory ρ hρ ν) Qsetᶜ).toReal := by
      rw [measureReal_def]
      have hset : {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
          urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} = Qsetᶜ := by
        ext x
        simp [Qset]
      rw [hset]
    have hE1_eq : (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (n j)} =
        ((urnArrayMeasure ρ hρ ν) E1set).toReal := by
      rw [measureReal_def]
    rw [← hQc_eq, ← hE1_eq] at hto
    simpa only [A0] using hto
  have hRHS_zero : Tendsto (fun j : ℕ =>
      (2 * C * (1 + 1 / c1) * ((((H j + 1 : ℕ)) : ℝ)) *
        (Cmass j * (R2 j : ℝ))) / (n j : ℝ) +
        (urnTrajectory ρ hρ ν).real
          {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
            urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} +
        (urnArrayMeasure ρ hρ ν).real
          {U : List ℕ → ℕ → UrnState × ℕ |
            rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (n j)})
      atTop (𝓝 0) := by
    have hsum := (hfirst_zero.add hQc_zero').add hE1_zero
    simpa [add_assoc] using hsum
  have hpoint_div : ∀ᶠ j : ℕ in atTop,
      (∫⁻ U, ((((Finset.range (n j)).filter fun t =>
          walkerDepth (simTBRW U t) < H j).card : ℕ) : ℝ≥0∞)
          ∂(urnArrayMeasure ρ hρ ν)).toReal / (n j : ℝ) ≤
        (2 * C * (1 + 1 / c1) * ((((H j + 1 : ℕ)) : ℝ)) *
          (Cmass j * (R2 j : ℝ))) / (n j : ℝ) +
        (urnTrajectory ρ hρ ν).real
          {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
            urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} +
        (urnArrayMeasure ρ hρ ν).real
          {U : List ℕ → ℕ → UrnState × ℕ |
            rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (n j)} := by
    filter_upwards [hInt_bound_ev] with j hj
    have hnR : 0 < (n j : ℝ) := hn_pos j
    have hdiv := div_le_div_of_nonneg_right hj hnR.le
    have hrhs_eq :
        ((2 * C * (1 + 1 / c1) * ((((H j + 1 : ℕ)) : ℝ)) *
            (Cmass j * (R2 j : ℝ))) +
          (n j : ℝ) * (urnTrajectory ρ hρ ν).real
            {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
              urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} +
          (n j : ℝ) * (urnArrayMeasure ρ hρ ν).real
            {U : List ℕ → ℕ → UrnState × ℕ |
              rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (n j)}) / (n j : ℝ) =
        (2 * C * (1 + 1 / c1) * ((((H j + 1 : ℕ)) : ℝ)) *
          (Cmass j * (R2 j : ℝ))) / (n j : ℝ) +
        (urnTrajectory ρ hρ ν).real
          {x : ℕ → UrnState × ℕ | ¬ (goodColor x (R0 j) c1 (R2 j) ∧
            urnZeroTime x (urnStopIndex x (M j)) ≤ (R2 j : WithTop ℕ))} +
        (urnArrayMeasure ρ hρ ν).real
          {U : List ℕ → ℕ → UrnState × ℕ |
            rootStopIndex U (M j) ≤ rootLoopCount (simTBRW U) (n j)} := by
      field_simp [ne_of_gt hnR]
    exact hdiv.trans_eq hrhs_eq
  have hsqueeze := squeeze_zero'
    (Eventually.of_forall fun j => div_nonneg ENNReal.toReal_nonneg (hn_pos j).le)
    hpoint_div hRHS_zero
  simpa [H, n] using hsqueeze


private lemma sum_measureReal_walkerDepth_eq_lintegral
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (n H : ℕ) :
    (∑ t ∈ Finset.range n,
      (tbrwTrajectory ρ ν).real
        {x : ℕ → TBRWState | walkerDepth (x t) < H}) =
      (∫⁻ U : List ℕ → ℕ → UrnState × ℕ,
        ((((Finset.range n).filter fun t =>
          walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞)
        ∂(urnArrayMeasure ρ hρ ν)).toReal := by
  classical
  let μU := urnArrayMeasure ρ hρ ν
  let μT := tbrwTrajectory ρ ν
  have hEventT_meas : ∀ t : ℕ, MeasurableSet {x : ℕ → TBRWState |
      walkerDepth (x t) < H} := by
    intro t
    have hw : Measurable fun x : ℕ → TBRWState => walkerDepth (x t) :=
      (measurable_from_top (f := fun s : TBRWState => walkerDepth s)).comp
        (measurable_pi_apply t)
    exact measurableSet_lt hw measurable_const
  have hEventU_meas : ∀ t : ℕ, MeasurableSet {U : List ℕ → ℕ → UrnState × ℕ |
      walkerDepth (simTBRW U t) < H} := by
    intro t
    have hw : Measurable fun U : List ℕ → ℕ → UrnState × ℕ =>
        walkerDepth (simTBRW U t) :=
      (measurable_from_top (f := fun s : TBRWState => walkerDepth s)).comp
        ((measurable_pi_apply t).comp measurable_simTBRW)
    exact measurableSet_lt hw measurable_const
  have hcard_eq : ∀ U : List ℕ → ℕ → UrnState × ℕ,
      ((((Finset.range n).filter fun t =>
          walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) =
        ∑ t ∈ Finset.range n,
          ({U' : List ℕ → ℕ → UrnState × ℕ |
            walkerDepth (simTBRW U' t) < H}.indicator
              (fun _ => (1 : ℝ≥0∞)) U) := by
    intro U
    classical
    let p : ℕ → Prop := fun t => walkerDepth (simTBRW U t) < H
    calc ((((Finset.range n).filter p).card : ℕ) : ℝ≥0∞)
        = ∑ t ∈ (Finset.range n).filter p, (1 : ℝ≥0∞) := by simp
      _ = ∑ t ∈ Finset.range n, if p t then (1 : ℝ≥0∞) else 0 := by
          rw [Finset.sum_filter]
      _ = ∑ t ∈ Finset.range n,
            ({U' : List ℕ → ℕ → UrnState × ℕ |
              walkerDepth (simTBRW U' t) < H}.indicator
                (fun _ => (1 : ℝ≥0∞)) U) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hpt : p t
          · have hmem : U ∈ {U' : List ℕ → ℕ → UrnState × ℕ |
                walkerDepth (simTBRW U' t) < H} := hpt
            simp [hpt, hmem]
          · have hnot : U ∉ {U' : List ℕ → ℕ → UrnState × ℕ |
                walkerDepth (simTBRW U' t) < H} := hpt
            simp [hpt, hnot]
  have hterm_eq : ∀ t : ℕ, μU {U : List ℕ → ℕ → UrnState × ℕ |
        walkerDepth (simTBRW U t) < H} =
      ENNReal.ofReal (μT.real {x : ℕ → TBRWState | walkerDepth (x t) < H}) := by
    intro t
    have hmeas_eq : μU {U : List ℕ → ℕ → UrnState × ℕ |
        walkerDepth (simTBRW U t) < H} =
        μT {x : ℕ → TBRWState | walkerDepth (x t) < H} := by
      dsimp [μU, μT]
      rw [← simTBRW_law ρ hρ ν]
      exact (Measure.map_apply measurable_simTBRW (hEventT_meas t)).symm
    rw [hmeas_eq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hInt_eq :
      ∫⁻ U, ((((Finset.range n).filter fun t =>
          walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) ∂μU =
        ∑ t ∈ Finset.range n,
          ENNReal.ofReal (μT.real {x : ℕ → TBRWState |
            walkerDepth (x t) < H}) := by
    calc ∫⁻ U, ((((Finset.range n).filter fun t =>
            walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞) ∂μU
        = ∫⁻ U, ∑ t ∈ Finset.range n,
            ({U' : List ℕ → ℕ → UrnState × ℕ |
              walkerDepth (simTBRW U' t) < H}.indicator
                (fun _ => (1 : ℝ≥0∞)) U) ∂μU := by
            refine lintegral_congr fun U => hcard_eq U
      _ = ∑ t ∈ Finset.range n,
            ∫⁻ U, ({U' : List ℕ → ℕ → UrnState × ℕ |
              walkerDepth (simTBRW U' t) < H}.indicator
                (fun _ => (1 : ℝ≥0∞)) U) ∂μU := by
            exact lintegral_finsetSum (Finset.range n) (fun t _ =>
              measurable_const.indicator (hEventU_meas t))
      _ = ∑ t ∈ Finset.range n,
            μU {U : List ℕ → ℕ → UrnState × ℕ |
              walkerDepth (simTBRW U t) < H} := by
            refine Finset.sum_congr rfl fun t _ => ?_
            exact lintegral_indicator_one (hEventU_meas t)
      _ = ∑ t ∈ Finset.range n,
            ENNReal.ofReal (μT.real {x : ℕ → TBRWState |
              walkerDepth (x t) < H}) := by
            refine Finset.sum_congr rfl fun t _ => hterm_eq t
  have hto := congrArg ENNReal.toReal hInt_eq
  rw [ENNReal.toReal_sum (fun t _ => ENNReal.ofReal_ne_top)] at hto
  have hto' : (∫⁻ U : List ℕ → ℕ → UrnState × ℕ,
        ((((Finset.range n).filter fun t =>
          walkerDepth (simTBRW U t) < H).card : ℕ) : ℝ≥0∞)
        ∂(urnArrayMeasure ρ hρ ν)).toReal =
      ∑ t ∈ Finset.range n,
        μT.real {x : ℕ → TBRWState | walkerDepth (x t) < H} := by
    rw [hto]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact ENNReal.toReal_ofReal measureReal_nonneg
  exact hto'.symm

set_option maxHeartbeats 3000000 in
/-- **Occupation-time Cesàro bound along dyadic scales.** For every `δ > 0` small
enough, the expected fraction of times `< 2^j` at which the walker has depth
`< (2^j)^(1/2 - 8δ)` tends to zero. This is the occupation-time estimate (Step 5B)
towards the lower half of `Question_1_5_walker_depth`. -/
private theorem dyadic_occupation_cesaro_tendsto_zero
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (hν0 : ν 0 < 1)
    {m m₂ : ℝ} (hmean : (leafMean ν).toReal = m)
    (hsecond : (leafSecondMoment ν).toReal = m₂)
    (hmean_top : leafMean ν ≠ ⊤) (hsecond_top : leafSecondMoment ν ≠ ⊤)
    (hm : 0 < m) (hcrit : ρ = 1 + 2 * m)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {δ : ℝ} (hδ : 0 < δ) (hδlt : δ < 1 / 16) :
    Tendsto (fun j : ℕ =>
      (1 / (((2 ^ j : ℕ)) : ℝ)) *
        ∑ t ∈ Finset.range (2 ^ j),
          (tbrwTrajectory ρ ν).real
            {x : ℕ → TBRWState |
              walkerDepth (x t) < dyadicPow (1 / 2 - 8 * δ) j})
      atTop (𝓝 0) := by
  have h := dyadic_occupation_expectation_tendsto_zero ρ hρ ν hν0 hmean hsecond
    hmean_top hsecond_top hm hcrit hν_summ hρν hδ hδlt
  have hfun : (fun j : ℕ =>
      (1 / (((2 ^ j : ℕ)) : ℝ)) *
        ∑ t ∈ Finset.range (2 ^ j),
          (tbrwTrajectory ρ ν).real
            {x : ℕ → TBRWState |
              walkerDepth (x t) < dyadicPow (1 / 2 - 8 * δ) j}) =
      fun j : ℕ =>
        (∫⁻ U : List ℕ → ℕ → UrnState × ℕ,
          ((((Finset.range (2 ^ j)).filter fun t =>
            walkerDepth (simTBRW U t) < dyadicPow (1 / 2 - 8 * δ) j).card : ℕ) : ℝ≥0∞)
          ∂(urnArrayMeasure ρ hρ ν)).toReal / (((2 ^ j : ℕ)) : ℝ) := by
    funext j
    rw [sum_measureReal_walkerDepth_eq_lintegral ρ hρ ν (2 ^ j)
      (dyadicPow (1 / 2 - 8 * δ) j)]
    ring
  rw [hfun]
  exact h

end EJP.P25_EJP1460
