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

end EJP.P25_EJP1460
