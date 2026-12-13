module

public import EJP.P25_EJP1460.UrnSpectral

/-!
# TBRW Urn Growth, Color Counts `N_ℓ`, and Draw Counts `Y_k^i`

Formalizes the urn growth operation `addColors`, the urn step and trajectory
(`urnStepPMF`, `urnTrajectory`), the color-count process `urnColorsAtZeroTime`
(`N_ℓ`), the draw-count process `urnDrawCountAtZeroTime` (`Y_k^i`), and the
negative-binomial law `urnYLaw` (using `negBinomPMF`) for Lemma 3.2 /
Corollary 3.5 of Blanc-Renaudie–Cazaux–Conchon-Kerjan–Lions–Singh (EJP 2026).
-/

public section

namespace EJP.P25_EJP1460

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

/-! ### Urn growth (`addColors`) and weight/draw identities -/

/-- Add `j` new colors (each of weight `1`) to an urn state `u`. -/
@[expose] def addColors (j : ℕ) (u : UrnState) : UrnState where
  colors := u.colors + j
  one_le := by have := u.one_le; omega

@[simp] theorem addColors_colors (j : ℕ) (u : UrnState) :
    (addColors j u).colors = u.colors + j := rfl

@[simp] theorem addColors_zero (u : UrnState) : addColors 0 u = u := by
  cases u
  simp [addColors]

theorem addColors_add (j k : ℕ) (u : UrnState) :
    addColors k (addColors j u) = addColors (j + k) u := by
  cases u
  simp [addColors, Nat.add_assoc]

theorem urnWeight_addColors_castLE (ρ : ℝ) (j : ℕ) (u : UrnState) (i : Fin u.colors) :
    urnWeight ρ (addColors j u) (Fin.castLE (Nat.le_add_right u.colors j) i) =
      urnWeight ρ u i := rfl

theorem urnWeight_addColors_new (ρ : ℝ) (j : ℕ) (u : UrnState)
    (i : Fin (addColors j u).colors) (hi : u.colors ≤ i.val) :
    urnWeight ρ (addColors j u) i = 1 := by
  have hu : 1 ≤ u.colors := u.one_le
  have hne : i.val ≠ 0 := by omega
  simp [urnWeight, urnWeightNat, hne]

theorem urnTotal_addColors (ρ : ℝ) (j : ℕ) (u : UrnState) :
    urnTotal ρ (addColors j u) = urnTotal ρ u + j := by
  have hu : 1 ≤ u.colors := u.one_le
  simp only [urnTotal, addColors_colors]
  have hcast : ((u.colors + j - 1 : ℕ) : ℝ≥0∞) =
      ((u.colors - 1 : ℕ) : ℝ≥0∞) + (j : ℝ≥0∞) := by
    have hsub : u.colors + j - 1 = (u.colors - 1) + j := by omega
    rw [hsub, Nat.cast_add]
  rw [hcast, add_assoc]

theorem urnDraw_zero_addColors (ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) (u : UrnState) :
    urnDraw ρ hρ (addColors j u) ⟨0, by have := (addColors j u).one_le; omega⟩ =
      ENNReal.ofReal ρ / (urnTotal ρ u + j) := by
  rw [urnDraw_zero, urnTotal_addColors]

/-- In any urn state `u` with `0 < ρ`, drawing color `0` is `ρ` times as likely
as drawing any given non-zero color `i`. -/
theorem urnDraw_zero_eq_mul_nonroot (ρ : ℝ) (hρ : 0 < ρ) (u : UrnState)
    (i : Fin u.colors) (hi : i.val ≠ 0) :
    urnDraw ρ hρ u ⟨0, by have := u.one_le; omega⟩ =
      ENNReal.ofReal ρ * urnDraw ρ hρ u i := by
  rw [urnDraw_zero, urnDraw, PMF.normalize_apply]
  have hwi : urnWeight ρ u i = 1 := by simp [urnWeight, urnWeightNat, hi]
  have ht : (∑' x, urnWeight ρ u x) = urnTotal ρ u := by
    rw [tsum_fintype, sum_urnWeight]
  rw [hwi, ht, div_eq_mul_inv, one_mul]

/-- Conditional on drawing either color `0` or a fixed non-zero color `i`,
color `0` is drawn with probability `ρ / (1 + ρ)`. -/
theorem urnDraw_cond_zero_over_pair {ρ : ℝ} (hρ : 0 < ρ) (u : UrnState)
    (i : Fin u.colors) (hi : i.val ≠ 0) :
    urnDraw ρ hρ u ⟨0, by have := u.one_le; omega⟩ /
        (urnDraw ρ hρ u ⟨0, by have := u.one_le; omega⟩ + urnDraw ρ hρ u i) =
      ENNReal.ofReal (ρ / (1 + ρ)) := by
  have hdi_pos : 0 < urnDraw ρ hρ u i := by
    rw [urnDraw, PMF.normalize_apply]
    have hwi : urnWeight ρ u i = 1 := by simp [urnWeight, urnWeightNat, hi]
    have ht : (∑' x, urnWeight ρ u x) = urnTotal ρ u := by
      rw [tsum_fintype, sum_urnWeight]
    rw [hwi, ht, one_mul]
    exact ENNReal.inv_pos.mpr
      ((ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.natCast_lt_top _⟩).ne)
  have hdi_ne_top : urnDraw ρ hρ u i ≠ ⊤ := PMF.apply_ne_top _ _
  rw [urnDraw_zero_eq_mul_nonroot ρ hρ u i hi]
  have hadd : ENNReal.ofReal ρ * urnDraw ρ hρ u i + urnDraw ρ hρ u i =
      (ENNReal.ofReal ρ + 1) * urnDraw ρ hρ u i := by ring
  rw [hadd, ENNReal.mul_div_mul_right _ _ hdi_pos.ne' hdi_ne_top]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hρ.le zero_le_one,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1; ring

/-! ### Urn step PMF, trajectory, `N_ℓ`, and `Y_k^i` -/

instance : MeasurableSpace UrnState := ⊤
instance : DiscreteMeasurableSpace UrnState := ⟨fun _ => trivial⟩
instance : MeasurableSingletonClass UrnState := ⟨fun _ => trivial⟩

/-- Initial urn state containing only color `0` (with weight `ρ`). -/
@[expose] def initialUrn : UrnState where
  colors := 1
  one_le := le_rfl

/-- One step of the TBRW urn: add `j ~ ν` new colors to `u`, then draw a ball
according to `urnDraw ρ hρ (addColors j u)` and return `(updatedUrn, drawnColor)`. -/
@[expose] noncomputable def urnStepPMF (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (u : UrnState) : PMF (UrnState × ℕ) :=
  ν.bind fun j =>
    (urnDraw ρ hρ (addColors j u)).map fun i => (addColors j u, i.val)

/-- Markov kernel for the urn process on `UrnState × ℕ`. -/
@[expose] noncomputable def urnStepKernel (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    Kernel (UrnState × ℕ) (UrnState × ℕ) where
  toFun p := (urnStepPMF ρ hρ ν p.1).toMeasure
  measurable' :=
    (measurable_from_top (f := fun u : UrnState => (urnStepPMF ρ hρ ν u).toMeasure)).comp
      measurable_fst

instance (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    IsMarkovKernel (urnStepKernel ρ hρ ν) :=
  ⟨fun p => by change IsProbabilityMeasure (urnStepPMF ρ hρ ν p.1).toMeasure; infer_instance⟩

/-- Adapted kernel family for `Kernel.trajMeasure`. -/
@[expose] noncomputable def urnFamily (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, UrnState × ℕ) (UrnState × ℕ) :=
  (urnStepKernel ρ hρ ν).comap
    (fun f : Π _ : Finset.Iic n, UrnState × ℕ => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

instance (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (n : ℕ) :
    IsMarkovKernel (urnFamily ρ hρ ν n) := by
  unfold urnFamily
  infer_instance

/-- Law on `ℕ → UrnState × ℕ` of the TBRW urn starting at `s₀`. -/
@[expose] noncomputable def urnTrajectoryFrom (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (s₀ : UrnState × ℕ) : Measure (ℕ → UrnState × ℕ) :=
  Kernel.trajMeasure (κ := urnFamily ρ hρ ν) (Measure.dirac s₀)

/-- Law on `ℕ → UrnState × ℕ` of the TBRW urn starting at `(initialUrn, 0)`. -/
@[expose] noncomputable def urnTrajectory (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    Measure (ℕ → UrnState × ℕ) :=
  urnTrajectoryFrom ρ hρ ν (initialUrn, 0)

/-- Number of times color `0` has been drawn in steps `1, ..., n`. -/
@[expose] noncomputable def urnZeroCount (x : ℕ → UrnState × ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter fun m => (x m).2 = 0).card

@[simp] theorem urnZeroCount_zero (x : ℕ → UrnState × ℕ) : urnZeroCount x 0 = 0 := by
  simp [urnZeroCount]

theorem urnZeroCount_mono (x : ℕ → UrnState × ℕ) : Monotone (urnZeroCount x) := by
  classical
  intro n m hnm
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hnm))

/-- First time `n` at which color `0` has been drawn `k` times (`⊤` if never). -/
@[expose] noncomputable def urnZeroTime (x : ℕ → UrnState × ℕ) (k : ℕ) : WithTop ℕ := by
  classical
  exact if h : ∃ n, urnZeroCount x n = k then (Nat.find h : WithTop ℕ) else ⊤

theorem urnZeroTime_zero (x : ℕ → UrnState × ℕ) : urnZeroTime x 0 = 0 := by
  classical
  unfold urnZeroTime
  split_ifs with h
  · have hle : Nat.find h ≤ 0 := Nat.find_min' h (urnZeroCount_zero x)
    have hzero : Nat.find h = 0 := le_antisymm hle (Nat.zero_le _)
    simp [hzero]
  · exact absurd ⟨0, urnZeroCount_zero x⟩ h

/-- Number of non-zero colors present in the urn at the `k`-th draw of color `0` (`N_k`). -/
@[expose] noncomputable def urnColorsAtZeroTime (x : ℕ → UrnState × ℕ) (k : ℕ) : ℕ :=
  (x ((urnZeroTime x k).untopD 0)).1.colors - 1

/-- Number of times color `i` has been drawn in steps `1, ..., n`. -/
@[expose] noncomputable def urnColorCount (x : ℕ → UrnState × ℕ) (n i : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter fun m => (x m).2 = i).card

/-- Number of times color `i` has been drawn by the `k`-th draw of color `0` (`Y_k^i`). -/
@[expose] noncomputable def urnDrawCountAtZeroTime (x : ℕ → UrnState × ℕ) (k i : ℕ) : ℕ :=
  urnColorCount x ((urnZeroTime x k).untopD 0) i

@[simp] theorem urnDrawCountAtZeroTime_zero (x : ℕ → UrnState × ℕ) (i : ℕ) :
    urnDrawCountAtZeroTime x 0 i = 0 := by
  simp [urnDrawCountAtZeroTime, urnColorCount, urnZeroTime_zero]

/-! ### Negative-binomial law `urnYLaw` for `Y_k^i` and mean formulas -/

/-- Negative-binomial law of `Y_k^i` conditioned on `N_{ℓ - 1} < i ≤ N_ℓ`:
number of failures before `k - ℓ + 1` successes at success rate `ρ / (1 + ρ)`. -/
@[expose] noncomputable def urnYLaw (ρ : ℝ) (hρ : 0 < ρ) (k ℓ : ℕ) : PMF ℕ :=
  negBinomPMF (ρ / (1 + ρ)) (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity)) (k - ℓ)

@[simp] theorem urnYLaw_apply (ρ : ℝ) (hρ : 0 < ρ) (k ℓ m : ℕ) :
    urnYLaw ρ hρ k ℓ m =
      ENNReal.ofReal ((Nat.choose (m + (k - ℓ)) m : ℝ) *
        (ρ / (1 + ρ)) ^ (k - ℓ + 1) * (1 - ρ / (1 + ρ)) ^ m) :=
  negBinomPMF_apply _ _ _ _ _

theorem urnYLaw_tsum (ρ : ℝ) (hρ : 0 < ρ) (k ℓ : ℕ) :
    ∑' m : ℕ, urnYLaw ρ hρ k ℓ m = 1 :=
  negBinomPMF_tsum _ _ _ _

/-- Mean of `urnYLaw ρ hρ k ℓ`: `(k - ℓ + 1) / ρ`. -/
theorem urnYLaw_mean {ρ : ℝ} (hρ : 0 < ρ) (k ℓ : ℕ) :
    ∑' m : ℕ, (m : ℝ) * (urnYLaw ρ hρ k ℓ m).toReal =
      ((k - ℓ + 1 : ℕ) : ℝ) / ρ := by
  unfold urnYLaw
  exact negBinomPMF_mean_ratio hρ (k - ℓ)

/-- Expected number of new colors added in a single `urnStepPMF` transition equals the mean of `ν`. -/
theorem urnStepPMF_expected_newColors {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal) (u : UrnState) :
    ∑' p : UrnState × ℕ, ((p.1.colors - u.colors : ℕ) : ℝ) * (urnStepPMF ρ hρ ν u p).toReal =
      ∑' j : ℕ, (j : ℝ) * (ν j).toReal := by
  classical
  have hsingle : ∀ j : ℕ,
      ∑' i : Fin (addColors j u).colors,
        (((addColors j u).colors - u.colors : ℕ) : ℝ) *
          (ν j).toReal * (urnDraw ρ hρ (addColors j u) i).toReal =
        (j : ℝ) * (ν j).toReal := by
    intro j
    rw [tsum_fintype, ← Finset.mul_sum]
    have hsum1 : ∑ i : Fin (addColors j u).colors,
        (urnDraw ρ hρ (addColors j u) i).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
      have hts := (urnDraw ρ hρ (addColors j u)).tsum_coe
      rw [tsum_fintype] at hts
      rw [hts, ENNReal.toReal_one]
    rw [hsum1, mul_one]
    simp [addColors_colors]
  have hhas : HasSum (fun p : UrnState × ℕ =>
      ((p.1.colors - u.colors : ℕ) : ℝ) * (urnStepPMF ρ hρ ν u p).toReal)
      (∑' j : ℕ, (j : ℝ) * (ν j).toReal) := by
    let e : (Σ j : ℕ, Fin (addColors j u).colors) → UrnState × ℕ :=
      fun ⟨j, i⟩ => (addColors j u, i.val)
    have he_inj : Function.Injective e := by
      rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
      have h1 : (addColors j₁ u).colors = (addColors j₂ u).colors := congrArg (fun q => q.1.colors) h
      have hj : j₁ = j₂ := by simpa [addColors_colors] using h1
      subst hj
      have hv : i₁.val = i₂.val := congrArg Prod.snd h
      exact congrArg (Sigma.mk j₁) (Fin.ext hv)
    have hzero : ∀ p : UrnState × ℕ, p ∉ Set.range e →
        ((p.1.colors - u.colors : ℕ) : ℝ) * (urnStepPMF ρ hρ ν u p).toReal = 0 := by
      intro p hp
      have hsub : urnStepPMF ρ hρ ν u p = 0 := by
        unfold urnStepPMF
        rw [PMF.bind_apply]
        refine tsum_eq_zero_iff.mpr fun j => ?_
        have hm : (PMF.map (fun i : Fin (addColors j u).colors => (addColors j u, i.val))
            (urnDraw ρ hρ (addColors j u))) p = 0 := by
          rw [PMF.map_apply]
          refine tsum_eq_zero_iff.mpr fun i => ?_
          have hne : p ≠ (addColors j u, i.val) := fun h => hp ⟨⟨j, i⟩, h.symm⟩
          simp [hne]
        exact mul_eq_zero.mpr (Or.inr hm)
      simp [hsub]
    rw [← Function.Injective.hasSum_iff he_inj hzero]
    have hsigma : ∀ x : Σ j : ℕ, Fin (addColors j u).colors,
        (((e x).1.colors - u.colors : ℕ) : ℝ) * (urnStepPMF ρ hρ ν u (e x)).toReal =
          (x.1 : ℝ) * (ν x.1).toReal * (urnDraw ρ hρ (addColors x.1 u) x.2).toReal := by
      rintro ⟨j, i⟩
      have hj : (addColors j u).colors - u.colors = j := by simp [addColors_colors]
      have hpmf : urnStepPMF ρ hρ ν u (addColors j u, i.val) =
          ν j * urnDraw ρ hρ (addColors j u) i := by
        unfold urnStepPMF
        rw [PMF.bind_apply]
        refine (tsum_eq_single j fun j' hj' => ?_).trans ?_
        · have hne : ∀ i' : Fin (addColors j' u).colors,
              (addColors j' u, i'.val) ≠ (addColors j u, i.val) := by
            intro i' hi'
            apply hj'
            have hc := congrArg (fun q => q.1.colors) hi'
            simpa [addColors_colors] using hc
          refine mul_eq_zero.mpr (Or.inr ?_)
          rw [PMF.map_apply]
          refine tsum_eq_zero_iff.mpr fun i' => ?_
          rw [ite_eq_right]
          intro h
          exact absurd h (hne i').symm
        · congr 1
          rw [PMF.map_apply]
          refine (tsum_eq_single i fun i' hi' => ?_).trans ?_
          · have hne : (addColors j u, i.val) ≠ (addColors j u, i'.val) := by
              intro h
              apply hi'
              exact Fin.ext (congrArg Prod.snd h).symm
            simp [hne]
          · simp
      dsimp only [e]
      rw [hj, hpmf, ENNReal.toReal_mul, mul_assoc]
    have hsumm_sigma : Summable
        (fun x : Σ j : ℕ, Fin (addColors j u).colors =>
          (x.1 : ℝ) * (ν x.1).toReal * (urnDraw ρ hρ (addColors x.1 u) x.2).toReal) := by
      refine (summable_sigma_of_nonneg
        (fun ⟨j, i⟩ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg)).mpr
        ⟨fun j => (hasSum_fintype _).summable, ?_⟩
      refine hν.congr fun j => ?_
      have hs := hsingle j
      simp only [addColors_colors, Nat.add_sub_cancel_left] at hs
      exact hs.symm
    have hhas_sigma : HasSum
        (fun x : Σ j : ℕ, Fin (addColors j u).colors =>
          (x.1 : ℝ) * (ν x.1).toReal * (urnDraw ρ hρ (addColors x.1 u) x.2).toReal)
        (∑' j : ℕ, (j : ℝ) * (ν j).toReal) := by
      have hts := hsumm_sigma.tsum_sigma' (fun j => (hasSum_fintype _).summable)
      have hsum_j : (∑' j : ℕ, ∑' i : Fin (addColors j u).colors,
          (j : ℝ) * (ν j).toReal * (urnDraw ρ hρ (addColors j u) i).toReal) =
          ∑' j : ℕ, (j : ℝ) * (ν j).toReal := by
        refine tsum_congr fun j => ?_
        have hs := hsingle j
        simp only [addColors_colors, Nat.add_sub_cancel_left] at hs
        exact hs
      rw [← hsum_j, ← hts]
      exact hsumm_sigma.hasSum
    exact hhas_sigma.congr_fun hsigma
  exact hhas.tsum_eq

/-- Closed-form mean increment `E[N_ℓ - N_{ℓ-1}] = νMean * (ρ / (ρ - νMean)) ^ ℓ` (Lemma 3.2). -/
@[expose] noncomputable def urnDeltaNMean (ρ νMean : ℝ) (ℓ : ℕ) : ℝ :=
  νMean * (ρ / (ρ - νMean)) ^ ℓ

/-- Closed-form mean `E[N_k] = ∑_{ℓ=1}^k E[N_ℓ - N_{ℓ-1}]` (Lemma 3.2). -/
@[expose] noncomputable def urnNMean (ρ νMean : ℝ) (k : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 k, urnDeltaNMean ρ νMean ℓ

theorem urnDeltaNMean_one (ρ νMean : ℝ) :
    urnDeltaNMean ρ νMean 1 = νMean * (ρ / (ρ - νMean)) := by
  simp [urnDeltaNMean]

theorem urnDeltaNMean_succ (ρ νMean : ℝ) (ℓ : ℕ) :
    urnDeltaNMean ρ νMean (ℓ + 1) = (ρ / (ρ - νMean)) * urnDeltaNMean ρ νMean ℓ := by
  simp [urnDeltaNMean, pow_succ]
  ring

theorem urnNMean_sub (ρ νMean : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    urnNMean ρ νMean k - urnNMean ρ νMean (k - 1) = urnDeltaNMean ρ νMean k := by
  unfold urnNMean
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : k ∉ Finset.Icc 1 (k - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnot]
  ring

/-! ### Generating function identity (Proposition 3.4) -/

private lemma tsum_choose_add_pow_of_lt_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    Summable (fun r : ℕ => (Nat.choose (r + k) r : ℝ) * q ^ r) ∧
      ∑' r : ℕ, (Nat.choose (r + k) r : ℝ) * q ^ r = (1 - q)⁻¹ ^ (k + 1) := by
  have hp0 : 0 < 1 - q := sub_pos.mpr hq1
  have hp1 : 1 - q ≤ 1 := sub_le_self 1 hq0
  have hts : ∑' r : ℕ, ENNReal.ofReal
      ((Nat.choose (r + k) r : ℝ) * (1 - q) ^ (k + 1) * q ^ r) = 1 := by
    have h := negBinomPMF_tsum (1 - q) hp0 hp1 k
    simpa [negBinomPMF_apply, sub_sub_cancel] using h
  have hnonneg : ∀ r : ℕ, 0 ≤ (Nat.choose (r + k) r : ℝ) * (1 - q) ^ (k + 1) * q ^ r := fun r =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _)) (pow_nonneg hq0 _)
  have hsumm : Summable fun r : ℕ =>
      (Nat.choose (r + k) r : ℝ) * (1 - q) ^ (k + 1) * q ^ r := by
    refine summable_of_sum_le (c := 1) hnonneg fun s => ?_
    have hle : (∑ r ∈ s, ENNReal.ofReal ((Nat.choose (r + k) r : ℝ) * (1 - q) ^ (k + 1) * q ^ r)) ≤ 1 := by
      rw [← hts]
      exact sum_le_tsum s
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => hnonneg r), ← ENNReal.ofReal_one] at hle
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle
  have hsum1 : ∑' r : ℕ, (Nat.choose (r + k) r : ℝ) * (1 - q) ^ (k + 1) * q ^ r = 1 := by
    have hof : ENNReal.ofReal (∑' r : ℕ, (Nat.choose (r + k) r : ℝ) * (1 - q) ^ (k + 1) * q ^ r) =
        ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm, hts, ENNReal.ofReal_one]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (tsum_nonneg hnonneg) zero_le_one).mp hof
  have hfactor : ∀ r : ℕ,
      (Nat.choose (r + k) r : ℝ) * q ^ r =
        ((1 - q)⁻¹ ^ (k + 1)) * ((Nat.choose (r + k) r : ℝ) * (1 - q) ^ (k + 1) * q ^ r) := by
    intro r
    have hne : (1 - q) ≠ 0 := hp0.ne'
    calc (Nat.choose (r + k) r : ℝ) * q ^ r
        = ((1 - q)⁻¹ ^ (k + 1) * (1 - q) ^ (k + 1)) *
            ((Nat.choose (r + k) r : ℝ) * q ^ r) := by
          rw [← mul_pow, inv_mul_cancel₀ hne, one_pow, one_mul]
      _ = ((1 - q)⁻¹ ^ (k + 1)) *
            ((Nat.choose (r + k) r : ℝ) * (1 - q) ^ (k + 1) * q ^ r) := by ring
  refine ⟨?_, ?_⟩
  · exact (hsumm.mul_left ((1 - q)⁻¹ ^ (k + 1))).congr fun r => (hfactor r).symm
  · simp_rw [hfactor]
    rw [tsum_mul_left, hsum1, mul_one]

private lemma urn_genFun_series_sigma_summable {ρ : ℝ} (hρ : 0 < ρ) {νMean : ℝ}
    (hν0 : 0 ≤ νMean) (hρν : νMean < ρ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < (ρ - νMean) / ρ) (k : ℕ) :
    Summable fun q : Σ n : ℕ, {ℓ : ℕ // ℓ ∈ Finset.Icc 1 n} =>
      s ^ q.1 * ((urnYLaw ρ hρ q.1 q.2.1 k).toReal * urnDeltaNMean ρ νMean q.2.1) := by
  have hq0 : 0 ≤ s * ρ / (1 + ρ) := by positivity
  have hsρ_lt : s * ρ < ρ - νMean := by
    have := (lt_div_iff₀ hρ).mp hs1
    linarith
  have hq1 : s * ρ / (1 + ρ) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hr0 : 0 ≤ s * ρ / (ρ - νMean) := div_nonneg (by positivity) (sub_nonneg.mpr hρν.le)
  have hr1 : s * ρ / (ρ - νMean) < 1 := by
    rw [div_lt_one (sub_pos.mpr hρν)]
    exact hsρ_lt
  let a : ℕ → ℝ := fun r =>
    s ^ r * (Nat.choose (k + r) k : ℝ) * (ρ / (1 + ρ)) ^ (r + 1) * (1 - ρ / (1 + ρ)) ^ k
  let b : ℕ → ℝ := fun m => s ^ (m + 1) * urnDeltaNMean ρ νMean (m + 1)
  have ha_nonneg : ∀ r, 0 ≤ a r := fun r => by
    dsimp [a]
    refine mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hs0.le _) (Nat.cast_nonneg _))
      (pow_nonneg (by positivity) _))
      (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))) _)
  have hb_nonneg : ∀ m, 0 ≤ b m := fun m => by
    dsimp [b, urnDeltaNMean]
    exact mul_nonneg (pow_nonneg hs0.le _)
      (mul_nonneg hν0 (pow_nonneg (div_nonneg hρ.le (sub_nonneg.mpr hρν.le)) _))
  obtain ⟨hcho_summ, -⟩ := tsum_choose_add_pow_of_lt_one hq0 hq1 k
  have ha_eq : ∀ r : ℕ, a r = (ρ / (1 + ρ)) * (1 - ρ / (1 + ρ)) ^ k *
      ((Nat.choose (r + k) r : ℝ) * (s * ρ / (1 + ρ)) ^ r) := fun r => by
    dsimp [a]
    rw [← Nat.choose_symm (by omega : r ≤ r + k), show r + k - r = k by omega, add_comm r k]
    rw [pow_succ, mul_div_assoc', div_pow, div_pow, mul_pow]
    ring
  have ha_summ : Summable a := by
    simpa only [← ha_eq] using hcho_summ.mul_left ((ρ / (1 + ρ)) * (1 - ρ / (1 + ρ)) ^ k)
  have hb_eq : ∀ m : ℕ, b m = νMean * (s * ρ / (ρ - νMean)) * (s * ρ / (ρ - νMean)) ^ m := fun m => by
    dsimp [b, urnDeltaNMean]
    rw [pow_succ, pow_succ, mul_div_assoc', div_pow, div_pow, mul_pow]
    ring
  have hb_summ : Summable b := by
    simpa only [← hb_eq] using (summable_geometric_of_lt_one hr0 hr1).mul_left
      (νMean * (s * ρ / (ρ - νMean)))
  have hab_summ : Summable fun p : ℕ × ℕ => a p.1 * b p.2 :=
    summable_mul_of_summable_norm
      (by simpa [Real.norm_of_nonneg (ha_nonneg _)] using ha_summ)
      (by simpa [Real.norm_of_nonneg (hb_nonneg _)] using hb_summ)
  let e : ℕ × ℕ ≃ Σ n : ℕ, {ℓ : ℕ // ℓ ∈ Finset.Icc 1 n} :=
    { toFun := fun ⟨r, m⟩ => ⟨r + m + 1, ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
      invFun := fun ⟨n, ⟨ℓ, hℓ⟩⟩ =>
        have h1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
        have h2 : ℓ ≤ n := (Finset.mem_Icc.mp hℓ).2
        (n - ℓ, ℓ - 1)
      left_inv := fun ⟨r, m⟩ => by simp
      right_inv := fun ⟨n, ⟨ℓ, hℓ⟩⟩ => by
        have h1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
        have h2 : ℓ ≤ n := (Finset.mem_Icc.mp hℓ).2
        ext <;> simp <;> omega }
  have he_term : ∀ p : ℕ × ℕ,
      a p.1 * b p.2 =
        s ^ (e p).1 * ((urnYLaw ρ hρ (e p).1 (e p).2.1 k).toReal *
          urnDeltaNMean ρ νMean (e p).2.1) := by
    rintro ⟨r, m⟩
    have hnonneg_y : 0 ≤ (Nat.choose (k + (r + m + 1 - (m + 1))) k : ℝ) *
        (ρ / (1 + ρ)) ^ (r + m + 1 - (m + 1) + 1) * (1 - ρ / (1 + ρ)) ^ k :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
        (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))) _)
    have hy : (urnYLaw ρ hρ (r + m + 1) (m + 1) k).toReal =
        (Nat.choose (k + r) k : ℝ) * (ρ / (1 + ρ)) ^ (r + 1) * (1 - ρ / (1 + ρ)) ^ k := by
      rw [urnYLaw_apply, ENNReal.toReal_ofReal hnonneg_y,
        show r + m + 1 - (m + 1) = r by omega]
    dsimp [e, a, b]
    rw [hy, show r + m + 1 = r + (m + 1) by omega, pow_add]
    ring
  rw [← e.summable_iff]
  exact hab_summ.congr fun p => he_term p

/-- Summability of the generating-function series in `urn_genFun_series_eq`. -/
theorem urn_genFun_series_summable {ρ : ℝ} (hρ : 0 < ρ) {νMean : ℝ}
    (hν0 : 0 ≤ νMean) (hρν : νMean < ρ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < (ρ - νMean) / ρ) (k : ℕ) :
    Summable fun n : ℕ => s ^ n *
      ∑ ℓ ∈ Finset.Icc 1 n, (urnYLaw ρ hρ n ℓ k).toReal * urnDeltaNMean ρ νMean ℓ := by
  have hsig := (urn_genFun_series_sigma_summable hρ hν0 hρν hs0 hs1 k).sigma
  refine hsig.congr fun n => ?_
  rw [tsum_fintype]
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_coe_sort (Finset.Icc 1 n)
    (fun ℓ => s ^ n * ((urnYLaw ρ hρ n ℓ k).toReal * urnDeltaNMean ρ νMean ℓ))

/-- Analytic/series core of Proposition 3.4: closed form for the `s^n`-weighted sum
over `urnYLaw` and `urnDeltaNMean`. -/
theorem urn_genFun_series_eq {ρ : ℝ} (hρ : 0 < ρ) {νMean : ℝ}
    (hν0 : 0 ≤ νMean) (hρν : νMean < ρ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < (ρ - νMean) / ρ) (k : ℕ) :
    ∑' n : ℕ, s ^ n *
        ∑ ℓ ∈ Finset.Icc 1 n, (urnYLaw ρ hρ n ℓ k).toReal * urnDeltaNMean ρ νMean ℓ =
      νMean * ρ ^ 2 * s /
        ((ρ - νMean - ρ * s) * (ρ + 1 - ρ * s)) *
        (1 / (ρ + 1 - ρ * s)) ^ k := by
  have hq0 : 0 ≤ s * ρ / (1 + ρ) := by positivity
  have hsρ_lt : s * ρ < ρ - νMean := by
    have := (lt_div_iff₀ hρ).mp hs1
    linarith
  have hq1 : s * ρ / (1 + ρ) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hr0 : 0 ≤ s * ρ / (ρ - νMean) := div_nonneg (by positivity) (sub_nonneg.mpr hρν.le)
  have hr1 : s * ρ / (ρ - νMean) < 1 := by
    rw [div_lt_one (sub_pos.mpr hρν)]
    exact hsρ_lt
  -- Factor `a r * b m`
  let a : ℕ → ℝ := fun r =>
    s ^ r * (Nat.choose (k + r) k : ℝ) * (ρ / (1 + ρ)) ^ (r + 1) * (1 - ρ / (1 + ρ)) ^ k
  let b : ℕ → ℝ := fun m => s ^ (m + 1) * urnDeltaNMean ρ νMean (m + 1)
  have ha_nonneg : ∀ r, 0 ≤ a r := fun r => by
    dsimp [a]
    refine mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hs0.le _) (Nat.cast_nonneg _))
      (pow_nonneg (by positivity) _)) (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))) _)
  have hb_nonneg : ∀ m, 0 ≤ b m := fun m => by
    dsimp [b, urnDeltaNMean]
    exact mul_nonneg (pow_nonneg hs0.le _)
      (mul_nonneg hν0 (pow_nonneg (div_nonneg hρ.le (sub_nonneg.mpr hρν.le)) _))
  obtain ⟨hcho_summ, hcho_tsum⟩ := tsum_choose_add_pow_of_lt_one hq0 hq1 k
  have ha_eq : ∀ r : ℕ, a r = (ρ / (1 + ρ)) * (1 - ρ / (1 + ρ)) ^ k *
      ((Nat.choose (r + k) r : ℝ) * (s * ρ / (1 + ρ)) ^ r) := fun r => by
    dsimp [a]
    rw [← Nat.choose_symm (by omega : r ≤ r + k), show r + k - r = k by omega, add_comm r k]
    rw [pow_succ, mul_div_assoc', div_pow, div_pow, mul_pow]
    ring
  have ha_summ : Summable a := by
    simpa only [← ha_eq] using hcho_summ.mul_left ((ρ / (1 + ρ)) * (1 - ρ / (1 + ρ)) ^ k)
  have ha_tsum : ∑' r : ℕ, a r =
      (ρ / (ρ + 1 - ρ * s)) * (1 / (ρ + 1 - ρ * s)) ^ k := by
    simp_rw [ha_eq]
    rw [tsum_mul_left, hcho_tsum]
    have h1q : 1 - s * ρ / (1 + ρ) = (ρ + 1 - ρ * s) / (1 + ρ) := by
      field_simp [show 1 + ρ ≠ 0 by positivity]
      ring
    have h1p : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by
      field_simp [show 1 + ρ ≠ 0 by positivity]
      ring
    rw [h1q, h1p, inv_div]
    have hden1 : ρ + 1 - ρ * s ≠ 0 := by linarith
    have hden2 : 1 + ρ ≠ 0 := by positivity
    rw [div_pow, div_pow, div_pow, one_pow, pow_succ (1 + ρ) k, pow_succ (ρ + 1 - ρ * s) k]
    field_simp [hden1, hden2]
  have hb_eq : ∀ m : ℕ, b m = νMean * (s * ρ / (ρ - νMean)) * (s * ρ / (ρ - νMean)) ^ m := fun m => by
    dsimp [b, urnDeltaNMean]
    rw [pow_succ, pow_succ, mul_div_assoc', div_pow, div_pow, mul_pow]
    ring
  have hb_summ : Summable b := by
    simpa only [← hb_eq] using (summable_geometric_of_lt_one hr0 hr1).mul_left
      (νMean * (s * ρ / (ρ - νMean)))
  have hb_tsum : ∑' m : ℕ, b m = νMean * ρ * s / (ρ - νMean - ρ * s) := by
    simp_rw [hb_eq]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    have hden1 : ρ - νMean ≠ 0 := (sub_pos.mpr hρν).ne'
    have hden2 : ρ - νMean - ρ * s ≠ 0 := by linarith
    field_simp [hden1, hden2]
  have hab_summ : Summable fun p : ℕ × ℕ => a p.1 * b p.2 :=
    summable_mul_of_summable_norm
      (by simpa [Real.norm_of_nonneg (ha_nonneg _)] using ha_summ)
      (by simpa [Real.norm_of_nonneg (hb_nonneg _)] using hb_summ)
  -- Reindex `(r, m) ↦ (r + m + 1, m + 1)` into `Σ n : ℕ, {ℓ : ℕ // ℓ ∈ Finset.Icc 1 n}`
  let e : ℕ × ℕ ≃ Σ n : ℕ, {ℓ : ℕ // ℓ ∈ Finset.Icc 1 n} :=
    { toFun := fun ⟨r, m⟩ => ⟨r + m + 1, ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
      invFun := fun ⟨n, ⟨ℓ, hℓ⟩⟩ =>
        have h1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
        have h2 : ℓ ≤ n := (Finset.mem_Icc.mp hℓ).2
        (n - ℓ, ℓ - 1)
      left_inv := fun ⟨r, m⟩ => by simp
      right_inv := fun ⟨n, ⟨ℓ, hℓ⟩⟩ => by
        have h1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
        have h2 : ℓ ≤ n := (Finset.mem_Icc.mp hℓ).2
        ext <;> simp <;> omega }
  have he_term : ∀ p : ℕ × ℕ,
      a p.1 * b p.2 =
        s ^ (e p).1 * ((urnYLaw ρ hρ (e p).1 (e p).2.1 k).toReal *
          urnDeltaNMean ρ νMean (e p).2.1) := by
    rintro ⟨r, m⟩
    have hnonneg_y : 0 ≤ (Nat.choose (k + (r + m + 1 - (m + 1))) k : ℝ) *
        (ρ / (1 + ρ)) ^ (r + m + 1 - (m + 1) + 1) * (1 - ρ / (1 + ρ)) ^ k :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
        (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))) _)
    have hy : (urnYLaw ρ hρ (r + m + 1) (m + 1) k).toReal =
        (Nat.choose (k + r) k : ℝ) * (ρ / (1 + ρ)) ^ (r + 1) * (1 - ρ / (1 + ρ)) ^ k := by
      rw [urnYLaw_apply, ENNReal.toReal_ofReal hnonneg_y,
        show r + m + 1 - (m + 1) = r by omega]
    dsimp [e, a, b]
    rw [hy, show r + m + 1 = r + (m + 1) by omega, pow_add]
    ring
  have hsigma_summ : Summable fun q : Σ n : ℕ, {ℓ : ℕ // ℓ ∈ Finset.Icc 1 n} =>
      s ^ q.1 * ((urnYLaw ρ hρ q.1 q.2.1 k).toReal * urnDeltaNMean ρ νMean q.2.1) := by
    rw [← e.summable_iff]
    refine hab_summ.congr fun p => he_term p
  have hsigma_tsum : (∑' q : Σ n : ℕ, {ℓ : ℕ // ℓ ∈ Finset.Icc 1 n},
      s ^ q.1 * ((urnYLaw ρ hρ q.1 q.2.1 k).toReal * urnDeltaNMean ρ νMean q.2.1)) =
      ∑' n : ℕ, s ^ n *
        ∑ ℓ ∈ Finset.Icc 1 n, (urnYLaw ρ hρ n ℓ k).toReal * urnDeltaNMean ρ νMean ℓ := by
    rw [hsigma_summ.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
    refine tsum_congr fun n => ?_
    rw [tsum_fintype]
    dsimp only
    rw [Finset.mul_sum]
    exact Finset.sum_coe_sort (Finset.Icc 1 n)
      (fun ℓ => s ^ n * ((urnYLaw ρ hρ n ℓ k).toReal * urnDeltaNMean ρ νMean ℓ))
  rw [← hsigma_tsum, ← e.tsum_eq]
  have hprod_eq : (∑' p : ℕ × ℕ,
      s ^ (e p).1 * ((urnYLaw ρ hρ (e p).1 (e p).2.1 k).toReal * urnDeltaNMean ρ νMean (e p).2.1)) =
      (∑' r : ℕ, a r) * (∑' m : ℕ, b m) := by
    rw [← tsum_congr he_term, ha_summ.tsum_mul_tsum hb_summ hab_summ]
  rw [hprod_eq, ha_tsum, hb_tsum]
  have hden1 : ρ - νMean - ρ * s ≠ 0 := by linarith
  have hden2 : ρ + 1 - ρ * s ≠ 0 := by linarith
  field_simp [hden1, hden2]

/-! ### Trajectory support, path counts, and Proposition 3.4 reduction -/

/-- Along `urnTrajectoryFrom`, the initial state at time `0` is `s₀` a.s. -/
theorem urnTrajectoryFrom_ae_zero (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (s₀ : UrnState × ℕ) :
    ∀ᵐ x ∂(urnTrajectoryFrom ρ hρ ν s₀), x 0 = s₀ := by
  have hpi : ((Measure.dirac s₀).map
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => UrnState × ℕ)).symm) =
      Measure.dirac (fun _ : Finset.Iic 0 => s₀) := by
    rw [Measure.map_dirac]
    rfl
  have htraj : urnTrajectoryFrom ρ hρ ν s₀ =
      Kernel.traj (urnFamily ρ hρ ν) 0 (fun _ : Finset.Iic 0 => s₀) := by
    unfold urnTrajectoryFrom Kernel.trajMeasure
    rw [hpi, Measure.dirac_bind (Kernel.measurable _)]
  have hmap : (urnTrajectoryFrom ρ hρ ν s₀).map (Preorder.frestrictLe 0) =
      Measure.dirac (fun _ : Finset.Iic 0 => s₀) := by
    rw [htraj, ← Kernel.map_apply _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Kernel.id_apply]
  have hmeas_pt : MeasurableSet {y : Π _ : Finset.Iic 0, UrnState × ℕ |
      y ⟨0, Finset.mem_Iic.mpr le_rfl⟩ = s₀} := by
    change MeasurableSet ((fun y : Π _ : Finset.Iic 0, UrnState × ℕ =>
        y ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' {s₀})
    exact measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0)
      (measurableSet_singleton s₀)
  have hae : ∀ᵐ y ∂((urnTrajectoryFrom ρ hρ ν s₀).map (Preorder.frestrictLe 0)),
      y ⟨0, Finset.mem_Iic.mpr le_rfl⟩ = s₀ := by
    rw [hmap, ae_dirac_iff hmeas_pt]
  exact ae_of_ae_map (Preorder.measurable_frestrictLe 0).aemeasurable hae

/-- Along `urnTrajectory`, the initial state at time `0` is `(initialUrn, 0)` a.s. -/
theorem urnTrajectory_ae_zero (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    ∀ᵐ x ∂(urnTrajectory ρ hρ ν), x 0 = (initialUrn, 0) :=
  urnTrajectoryFrom_ae_zero ρ hρ ν (initialUrn, 0)

private lemma urnStepPMF_ae_step (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (u : UrnState) :
    ∀ᵐ p' ∂(urnStepPMF ρ hρ ν u).toMeasure,
      u.colors ≤ p'.1.colors ∧ p'.2 < p'.1.colors := by
  classical
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff, Set.disjoint_left]
  · intro p' hp' hnot
    rw [PMF.mem_support_iff] at hp'
    have hex : ∃ j : ℕ, ∃ i : Fin (addColors j u).colors,
        p' = (addColors j u, i.val) := by
      by_contra hcon
      push Not at hcon
      apply hp'
      unfold urnStepPMF
      rw [PMF.bind_apply]
      refine tsum_eq_zero_iff.mpr fun j => ?_
      refine mul_eq_zero.mpr (Or.inr ?_)
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun i => ?_
      split_ifs with h
      · exact absurd h (hcon j i)
      · rfl
    rcases hex with ⟨j, i, rfl⟩
    exact hnot ⟨by simp [addColors_colors], i.isLt⟩
  · have hm1 : Measurable fun p' : UrnState × ℕ => p'.1.colors :=
      (measurable_from_top (f := fun u : UrnState => u.colors)).comp measurable_fst
    have hm2 : Measurable fun p' : UrnState × ℕ => p'.2 := measurable_snd
    exact ((measurableSet_le measurable_const hm1).inter (measurableSet_lt hm2 hm1)).compl

/-- Along `urnTrajectory`, the number of colors is nondecreasing and every drawn color
is strictly less than the current color count a.s. -/
theorem urnTrajectory_ae_step (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    ∀ᵐ x ∂(urnTrajectory ρ hρ ν), ∀ m : ℕ,
      (x m).1.colors ≤ (x (m + 1)).1.colors ∧
      (x (m + 1)).2 < (x (m + 1)).1.colors := by
  rw [ae_all_iff]
  intro n
  let P : (UrnState × ℕ) × (UrnState × ℕ) → Prop :=
    fun q => q.1.1.colors ≤ q.2.1.colors ∧ q.2.2 < q.2.1.colors
  have hmeas : MeasurableSet
      {p : (Π _ : Finset.Iic n, UrnState × ℕ) × (UrnState × ℕ) |
        P (p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩, p.2)} := by
    have hm_a : Measurable fun p : (Π _ : Finset.Iic n, UrnState × ℕ) × (UrnState × ℕ) =>
        (p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1.colors :=
      (measurable_from_top (f := fun u : UrnState => u.colors)).comp
        (measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst))
    have hm_b1 : Measurable fun p : (Π _ : Finset.Iic n, UrnState × ℕ) × (UrnState × ℕ) =>
        p.2.1.colors :=
      (measurable_from_top (f := fun u : UrnState => u.colors)).comp
        (measurable_fst.comp measurable_snd)
    have hm_b2 : Measurable fun p : (Π _ : Finset.Iic n, UrnState × ℕ) × (UrnState × ℕ) =>
        p.2.2 :=
      measurable_snd.comp measurable_snd
    exact (measurableSet_le hm_a hm_b1).inter (measurableSet_lt hm_b2 hm_b1)
  have hcomp : ∀ᵐ p ∂((urnTrajectory ρ hρ ν).map (Preorder.frestrictLe n) ⊗ₘ urnFamily ρ hρ ν n),
      P (p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩, p.2) := by
    refine Measure.ae_compProd_of_ae_ae hmeas (ae_of_all _ fun f => ?_)
    rw [urnFamily, Kernel.comap_apply, urnStepKernel]
    exact urnStepPMF_ae_step ρ hρ ν (f ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
  have hmap : (urnTrajectory ρ hρ ν).map (Preorder.frestrictLe n) ⊗ₘ urnFamily ρ hρ ν n =
      (urnTrajectory ρ hρ ν).map (fun x => (Preorder.frestrictLe n x, x (n + 1))) := by
    unfold urnTrajectory
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  rw [hmap] at hcomp
  exact ae_of_ae_map
    ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))).aemeasurable hcomp

theorem urnColorsAtZeroTime_zero_of_init {x : ℕ → UrnState × ℕ} (hx0 : x 0 = (initialUrn, 0)) :
    urnColorsAtZeroTime x 0 = 0 := by
  simp [urnColorsAtZeroTime, urnZeroTime_zero, hx0, initialUrn]

theorem urnZeroCount_succ (x : ℕ → UrnState × ℕ) (m : ℕ) :
    urnZeroCount x (m + 1) =
      urnZeroCount x m + if (x (m + 1)).2 = 0 then 1 else 0 := by
  classical
  unfold urnZeroCount
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hnot]), add_comm]
  · simp

theorem urnZeroCount_exists_le (x : ℕ → UrnState × ℕ) {T k : ℕ}
    (hk : k ≤ urnZeroCount x T) : ∃ m ≤ T, urnZeroCount x m = k := by
  induction T generalizing k with
  | zero =>
    simp only [urnZeroCount_zero, Nat.le_zero] at hk
    exact ⟨0, le_rfl, by simp [hk]⟩
  | succ T ih =>
    by_cases hle : k ≤ urnZeroCount x T
    · obtain ⟨m, hmT, hm⟩ := ih hle
      exact ⟨m, hmT.trans (Nat.le_succ T), hm⟩
    · have hsucc := urnZeroCount_succ x T
      have hk_eq : k = urnZeroCount x (T + 1) := by
        split_ifs at hsucc <;> omega
      exact ⟨T + 1, le_rfl, hk_eq.symm⟩

theorem urnZeroTime_mono_of_ne_top (x : ℕ → UrnState × ℕ) {j₁ j₂ : ℕ}
    (hj : j₁ ≤ j₂) (hfin : urnZeroTime x j₂ ≠ ⊤) :
    urnZeroTime x j₁ ≠ ⊤ ∧ (urnZeroTime x j₁).untopD 0 ≤ (urnZeroTime x j₂).untopD 0 := by
  classical
  unfold urnZeroTime at hfin ⊢
  split_ifs at hfin with h2
  · have h2spec : urnZeroCount x (Nat.find h2) = j₂ := Nat.find_spec h2
    obtain ⟨m, hm_le, hm_eq⟩ := urnZeroCount_exists_le x (hj.trans h2spec.ge)
    have h1 : ∃ n, urnZeroCount x n = j₁ := ⟨m, hm_eq⟩
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
    refine ⟨WithTop.coe_ne_top, ?_⟩
    exact (Nat.find_min' h1 hm_eq).trans hm_le
  · exact absurd rfl hfin

theorem urnColorsAtZeroTime_mono_of_ne_top {x : ℕ → UrnState × ℕ}
    (hmono : ∀ m : ℕ, (x m).1.colors ≤ (x (m + 1)).1.colors)
    {n j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ n) (hfin : urnZeroTime x n ≠ ⊤) :
    urnColorsAtZeroTime x j₁ ≤ urnColorsAtZeroTime x j₂ := by
  have hfin2 : urnZeroTime x j₂ ≠ ⊤ := (urnZeroTime_mono_of_ne_top x hj₂ hfin).1
  have hle := (urnZeroTime_mono_of_ne_top x hj hfin2).2
  have hcmono : Monotone fun m => (x m).1.colors := monotone_nat_of_le_succ hmono
  exact Nat.sub_le_sub_right (hcmono hle) 1

theorem urnColorCount_succ (x : ℕ → UrnState × ℕ) (m i : ℕ) :
    urnColorCount x (m + 1) i =
      urnColorCount x m i + if (x (m + 1)).2 = i then 1 else 0 := by
  classical
  unfold urnColorCount
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hnot]), add_comm]
  · simp

/-- Partition of `Finset.Icc 1 (N n)` by the first hitting epoch `ℓ ∈ Finset.Icc 1 n`
with `N (ℓ - 1) < i ≤ N ℓ`, for any monotone `N : ℕ → ℕ` with `N 0 = 0`. -/
theorem sum_Icc_colors_eq_tsum_Icc_split
    (N : ℕ → ℕ) (hN0 : N 0 = 0) (hNmono : Monotone N)
    (g : ℕ → ℝ≥0∞) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 (N n), g i =
      ∑' i : ℕ, ∑ ℓ ∈ Finset.Icc 1 n,
        if N (ℓ - 1) < i ∧ i ≤ N ℓ then g i else 0 := by
  have hinner : ∀ i : ℕ,
      (∑ ℓ ∈ Finset.Icc 1 n, if N (ℓ - 1) < i ∧ i ≤ N ℓ then g i else 0) =
        if i ∈ Finset.Icc 1 (N n) then g i else 0 := by
    intro i
    by_cases hi : i ∈ Finset.Icc 1 (N n)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hi h)]
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
      have hex : ∃ ℓ ∈ Finset.Icc 1 n, N (ℓ - 1) < i ∧ i ≤ N ℓ := by
        clear hi
        induction n with
        | zero => simp [hN0] at hin; omega
        | succ m ih =>
          by_cases hm : i ≤ N m
          · obtain ⟨ℓ, hℓ, hlt, hle⟩ := ih hm
            exact ⟨ℓ, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1,
              (Finset.mem_Icc.mp hℓ).2.trans (Nat.le_succ m)⟩, hlt, hle⟩
          · exact ⟨m + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩,
              Nat.lt_of_not_ge hm, hin⟩
      obtain ⟨ℓ₀, hℓ₀_mem, hℓ₀_lt, hℓ₀_le⟩ := hex
      refine Finset.sum_eq_single_of_mem ℓ₀ hℓ₀_mem ?_ |>.trans (by simp [hℓ₀_lt, hℓ₀_le])
      intro ℓ hℓ_mem hne
      rw [ite_eq_right_iff]
      intro ⟨h1, h2⟩
      exfalso
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ℓ ≤ ℓ₀ - 1 := by omega
        have := (hNmono hle).trans_lt hℓ₀_lt
        omega
      · have hle : ℓ₀ ≤ ℓ - 1 := by omega
        have := hℓ₀_le.trans (hNmono hle)
        omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
      refine Finset.sum_eq_zero fun ℓ hℓ => ?_
      rw [ite_eq_right_iff]
      intro ⟨h1, h2⟩
      exfalso
      apply hi
      have hℓ_le : ℓ ≤ n := (Finset.mem_Icc.mp hℓ).2
      exact Finset.mem_Icc.mpr ⟨by omega, h2.trans (hNmono hℓ_le)⟩
  simp_rw [hinner]
  rw [tsum_eq_sum (s := Finset.Icc 1 (N n))]
  · refine Finset.sum_congr rfl fun i hi => by simp [hi]
  · intro i hi
    simp [hi]

/-- Reduction of Proposition 3.4 (`urn_genFun_eq`) and its summability (`urn_genFun_summable`)
to Lemma 3.3 (`urn_expected_localTime_eq`). -/
theorem urn_genFun_summable_and_eq_of_expected_localTime {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (_hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < (ρ - ∑' j : ℕ, (j : ℝ) * (ν j).toReal) / ρ)
    (k : ℕ)
    (hlemma33 : ∀ n : ℕ,
      (∫⁻ x, (∑ ℓ ∈ Finset.Icc 1 (urnColorsAtZeroTime x n),
        if urnDrawCountAtZeroTime x n ℓ = k then (1 : ℝ≥0∞) else 0)
        ∂(urnTrajectory ρ hρ ν)).toReal =
      ∑ ℓ ∈ Finset.Icc 1 n, (urnYLaw ρ hρ n ℓ k).toReal *
        urnDeltaNMean ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) ℓ) :
    Summable (fun n : ℕ => s ^ n *
      (∫⁻ x, (∑ ℓ ∈ Finset.Icc 1 (urnColorsAtZeroTime x n),
        if urnDrawCountAtZeroTime x n ℓ = k then (1 : ℝ≥0∞) else 0)
        ∂(urnTrajectory ρ hρ ν)).toReal) ∧
    (∑' n : ℕ, s ^ n *
      (∫⁻ x, (∑ ℓ ∈ Finset.Icc 1 (urnColorsAtZeroTime x n),
        if urnDrawCountAtZeroTime x n ℓ = k then (1 : ℝ≥0∞) else 0)
        ∂(urnTrajectory ρ hρ ν)).toReal =
      (∑' j : ℕ, (j : ℝ) * (ν j).toReal) * ρ ^ 2 * s /
        ((ρ - (∑' j : ℕ, (j : ℝ) * (ν j).toReal) - ρ * s) * (ρ + 1 - ρ * s)) *
        (1 / (ρ + 1 - ρ * s)) ^ k) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  simp_rw [hlemma33]
  exact ⟨urn_genFun_series_summable hρ hν0 hρν hs0 hs1 k,
    urn_genFun_series_eq hρ hν0 hρν hs0 hs1 k⟩

/-! ### 1-step Markov disintegration on `urnTrajectoryFrom` -/

/-- Shift a trajectory by one step: `(urnShift x) n = x (n + 1)`. -/
@[expose] def urnShift (x : ℕ → UrnState × ℕ) : ℕ → UrnState × ℕ := fun n => x (n + 1)

/-- Prepend an initial state `s₀` to a trajectory `y`. -/
@[expose] def urnCons (s₀ : UrnState × ℕ) (y : ℕ → UrnState × ℕ) : ℕ → UrnState × ℕ :=
  fun n => Nat.casesOn n s₀ y

lemma measurable_urnShift : Measurable urnShift :=
  Measurable.of_eval fun n => measurable_pi_apply (n + 1)

lemma measurable_urnCons (s₀ : UrnState × ℕ) : Measurable (urnCons s₀) :=
  Measurable.of_eval fun n => match n with
  | 0 => measurable_const
  | m + 1 => measurable_pi_apply m

private lemma urnTrajectoryFrom_eq_traj (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (s₀ : UrnState × ℕ) :
    urnTrajectoryFrom ρ hρ ν s₀ =
      Kernel.traj (urnFamily ρ hρ ν) 0 (fun _ : Finset.Iic 0 => s₀) := by
  have hpi : ((Measure.dirac s₀).map
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => UrnState × ℕ)).symm) =
      Measure.dirac (fun _ : Finset.Iic 0 => s₀) := by
    rw [Measure.map_dirac]
    rfl
  unfold urnTrajectoryFrom Kernel.trajMeasure
  rw [hpi, Measure.dirac_bind (Kernel.measurable _)]

private def shiftIic (b : ℕ) (f : Π _ : Finset.Iic (b + 1), UrnState × ℕ) :
    Π _ : Finset.Iic b, UrnState × ℕ :=
  fun i => f ⟨i.1 + 1, Finset.mem_Iic.mpr (Nat.succ_le_succ (Finset.mem_Iic.mp i.2))⟩

private lemma measurable_shiftIic (b : ℕ) : Measurable (shiftIic b) :=
  Measurable.of_eval fun i =>
    measurable_pi_apply (⟨i.1 + 1, Finset.mem_Iic.mpr (Nat.succ_le_succ (Finset.mem_Iic.mp i.2))⟩ :
      Finset.Iic (b + 1))

private lemma map_shiftIic_partialTraj (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (x₁ : Π _ : Finset.Iic 1, UrnState × ℕ) (b : ℕ) :
    (Kernel.partialTraj (X := fun _ => UrnState × ℕ) (urnFamily ρ hρ ν) 1 (b + 1) x₁).map (shiftIic b) =
      Kernel.partialTraj (X := fun _ => UrnState × ℕ) (urnFamily ρ hρ ν) 0 b
        (fun _ : Finset.Iic 0 => x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩) := by
  induction b with
  | zero =>
    rw [Kernel.partialTraj_self, Kernel.partialTraj_self, Kernel.id_apply, Kernel.id_apply,
      Measure.map_dirac]
    congr 1
    funext ⟨i, hi⟩
    have hi0 : i = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hi)
    subst hi0
    rfl
  | succ b ih =>
    let κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, UrnState × ℕ) (UrnState × ℕ) := urnFamily ρ hρ ν
    have hL : (Kernel.partialTraj (X := fun _ => UrnState × ℕ) κ 1 (b + 2) x₁).map (shiftIic (b + 1)) =
        (Kernel.partialTraj (X := fun _ => UrnState × ℕ) κ 1 (b + 1) x₁).bind
          ((Kernel.id ×ₖ ((κ (b + 1)).map
            (MeasurableEquiv.piSingleton (X := fun _ => UrnState × ℕ) (b + 1)))).map
            (shiftIic (b + 1) ∘ IicProdIoc (X := fun _ => UrnState × ℕ) (b + 1) (b + 2))) := by
      rw [Kernel.partialTraj_succ_of_le (by omega : 1 ≤ b + 1),
        Kernel.map_apply _ (measurable_IicProdIoc (X := fun _ => UrnState × ℕ)),
        Measure.map_map (measurable_shiftIic (b + 1))
          (measurable_IicProdIoc (X := fun _ => UrnState × ℕ)),
        Kernel.comp_apply]
      rw [Measure.map_bind (Kernel.measurable _).aemeasurable
        ((measurable_shiftIic (b + 1)).comp
          (measurable_IicProdIoc (X := fun _ => UrnState × ℕ))).aemeasurable]
      congr 1
      funext f
      rw [Kernel.map_apply _ ((measurable_shiftIic (b + 1)).comp
        (measurable_IicProdIoc (X := fun _ => UrnState × ℕ)))]
    have hR : Kernel.partialTraj (X := fun _ => UrnState × ℕ) κ 0 (b + 1)
          (fun _ : Finset.Iic 0 => x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩) =
        (Kernel.partialTraj (X := fun _ => UrnState × ℕ) κ 0 b
          (fun _ : Finset.Iic 0 => x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩)).bind
          ((Kernel.id ×ₖ ((κ b).map
            (MeasurableEquiv.piSingleton (X := fun _ => UrnState × ℕ) b))).map
            (IicProdIoc (X := fun _ => UrnState × ℕ) b (b + 1))) := by
      rw [Kernel.partialTraj_succ_of_le (Nat.zero_le b),
        Kernel.map_apply _ (measurable_IicProdIoc (X := fun _ => UrnState × ℕ)),
        Kernel.comp_apply]
      rw [Measure.map_bind (Kernel.measurable _).aemeasurable
        (measurable_IicProdIoc (X := fun _ => UrnState × ℕ)).aemeasurable]
      congr 1
      funext g
      rw [Kernel.map_apply _ (measurable_IicProdIoc (X := fun _ => UrnState × ℕ))]
    rw [hL, hR, ← ih, Measure.bind_map (measurable_shiftIic b).aemeasurable
      (Kernel.measurable _).aemeasurable]
    congr 1
    funext f
    rw [Kernel.map_apply _ ((measurable_shiftIic (b + 1)).comp
          (measurable_IicProdIoc (X := fun _ => UrnState × ℕ))),
      Kernel.map_apply _ (measurable_IicProdIoc (X := fun _ => UrnState × ℕ)),
      Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.id_apply,
      Measure.dirac_prod, Measure.dirac_prod,
      Measure.map_map ((measurable_shiftIic (b + 1)).comp
        (measurable_IicProdIoc (X := fun _ => UrnState × ℕ)))
        measurable_prodMk_left,
      Measure.map_map (measurable_IicProdIoc (X := fun _ => UrnState × ℕ))
        measurable_prodMk_left,
      Kernel.map_apply _ (MeasurableEquiv.piSingleton (X := fun _ => UrnState × ℕ) (b + 1)).measurable,
      Kernel.map_apply _ (MeasurableEquiv.piSingleton (X := fun _ => UrnState × ℕ) b).measurable,
      Measure.map_map (Measurable.comp ((measurable_shiftIic (b + 1)).comp
        (measurable_IicProdIoc (X := fun _ => UrnState × ℕ)))
        measurable_prodMk_left)
        (MeasurableEquiv.piSingleton (X := fun _ => UrnState × ℕ) (b + 1)).measurable,
      Measure.map_map (Measurable.comp (measurable_IicProdIoc (X := fun _ => UrnState × ℕ))
        measurable_prodMk_left)
        (MeasurableEquiv.piSingleton (X := fun _ => UrnState × ℕ) b).measurable]
    have hκ : κ (b + 1) f = κ b (shiftIic b f) := by
      simp [κ, urnFamily, shiftIic]
    rw [hκ]
    refine Measure.map_congr (ae_of_all _ fun s => ?_)
    funext i
    rcases i with ⟨i, hi⟩
    rw [Finset.mem_Iic] at hi
    by_cases hib : i ≤ b
    · have hi1 : i + 1 ≤ b + 1 := Nat.succ_le_succ hib
      simp [shiftIic, IicProdIoc, hib, hi1]
    · have hib' : i = b + 1 := by omega
      subst hib'
      simp [shiftIic, IicProdIoc, MeasurableEquiv.piSingleton]

private lemma map_urnShift_traj (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (x₁ : Π _ : Finset.Iic 1, UrnState × ℕ) :
    (Kernel.traj (urnFamily ρ hρ ν) 1 x₁).map urnShift =
      urnTrajectoryFrom ρ hρ ν (x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩) := by
  rw [urnTrajectoryFrom_eq_traj, Kernel.traj_apply]
  have hlim := Kernel.isProjectiveLimit_trajFun (X := fun _ : ℕ => UrnState × ℕ)
    (urnFamily ρ hρ ν) 0 (fun _ : Finset.Iic 0 => x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩)
  have hfam := Kernel.isProjectiveMeasureFamily_partialTraj (X := fun _ : ℕ => UrnState × ℕ)
    (urnFamily ρ hρ ν) (fun _ : Finset.Iic 0 => x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩)
  have _ : ∀ i : Finset ℕ, IsFiniteMeasure (inducedFamily (X := fun _ : ℕ => UrnState × ℕ)
      (fun n => Kernel.partialTraj (X := fun _ : ℕ => UrnState × ℕ) (urnFamily ρ hρ ν) 0 n
        (fun _ : Finset.Iic 0 => x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩)) i) := fun _ => by
    unfold inducedFamily
    infer_instance
  refine (hlim.unique ((isProjectiveLimit_nat_iff hfam _).2 fun b => ?_)).symm
  rw [inducedFamily_Iic,
    Measure.map_map (Preorder.measurable_frestrictLe b) measurable_urnShift]
  rw [show (Preorder.frestrictLe b ∘ urnShift : (ℕ → UrnState × ℕ) → _) =
        shiftIic b ∘ Preorder.frestrictLe (b + 1) from rfl,
    ← Measure.map_map (measurable_shiftIic b) (Preorder.measurable_frestrictLe (b + 1)),
    ← Kernel.traj_apply,
    Kernel.traj_map_frestrictLe_apply (X := fun _ => UrnState × ℕ) (κ := urnFamily ρ hρ ν) 1 (b + 1) x₁,
    map_shiftIic_partialTraj]

/-- 1-step Markov disintegration on `urnTrajectoryFrom`: integrating `g` over
`urnTrajectoryFrom ρ hρ ν s₀` splits the first transition via `urnStepPMF ρ hρ ν s₀.1`
and shifts the remaining trajectory. -/
theorem lintegral_urnTrajectoryFrom (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (s₀ : UrnState × ℕ)
    {g : (ℕ → UrnState × ℕ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(urnTrajectoryFrom ρ hρ ν s₀) =
      ∑' s₁ : UrnState × ℕ, urnStepPMF ρ hρ ν s₀.1 s₁ *
        ∫⁻ y, g (urnCons s₀ y) ∂(urnTrajectoryFrom ρ hρ ν s₁) := by
  have hae : ∀ᵐ x ∂(urnTrajectoryFrom ρ hρ ν s₀), g x = g (urnCons s₀ (urnShift x)) := by
    filter_upwards [urnTrajectoryFrom_ae_zero ρ hρ ν s₀] with x hx0
    congr 1
    funext n
    cases n with
    | zero => exact hx0
    | succ m => rfl
  rw [lintegral_congr_ae hae]
  have htraj : urnTrajectoryFrom ρ hρ ν s₀ =
      (Kernel.traj (urnFamily ρ hρ ν) 1) ∘ₘ
        (Kernel.partialTraj (urnFamily ρ hρ ν) 0 1 (fun _ : Finset.Iic 0 => s₀)) := by
    rw [urnTrajectoryFrom_eq_traj, ← Kernel.traj_comp_partialTraj (Nat.zero_le 1), Kernel.comp_apply]
  have hg' : Measurable fun x => g (urnCons s₀ (urnShift x)) :=
    hg.comp ((measurable_urnCons s₀).comp measurable_urnShift)
  rw [htraj, Measure.lintegral_bind (Kernel.measurable _).aemeasurable hg'.aemeasurable]
  have hinner : ∀ x₁ : Π _ : Finset.Iic 1, UrnState × ℕ,
      ∫⁻ x, g (urnCons s₀ (urnShift x)) ∂(Kernel.traj (urnFamily ρ hρ ν) 1 x₁) =
        ∫⁻ y, g (urnCons s₀ y) ∂(urnTrajectoryFrom ρ hρ ν (x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩)) := by
    intro x₁
    rw [← map_urnShift_traj ρ hρ ν x₁]
    exact (lintegral_map (hg.comp (measurable_urnCons s₀)) measurable_urnShift).symm
  simp_rw [hinner]
  have hm_comp : Measurable (fun s₁ : UrnState × ℕ =>
      IicProdIoc (X := fun _ => UrnState × ℕ) 0 (0 + 1)
        (fun _ : Finset.Iic 0 => s₀,
          MeasurableEquiv.piSingleton (X := fun _ => UrnState × ℕ) 0 s₁)) :=
    (measurable_IicProdIoc (X := fun _ => UrnState × ℕ)).comp
      (measurable_prodMk_left.comp
        (MeasurableEquiv.piSingleton (X := fun _ => UrnState × ℕ) 0).measurable)
  have hp01 : Kernel.partialTraj (X := fun _ => UrnState × ℕ) (urnFamily ρ hρ ν) 0 1
        (fun _ : Finset.Iic 0 => s₀) =
      ((urnStepPMF ρ hρ ν s₀.1).toMeasure).map
        (fun s₁ => IicProdIoc (X := fun _ => UrnState × ℕ) 0 (0 + 1)
          (fun _ : Finset.Iic 0 => s₀,
            MeasurableEquiv.piSingleton (X := fun _ => UrnState × ℕ) 0 s₁)) := by
    rw [Kernel.partialTraj_succ_self 0,
      Kernel.map_apply _ (measurable_IicProdIoc (X := fun _ => UrnState × ℕ)),
      Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map (measurable_IicProdIoc (X := fun _ => UrnState × ℕ))
        measurable_prodMk_left,
      Kernel.map_apply _ (MeasurableEquiv.piSingleton (X := fun _ => UrnState × ℕ) 0).measurable,
      Measure.map_map ((measurable_IicProdIoc (X := fun _ => UrnState × ℕ)).comp
        measurable_prodMk_left)
        (MeasurableEquiv.piSingleton (X := fun _ => UrnState × ℕ) 0).measurable]
    rfl
  have : Countable UrnState :=
    Function.Injective.countable (f := fun u : UrnState => u.colors)
      fun ⟨a, _⟩ ⟨b, _⟩ h => by cases h; rfl
  have hm_top : Measurable (fun s₁ : UrnState × ℕ =>
      ∫⁻ y, g (urnCons s₀ y) ∂urnTrajectoryFrom ρ hρ ν s₁) :=
    fun s _ => (Set.to_countable _).measurableSet
  have hm_eval : Measurable (fun x₁ : Π _ : Finset.Iic 1, UrnState × ℕ =>
      ∫⁻ y, g (urnCons s₀ y) ∂urnTrajectoryFrom ρ hρ ν (x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩)) :=
    hm_top.comp (measurable_pi_apply (⟨1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 1))
  rw [hp01, lintegral_map hm_eval hm_comp]
  have heval : ∀ s₁ : UrnState × ℕ,
      (IicProdIoc (X := fun _ => UrnState × ℕ) 0 (0 + 1)
        (fun _ : Finset.Iic 0 => s₀,
          MeasurableEquiv.piSingleton (X := fun _ => UrnState × ℕ) 0 s₁))
        ⟨1, Finset.mem_Iic.mpr le_rfl⟩ = s₁ := by
    intro s₁
    simp [IicProdIoc, MeasurableEquiv.piSingleton]
  simp_rw [heval]
  rw [lintegral_countable']
  refine tsum_congr fun s₁ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s₁), mul_comm]

end EJP.P25_EJP1460
