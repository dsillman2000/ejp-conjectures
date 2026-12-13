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

/-- Law on `ℕ → UrnState × ℕ` of the TBRW urn starting at `(initialUrn, 0)`. -/
@[expose] noncomputable def urnTrajectory (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) :
    Measure (ℕ → UrnState × ℕ) :=
  Kernel.trajMeasure (κ := urnFamily ρ hρ ν) (Measure.dirac (initialUrn, 0))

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

end EJP.P25_EJP1460
