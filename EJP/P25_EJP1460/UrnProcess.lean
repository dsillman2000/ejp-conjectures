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

/-- Weighted first-moment statistic `A_w = ∑ w_i t^{Y_k^i}` over the non-root colors. -/
@[expose] noncomputable def urnWeightedA (w : ℕ → ℝ) (t : ℝ)
    (x : ℕ → UrnState × ℕ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (urnColorsAtZeroTime x k),
    w i * t ^ urnDrawCountAtZeroTime x k i

/-- Weighted second-moment statistic `B_w = ∑ w_i^2 t^{2 Y_k^i}` over the non-root colors. -/
@[expose] noncomputable def urnWeightedB (w : ℕ → ℝ) (t : ℝ)
    (x : ℕ → UrnState × ℕ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (urnColorsAtZeroTime x k),
    (w i) ^ 2 * (t ^ 2) ^ urnDrawCountAtZeroTime x k i

theorem urnWeightedA_nonneg {w : ℕ → ℝ} {t : ℝ} (hw : ∀ i, 0 ≤ w i)
    (ht : 0 ≤ t) (x : ℕ → UrnState × ℕ) (k : ℕ) : 0 ≤ urnWeightedA w t x k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg ht _)

theorem urnWeightedB_nonneg {w : ℕ → ℝ} {t : ℝ}
    (x : ℕ → UrnState × ℕ) (k : ℕ) : 0 ≤ urnWeightedB w t x k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg (w i)) (pow_nonneg (sq_nonneg t) _)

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

/-- Probability-generating function of `urnYLaw`:
for `0 ≤ t` with `t / (1 + ρ) < 1`,
`∑ m, t^m * P(Y_k^ℓ = m) = (ρ / (1 + ρ - t)) ^ (k - ℓ + 1)`. -/
theorem urnYLaw_pgf {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t / (1 + ρ) < 1) (k ℓ : ℕ) :
    ∑' m : ℕ, t ^ m * (urnYLaw ρ hρ k ℓ m).toReal =
      (ρ / (1 + ρ - t)) ^ (k - ℓ + 1) := by
  have hp0 : 0 < ρ / (1 + ρ) := by positivity
  have hp1 : ρ / (1 + ρ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have h1p : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by
    field_simp
    ring
  have ht_lt : t < 1 + ρ := by
    have hpos : 0 < 1 + ρ := by positivity
    rwa [div_lt_one hpos] at ht1
  have hbase : ρ / (1 + ρ) / (1 - (1 - ρ / (1 + ρ)) * t) = ρ / (1 + ρ - t) := by
    rw [h1p]
    field_simp [show (1 + ρ : ℝ) ≠ 0 by positivity, show 1 + ρ - t ≠ 0 by linarith]
  have ht' : (1 - ρ / (1 + ρ)) * t < 1 := by
    rw [h1p]
    simpa [div_eq_mul_inv, mul_comm] using ht1
  have h := negBinomPMF_pgf hp0 hp1 ht0 ht' (k - ℓ)
  rw [hbase] at h
  simpa [urnYLaw] using h

/-- Second-moment generating function of `urnYLaw`: the same PGF evaluated at `t^2`. -/
theorem urnYLaw_pgf_sq {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ}
    (ht : t ^ 2 / (1 + ρ) < 1) (k ℓ : ℕ) :
    ∑' m : ℕ, (t ^ 2) ^ m * (urnYLaw ρ hρ k ℓ m).toReal =
      (ρ / (1 + ρ - t ^ 2)) ^ (k - ℓ + 1) :=
  urnYLaw_pgf hρ (sq_nonneg t) ht k ℓ

theorem summable_urnYLaw_pgf {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t / (1 + ρ) < 1) (k ℓ : ℕ) :
    Summable fun m : ℕ => t ^ m * (urnYLaw ρ hρ k ℓ m).toReal := by
  have hp0 : 0 < ρ / (1 + ρ) := by positivity
  have hp1 : ρ / (1 + ρ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have h1p : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by
    field_simp
    ring
  have ht' : (1 - ρ / (1 + ρ)) * t < 1 := by
    rw [h1p]
    simpa [div_eq_mul_inv, mul_comm] using ht1
  unfold urnYLaw
  exact summable_negBinomPMF_pgf hp0 hp1 ht0 ht' (k - ℓ)

theorem summable_urnYLaw_pgf_sq {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ}
    (ht : t ^ 2 / (1 + ρ) < 1) (k ℓ : ℕ) :
    Summable fun m : ℕ => (t ^ 2) ^ m * (urnYLaw ρ hρ k ℓ m).toReal :=
  summable_urnYLaw_pgf hρ (sq_nonneg t) ht k ℓ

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

/-! ### Step 2: Finite-horizon `urnYLaw` upper bound -/

lemma urnZeroCount_urnCons (s₀ : UrnState × ℕ) (y : ℕ → UrnState × ℕ) (n : ℕ) :
    urnZeroCount (urnCons s₀ y) (n + 1) =
      (if (y 0).2 = 0 then 1 else 0) + urnZeroCount y n := by
  induction n with
  | zero =>
    unfold urnZeroCount urnCons
    by_cases h : (y 0).2 = 0
    · simp [Finset.Icc_self, Finset.filter_singleton, h]
    · simp [Finset.Icc_self, Finset.filter_singleton, h]
  | succ n ih =>
    rw [urnZeroCount_succ, urnZeroCount_succ y, ih]
    change (if (y 0).2 = 0 then 1 else 0) + urnZeroCount y n +
        (if (y (n + 1)).2 = 0 then 1 else 0) =
      (if (y 0).2 = 0 then 1 else 0) +
        (urnZeroCount y n + if (y (n + 1)).2 = 0 then 1 else 0)
    omega

lemma urnColorCount_urnCons (s₀ : UrnState × ℕ) (y : ℕ → UrnState × ℕ) (n i : ℕ) :
    urnColorCount (urnCons s₀ y) (n + 1) i =
      (if (y 0).2 = i then 1 else 0) + urnColorCount y n i := by
  induction n with
  | zero =>
    unfold urnColorCount urnCons
    by_cases h : (y 0).2 = i
    · simp [Finset.Icc_self, Finset.filter_singleton, h]
    · simp [Finset.Icc_self, Finset.filter_singleton, h]
  | succ n ih =>
    rw [urnColorCount_succ, urnColorCount_succ y, ih]
    change (if (y 0).2 = i then 1 else 0) + urnColorCount y n i +
        (if (y (n + 1)).2 = i then 1 else 0) =
      (if (y 0).2 = i then 1 else 0) +
        (urnColorCount y n i + if (y (n + 1)).2 = i then 1 else 0)
    omega

/-- Negative-binomial sequence `C(r, m)` for `r` remaining `0`-draws (`C(0, m) = 1_{m = 0}`,
`C(r + 1, m) = urnYLaw ρ hρ r 0 m`). -/
@[expose] noncomputable def urnNBSeq (ρ : ℝ) (hρ : 0 < ρ) : ℕ → ℕ → ℝ≥0∞
  | 0, m => if m = 0 then 1 else 0
  | r + 1, m => urnYLaw ρ hρ r 0 m

private lemma urnNBSeq_pascal {ρ : ℝ} (hρ : 0 < ρ) (r m : ℕ) :
    ENNReal.ofReal (1 + ρ) * urnNBSeq ρ hρ (r + 1) m =
      ENNReal.ofReal ρ * urnNBSeq ρ hρ r m +
        if m = 0 then 0 else urnNBSeq ρ hρ (r + 1) (m - 1) := by
  have h1ρ : 0 < 1 + ρ := by positivity
  cases r with
  | zero =>
    cases m with
    | zero =>
      simp only [urnNBSeq, urnYLaw_apply, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        one_mul, zero_add, pow_one, pow_zero, mul_one, ↓reduceIte, add_zero]
      rw [← ENNReal.ofReal_mul h1ρ.le]
      congr 1
      field_simp [h1ρ.ne']
    | succ m =>
      simp only [urnNBSeq, urnYLaw_apply, Nat.sub_zero, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, zero_add, mul_zero, add_zero, Nat.choose_self, Nat.cast_one,
        one_mul, pow_one]
      rw [← ENNReal.ofReal_mul h1ρ.le]
      congr 1
      have h1p : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by field_simp [h1ρ.ne']; ring
      rw [h1p, pow_succ]
      field_simp [h1ρ.ne']
  | succ r =>
    cases m with
    | zero =>
      simp only [urnNBSeq, urnYLaw_apply, Nat.sub_zero, zero_add, Nat.choose_zero_right,
        Nat.cast_one, one_mul, pow_zero, mul_one, ↓reduceIte, add_zero]
      rw [← ENNReal.ofReal_mul h1ρ.le, ← ENNReal.ofReal_mul hρ.le]
      congr 1
      rw [pow_succ]
      field_simp [h1ρ.ne']
    | succ m =>
      simp only [urnNBSeq, urnYLaw_apply, Nat.sub_zero, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel]
      have hnn1 : 0 ≤ (Nat.choose (m + 1 + (r + 1)) (m + 1) : ℝ) *
          (ρ / (1 + ρ)) ^ (r + 1 + 1) * (1 - ρ / (1 + ρ)) ^ (m + 1) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
          (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))) _)
      have hnn2 : 0 ≤ (Nat.choose (m + 1 + r) (m + 1) : ℝ) *
          (ρ / (1 + ρ)) ^ (r + 1) * (1 - ρ / (1 + ρ)) ^ (m + 1) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
          (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))) _)
      have hnn3 : 0 ≤ (Nat.choose (m + (r + 1)) m : ℝ) *
          (ρ / (1 + ρ)) ^ (r + 1 + 1) * (1 - ρ / (1 + ρ)) ^ m :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
          (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))) _)
      rw [← ENNReal.ofReal_mul h1ρ.le, ← ENNReal.ofReal_mul hρ.le,
        ← ENNReal.ofReal_add (mul_nonneg hρ.le hnn2) hnn3]
      congr 1
      have hch : (Nat.choose (m + 1 + (r + 1)) (m + 1) : ℝ) =
          (Nat.choose (m + 1 + r) (m + 1) : ℝ) + (Nat.choose (m + (r + 1)) m : ℝ) := by
        exact_mod_cast (by
          rw [show m + 1 + (r + 1) = (m + 1 + r) + 1 by omega,
            show m + (r + 1) = m + 1 + r by omega, Nat.choose_succ_succ, add_comm] :
            Nat.choose (m + 1 + (r + 1)) (m + 1) =
              Nat.choose (m + 1 + r) (m + 1) + Nat.choose (m + (r + 1)) m)
      have h1p : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by field_simp [h1ρ.ne']; ring
      rw [hch, h1p, pow_succ (ρ / (1 + ρ)) (r + 1), pow_succ (1 / (1 + ρ)) m]
      field_simp [h1ρ.ne']

private lemma urnDraw_collapse_urnNBSeq {ρ : ℝ} (hρ : 0 < ρ) (u : UrnState)
    (i : Fin u.colors) (hi : i.val ≠ 0) (r m : ℕ) :
    (∑ c : Fin u.colors, urnDraw ρ hρ u c *
      (if c.val = 0 then urnNBSeq ρ hρ r m
       else if c.val = i.val then (if m = 0 then 0 else urnNBSeq ρ hρ (r + 1) (m - 1))
       else urnNBSeq ρ hρ (r + 1) m)) =
      urnNBSeq ρ hρ (r + 1) m := by
  have hsum1 : ∑ c : Fin u.colors, urnDraw ρ hρ u c = 1 := by
    have h := (urnDraw ρ hρ u).tsum_coe
    rwa [tsum_fintype] at h
  let c₀ : Fin u.colors := ⟨0, by have := u.one_le; omega⟩
  have hne : i ≠ c₀ := fun h => hi (congrArg Fin.val h)
  have hsplit : ∀ f : Fin u.colors → ℝ≥0∞,
      (∑ c : Fin u.colors, f c) =
        f c₀ + f i + ∑ c ∈ (Finset.univ.erase c₀).erase i, f c := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ c₀),
      ← Finset.add_sum_erase (Finset.univ.erase c₀) f (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)]
    ring
  have hsum_rest : (∑ c ∈ (Finset.univ.erase c₀).erase i, urnDraw ρ hρ u c) +
      urnDraw ρ hρ u c₀ + urnDraw ρ hρ u i = 1 := by
    rw [← hsum1, hsplit (fun c => urnDraw ρ hρ u c)]
    ring
  rw [hsplit]
  have hc₀_val : c₀.val = 0 := rfl
  have hrest : (∑ c ∈ (Finset.univ.erase c₀).erase i, urnDraw ρ hρ u c *
      (if c.val = 0 then urnNBSeq ρ hρ r m
       else if c.val = i.val then (if m = 0 then 0 else urnNBSeq ρ hρ (r + 1) (m - 1))
       else urnNBSeq ρ hρ (r + 1) m)) =
      (∑ c ∈ (Finset.univ.erase c₀).erase i, urnDraw ρ hρ u c) * urnNBSeq ρ hρ (r + 1) m := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc1 : c ≠ i := (Finset.mem_erase.mp hc).1
    have hc2 : c ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have hcv1 : c.val ≠ 0 := fun h => hc2 (Fin.ext h)
    have hcv2 : c.val ≠ i.val := fun h => hc1 (Fin.ext h)
    simp [hcv1, hcv2]
  simp only [hc₀_val, ↓reduceIte, hi, hrest]
  have hratio : urnDraw ρ hρ u c₀ = ENNReal.ofReal ρ * urnDraw ρ hρ u i :=
    urnDraw_zero_eq_mul_nonroot ρ hρ u i hi
  have hq0_qi : urnDraw ρ hρ u c₀ + urnDraw ρ hρ u i =
      ENNReal.ofReal (1 + ρ) * urnDraw ρ hρ u i := by
    rw [hratio]
    conv_lhs => rhs; rw [← one_mul (urnDraw ρ hρ u i)]
    rw [← add_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hρ.le zero_le_one, add_comm ρ 1]
  -- Use `ENNReal.add_sub_cancel_of_le` via `hsum_rest`
  have hmain : urnDraw ρ hρ u c₀ * urnNBSeq ρ hρ r m +
      urnDraw ρ hρ u i * (if m = 0 then 0 else urnNBSeq ρ hρ (r + 1) (m - 1)) +
      (∑ c ∈ (Finset.univ.erase c₀).erase i, urnDraw ρ hρ u c) * urnNBSeq ρ hρ (r + 1) m =
      (∑ c ∈ (Finset.univ.erase c₀).erase i, urnDraw ρ hρ u c +
        urnDraw ρ hρ u c₀ + urnDraw ρ hρ u i) * urnNBSeq ρ hρ (r + 1) m := by
    calc urnDraw ρ hρ u c₀ * urnNBSeq ρ hρ r m +
          urnDraw ρ hρ u i * (if m = 0 then 0 else urnNBSeq ρ hρ (r + 1) (m - 1)) +
          (∑ c ∈ (Finset.univ.erase c₀).erase i, urnDraw ρ hρ u c) * urnNBSeq ρ hρ (r + 1) m
        = (∑ c ∈ (Finset.univ.erase c₀).erase i, urnDraw ρ hρ u c) * urnNBSeq ρ hρ (r + 1) m +
            urnDraw ρ hρ u i * (ENNReal.ofReal ρ * urnNBSeq ρ hρ r m +
              (if m = 0 then 0 else urnNBSeq ρ hρ (r + 1) (m - 1))) := by
          rw [hratio]; ring
      _ = (∑ c ∈ (Finset.univ.erase c₀).erase i, urnDraw ρ hρ u c) * urnNBSeq ρ hρ (r + 1) m +
            urnDraw ρ hρ u i * (ENNReal.ofReal (1 + ρ) * urnNBSeq ρ hρ (r + 1) m) := by
          rw [urnNBSeq_pascal hρ r m]
      _ = ((∑ c ∈ (Finset.univ.erase c₀).erase i, urnDraw ρ hρ u c) +
            ENNReal.ofReal (1 + ρ) * urnDraw ρ hρ u i) * urnNBSeq ρ hρ (r + 1) m := by ring
      _ = (∑ c ∈ (Finset.univ.erase c₀).erase i, urnDraw ρ hρ u c +
            urnDraw ρ hρ u c₀ + urnDraw ρ hρ u i) * urnNBSeq ρ hρ (r + 1) m := by
          rw [← hq0_qi, add_assoc]
  rw [hmain, hsum_rest, one_mul]

lemma urnZeroTime_le_coe_iff (x : ℕ → UrnState × ℕ) {r T : ℕ} (_hr : 1 ≤ r) :
    urnZeroTime x r ≤ (T : WithTop ℕ) ↔ ∃ n ≤ T, urnZeroCount x n = r := by
  classical
  constructor
  · intro h
    unfold urnZeroTime at h
    split_ifs at h with hex
    · exact ⟨Nat.find hex, WithTop.coe_le_coe.mp h, Nat.find_spec hex⟩
    · simp at h
  · rintro ⟨n, hn, hcnt⟩
    have hex : ∃ m, urnZeroCount x m = r := ⟨n, hcnt⟩
    unfold urnZeroTime
    split_ifs
    exact WithTop.coe_le_coe.mpr ((Nat.find_min' hex hcnt).trans hn)

lemma urnZeroTime_eq_coe_iff (x : ℕ → UrnState × ℕ) {r n : ℕ} :
    urnZeroTime x r = (n : WithTop ℕ) ↔
      urnZeroCount x n = r ∧ ∀ k < n, urnZeroCount x k ≠ r := by
  classical
  constructor
  · intro h
    unfold urnZeroTime at h
    split_ifs at h with hex
    · have hfind : Nat.find hex = n := WithTop.coe_inj.mp h
      refine ⟨hfind ▸ Nat.find_spec hex, fun k hk => ?_⟩
      exact Nat.find_min hex (hfind.symm ▸ hk)
    · simp at h
  · rintro ⟨hcnt, hmin⟩
    have hex : ∃ m, urnZeroCount x m = r := ⟨n, hcnt⟩
    unfold urnZeroTime
    split_ifs
    exact WithTop.coe_inj.mpr
      (le_antisymm (Nat.find_min' ‹_› hcnt)
        (not_lt.mp fun hlt => hmin _ hlt (Nat.find_spec ‹_›)))

lemma measurable_urnZeroCount (n : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => urnZeroCount x n) := by
  classical
  have hfun : (fun x : ℕ → UrnState × ℕ => urnZeroCount x n) =
      fun x => ∑ m ∈ Finset.Icc 1 n, if (x m).2 = 0 then (1 : ℕ) else 0 := by
    ext x
    unfold urnZeroCount
    rw [Finset.card_filter]
  rw [hfun]
  refine Finset.measurable_sum _ fun m _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurable_snd.comp (measurable_pi_apply m)) (measurableSet_singleton 0)

lemma measurable_urnColorCount (n i : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => urnColorCount x n i) := by
  classical
  have hfun : (fun x : ℕ → UrnState × ℕ => urnColorCount x n i) =
      fun x => ∑ m ∈ Finset.Icc 1 n, if (x m).2 = i then (1 : ℕ) else 0 := by
    ext x
    unfold urnColorCount
    rw [Finset.card_filter]
  rw [hfun]
  refine Finset.measurable_sum _ fun m _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurable_snd.comp (measurable_pi_apply m)) (measurableSet_singleton i)

lemma measurableSet_urnZeroTime_eq (r n : ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ | urnZeroTime x r = (n : WithTop ℕ)} := by
  have hset : {x : ℕ → UrnState × ℕ | urnZeroTime x r = (n : WithTop ℕ)} =
      {x | urnZeroCount x n = r} ∩ ⋂ k ∈ Finset.range n, {x | urnZeroCount x k ≠ r} := by
    ext x
    simp [urnZeroTime_eq_coe_iff, Finset.mem_range]
  rw [hset]
  refine MeasurableSet.inter ((measurable_urnZeroCount n) (measurableSet_singleton r)) ?_
  refine Finset.measurableSet_biInter _ fun k _ => ?_
  exact ((measurable_urnZeroCount k) (measurableSet_singleton r)).compl

lemma measurableSet_urnZeroTime_le_and_drawCount (T r i m : ℕ) (_hr : 1 ≤ r) :
    MeasurableSet {x : ℕ → UrnState × ℕ |
      urnZeroTime x r ≤ (T : WithTop ℕ) ∧ urnDrawCountAtZeroTime x r i = m} := by
  have hset : {x : ℕ → UrnState × ℕ |
      urnZeroTime x r ≤ (T : WithTop ℕ) ∧ urnDrawCountAtZeroTime x r i = m} =
      ⋃ n ∈ Finset.range (T + 1),
        ({x | urnZeroTime x r = (n : WithTop ℕ)} ∩ {x | urnColorCount x n i = m}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
    constructor
    · rintro ⟨hle, hdraw⟩
      have hne : urnZeroTime x r ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) hle
      obtain ⟨n₀, hn₀⟩ := WithTop.ne_top_iff_exists.mp hne
      have hn₀_le : n₀ ≤ T := WithTop.coe_le_coe.mp (hn₀ ▸ hle)
      refine ⟨n₀, Nat.lt_succ_of_le hn₀_le, hn₀.symm, ?_⟩
      change urnColorCount x ((urnZeroTime x r).untopD 0) i = m at hdraw
      rw [← hn₀] at hdraw
      exact hdraw
    · rintro ⟨n, hn, heq, hcnt⟩
      refine ⟨heq ▸ WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp hn), ?_⟩
      change urnColorCount x ((urnZeroTime x r).untopD 0) i = m
      rw [heq]
      exact hcnt
  rw [hset]
  refine Finset.measurableSet_biUnion (Finset.range (T + 1)) fun n _ => ?_
  exact (measurableSet_urnZeroTime_eq r n).inter
    ((measurable_urnColorCount n i) (measurableSet_singleton m))

lemma urnZeroTime_urnCons_one_of_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 = 0) : urnZeroTime (urnCons s₀ y) 1 = 1 := by
  rw [show (1 : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ) from rfl, urnZeroTime_eq_coe_iff]
  refine ⟨?_, fun k hk => ?_⟩
  · rw [urnZeroCount_urnCons, hy, urnZeroCount_zero]; simp
  · obtain rfl : k = 0 := by omega
    rw [urnZeroCount_zero]
    omega

lemma urnZeroTime_urnCons_of_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 = 0) {r : ℕ} (hr : 1 ≤ r) (T : ℕ) :
    urnZeroTime (urnCons s₀ y) (r + 1) ≤ ((T + 1 : ℕ) : WithTop ℕ) ↔
      urnZeroTime y r ≤ (T : WithTop ℕ) := by
  rw [urnZeroTime_le_coe_iff _ (by omega), urnZeroTime_le_coe_iff _ hr]
  constructor
  · rintro ⟨n, hn, hcnt⟩
    rcases n with _ | n'
    · rw [urnZeroCount_zero] at hcnt; omega
    · refine ⟨n', by omega, ?_⟩
      rw [urnZeroCount_urnCons, hy] at hcnt
      simp only [↓reduceIte] at hcnt
      omega
  · rintro ⟨n', hn', hcnt'⟩
    refine ⟨n' + 1, by omega, ?_⟩
    rw [urnZeroCount_urnCons, hy, hcnt']
    simp only [↓reduceIte]
    omega

lemma urnZeroTime_untopD_urnCons_of_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 = 0) {r : ℕ} (hr : 1 ≤ r) (hfin : urnZeroTime y r ≠ ⊤) :
    (urnZeroTime (urnCons s₀ y) (r + 1)).untopD 0 = (urnZeroTime y r).untopD 0 + 1 := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hspec := (urnZeroTime_eq_coe_iff y).mp hn.symm
  have hcons : urnZeroTime (urnCons s₀ y) (r + 1) = ((n + 1 : ℕ) : WithTop ℕ) := by
    rw [urnZeroTime_eq_coe_iff]
    refine ⟨?_, fun k hk => ?_⟩
    · rw [urnZeroCount_urnCons, hy, hspec.1]; simp only [↓reduceIte]; omega
    · rcases k with _ | k'
      · rw [urnZeroCount_zero]; omega
      · rw [urnZeroCount_urnCons, hy]
        have hk' := hspec.2 k' (by omega)
        simp only [↓reduceIte]
        omega
  simp [hcons, ← hn]
  rfl

lemma urnZeroTime_urnCons_of_ne_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 ≠ 0) {r : ℕ} (hr : 1 ≤ r) (T : ℕ) :
    urnZeroTime (urnCons s₀ y) r ≤ ((T + 1 : ℕ) : WithTop ℕ) ↔
      urnZeroTime y r ≤ (T : WithTop ℕ) := by
  rw [urnZeroTime_le_coe_iff _ hr, urnZeroTime_le_coe_iff _ hr]
  constructor
  · rintro ⟨n, hn, hcnt⟩
    rcases n with _ | n'
    · rw [urnZeroCount_zero] at hcnt; omega
    · refine ⟨n', by omega, ?_⟩
      rw [urnZeroCount_urnCons] at hcnt
      simp only [hy, ↓reduceIte, zero_add] at hcnt
      exact hcnt
  · rintro ⟨n', hn', hcnt'⟩
    refine ⟨n' + 1, by omega, ?_⟩
    rw [urnZeroCount_urnCons]
    simp only [hy, ↓reduceIte, zero_add, hcnt']

lemma urnZeroTime_untopD_urnCons_of_ne_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 ≠ 0) {r : ℕ} (hr : 1 ≤ r) (hfin : urnZeroTime y r ≠ ⊤) :
    (urnZeroTime (urnCons s₀ y) r).untopD 0 = (urnZeroTime y r).untopD 0 + 1 := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hspec := (urnZeroTime_eq_coe_iff y).mp hn.symm
  have hcons : urnZeroTime (urnCons s₀ y) r = ((n + 1 : ℕ) : WithTop ℕ) := by
    rw [urnZeroTime_eq_coe_iff]
    refine ⟨?_, fun k hk => ?_⟩
    · rw [urnZeroCount_urnCons]; simp [hy, hspec.1]
    · rcases k with _ | k'
      · rw [urnZeroCount_zero]; omega
      · rw [urnZeroCount_urnCons]
        have hk' := hspec.2 k' (by omega)
        simp [hy, hk']
  simp [hcons, ← hn]
  rfl

/-- Splitting a `urnStepPMF` `tsum` into the `ν`-average over `j` and the finite colour
sum over `Fin (addColors j u).colors`. -/
theorem tsum_urnStepPMF_mul (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (u : UrnState)
    (F : UrnState × ℕ → ℝ≥0∞) :
    ∑' s₁ : UrnState × ℕ, urnStepPMF ρ hρ ν u s₁ * F s₁ =
      ∑' j : ℕ, ν j *
        ∑ c : Fin (addColors j u).colors,
          urnDraw ρ hρ (addColors j u) c * F (addColors j u, c.val) := by
  classical
  have hexpand : ∀ s₁ : UrnState × ℕ, urnStepPMF ρ hρ ν u s₁ * F s₁ =
      ∑' j : ℕ, ν j *
        (((urnDraw ρ hρ (addColors j u)).map fun c => (addColors j u, c.val)) s₁ * F s₁) := by
    intro s₁
    simp only [urnStepPMF, PMF.bind_apply]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun j => ?_
    rw [mul_assoc]
  simp_rw [hexpand]
  rw [tsum_comm]
  refine tsum_congr fun j => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  have hmap : ∀ s₁ : UrnState × ℕ,
      ((urnDraw ρ hρ (addColors j u)).map fun c => (addColors j u, c.val)) s₁ * F s₁ =
        ∑' c : Fin (addColors j u).colors,
          (if s₁ = (addColors j u, c.val) then
            urnDraw ρ hρ (addColors j u) c * F (addColors j u, c.val)
          else 0) := by
    intro s₁
    rw [PMF.map_apply]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun c => ?_
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [hmap]
  rw [tsum_comm, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tsum_eq_single (addColors j u, c.val)]
  · simp
  · intro s₁ hs₁
    simp [hs₁]

/-- Finite-horizon upper bound on the joint event `{τ_r ≤ T, Y_r^i = m}` starting from any state
`(u, d)` with color `i` already present (`1 ≤ i < u.colors`). -/
theorem urnTrajectoryFrom_zeroTime_le_urnNBSeq {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (T : ℕ) : ∀ (u : UrnState) (d r i m : ℕ), 1 ≤ r → 1 ≤ i → i < u.colors →
      urnTrajectoryFrom ρ hρ ν (u, d)
        {x | urnZeroTime x r ≤ (T : WithTop ℕ) ∧ urnDrawCountAtZeroTime x r i = m} ≤
        urnNBSeq ρ hρ r m := by
  induction T with
  | zero =>
    intro u d r i m hr _ _
    have hempty : {x : ℕ → UrnState × ℕ |
        urnZeroTime x r ≤ ((0 : ℕ) : WithTop ℕ) ∧ urnDrawCountAtZeroTime x r i = m} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hle
      obtain ⟨n, hn, hcnt⟩ := (urnZeroTime_le_coe_iff x hr).mp hle
      obtain rfl : n = 0 := by omega
      rw [urnZeroCount_zero] at hcnt
      omega
    rw [hempty, measure_empty]
    exact bot_le
  | succ T ih =>
    intro u d r i m hr hi hiu
    let S : Set (ℕ → UrnState × ℕ) :=
      {x | urnZeroTime x r ≤ ((T + 1 : ℕ) : WithTop ℕ) ∧ urnDrawCountAtZeroTime x r i = m}
    have hS : MeasurableSet S := measurableSet_urnZeroTime_le_and_drawCount (T + 1) r i m hr
    rw [← MeasureTheory.lintegral_indicator_one hS,
      show (∫⁻ x, S.indicator 1 x ∂urnTrajectoryFrom ρ hρ ν (u, d)) =
        ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) x ∂urnTrajectoryFrom ρ hρ ν (u, d) from rfl,
      lintegral_urnTrajectoryFrom ρ hρ ν (u, d) (Measurable.indicator measurable_const hS),
      tsum_urnStepPMF_mul]
    have hinner : ∀ (j : ℕ) (c : Fin (addColors j u).colors),
        ∫⁻ y, S.indicator 1 (urnCons (u, d) y)
          ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) ≤
          if c.val = 0 then urnNBSeq ρ hρ (r - 1) m
          else if c.val = i then (if m = 0 then 0 else urnNBSeq ρ hρ r (m - 1))
          else urnNBSeq ρ hρ r m := by
      intro j c
      have hae := urnTrajectoryFrom_ae_zero ρ hρ ν (addColors j u, c.val)
      have hcongr : ∫⁻ y, S.indicator 1 (urnCons (u, d) y)
          ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
          ∫⁻ y, (if c.val = 0 then
              if r = 1 then (if m = 0 then (1 : ℝ≥0∞) else 0)
              else {y | urnZeroTime y (r - 1) ≤ (T : WithTop ℕ) ∧
                urnDrawCountAtZeroTime y (r - 1) i = m}.indicator 1 y
            else if c.val = i then
              if m = 0 then (0 : ℝ≥0∞)
              else {y | urnZeroTime y r ≤ (T : WithTop ℕ) ∧
                urnDrawCountAtZeroTime y r i = m - 1}.indicator 1 y
            else
              {y | urnZeroTime y r ≤ (T : WithTop ℕ) ∧
                urnDrawCountAtZeroTime y r i = m}.indicator 1 y)
            ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [hae] with y hy
        have hy2 : (y 0).2 = c.val := congrArg Prod.snd hy
        by_cases hc0 : c.val = 0
        · have hy0 : (y 0).2 = 0 := hy2.trans hc0
          simp only [hc0, ↓reduceIte]
          by_cases hr1 : r = 1
          · subst hr1
            simp only [↓reduceIte]
            have hzt : urnZeroTime (urnCons (u, d) y) 1 = 1 :=
              urnZeroTime_urnCons_one_of_zero hy0
            have hdraw : urnDrawCountAtZeroTime (urnCons (u, d) y) 1 i = 0 := by
              rw [urnDrawCountAtZeroTime, hzt]
              change urnColorCount (urnCons (u, d) y) 1 i = 0
              rw [urnColorCount_urnCons, hy0]
              simp only [show (0 : ℕ) ≠ i by omega, ↓reduceIte, zero_add]
              simp [urnColorCount]
            by_cases hm0 : m = 0
            · have hmem : urnCons (u, d) y ∈ S := by
                simp [S, hzt, hdraw, hm0]
              simp [hm0, Set.indicator_of_mem hmem]
            · have hnotmem : urnCons (u, d) y ∉ S := by
                simp only [S, Set.mem_ofPred_eq, hzt, hdraw]
                rintro ⟨_, h⟩
                exact hm0 h.symm
              simp [hm0, Set.indicator_of_notMem hnotmem]
          · simp only [hr1, ↓reduceIte]
            obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
            have hr' : 1 ≤ r' := by omega
            have heqv : urnCons (u, d) y ∈ S ↔
                urnZeroTime y r' ≤ (T : WithTop ℕ) ∧
                  urnDrawCountAtZeroTime y r' i = m := by
              simp only [S, Set.mem_ofPred_eq,
                urnZeroTime_urnCons_of_zero hy0 hr' T]
              constructor
              · rintro ⟨hle, hdraw⟩
                refine ⟨hle, ?_⟩
                have hfin : urnZeroTime y r' ≠ ⊤ :=
                  ne_top_of_le_ne_top WithTop.coe_ne_top hle
                have huntop := urnZeroTime_untopD_urnCons_of_zero (s₀ := (u, d)) hy0 hr' hfin
                have hdraw' : urnColorCount (urnCons (u, d) y)
                    ((urnZeroTime y r').untopD 0 + 1) i = m := by
                  simpa [urnDrawCountAtZeroTime, huntop] using hdraw
                rw [urnColorCount_urnCons, hy0] at hdraw'
                simp only [show (0 : ℕ) ≠ i by omega, ↓reduceIte, zero_add] at hdraw'
                exact hdraw'
              · rintro ⟨hle, hdraw⟩
                refine ⟨hle, ?_⟩
                have hfin : urnZeroTime y r' ≠ ⊤ :=
                  ne_top_of_le_ne_top WithTop.coe_ne_top hle
                have huntop := urnZeroTime_untopD_urnCons_of_zero (s₀ := (u, d)) hy0 hr' hfin
                simpa [urnDrawCountAtZeroTime, huntop, urnColorCount_urnCons, hy0,
                  show (0 : ℕ) ≠ i by omega] using hdraw
            by_cases hmem : urnCons (u, d) y ∈ S
            · have hmem' : y ∈ {y | urnZeroTime y r' ≤ (T : WithTop ℕ) ∧
                  urnDrawCountAtZeroTime y r' i = m} := by simpa [Nat.succ_sub_one] using heqv.mp hmem
              simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
            · have hmem' : y ∉ {y | urnZeroTime y r' ≤ (T : WithTop ℕ) ∧
                  urnDrawCountAtZeroTime y r' i = m} := by simpa [Nat.succ_sub_one] using mt heqv.mpr hmem
              simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
        · have hy0 : (y 0).2 ≠ 0 := fun h => hc0 (hy2.symm.trans h)
          simp only [hc0, ↓reduceIte]
          by_cases hci : c.val = i
          · have hyi : (y 0).2 = i := hy2.trans hci
            simp only [hci, ↓reduceIte]
            by_cases hm0 : m = 0
            · subst hm0
              simp only [↓reduceIte]
              have hnotmem : urnCons (u, d) y ∉ S := by
                rintro ⟨hle, hdraw⟩
                have hle' := (urnZeroTime_urnCons_of_ne_zero hy0 hr T).mp hle
                have hfin : urnZeroTime y r ≠ ⊤ :=
                  ne_top_of_le_ne_top WithTop.coe_ne_top hle'
                have huntop := urnZeroTime_untopD_urnCons_of_ne_zero (s₀ := (u, d)) hy0 hr hfin
                simp only [urnDrawCountAtZeroTime, huntop, urnColorCount_urnCons,
                  hyi, ↓reduceIte] at hdraw
                omega
              simp [Set.indicator_of_notMem hnotmem]
            · simp only [hm0, ↓reduceIte]
              have heqv : urnCons (u, d) y ∈ S ↔
                  urnZeroTime y r ≤ (T : WithTop ℕ) ∧
                    urnDrawCountAtZeroTime y r i = m - 1 := by
                simp only [S, Set.mem_ofPred_eq, urnZeroTime_urnCons_of_ne_zero hy0 hr T]
                constructor
                · rintro ⟨hle, hdraw⟩
                  refine ⟨hle, ?_⟩
                  have hfin : urnZeroTime y r ≠ ⊤ :=
                    ne_top_of_le_ne_top WithTop.coe_ne_top hle
                  have huntop := urnZeroTime_untopD_urnCons_of_ne_zero (s₀ := (u, d)) hy0 hr hfin
                  simp only [urnDrawCountAtZeroTime, huntop, urnColorCount_urnCons,
                    hyi, ↓reduceIte] at hdraw
                  unfold urnDrawCountAtZeroTime
                  omega
                · rintro ⟨hle, hdraw⟩
                  refine ⟨hle, ?_⟩
                  have hfin : urnZeroTime y r ≠ ⊤ :=
                    ne_top_of_le_ne_top WithTop.coe_ne_top hle
                  have huntop := urnZeroTime_untopD_urnCons_of_ne_zero (s₀ := (u, d)) hy0 hr hfin
                  simp only [urnDrawCountAtZeroTime, huntop, urnColorCount_urnCons,
                    hyi, ↓reduceIte]
                  change 1 + urnDrawCountAtZeroTime y r i = m
                  rw [hdraw]
                  omega
              by_cases hmem : urnCons (u, d) y ∈ S
              · have hmem' : y ∈ {y | urnZeroTime y r ≤ (T : WithTop ℕ) ∧
                    urnDrawCountAtZeroTime y r i = m - 1} := heqv.mp hmem
                simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
              · have hmem' : y ∉ {y | urnZeroTime y r ≤ (T : WithTop ℕ) ∧
                    urnDrawCountAtZeroTime y r i = m - 1} := mt heqv.mpr hmem
                simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
          · have hyi : (y 0).2 ≠ i := fun h => hci (hy2.symm.trans h)
            simp only [hci, ↓reduceIte]
            have heqv : urnCons (u, d) y ∈ S ↔
                urnZeroTime y r ≤ (T : WithTop ℕ) ∧
                  urnDrawCountAtZeroTime y r i = m := by
              simp only [S, Set.mem_ofPred_eq, urnZeroTime_urnCons_of_ne_zero hy0 hr T]
              constructor
              · rintro ⟨hle, hdraw⟩
                refine ⟨hle, ?_⟩
                have hfin : urnZeroTime y r ≠ ⊤ :=
                  ne_top_of_le_ne_top WithTop.coe_ne_top hle
                have huntop := urnZeroTime_untopD_urnCons_of_ne_zero (s₀ := (u, d)) hy0 hr hfin
                simpa [urnDrawCountAtZeroTime, huntop, urnColorCount_urnCons, hyi] using hdraw
              · rintro ⟨hle, hdraw⟩
                refine ⟨hle, ?_⟩
                have hfin : urnZeroTime y r ≠ ⊤ :=
                  ne_top_of_le_ne_top WithTop.coe_ne_top hle
                have huntop := urnZeroTime_untopD_urnCons_of_ne_zero (s₀ := (u, d)) hy0 hr hfin
                simpa [urnDrawCountAtZeroTime, huntop, urnColorCount_urnCons, hyi] using hdraw
            by_cases hmem : urnCons (u, d) y ∈ S
            · have hmem' : y ∈ {y | urnZeroTime y r ≤ (T : WithTop ℕ) ∧
                  urnDrawCountAtZeroTime y r i = m} := heqv.mp hmem
              simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
            · have hmem' : y ∉ {y | urnZeroTime y r ≤ (T : WithTop ℕ) ∧
                  urnDrawCountAtZeroTime y r i = m} := mt heqv.mpr hmem
              simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
      rw [hcongr]
      have hiu' : i < (addColors j u).colors := by
        rw [addColors_colors]; omega
      by_cases hc0 : c.val = 0
      · simp only [hc0, ↓reduceIte]
        by_cases hr1 : r = 1
        · subst hr1
          simp only [↓reduceIte, Nat.sub_self, urnNBSeq]
          by_cases hm0 : m = 0
          · simp only [hm0, ↓reduceIte, MeasureTheory.lintegral_const]
            exact le_of_eq (by unfold urnTrajectoryFrom; simp)
          · simp [hm0]
        · simp only [hr1, ↓reduceIte]
          rw [MeasureTheory.lintegral_indicator_one
            (measurableSet_urnZeroTime_le_and_drawCount T (r - 1) i m (by omega))]
          have hs1 : (addColors j u, c.val) = (addColors j u, 0) := by simp [hc0]
          rw [← hs1]
          exact ih (addColors j u) c.val (r - 1) i m (by omega) hi hiu'
      · simp only [hc0, ↓reduceIte]
        by_cases hci : c.val = i
        · simp only [hci, ↓reduceIte]
          by_cases hm0 : m = 0
          · simp [hm0]
          · simp only [hm0, ↓reduceIte]
            rw [MeasureTheory.lintegral_indicator_one
              (measurableSet_urnZeroTime_le_and_drawCount T r i (m - 1) hr)]
            have hs1 : (addColors j u, c.val) = (addColors j u, i) := by simp [hci]
            rw [← hs1]
            exact ih (addColors j u) c.val r i (m - 1) hr hi hiu'
        · simp only [hci, ↓reduceIte]
          rw [MeasureTheory.lintegral_indicator_one
            (measurableSet_urnZeroTime_le_and_drawCount T r i m hr)]
          exact ih (addColors j u) c.val r i m hr hi hiu'
    have hsum_j : ∀ j : ℕ,
        ∑ c : Fin (addColors j u).colors,
          urnDraw ρ hρ (addColors j u) c *
            ∫⁻ y, S.indicator 1 (urnCons (u, d) y)
              ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) ≤
          urnNBSeq ρ hρ r m := by
      intro j
      have hle1 : ∑ c : Fin (addColors j u).colors,
          urnDraw ρ hρ (addColors j u) c *
            ∫⁻ y, S.indicator 1 (urnCons (u, d) y)
              ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) ≤
          ∑ c : Fin (addColors j u).colors,
            urnDraw ρ hρ (addColors j u) c *
              (if c.val = 0 then urnNBSeq ρ hρ (r - 1) m
              else if c.val = i then (if m = 0 then 0 else urnNBSeq ρ hρ r (m - 1))
              else urnNBSeq ρ hρ r m) :=
        Finset.sum_le_sum fun c _ => by gcongr; exact hinner j c
      refine hle1.trans_eq ?_
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hiu' : i < (addColors j u).colors := by
        have := addColors_colors j u; omega
      simpa [Nat.succ_sub_one] using
        urnDraw_collapse_urnNBSeq hρ (addColors j u) ⟨i, hiu'⟩ (Nat.ne_of_gt hi) r' m
    calc ∑' j : ℕ, ν j *
          ∑ c : Fin (addColors j u).colors,
            urnDraw ρ hρ (addColors j u) c *
              ∫⁻ y, S.indicator 1 (urnCons (u, d) y)
                ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)
        ≤ ∑' j : ℕ, ν j * urnNBSeq ρ hρ r m :=
          tsum_le_tsum fun j => by gcongr; exact hsum_j j
      _ = (∑' j : ℕ, ν j) * urnNBSeq ρ hρ r m := ENNReal.tsum_mul_right
      _ = urnNBSeq ρ hρ r m := by rw [ν.tsum_coe, one_mul]

/-- Infinite-horizon upper bound on `{τ_r < ⊤, Y_r^i = m}` obtained by taking `T → ∞`. -/
theorem urnTrajectoryFrom_zeroTime_ne_top_le_urnNBSeq {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ)
    (u : UrnState) (d r i m : ℕ) (hr : 1 ≤ r) (hi : 1 ≤ i) (hiu : i < u.colors) :
    urnTrajectoryFrom ρ hρ ν (u, d)
        {x | urnZeroTime x r ≠ ⊤ ∧ urnDrawCountAtZeroTime x r i = m} ≤
      urnNBSeq ρ hρ r m := by
  let S : ℕ → Set (ℕ → UrnState × ℕ) := fun T =>
    {x | urnZeroTime x r ≤ (T : WithTop ℕ) ∧ urnDrawCountAtZeroTime x r i = m}
  have hmono : Monotone S := by
    intro T₁ T₂ hT x hx
    exact ⟨hx.1.trans (WithTop.coe_le_coe.mpr hT), hx.2⟩
  have hunion : {x : ℕ → UrnState × ℕ |
      urnZeroTime x r ≠ ⊤ ∧ urnDrawCountAtZeroTime x r i = m} = ⋃ T : ℕ, S T := by
    ext x
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hne, hdraw⟩
      obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hne
      exact ⟨T, hT ▸ le_rfl, hdraw⟩
    · rintro ⟨T, hle, hdraw⟩
      exact ⟨ne_top_of_le_ne_top WithTop.coe_ne_top hle, hdraw⟩
  rw [hunion, hmono.measure_iUnion]
  exact iSup_le fun T => urnTrajectoryFrom_zeroTime_le_urnNBSeq hρ ν T u d r i m hr hi hiu

/-! ### Step 3: Finite mean hitting time, a.s. finiteness, and Lemma 3.3 / Prop 3.4 -/

private lemma urnDraw_nonroot_sum_mul (ρ : ℝ) (hρ : 0 < ρ) (u : UrnState) (a : ℝ≥0∞) :
    ∑ c : Fin u.colors, urnDraw ρ hρ u c * (if c.val = 0 then (0 : ℝ≥0∞) else a) =
      (((u.colors - 1 : ℕ) : ℝ≥0∞) / urnTotal ρ u) * a := by
  let c₀ : Fin u.colors := ⟨0, by have := u.one_le; omega⟩
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun c : Fin u.colors => urnDraw ρ hρ u c * (if c.val = 0 then (0 : ℝ≥0∞) else a))
    (Finset.mem_univ c₀)
  rw [← hsplit]
  have hc₀ : urnDraw ρ hρ u c₀ * (if c₀.val = 0 then (0 : ℝ≥0∞) else a) = 0 := by simp [c₀]
  rw [hc₀, zero_add]
  have hrest : ∀ c ∈ Finset.univ.erase c₀,
      urnDraw ρ hρ u c * (if c.val = 0 then (0 : ℝ≥0∞) else a) = (1 / urnTotal ρ u) * a := by
    intro c hc
    have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
    have hcv : c.val ≠ 0 := fun h => hne (Fin.ext h)
    simp only [hcv, ↓reduceIte]
    congr 1
    rw [urnDraw, PMF.normalize_apply]
    have hw : urnWeight ρ u c = 1 := by simp [urnWeight, urnWeightNat, hcv]
    have ht : (∑' x, urnWeight ρ u x) = urnTotal ρ u := by
      rw [tsum_fintype, sum_urnWeight]
    rw [hw, ht, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₀),
    Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_one_div]

/-- The total urn weight in `ℝ≥0∞` is `ofReal (ρ + (colors - 1))`. -/
lemma urnTotal_eq_ofReal (ρ : ℝ) (hρ : 0 < ρ) (u : UrnState) :
    urnTotal ρ u = ENNReal.ofReal (ρ + (u.colors - 1 : ℕ)) := by
  have h1 := urnTotal_addColors ρ 0 ⟨1, le_rfl⟩
  have hu : urnTotal ρ u = ENNReal.ofReal ρ + ((u.colors - 1 : ℕ) : ℝ≥0∞) := by
    have h := urnTotal_addColors ρ (u.colors - 1) ⟨1, le_rfl⟩
    have hst : addColors (u.colors - 1) ⟨1, le_rfl⟩ = u := by
      cases u with | mk cols hcols => simp [addColors]; omega
    rw [hst] at h
    rw [h]
    have hbase : urnTotal ρ ⟨1, le_rfl⟩ = ENNReal.ofReal ρ := by
      rw [urnTotal]
      simp
    rw [hbase]
  rw [hu, ENNReal.ofReal_add hρ.le (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private lemma untopD_min_natCast_eq_sum (T : ℕ) (w : WithTop ℕ) :
    (min (T : WithTop ℕ) w).untopD 0 =
      ∑ t ∈ Finset.range T, if (t : WithTop ℕ) < w then (1 : ℕ) else 0 := by
  induction w with
  | top =>
    simp only [min_top_right]
    have h1 : ∀ t : ℕ, (t : WithTop ℕ) < ⊤ := fun t => by
      rw [← WithTop.coe_natCast]
      exact WithTop.coe_lt_top t
    simp only [h1, ↓reduceIte, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [← WithTop.coe_natCast]
    rfl
  | coe n =>
    rw [← WithTop.coe_natCast T, ← WithTop.coe_min]
    change min T n = ∑ t ∈ Finset.range T, if (t : WithTop ℕ) < (n : WithTop ℕ) then 1 else 0
    have hsum : (∑ t ∈ Finset.range T,
        if (t : WithTop ℕ) < (n : WithTop ℕ) then (1 : ℕ) else 0) =
        ((Finset.range T).filter (fun t => t < n)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [Nat.cast_lt]
    rw [hsum]
    have hflt : (Finset.range T).filter (fun t => t < n) = Finset.range (min T n) := by
      ext t
      simp [Finset.mem_range, lt_min_iff]
    rw [hflt, Finset.card_range]

private lemma measurable_min_urnZeroTime_untopD (T : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ =>
      (((min (T : WithTop ℕ) (urnZeroTime x 1)).untopD 0 : ℕ) : ℝ≥0∞)) := by
  refine measurable_from_top.comp ?_
  have hfun : (fun x : ℕ → UrnState × ℕ => (min (T : WithTop ℕ) (urnZeroTime x 1)).untopD 0) =
      fun x => ∑ t ∈ Finset.range T,
        if (t : WithTop ℕ) < urnZeroTime x 1 then (1 : ℕ) else 0 := by
    ext x
    exact untopD_min_natCast_eq_sum T (urnZeroTime x 1)
  rw [hfun]
  refine Finset.measurable_sum _ fun t _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  have hset : {x : ℕ → UrnState × ℕ | (t : WithTop ℕ) < urnZeroTime x 1} =
      ⋂ k ∈ Finset.range (t + 1), {x | urnZeroTime x 1 ≠ (k : WithTop ℕ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
    constructor
    · intro hlt k hk heq
      rw [heq, Nat.cast_lt] at hlt
      omega
    · intro hne
      rcases eq_or_ne (urnZeroTime x 1) ⊤ with htop | hfin
      · rw [htop, ← WithTop.coe_natCast]
        exact WithTop.coe_lt_top t
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
        rw [← hn, ← WithTop.coe_natCast, WithTop.coe_lt_coe]
        by_contra hle
        exact hne n (Nat.lt_succ_of_le (not_lt.mp hle)) hn.symm
  rw [hset]
  exact Finset.measurableSet_biInter _ fun k _ => (measurableSet_urnZeroTime_eq 1 k).compl

private lemma min_urnZeroTime_urnCons_of_ne_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 ≠ 0) (T : ℕ) :
    (min ((T + 1 : ℕ) : WithTop ℕ) (urnZeroTime (urnCons s₀ y) 1)).untopD 0 =
      1 + (min (T : WithTop ℕ) (urnZeroTime y 1)).untopD 0 := by
  rcases eq_or_ne (urnZeroTime y 1) ⊤ with htop | hfin
  · have hcons_top : urnZeroTime (urnCons s₀ y) 1 = ⊤ := by
      by_contra hne
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
      have hspec := (urnZeroTime_eq_coe_iff (urnCons s₀ y)).mp hn.symm
      rcases n with _ | n'
      · rw [urnZeroCount_zero] at hspec; omega
      · have hle : urnZeroTime y 1 ≤ (n' : WithTop ℕ) := by
          rw [urnZeroTime_le_coe_iff y le_rfl]
          refine ⟨n', le_rfl, ?_⟩
          have hcnt := hspec.1
          rw [urnZeroCount_urnCons] at hcnt
          simp only [hy, ↓reduceIte, zero_add] at hcnt
          exact hcnt
        rw [htop] at hle
        simp at hle
    rw [untopD_min_natCast_eq_sum, untopD_min_natCast_eq_sum]
    have h1 : ∀ t : ℕ, (t : WithTop ℕ) < urnZeroTime (urnCons s₀ y) 1 := fun t => by
      rw [hcons_top, ← WithTop.coe_natCast]; exact WithTop.coe_lt_top t
    have h2 : ∀ t : ℕ, (t : WithTop ℕ) < urnZeroTime y 1 := fun t => by
      rw [htop, ← WithTop.coe_natCast]; exact WithTop.coe_lt_top t
    simp [h1, h2]
    omega
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hspec := (urnZeroTime_eq_coe_iff y).mp hn.symm
    have hcons : urnZeroTime (urnCons s₀ y) 1 = ((n + 1 : ℕ) : WithTop ℕ) := by
      rw [urnZeroTime_eq_coe_iff]
      refine ⟨?_, fun k hk => ?_⟩
      · rw [urnZeroCount_urnCons]; simp [hy, hspec.1]
      · rcases k with _ | k'
        · rw [urnZeroCount_zero]; omega
        · rw [urnZeroCount_urnCons]
          have hk' := hspec.2 k' (by omega)
          simp [hy, hk']
    rw [hcons, ← hn, ← WithTop.coe_natCast (T + 1), ← WithTop.coe_natCast (n + 1),
      ← WithTop.coe_natCast T, ← WithTop.coe_min, ← WithTop.coe_min]
    change min (T + 1) (n + 1) = 1 + min T n
    omega

/-- Truncated first return time to color `0` has expectation bounded by `(ρ + u.colors - 1) / (ρ - νMean)`. -/
theorem urnTrajectoryFrom_min_zeroTime_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (T : ℕ) : ∀ (u : UrnState) (d : ℕ),
      ∫⁻ x, (((min (T : WithTop ℕ) (urnZeroTime x 1)).untopD 0 : ℕ) : ℝ≥0∞)
        ∂urnTrajectoryFrom ρ hρ ν (u, d) ≤
      ENNReal.ofReal ((ρ + (u.colors - 1 : ℕ)) /
        (ρ - ∑' j : ℕ, (j : ℝ) * (ν j).toReal)) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hdiff : 0 < ρ - νMean := sub_pos.mpr hρν
  induction T with
  | zero =>
    intro u d
    simp
  | succ T ih =>
    intro u d
    rw [lintegral_urnTrajectoryFrom ρ hρ ν (u, d) (measurable_min_urnZeroTime_untopD (T + 1)),
      tsum_urnStepPMF_mul]
    have hinner : ∀ (j : ℕ) (c : Fin (addColors j u).colors),
        ∫⁻ y, (((min ((T + 1 : ℕ) : WithTop ℕ) (urnZeroTime (urnCons (u, d) y) 1)).untopD 0 : ℕ) : ℝ≥0∞)
          ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) ≤
          (1 : ℝ≥0∞) + if c.val = 0 then (0 : ℝ≥0∞)
          else ENNReal.ofReal ((ρ + ((addColors j u).colors - 1 : ℕ)) / (ρ - νMean)) := by
      intro j c
      have hae := urnTrajectoryFrom_ae_zero ρ hρ ν (addColors j u, c.val)
      by_cases hc0 : c.val = 0
      · have hcongr : ∫⁻ y, (((min ((T + 1 : ℕ) : WithTop ℕ)
            (urnZeroTime (urnCons (u, d) y) 1)).untopD 0 : ℕ) : ℝ≥0∞)
            ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) = 1 := by
          have h1 : ∫⁻ y, (((min ((T + 1 : ℕ) : WithTop ℕ)
              (urnZeroTime (urnCons (u, d) y) 1)).untopD 0 : ℕ) : ℝ≥0∞)
              ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
              ∫⁻ _y, (1 : ℝ≥0∞) ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
            refine MeasureTheory.lintegral_congr_ae ?_
            filter_upwards [hae] with y hy
            have hy0 : (y 0).2 = 0 := (congrArg Prod.snd hy).trans hc0
            have hzt := urnZeroTime_urnCons_one_of_zero (s₀ := (u, d)) hy0
            have hmin : min ((T + 1 : ℕ) : WithTop ℕ) (1 : WithTop ℕ) = 1 :=
              min_eq_right (Nat.cast_le.mpr (Nat.le_add_left 1 T))
            rw [hzt, hmin, show (1 : WithTop ℕ) = WithTop.some 1 from rfl, WithTop.untopD_coe]
            norm_cast
          rw [h1, MeasureTheory.lintegral_const]
          have hprob : (urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)) Set.univ = 1 := by
            unfold urnTrajectoryFrom; simp
          simp [hprob]
        rw [hcongr, hc0]
        simp
      · have hcongr : ∫⁻ y, (((min ((T + 1 : ℕ) : WithTop ℕ)
            (urnZeroTime (urnCons (u, d) y) 1)).untopD 0 : ℕ) : ℝ≥0∞)
            ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
            1 + ∫⁻ y, (((min (T : WithTop ℕ) (urnZeroTime y 1)).untopD 0 : ℕ) : ℝ≥0∞)
              ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
          have h1 : ∫⁻ y, (((min ((T + 1 : ℕ) : WithTop ℕ)
              (urnZeroTime (urnCons (u, d) y) 1)).untopD 0 : ℕ) : ℝ≥0∞)
              ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
              ∫⁻ y, (1 + (((min (T : WithTop ℕ) (urnZeroTime y 1)).untopD 0 : ℕ) : ℝ≥0∞))
                ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
            refine MeasureTheory.lintegral_congr_ae ?_
            filter_upwards [hae] with y hy
            have hy0 : (y 0).2 ≠ 0 := fun h => hc0 ((congrArg Prod.snd hy).symm.trans h)
            rw [min_urnZeroTime_urnCons_of_ne_zero hy0 T, Nat.cast_add, Nat.cast_one]
          rw [h1, MeasureTheory.lintegral_add_left measurable_const]
          have hprob : (urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)) Set.univ = 1 := by
            unfold urnTrajectoryFrom; simp
          simp [hprob]
        rw [hcongr]
        simp only [hc0, ↓reduceIte]
        exact add_le_add (le_refl 1) (ih (addColors j u) c.val)
    have hsum_j : ∀ j : ℕ,
        ∑ c : Fin (addColors j u).colors,
          urnDraw ρ hρ (addColors j u) c *
            ∫⁻ y, (((min ((T + 1 : ℕ) : WithTop ℕ)
              (urnZeroTime (urnCons (u, d) y) 1)).untopD 0 : ℕ) : ℝ≥0∞)
              ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) ≤
          1 + ENNReal.ofReal (((u.colors - 1 : ℕ) + (j : ℝ)) / (ρ - νMean)) := by
      intro j
      have hle1 : ∑ c : Fin (addColors j u).colors,
          urnDraw ρ hρ (addColors j u) c *
            ∫⁻ y, (((min ((T + 1 : ℕ) : WithTop ℕ)
              (urnZeroTime (urnCons (u, d) y) 1)).untopD 0 : ℕ) : ℝ≥0∞)
              ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) ≤
          ∑ c : Fin (addColors j u).colors,
            urnDraw ρ hρ (addColors j u) c *
              (1 + if c.val = 0 then (0 : ℝ≥0∞)
                else ENNReal.ofReal ((ρ + ((addColors j u).colors - 1 : ℕ)) / (ρ - νMean))) :=
        Finset.sum_le_sum fun c _ => by gcongr; exact hinner j c
      refine hle1.trans_eq ?_
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
      have hpmf : ∑ c : Fin (addColors j u).colors, urnDraw ρ hρ (addColors j u) c = 1 :=
        (tsum_fintype _).symm.trans (urnDraw ρ hρ (addColors j u)).tsum_coe
      rw [hpmf, urnDraw_nonroot_sum_mul ρ hρ (addColors j u)]
      congr 1
      have hcols : ((addColors j u).colors - 1 : ℕ) = (u.colors - 1) + j := by
        have := addColors_colors j u
        have hu1 := u.one_le
        omega
      rw [urnTotal_eq_ofReal ρ hρ (addColors j u), hcols]
      have hpos : 0 < ρ + (((u.colors - 1) + j : ℕ) : ℝ) := by positivity
      rw [← ENNReal.ofReal_natCast ((u.colors - 1) + j),
        ← ENNReal.ofReal_div_of_pos hpos,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hne : ρ + (((u.colors - 1) + j : ℕ) : ℝ) ≠ 0 := hpos.ne'
      push_cast
      field_simp [hne]
    have htsum_j : ∑' j : ℕ, ν j *
        (1 + ENNReal.ofReal (((u.colors - 1 : ℕ) + (j : ℝ)) / (ρ - νMean))) =
        ENNReal.ofReal ((ρ + (u.colors - 1 : ℕ)) / (ρ - νMean)) := by
      have hsplit : ∀ j : ℕ, ν j *
          (1 + ENNReal.ofReal (((u.colors - 1 : ℕ) + (j : ℝ)) / (ρ - νMean))) =
          ν j * (1 + ENNReal.ofReal ((u.colors - 1 : ℕ) / (ρ - νMean))) +
            ENNReal.ofReal ((1 / (ρ - νMean)) * ((j : ℝ) * (ν j).toReal)) := by
        intro j
        have hj1 : ((u.colors - 1 : ℕ) + (j : ℝ)) / (ρ - νMean) =
            (u.colors - 1 : ℕ) / (ρ - νMean) + (j : ℝ) / (ρ - νMean) := by ring
        rw [hj1, ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc, mul_add]
        congr 1
        have hνj : ν j = ENNReal.ofReal (ν j).toReal := (ENNReal.ofReal_toReal (PMF.apply_ne_top ν j)).symm
        rw [hνj, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        congr 1
        ring
      simp_rw [hsplit]
      rw [tsum_add, ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
      have hsumm_scaled : Summable fun j : ℕ => (1 / (ρ - νMean)) * ((j : ℝ) * (ν j).toReal) :=
        hν_summ.mul_left _
      have hnonneg : ∀ j : ℕ, 0 ≤ (1 / (ρ - νMean)) * ((j : ℝ) * (ν j).toReal) := fun j =>
        mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
      rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm_scaled, tsum_mul_left]
      have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      rw [h1, ← ENNReal.ofReal_add zero_le_one (by positivity),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hν0)]
      congr 1
      change 1 + (u.colors - 1 : ℕ) / (ρ - νMean) + (1 / (ρ - νMean)) * νMean =
        (ρ + (u.colors - 1 : ℕ)) / (ρ - νMean)
      have hne : ρ - νMean ≠ 0 := hdiff.ne'
      field_simp [hne]
      ring
    calc ∑' j : ℕ, ν j *
          ∑ c : Fin (addColors j u).colors,
            urnDraw ρ hρ (addColors j u) c *
              ∫⁻ y, (((min ((T + 1 : ℕ) : WithTop ℕ)
                (urnZeroTime (urnCons (u, d) y) 1)).untopD 0 : ℕ) : ℝ≥0∞)
                ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)
        ≤ ∑' j : ℕ, ν j *
            (1 + ENNReal.ofReal (((u.colors - 1 : ℕ) + (j : ℝ)) / (ρ - νMean))) :=
          tsum_le_tsum fun j => by gcongr; exact hsum_j j
      _ = ENNReal.ofReal ((ρ + (u.colors - 1 : ℕ)) / (ρ - νMean)) := htsum_j

/-- Under `νMean < ρ`, the first return time `τ_1` to color `0` is a.s. finite from any `(u, d)`. -/
theorem urnTrajectoryFrom_ae_zeroTime_one_ne_top {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (u : UrnState) (d : ℕ) :
    ∀ᵐ x ∂urnTrajectoryFrom ρ hρ ν (u, d), urnZeroTime x 1 ≠ ⊤ := by
  let f : ℕ → (ℕ → UrnState × ℕ) → ℝ≥0∞ := fun T x =>
    (((min (T : WithTop ℕ) (urnZeroTime x 1)).untopD 0 : ℕ) : ℝ≥0∞)
  have hmono : Monotone f := by
    intro T₁ T₂ hT x
    dsimp only [f]
    norm_cast
    rw [untopD_min_natCast_eq_sum, untopD_min_natCast_eq_sum]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hT)
  have hsup_lt : (∫⁻ x, (⨆ T : ℕ, f T x) ∂urnTrajectoryFrom ρ hρ ν (u, d)) < ⊤ := by
    rw [MeasureTheory.lintegral_iSup (fun T => measurable_min_urnZeroTime_untopD T) hmono]
    refine lt_of_le_of_lt (iSup_le fun T => urnTrajectoryFrom_min_zeroTime_le hρ hν_summ hρν T u d) ?_
    exact ENNReal.ofReal_lt_top
  have hae : ∀ᵐ x ∂urnTrajectoryFrom ρ hρ ν (u, d), (⨆ T : ℕ, f T x) < ⊤ :=
    MeasureTheory.ae_lt_top (Measurable.iSup fun T => measurable_min_urnZeroTime_untopD T) hsup_lt.ne
  filter_upwards [hae] with x hx
  intro htop
  have hinf : (⨆ T : ℕ, f T x) = ⊤ :=
    iSup_eq_top.mpr fun b hb => by
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne
      refine ⟨n, ?_⟩
      dsimp only [f]
      rw [untopD_min_natCast_eq_sum]
      have hsum : ∀ t : ℕ, (if (t : WithTop ℕ) < urnZeroTime x 1 then (1 : ℕ) else 0) = 1 := by
        intro t
        rw [htop, ← WithTop.coe_natCast]
        simp
      simpa [hsum] using hn
  exact absurd hinf hx.ne

private lemma urnZeroTime_eq_top_urnCons_of_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 = 0) {k : ℕ} (hk : 1 ≤ k) :
    urnZeroTime (urnCons s₀ y) (k + 1) = ⊤ ↔ urnZeroTime y k = ⊤ := by
  classical
  constructor
  · intro htop
    by_contra hne
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    have hspec := (urnZeroTime_eq_coe_iff y).mp hn.symm
    have hle : urnZeroTime (urnCons s₀ y) (k + 1) ≤ ((n + 1 : ℕ) : WithTop ℕ) := by
      rw [urnZeroTime_le_coe_iff _ (by omega)]
      refine ⟨n + 1, le_rfl, ?_⟩
      rw [urnZeroCount_urnCons, hy, hspec.1]
      simp only [↓reduceIte]
      omega
    rw [htop] at hle
    simp at hle
  · intro htop
    by_contra hne
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    have hspec := (urnZeroTime_eq_coe_iff (urnCons s₀ y)).mp hn.symm
    rcases n with _ | n'
    · rw [urnZeroCount_zero] at hspec; omega
    · have hle : urnZeroTime y k ≤ (n' : WithTop ℕ) := by
        rw [urnZeroTime_le_coe_iff y hk]
        refine ⟨n', le_rfl, ?_⟩
        have hcnt := hspec.1
        rw [urnZeroCount_urnCons, hy] at hcnt
        simp only [↓reduceIte] at hcnt
        omega
      rw [htop] at hle
      simp at hle

private lemma urnZeroTime_eq_top_urnCons_of_ne_zero {s₀ : UrnState × ℕ} {y : ℕ → UrnState × ℕ}
    (hy : (y 0).2 ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    urnZeroTime (urnCons s₀ y) k = ⊤ ↔ urnZeroTime y k = ⊤ := by
  classical
  constructor
  · intro htop
    by_contra hne
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    have hspec := (urnZeroTime_eq_coe_iff y).mp hn.symm
    have hle : urnZeroTime (urnCons s₀ y) k ≤ ((n + 1 : ℕ) : WithTop ℕ) := by
      rw [urnZeroTime_le_coe_iff _ hk]
      refine ⟨n + 1, le_rfl, ?_⟩
      rw [urnZeroCount_urnCons]
      simp only [hy, ↓reduceIte, zero_add, hspec.1]
    rw [htop] at hle
    simp at hle
  · intro htop
    by_contra hne
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    have hspec := (urnZeroTime_eq_coe_iff (urnCons s₀ y)).mp hn.symm
    rcases n with _ | n'
    · rw [urnZeroCount_zero] at hspec; omega
    · have hle : urnZeroTime y k ≤ (n' : WithTop ℕ) := by
        rw [urnZeroTime_le_coe_iff y hk]
        refine ⟨n', le_rfl, ?_⟩
        have hcnt := hspec.1
        rw [urnZeroCount_urnCons] at hcnt
        simp only [hy, ↓reduceIte, zero_add] at hcnt
        exact hcnt
      rw [htop] at hle
      simp at hle

private lemma measurableSet_urnZeroTime_eq_top (k : ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ | urnZeroTime x k = ⊤} := by
  have hset : {x : ℕ → UrnState × ℕ | urnZeroTime x k = ⊤} =
      ⋂ n : ℕ, {x | urnZeroTime x k ≠ (n : WithTop ℕ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro htop n heq
      rw [htop] at heq
      exact WithTop.top_ne_coe heq
    · intro hne
      by_contra hne_top
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne_top
      exact hne n hn.symm
  rw [hset]
  exact MeasurableSet.iInter fun n => (measurableSet_urnZeroTime_eq k n).compl

private lemma measurableSet_urnZeroTime_one_le (T : ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ | urnZeroTime x 1 ≤ (T : WithTop ℕ)} := by
  have hset : {x : ℕ → UrnState × ℕ | urnZeroTime x 1 ≤ (T : WithTop ℕ)} =
      ⋃ n ∈ Finset.range (T + 1), {x | urnZeroTime x 1 = (n : WithTop ℕ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro hle
      have hne : urnZeroTime x 1 ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
      exact ⟨n, Nat.lt_succ_of_le (WithTop.coe_le_coe.mp (hn ▸ hle)), hn.symm⟩
    · rintro ⟨n, hn, heq⟩
      exact heq ▸ WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp hn)
  rw [hset]
  exact Finset.measurableSet_biUnion (Finset.range (T + 1)) fun n _ =>
    measurableSet_urnZeroTime_eq 1 n

/-- Under `νMean < ρ`, every hitting time `τ_k` is a.s. finite from any `(u, d)`. -/
theorem urnTrajectoryFrom_ae_zeroTime_ne_top {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (k : ℕ) :
    ∀ (u : UrnState) (d : ℕ),
      ∀ᵐ x ∂urnTrajectoryFrom ρ hρ ν (u, d), urnZeroTime x k ≠ ⊤ := by
  induction k with
  | zero =>
    intro u d
    exact Filter.Eventually.of_forall fun x => by simp [urnZeroTime_zero]
  | succ k ihk =>
    rcases k with _ | k'
    · exact fun u d => urnTrajectoryFrom_ae_zeroTime_one_ne_top hρ hν_summ hρν u d
    · let k := k' + 1
      have hk : 1 ≤ k := by omega
      have hE : ∀ (T : ℕ) (u : UrnState) (d : ℕ),
          urnTrajectoryFrom ρ hρ ν (u, d)
            {x | urnZeroTime x 1 ≤ (T : WithTop ℕ) ∧ urnZeroTime x (k + 1) = ⊤} = 0 := by
        intro T
        induction T with
        | zero =>
          intro u d
          have hempty : {x : ℕ → UrnState × ℕ |
              urnZeroTime x 1 ≤ ((0 : ℕ) : WithTop ℕ) ∧ urnZeroTime x (k + 1) = ⊤} = ∅ := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hle
            obtain ⟨n, hn, hcnt⟩ := (urnZeroTime_le_coe_iff x le_rfl).mp hle
            obtain rfl : n = 0 := by omega
            rw [urnZeroCount_zero] at hcnt
            omega
          rw [hempty, measure_empty]
        | succ T ihT =>
          intro u d
          let S : Set (ℕ → UrnState × ℕ) :=
            {x | urnZeroTime x 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) ∧ urnZeroTime x (k + 1) = ⊤}
          have hS : MeasurableSet S :=
            (measurableSet_urnZeroTime_one_le (T + 1)).inter
              (measurableSet_urnZeroTime_eq_top (k + 1))
          rw [← MeasureTheory.lintegral_indicator_one hS,
            show (∫⁻ x, S.indicator 1 x ∂urnTrajectoryFrom ρ hρ ν (u, d)) =
              ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) x ∂urnTrajectoryFrom ρ hρ ν (u, d) from rfl,
            lintegral_urnTrajectoryFrom ρ hρ ν (u, d) (Measurable.indicator measurable_const hS),
            tsum_urnStepPMF_mul]
          have hinner : ∀ (j : ℕ) (c : Fin (addColors j u).colors),
              ∫⁻ y, S.indicator (fun _ => (1 : ℝ≥0∞)) (urnCons (u, d) y)
                ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) = 0 := by
            intro j c
            have hae := urnTrajectoryFrom_ae_zero ρ hρ ν (addColors j u, c.val)
            by_cases hc0 : c.val = 0
            · have hcongr : ∫⁻ y, S.indicator (fun _ => (1 : ℝ≥0∞)) (urnCons (u, d) y)
                  ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
                  urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)
                    {y | urnZeroTime y k = ⊤} := by
                rw [← MeasureTheory.lintegral_indicator_one (measurableSet_urnZeroTime_eq_top k)]
                refine MeasureTheory.lintegral_congr_ae ?_
                filter_upwards [hae] with y hy
                have hy0 : (y 0).2 = 0 := (congrArg Prod.snd hy).trans hc0
                have hzt := urnZeroTime_urnCons_one_of_zero (s₀ := (u, d)) hy0
                have heqv : urnCons (u, d) y ∈ S ↔ urnZeroTime y k = ⊤ := by
                  simp only [S, Set.mem_ofPred_eq, hzt,
                    urnZeroTime_eq_top_urnCons_of_zero hy0 hk]
                  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Nat.cast_le.mpr (Nat.le_add_left 1 T), h⟩⟩
                by_cases hmem : urnCons (u, d) y ∈ S
                · have hmem' : y ∈ {y | urnZeroTime y k = ⊤} := heqv.mp hmem
                  simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
                · have hmem' : y ∉ {y | urnZeroTime y k = ⊤} := mt heqv.mpr hmem
                  simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
              rw [hcongr]
              simpa using MeasureTheory.ae_iff.mp (ihk (addColors j u) c.val)
            · have hcongr : ∫⁻ y, S.indicator (fun _ => (1 : ℝ≥0∞)) (urnCons (u, d) y)
                  ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
                  urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)
                    {y | urnZeroTime y 1 ≤ (T : WithTop ℕ) ∧ urnZeroTime y (k + 1) = ⊤} := by
                have hmeas_S' : MeasurableSet {y : ℕ → UrnState × ℕ |
                    urnZeroTime y 1 ≤ (T : WithTop ℕ) ∧ urnZeroTime y (k + 1) = ⊤} :=
                  (measurableSet_urnZeroTime_one_le T).inter
                    (measurableSet_urnZeroTime_eq_top (k + 1))
                rw [← MeasureTheory.lintegral_indicator_one hmeas_S']
                refine MeasureTheory.lintegral_congr_ae ?_
                filter_upwards [hae] with y hy
                have hy0 : (y 0).2 ≠ 0 := fun h => hc0 ((congrArg Prod.snd hy).symm.trans h)
                have heqv : urnCons (u, d) y ∈ S ↔
                    urnZeroTime y 1 ≤ (T : WithTop ℕ) ∧ urnZeroTime y (k + 1) = ⊤ := by
                  simp only [S, Set.mem_ofPred_eq]
                  rw [urnZeroTime_urnCons_of_ne_zero hy0 le_rfl T,
                    urnZeroTime_eq_top_urnCons_of_ne_zero hy0 (by omega)]
                by_cases hmem : urnCons (u, d) y ∈ S
                · have hmem' : y ∈ {y | urnZeroTime y 1 ≤ (T : WithTop ℕ) ∧
                      urnZeroTime y (k + 1) = ⊤} := heqv.mp hmem
                  simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
                · have hmem' : y ∉ {y | urnZeroTime y 1 ≤ (T : WithTop ℕ) ∧
                      urnZeroTime y (k + 1) = ⊤} := mt heqv.mpr hmem
                  simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
              rw [hcongr]
              exact ihT (addColors j u) c.val
          simp_rw [hinner]
          simp
      intro u d
      rw [MeasureTheory.ae_iff]
      simp only [ne_eq, not_not]
      have hsub : {x : ℕ → UrnState × ℕ | urnZeroTime x (k + 1) = ⊤} ⊆
          {x | urnZeroTime x 1 = ⊤} ∪
            ⋃ T : ℕ, {x | urnZeroTime x 1 ≤ (T : WithTop ℕ) ∧ urnZeroTime x (k + 1) = ⊤} := by
        intro x hx
        rcases eq_or_ne (urnZeroTime x 1) ⊤ with htop | hfin
        · exact Or.inl htop
        · obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hfin
          exact Or.inr (Set.mem_iUnion.mpr ⟨T, hT ▸ le_rfl, hx⟩)
      have hmeas0 : urnTrajectoryFrom ρ hρ ν (u, d) {x | urnZeroTime x 1 = ⊤} = 0 := by
        simpa using MeasureTheory.ae_iff.mp (urnTrajectoryFrom_ae_zeroTime_one_ne_top hρ hν_summ hρν u d)
      have hmeasU : urnTrajectoryFrom ρ hρ ν (u, d)
          (⋃ T : ℕ, {x | urnZeroTime x 1 ≤ (T : WithTop ℕ) ∧ urnZeroTime x (k + 1) = ⊤}) = 0 :=
        MeasureTheory.measure_iUnion_null fun T => hE T u d
      exact MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_union_null hmeas0 hmeasU)

/-- Exact `urnNBSeq` law for `{τ_r < ⊤, Y_r^i = m}` when `νMean < ρ` and `1 ≤ i < u.colors`. -/
theorem urnTrajectoryFrom_zeroTime_ne_top_eq_urnNBSeq {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (u : UrnState) (d r i m : ℕ) (hr : 1 ≤ r) (hi : 1 ≤ i) (hiu : i < u.colors) :
    urnTrajectoryFrom ρ hρ ν (u, d)
        {x | urnZeroTime x r ≠ ⊤ ∧ urnDrawCountAtZeroTime x r i = m} =
      urnNBSeq ρ hρ r m := by
  let a : ℕ → ℝ≥0∞ := fun m' =>
    urnTrajectoryFrom ρ hρ ν (u, d)
      {x | urnZeroTime x r ≠ ⊤ ∧ urnDrawCountAtZeroTime x r i = m'}
  let b : ℕ → ℝ≥0∞ := fun m' => urnNBSeq ρ hρ r m'
  have hle : ∀ m', a m' ≤ b m' := fun m' =>
    urnTrajectoryFrom_zeroTime_ne_top_le_urnNBSeq hρ ν u d r i m' hr hi hiu
  have hmeas_ne_top : ∀ m',
      MeasurableSet {x : ℕ → UrnState × ℕ |
        urnZeroTime x r ≠ ⊤ ∧ urnDrawCountAtZeroTime x r i = m'} := by
    intro m'
    have heq : {x : ℕ → UrnState × ℕ |
        urnZeroTime x r ≠ ⊤ ∧ urnDrawCountAtZeroTime x r i = m'} =
        ⋃ T : ℕ, {x | urnZeroTime x r ≤ (T : WithTop ℕ) ∧ urnDrawCountAtZeroTime x r i = m'} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hne, hdraw⟩
        obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hne
        exact ⟨T, hT ▸ le_rfl, hdraw⟩
      · rintro ⟨T, hle, hdraw⟩
        exact ⟨ne_top_of_le_ne_top WithTop.coe_ne_top hle, hdraw⟩
    rw [heq]
    exact MeasurableSet.iUnion fun T =>
      measurableSet_urnZeroTime_le_and_drawCount T r i m' hr
  have ha_sum : ∑' m', a m' = 1 := by
    have hdisj : Pairwise (Function.onFun Disjoint fun m' : ℕ =>
        {x : ℕ → UrnState × ℕ | urnZeroTime x r ≠ ⊤ ∧ urnDrawCountAtZeroTime x r i = m'}) := by
      intro m₁ m₂ hm
      exact Set.disjoint_left.mpr fun x hx1 hx2 => hm (hx1.2.symm.trans hx2.2)
    have hunion : (⋃ m' : ℕ, {x : ℕ → UrnState × ℕ |
        urnZeroTime x r ≠ ⊤ ∧ urnDrawCountAtZeroTime x r i = m'}) =
        {x | urnZeroTime x r ≠ ⊤} := by
      ext x
      simp
    rw [← MeasureTheory.measure_iUnion hdisj hmeas_ne_top, hunion]
    have hae : ∀ᵐ x ∂urnTrajectoryFrom ρ hρ ν (u, d), urnZeroTime x r ≠ ⊤ :=
      urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν r u d
    have htop0 : urnTrajectoryFrom ρ hρ ν (u, d) {x | urnZeroTime x r = ⊤} = 0 := by
      simpa using MeasureTheory.ae_iff.mp hae
    have : MeasureTheory.IsProbabilityMeasure (urnTrajectoryFrom ρ hρ ν (u, d)) := by
      unfold urnTrajectoryFrom; infer_instance
    rw [show {x : ℕ → UrnState × ℕ | urnZeroTime x r ≠ ⊤} =
        {x : ℕ → UrnState × ℕ | urnZeroTime x r = ⊤}ᶜ from rfl,
      MeasureTheory.measure_compl (measurableSet_urnZeroTime_eq_top r)
        (MeasureTheory.measure_ne_top _ _), htop0, tsub_zero]
    exact MeasureTheory.measure_univ
  have hb_sum : ∑' m', b m' = 1 := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact (urnYLaw ρ hρ r' 0).tsum_coe
  refine le_antisymm (hle m) ?_
  by_contra hlt
  have hlt' : a m < b m := lt_of_not_ge hlt
  have hrest_le : (∑' n, if n = m then 0 else a n) ≤ ∑' n, if n = m then 0 else b n :=
    tsum_le_tsum fun n => by split_ifs <;> [exact le_rfl; exact hle n]
  have hrest_a_ne_top : (∑' n, if n = m then 0 else a n) ≠ ⊤ := by
    have hle1 : (∑' n, if n = m then 0 else a n) ≤ ∑' n, a n :=
      tsum_le_tsum fun n => by split_ifs <;> [exact bot_le; exact le_rfl]
    rw [ha_sum] at hle1
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  have hsum_lt : a m + (∑' n, if n = m then 0 else a n) <
      b m + (∑' n, if n = m then 0 else b n) :=
    ENNReal.add_lt_add_of_lt_of_le hrest_a_ne_top hlt' hrest_le
  have ha_eq : a m + (∑' n, if n = m then 0 else a n) = ∑' n, a n := by
    convert (tsum_eq_add_tsum_ite (f := a) m).symm
  have hb_eq : b m + (∑' n, if n = m then 0 else b n) = ∑' n, b n := by
    convert (tsum_eq_add_tsum_ite (f := b) m).symm
  rw [ha_eq, hb_eq, ha_sum, hb_sum] at hsum_lt
  exact lt_irrefl 1 hsum_lt

/-! ### Step 3d-3e: Exact stage local-time expectation (Lemma 3.3) and Prop 3.4 -/

private noncomputable def urnG (ρ νMean : ℝ) (r : ℕ) (u : UrnState) : ℝ :=
  (ρ / (ρ - νMean)) ^ (r - 1) * νMean * (ρ + (u.colors - 1 : ℕ)) / (ρ - νMean)

private lemma urnG_nonneg {ρ νMean : ℝ} (hρ : 0 < ρ) (hν0 : 0 ≤ νMean) (hρν : νMean < ρ)
    (r : ℕ) (u : UrnState) : 0 ≤ urnG ρ νMean r u := by
  unfold urnG
  have hdiff : 0 < ρ - νMean := sub_pos.mpr hρν
  positivity

private lemma urnG_one (ρ νMean : ℝ) (u : UrnState) :
    urnG ρ νMean 1 u = νMean * (ρ + (u.colors - 1 : ℕ)) / (ρ - νMean) := by
  simp [urnG]

private lemma urnG_succ (ρ νMean : ℝ) {r : ℕ} (hr : 1 ≤ r) (u : UrnState) :
    urnG ρ νMean (r + 1) u = (ρ / (ρ - νMean)) * urnG ρ νMean r u := by
  unfold urnG
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_sub_one, pow_succ]
  ring

private lemma urnG_base_eq_urnDeltaNMean {ρ νMean : ℝ} (hρ : 0 < ρ) (hρν : νMean < ρ)
    {r : ℕ} (hr : 1 ≤ r) :
    urnG ρ νMean r ⟨1, le_rfl⟩ = urnDeltaNMean ρ νMean r := by
  unfold urnG urnDeltaNMean
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_sub_one, Nat.sub_self, Nat.cast_zero, add_zero]
  have hdiff : ρ - νMean ≠ 0 := (sub_pos.mpr hρν).ne'
  rw [pow_succ]
  field_simp [hdiff]

private lemma tsum_urnG_one {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (u : UrnState) :
    ∑' j : ℕ, ν j * (ENNReal.ofReal (j : ℝ) +
        (((addColors j u).colors - 1 : ℕ) : ℝ≥0∞) / urnTotal ρ (addColors j u) *
          ENNReal.ofReal (urnG ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) 1 (addColors j u))) =
      ENNReal.ofReal (urnG ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) 1 u) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hdiff : 0 < ρ - νMean := sub_pos.mpr hρν
  have hstep : ∀ j : ℕ, ν j * (ENNReal.ofReal (j : ℝ) +
      (((addColors j u).colors - 1 : ℕ) : ℝ≥0∞) / urnTotal ρ (addColors j u) *
        ENNReal.ofReal (urnG ρ νMean 1 (addColors j u))) =
      ν j * ENNReal.ofReal (νMean * (u.colors - 1 : ℕ) / (ρ - νMean)) +
        ENNReal.ofReal ((1 + νMean / (ρ - νMean)) * ((j : ℝ) * (ν j).toReal)) := by
    intro j
    have hcols : ((addColors j u).colors - 1 : ℕ) = (u.colors - 1) + j := by
      have := addColors_colors j u; have := u.one_le; omega
    rw [urnTotal_eq_ofReal ρ hρ (addColors j u), hcols, urnG_one, hcols]
    have hpos : 0 < ρ + (((u.colors - 1) + j : ℕ) : ℝ) := by positivity
    rw [← ENNReal.ofReal_natCast ((u.colors - 1) + j),
      ← ENNReal.ofReal_div_of_pos hpos,
      ← ENNReal.ofReal_mul (by positivity)]
    have hsimp : ((u.colors - 1) + j : ℕ) / (ρ + (((u.colors - 1) + j : ℕ) : ℝ)) *
        (νMean * (ρ + (((u.colors - 1) + j : ℕ) : ℝ)) / (ρ - νMean)) =
        νMean * (u.colors - 1 : ℕ) / (ρ - νMean) + (νMean / (ρ - νMean)) * j := by
      have hne : ρ + (((u.colors - 1) + j : ℕ) : ℝ) ≠ 0 := hpos.ne'
      push_cast
      field_simp [hne, hdiff.ne']
    rw [hsimp, ← ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity)]
    have hadd : (j : ℝ) + (νMean * (u.colors - 1 : ℕ) / (ρ - νMean) + (νMean / (ρ - νMean)) * j) =
        νMean * (u.colors - 1 : ℕ) / (ρ - νMean) + (1 + νMean / (ρ - νMean)) * j := by ring
    rw [hadd, ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
    congr 1
    have hνj : ν j = ENNReal.ofReal (ν j).toReal :=
      (ENNReal.ofReal_toReal (PMF.apply_ne_top ν j)).symm
    rw [hνj, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1
    ring
  dsimp only [νMean] at hstep
  simp_rw [hstep]
  rw [tsum_add, ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
  have hsumm : Summable fun j : ℕ => (1 + νMean / (ρ - νMean)) * ((j : ℝ) * (ν j).toReal) :=
    hν_summ.mul_left _
  have hnonneg : ∀ j : ℕ, 0 ≤ (1 + νMean / (ρ - νMean)) * ((j : ℝ) * (ν j).toReal) := fun j =>
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm, tsum_mul_left,
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hν0), urnG_one]
  congr 1
  change νMean * (u.colors - 1 : ℕ) / (ρ - νMean) + (1 + νMean / (ρ - νMean)) * νMean =
    νMean * (ρ + (u.colors - 1 : ℕ)) / (ρ - νMean)
  field_simp [hdiff.ne']
  ring

private lemma tsum_urnG_succ {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) {r : ℕ} (hr : 1 ≤ r) (u : UrnState) :
    ∑' j : ℕ, ν j *
        ((ENNReal.ofReal ρ / urnTotal ρ (addColors j u)) *
            ENNReal.ofReal (urnG ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) r (addColors j u)) +
          (((addColors j u).colors - 1 : ℕ) : ℝ≥0∞) / urnTotal ρ (addColors j u) *
            ENNReal.ofReal (urnG ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) (r + 1) (addColors j u))) =
      ENNReal.ofReal (urnG ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) (r + 1) u) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hdiff : 0 < ρ - νMean := sub_pos.mpr hρν
  let C : ℝ := (ρ / (ρ - νMean)) ^ r * νMean / (ρ - νMean)
  have hC0 : 0 ≤ C := by positivity
  have hstep : ∀ j : ℕ, ν j *
      ((ENNReal.ofReal ρ / urnTotal ρ (addColors j u)) *
          ENNReal.ofReal (urnG ρ νMean r (addColors j u)) +
        (((addColors j u).colors - 1 : ℕ) : ℝ≥0∞) / urnTotal ρ (addColors j u) *
          ENNReal.ofReal (urnG ρ νMean (r + 1) (addColors j u))) =
      ν j * ENNReal.ofReal (C * (ρ - νMean + (u.colors - 1 : ℕ))) +
        ENNReal.ofReal (C * ((j : ℝ) * (ν j).toReal)) := by
    intro j
    have hcols : ((addColors j u).colors - 1 : ℕ) = (u.colors - 1) + j := by
      have := addColors_colors j u; have := u.one_le; omega
    rw [urnTotal_eq_ofReal ρ hρ (addColors j u), hcols]
    have hpos : 0 < ρ + (((u.colors - 1) + j : ℕ) : ℝ) := by positivity
    rw [← ENNReal.ofReal_div_of_pos hpos,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast ((u.colors - 1) + j),
      ← ENNReal.ofReal_div_of_pos hpos,
      ← ENNReal.ofReal_mul (by positivity)]
    have hg1 : urnG ρ νMean r (addColors j u) =
        (ρ / (ρ - νMean)) ^ (r - 1) * νMean *
          (ρ + (((u.colors - 1) + j : ℕ) : ℝ)) / (ρ - νMean) := by
      unfold urnG
      rw [hcols]
    have hg2 : urnG ρ νMean (r + 1) (addColors j u) =
        C * (ρ + (((u.colors - 1) + j : ℕ) : ℝ)) := by
      unfold urnG
      rw [hcols]
      simp only [C, show r + 1 - 1 = r from by omega]
      ring
    rw [hg1, hg2]
    have hcancel : ρ / (ρ + (((u.colors - 1) + j : ℕ) : ℝ)) *
        ((ρ / (ρ - νMean)) ^ (r - 1) * νMean *
          (ρ + (((u.colors - 1) + j : ℕ) : ℝ)) / (ρ - νMean)) +
        (((u.colors - 1) + j : ℕ) : ℝ) / (ρ + (((u.colors - 1) + j : ℕ) : ℝ)) *
        (C * (ρ + (((u.colors - 1) + j : ℕ) : ℝ))) =
        C * (ρ - νMean + (u.colors - 1 : ℕ)) + C * j := by
      have hne : ρ + (((u.colors - 1) + j : ℕ) : ℝ) ≠ 0 := hpos.ne'
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      simp only [C, Nat.succ_sub_one, pow_succ]
      push_cast
      field_simp [hne, hdiff.ne']
      ring
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), hcancel,
      ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
    congr 1
    have hνj : ν j = ENNReal.ofReal (ν j).toReal :=
      (ENNReal.ofReal_toReal (PMF.apply_ne_top ν j)).symm
    rw [hνj, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1
    ring
  dsimp only [νMean] at hstep
  simp_rw [hstep]
  rw [tsum_add, ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
  have hsumm : Summable fun j : ℕ => C * ((j : ℝ) * (ν j).toReal) := hν_summ.mul_left _
  have hnonneg : ∀ j : ℕ, 0 ≤ C * ((j : ℝ) * (ν j).toReal) := fun j =>
    mul_nonneg hC0 (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm, tsum_mul_left,
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hC0 hν0)]
  congr 1
  have hg : urnG ρ νMean (r + 1) u = C * (ρ + (u.colors - 1 : ℕ)) := by
    simp [urnG, C]
    ring
  rw [hg]
  change C * (ρ - νMean + (u.colors - 1 : ℕ)) + C * νMean = C * (ρ + (u.colors - 1 : ℕ))
  ring

private noncomputable def urnStageLocalTime (x : ℕ → UrnState × ℕ) (r n k : ℕ) : ℝ≥0∞ :=
  ∑ ℓ ∈ Finset.Icc (urnColorsAtZeroTime x (r - 1) + 1) (urnColorsAtZeroTime x r),
    if urnDrawCountAtZeroTime x n ℓ = k then (1 : ℝ≥0∞) else 0

private lemma measurable_urnZeroTime_untopD (r : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => (urnZeroTime x r).untopD 0) := by
  refine measurable_to_countable' fun m => ?_
  by_cases hm : m = 0
  · subst hm
    have hset : {x : ℕ → UrnState × ℕ | (urnZeroTime x r).untopD 0 = 0} =
        {x | urnZeroTime x r = ((0 : ℕ) : WithTop ℕ)} ∪ {x | urnZeroTime x r = ⊤} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      rcases eq_or_ne (urnZeroTime x r) ⊤ with htop | hfin
      · simp [htop]
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
        rw [← hn]
        change n = 0 ↔ (n : WithTop ℕ) = 0 ∨ (n : WithTop ℕ) = ⊤
        simp [Nat.cast_eq_zero]
    change MeasurableSet {x : ℕ → UrnState × ℕ | (urnZeroTime x r).untopD 0 = 0}
    rw [hset]
    exact (measurableSet_urnZeroTime_eq r 0).union (measurableSet_urnZeroTime_eq_top r)
  · have hset : {x : ℕ → UrnState × ℕ | (urnZeroTime x r).untopD 0 = m} =
        {x | urnZeroTime x r = (m : WithTop ℕ)} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      rcases eq_or_ne (urnZeroTime x r) ⊤ with htop | hfin
      · simp [htop, Ne.symm hm]
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
        rw [← hn]
        change n = m ↔ (n : WithTop ℕ) = (m : WithTop ℕ)
        simp
    change MeasurableSet {x : ℕ → UrnState × ℕ | (urnZeroTime x r).untopD 0 = m}
    rw [hset]
    exact measurableSet_urnZeroTime_eq r m

private lemma measurable_urnColorsAtZeroTime (r : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => urnColorsAtZeroTime x r) := by
  refine measurable_to_countable' fun m => ?_
  have hset : {x : ℕ → UrnState × ℕ | urnColorsAtZeroTime x r = m} =
      ⋃ t : ℕ, ({x | (urnZeroTime x r).untopD 0 = t} ∩
        {x | (x t).1.colors - 1 = m}) := by
    ext x
    simp [urnColorsAtZeroTime]
  change MeasurableSet {x : ℕ → UrnState × ℕ | urnColorsAtZeroTime x r = m}
  rw [hset]
  refine MeasurableSet.iUnion fun t => MeasurableSet.inter ?_ ?_
  · exact (measurable_urnZeroTime_untopD r) (measurableSet_singleton t)
  · have hm : Measurable fun x : ℕ → UrnState × ℕ => (x t).1.colors - 1 :=
      (measurable_from_top (f := fun u : UrnState => u.colors - 1)).comp
        (measurable_fst.comp (measurable_pi_apply t))
    exact hm (measurableSet_singleton m)

private lemma measurable_urnDrawCountAtZeroTime (n ℓ : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => urnDrawCountAtZeroTime x n ℓ) := by
  refine measurable_to_countable' fun m => ?_
  have hset : {x : ℕ → UrnState × ℕ | urnDrawCountAtZeroTime x n ℓ = m} =
      ⋃ t : ℕ, ({x | (urnZeroTime x n).untopD 0 = t} ∩
        {x | urnColorCount x t ℓ = m}) := by
    ext x
    simp [urnDrawCountAtZeroTime]
  change MeasurableSet {x : ℕ → UrnState × ℕ | urnDrawCountAtZeroTime x n ℓ = m}
  rw [hset]
  refine MeasurableSet.iUnion fun t => MeasurableSet.inter ?_ ?_
  · exact (measurable_urnZeroTime_untopD n) (measurableSet_singleton t)
  · exact (measurable_urnColorCount t ℓ) (measurableSet_singleton m)

private lemma measurable_urnStageLocalTime (r n k : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => urnStageLocalTime x r n k) := by
  have hfun : (fun x : ℕ → UrnState × ℕ => urnStageLocalTime x r n k) =
      fun x => ⨆ N : ℕ, ∑ ℓ ∈ Finset.range N,
        if urnColorsAtZeroTime x (r - 1) + 1 ≤ ℓ ∧
            ℓ ≤ urnColorsAtZeroTime x r ∧ urnDrawCountAtZeroTime x n ℓ = k then
          (1 : ℝ≥0∞)
        else 0 := by
    ext x
    have htsum : urnStageLocalTime x r n k = ∑' ℓ : ℕ,
        if urnColorsAtZeroTime x (r - 1) + 1 ≤ ℓ ∧
            ℓ ≤ urnColorsAtZeroTime x r ∧ urnDrawCountAtZeroTime x n ℓ = k then
          (1 : ℝ≥0∞)
        else 0 := by
      unfold urnStageLocalTime
      symm
      rw [tsum_eq_sum (s := Finset.Icc (urnColorsAtZeroTime x (r - 1) + 1) (urnColorsAtZeroTime x r))]
      · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        rw [Finset.mem_Icc] at hℓ
        by_cases hk : urnDrawCountAtZeroTime x n ℓ = k
        · simp [hℓ.1, hℓ.2, hk]
        · simp [hk]
      · intro ℓ hℓ
        rw [Finset.mem_Icc] at hℓ
        split_ifs with h
        · exact absurd ⟨h.1, h.2.1⟩ hℓ
        · rfl
    rw [htsum, ENNReal.tsum_eq_iSup_nat]
  rw [hfun]
  refine Measurable.iSup fun N => Finset.measurable_sum _ fun ℓ _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le ((measurable_urnColorsAtZeroTime (r - 1)).add_const 1) measurable_const).inter
    ((measurableSet_le measurable_const (measurable_urnColorsAtZeroTime r)).inter
      ((measurable_urnDrawCountAtZeroTime n ℓ) (measurableSet_singleton k)))

private lemma urnTrajectoryFrom_ae_step (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (s₀ : UrnState × ℕ) :
    ∀ᵐ x ∂(urnTrajectoryFrom ρ hρ ν s₀), ∀ m : ℕ,
      (x m).1.colors ≤ (x (m + 1)).1.colors ∧
      (x (m + 1)).2 < (x (m + 1)).1.colors := by
  rw [MeasureTheory.ae_all_iff]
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
  have hcomp : ∀ᵐ p ∂((urnTrajectoryFrom ρ hρ ν s₀).map (Preorder.frestrictLe n) ⊗ₘ
      urnFamily ρ hρ ν n),
      P (p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩, p.2) := by
    refine MeasureTheory.Measure.ae_compProd_of_ae_ae hmeas
      (Filter.Eventually.of_forall fun f => ?_)
    rw [urnFamily, ProbabilityTheory.Kernel.comap_apply, urnStepKernel]
    exact urnStepPMF_ae_step ρ hρ ν (f ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
  have hmap : (urnTrajectoryFrom ρ hρ ν s₀).map (Preorder.frestrictLe n) ⊗ₘ
      urnFamily ρ hρ ν n =
      (urnTrajectoryFrom ρ hρ ν s₀).map (fun x => (Preorder.frestrictLe n x, x (n + 1))) := by
    unfold urnTrajectoryFrom
    exact ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  rw [hmap] at hcomp
  exact MeasureTheory.ae_of_ae_map
    ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))).aemeasurable hcomp

private lemma urnColorsAtZeroTime_zero_of_eq {x : ℕ → UrnState × ℕ} {s₀ : UrnState × ℕ}
    (hx0 : x 0 = s₀) : urnColorsAtZeroTime x 0 = s₀.1.colors - 1 := by
  simp [urnColorsAtZeroTime, urnZeroTime_zero, hx0]

lemma urnDrawCountAtZeroTime_urnCons_of_zero {s₀ : UrnState × ℕ}
    {y : ℕ → UrnState × ℕ} (hy : (y 0).2 = 0) {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hfin : urnZeroTime y (n - 1) ≠ ⊤) :
    urnDrawCountAtZeroTime (urnCons s₀ y) n ℓ = urnDrawCountAtZeroTime y (n - 1) ℓ := by
  by_cases hn1 : n = 1
  · subst hn1
    have hzt := urnZeroTime_urnCons_one_of_zero (s₀ := s₀) hy
    simp only [urnDrawCountAtZeroTime, hzt, Nat.sub_self, urnZeroTime_zero]
    rw [show (1 : WithTop ℕ).untopD 0 = 1 from by
        rw [show (1 : WithTop ℕ) = WithTop.some 1 from rfl, WithTop.untopD_coe],
      show (0 : WithTop ℕ).untopD 0 = 0 from by
        rw [show (0 : WithTop ℕ) = WithTop.some 0 from rfl, WithTop.untopD_coe],
      urnColorCount_urnCons, hy]
    simp [show (0 : ℕ) ≠ ℓ by omega, urnColorCount]
  · obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
    have hn2 : n = (n' + 1) + 1 := by omega
    have hfin' : urnZeroTime y (n' + 1) ≠ ⊤ := by rwa [show n' + 1 = n - 1 from by omega]
    rw [hn2]
    have huntop := urnZeroTime_untopD_urnCons_of_zero (s₀ := s₀) hy (by omega : 1 ≤ n' + 1) hfin'
    simp only [urnDrawCountAtZeroTime, huntop, Nat.add_sub_cancel]
    rw [urnColorCount_urnCons, hy]
    simp [show (0 : ℕ) ≠ ℓ by omega]

lemma urnDrawCountAtZeroTime_urnCons_of_ne_zero {s₀ : UrnState × ℕ}
    {y : ℕ → UrnState × ℕ} (hy : (y 0).2 ≠ 0) {n ℓ : ℕ} (hn : 1 ≤ n)
    (hfin : urnZeroTime y n ≠ ⊤) :
    urnDrawCountAtZeroTime (urnCons s₀ y) n ℓ =
      (if (y 0).2 = ℓ then 1 else 0) + urnDrawCountAtZeroTime y n ℓ := by
  have huntop := urnZeroTime_untopD_urnCons_of_ne_zero (s₀ := s₀) hy hn hfin
  simp only [urnDrawCountAtZeroTime, huntop]
  exact urnColorCount_urnCons s₀ y ((urnZeroTime y n).untopD 0) ℓ

private lemma urnTrajectoryFrom_birthStep_drawCount_eq {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (u : UrnState) (j n ℓ k : ℕ) (hn : 1 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓu : ℓ < (addColors j u).colors) :
    ∑ c : Fin (addColors j u).colors, urnDraw ρ hρ (addColors j u) c *
        ∫⁻ y, (if (if c.val = 0 then (if n = 1 then 0 else urnDrawCountAtZeroTime y (n - 1) ℓ)
            else (if c.val = ℓ then 1 else 0) + urnDrawCountAtZeroTime y n ℓ) = k then
          (1 : ℝ≥0∞) else 0)
          ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
      urnNBSeq ρ hρ n k := by
  have hterm : ∀ c : Fin (addColors j u).colors,
      ∫⁻ y, (if (if c.val = 0 then (if n = 1 then 0 else urnDrawCountAtZeroTime y (n - 1) ℓ)
          else (if c.val = ℓ then 1 else 0) + urnDrawCountAtZeroTime y n ℓ) = k then
        (1 : ℝ≥0∞) else 0)
        ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
        if c.val = 0 then urnNBSeq ρ hρ (n - 1) k
        else if c.val = ℓ then (if k = 0 then 0 else urnNBSeq ρ hρ n (k - 1))
        else urnNBSeq ρ hρ n k := by
    intro c
    by_cases hc0 : c.val = 0
    · simp only [hc0, ↓reduceIte]
      by_cases hn1 : n = 1
      · subst hn1
        simp only [↓reduceIte, Nat.sub_self, urnNBSeq]
        by_cases hk0 : k = 0
        · simp [hk0, MeasureTheory.lintegral_const,
            show (urnTrajectoryFrom ρ hρ ν (addColors j u, 0)) Set.univ = 1 from by
              unfold urnTrajectoryFrom; simp]
        · simp [hk0, Ne.symm hk0]
      · simp only [hn1, ↓reduceIte]
        have hae := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν (n - 1) (addColors j u) 0
        have heq := urnTrajectoryFrom_zeroTime_ne_top_eq_urnNBSeq hρ hν_summ hρν
          (addColors j u) 0 (n - 1) ℓ k (by omega) hℓ1 hℓu
        rw [← heq]
        have hmeas : MeasurableSet {y : ℕ → UrnState × ℕ |
            urnZeroTime y (n - 1) ≠ ⊤ ∧ urnDrawCountAtZeroTime y (n - 1) ℓ = k} :=
          (measurableSet_urnZeroTime_eq_top (n - 1)).compl.inter
            ((measurable_urnDrawCountAtZeroTime (n - 1) ℓ) (measurableSet_singleton k))
        rw [← MeasureTheory.lintegral_indicator_one hmeas]
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [hae] with y hy
        by_cases hdraw : urnDrawCountAtZeroTime y (n - 1) ℓ = k
        · have hmem : y ∈ {y | urnZeroTime y (n - 1) ≠ ⊤ ∧ urnDrawCountAtZeroTime y (n - 1) ℓ = k} :=
            ⟨hy, hdraw⟩
          simp [hdraw, Set.indicator_of_mem hmem]
        · have hnotmem : y ∉ {y | urnZeroTime y (n - 1) ≠ ⊤ ∧ urnDrawCountAtZeroTime y (n - 1) ℓ = k} :=
            fun h => hdraw h.2
          simp [hdraw]
    · simp only [hc0, ↓reduceIte]
      have hae := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν n (addColors j u) c.val
      by_cases hcℓ : c.val = ℓ
      · simp only [hcℓ, ↓reduceIte]
        by_cases hk0 : k = 0
        · subst hk0
          have hne : ∀ y, (if c.val = ℓ then 1 else 0) + urnDrawCountAtZeroTime y n ℓ ≠ 0 := by
            intro y; split_ifs; omega
          simp
        · simp only [hk0, ↓reduceIte]
          have heq := urnTrajectoryFrom_zeroTime_ne_top_eq_urnNBSeq hρ hν_summ hρν
            (addColors j u) ℓ n ℓ (k - 1) hn hℓ1 hℓu
          have hcℓ' : (addColors j u, c.val) = (addColors j u, ℓ) := by simp [hcℓ]
          have hae' : ∀ᵐ y ∂urnTrajectoryFrom ρ hρ ν (addColors j u, ℓ), urnZeroTime y n ≠ ⊤ := by
            rwa [← hcℓ']
          rw [← heq]
          have hmeas : MeasurableSet {y : ℕ → UrnState × ℕ |
              urnZeroTime y n ≠ ⊤ ∧ urnDrawCountAtZeroTime y n ℓ = k - 1} :=
            (measurableSet_urnZeroTime_eq_top n).compl.inter
              ((measurable_urnDrawCountAtZeroTime n ℓ) (measurableSet_singleton (k - 1)))
          rw [← MeasureTheory.lintegral_indicator_one hmeas]
          refine MeasureTheory.lintegral_congr_ae ?_
          filter_upwards [hae'] with y hy
          by_cases hdraw : urnDrawCountAtZeroTime y n ℓ = k - 1
          · have hmem : y ∈ {y | urnZeroTime y n ≠ ⊤ ∧ urnDrawCountAtZeroTime y n ℓ = k - 1} :=
              ⟨hy, hdraw⟩
            simp [hdraw, show 1 + (k - 1) = k by omega, Set.indicator_of_mem hmem]
          · have hnotmem : y ∉ {y | urnZeroTime y n ≠ ⊤ ∧ urnDrawCountAtZeroTime y n ℓ = k - 1} :=
              fun h => hdraw h.2
            have hne : 1 + urnDrawCountAtZeroTime y n ℓ ≠ k := by omega
            simp [hne, Set.indicator_of_notMem hnotmem]
      · simp only [hcℓ, ↓reduceIte]
        have heq := urnTrajectoryFrom_zeroTime_ne_top_eq_urnNBSeq hρ hν_summ hρν
          (addColors j u) c.val n ℓ k hn hℓ1 hℓu
        rw [← heq]
        have hmeas : MeasurableSet {y : ℕ → UrnState × ℕ |
            urnZeroTime y n ≠ ⊤ ∧ urnDrawCountAtZeroTime y n ℓ = k} :=
          (measurableSet_urnZeroTime_eq_top n).compl.inter
            ((measurable_urnDrawCountAtZeroTime n ℓ) (measurableSet_singleton k))
        rw [← MeasureTheory.lintegral_indicator_one hmeas]
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [hae] with y hy
        by_cases hdraw : urnDrawCountAtZeroTime y n ℓ = k
        · have hmem : y ∈ {y | urnZeroTime y n ≠ ⊤ ∧ urnDrawCountAtZeroTime y n ℓ = k} :=
            ⟨hy, hdraw⟩
          simp [hdraw, Set.indicator_of_mem hmem]
        · have hnotmem : y ∉ {y | urnZeroTime y n ≠ ⊤ ∧ urnDrawCountAtZeroTime y n ℓ = k} :=
            fun h => hdraw h.2
          simp [hdraw]
  simp_rw [hterm]
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa [Nat.succ_sub_one] using
    urnDraw_collapse_urnNBSeq hρ (addColors j u) ⟨ℓ, hℓu⟩ (Nat.ne_of_gt hℓ1) n' k

private lemma lintegral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma urnTrajectoryFrom_stageLocalTime_le {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∀ (r : ℕ), 1 ≤ r → ∀ (n k : ℕ), r ≤ n → ∀ (u : UrnState) (d : ℕ),
      ∫⁻ x, urnStageLocalTime x r n k ∂urnTrajectoryFrom ρ hρ ν (u, d) ≤
        urnNBSeq ρ hρ (n - r + 1) k *
          ENNReal.ofReal (urnG ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) r u) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have htrunc : ∀ (r : ℕ), 1 ≤ r → ∀ (T n k : ℕ), r ≤ n → ∀ (u : UrnState) (d : ℕ),
      ∫⁻ x, (if urnZeroTime x 1 ≤ (T : WithTop ℕ) then urnStageLocalTime x r n k else 0)
        ∂urnTrajectoryFrom ρ hρ ν (u, d) ≤
        urnNBSeq ρ hρ (n - r + 1) k * ENNReal.ofReal (urnG ρ νMean r u) := by
    intro r hr
    induction r with
    | zero => omega
    | succ r' ihr =>
      by_cases hr0 : r' = 0
      · subst hr0
        intro T
        induction T with
        | zero =>
          intro n k _ u d
          have hae : ∀ᵐ x ∂urnTrajectoryFrom ρ hρ ν (u, d), ¬ urnZeroTime x 1 ≤ ((0 : ℕ) : WithTop ℕ) :=
            Filter.Eventually.of_forall fun x hle => by
              obtain ⟨m, hm, hcnt⟩ := (urnZeroTime_le_coe_iff x le_rfl).mp hle
              obtain rfl : m = 0 := by omega
              rw [urnZeroCount_zero] at hcnt
              omega
          have h0 : ∫⁻ x, (if urnZeroTime x 1 ≤ ((0 : ℕ) : WithTop ℕ) then
              urnStageLocalTime x 1 n k else 0) ∂urnTrajectoryFrom ρ hρ ν (u, d) = 0 := by
            rw [MeasureTheory.lintegral_eq_zero_iff' ?_]
            · filter_upwards [hae] with x hx
              exact ite_eq_right_iff.mpr fun h => absurd h hx
            · exact (Measurable.ite (measurableSet_urnZeroTime_one_le 0)
                (measurable_urnStageLocalTime 1 n k) measurable_const).aemeasurable
          rw [h0]
          exact bot_le
        | succ T ihT =>
          intro n k hn u d
          have hmeas_int : Measurable fun x : ℕ → UrnState × ℕ =>
              if urnZeroTime x 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) then
                urnStageLocalTime x 1 n k else 0 :=
            Measurable.ite (measurableSet_urnZeroTime_one_le (T + 1))
              (measurable_urnStageLocalTime 1 n k) measurable_const
          rw [lintegral_urnTrajectoryFrom ρ hρ ν (u, d) hmeas_int, tsum_urnStepPMF_mul]
          have hsplit_inner : ∀ (j : ℕ) (c : Fin (addColors j u).colors),
              ∫⁻ y, (if urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) then
                  urnStageLocalTime (urnCons (u, d) y) 1 n k else 0)
                ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) ≤
                (∑ ℓ ∈ Finset.Icc u.colors ((addColors j u).colors - 1),
                  ∫⁻ y, (if (if c.val = 0 then
                        (if n = 1 then 0 else urnDrawCountAtZeroTime y (n - 1) ℓ)
                      else (if c.val = ℓ then 1 else 0) + urnDrawCountAtZeroTime y n ℓ) = k then
                      (1 : ℝ≥0∞) else 0)
                    ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)) +
                (if c.val = 0 then 0 else
                  urnNBSeq ρ hρ n k * ENNReal.ofReal (urnG ρ νMean 1 (addColors j u))) := by
            intro j c
            have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν (addColors j u, c.val)
            have hae_step := urnTrajectoryFrom_ae_step ρ hρ ν (addColors j u, c.val)
            have hae_fin := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν n (addColors j u) c.val
            have hae_fin_prev := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν (n - 1) (addColors j u) c.val
            by_cases hc0 : c.val = 0
            · have hcongr : ∫⁻ y, (if urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) then
                    urnStageLocalTime (urnCons (u, d) y) 1 n k else 0)
                  ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
                  ∑ ℓ ∈ Finset.Icc u.colors ((addColors j u).colors - 1),
                    ∫⁻ y, (if (if c.val = 0 then
                          (if n = 1 then 0 else urnDrawCountAtZeroTime y (n - 1) ℓ)
                        else (if c.val = ℓ then 1 else 0) + urnDrawCountAtZeroTime y n ℓ) = k then
                        (1 : ℝ≥0∞) else 0)
                      ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
                rw [← lintegral_finset_sum_eq _ _ _ fun ℓ _ => ?_]
                · refine MeasureTheory.lintegral_congr_ae ?_
                  filter_upwards [hae0, hae_fin_prev] with y hy hfin
                  have hy0 : (y 0).2 = 0 := (congrArg Prod.snd hy).trans hc0
                  have hzt := urnZeroTime_urnCons_one_of_zero (s₀ := (u, d)) hy0
                  have hle : urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) := by
                    rw [hzt]; exact Nat.cast_le.mpr (Nat.le_add_left 1 T)
                  simp only [hle, ↓reduceIte, hc0]
                  unfold urnStageLocalTime
                  have h0 : urnColorsAtZeroTime (urnCons (u, d) y) 0 + 1 = u.colors := by
                    rw [urnColorsAtZeroTime_zero_of_eq (s₀ := (u, d)) rfl]
                    dsimp only
                    have := u.one_le; omega
                  have h1 : urnColorsAtZeroTime (urnCons (u, d) y) 1 = (addColors j u).colors - 1 := by
                    simp [urnColorsAtZeroTime, hzt,
                      show (1 : WithTop ℕ).untopD 0 = 1 from by
                        rw [show (1 : WithTop ℕ) = WithTop.some 1 from rfl, WithTop.untopD_coe],
                      urnCons, hy]
                  rw [h0, h1]
                  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
                  rw [Finset.mem_Icc] at hℓ
                  have hℓ1 : 1 ≤ ℓ := le_trans u.one_le hℓ.1
                  by_cases hn1 : n = 1
                  · subst hn1
                    have hd0 : urnDrawCountAtZeroTime (urnCons (u, d) y) 1 ℓ = 0 := by
                      rw [urnDrawCountAtZeroTime_urnCons_of_zero hy0 le_rfl hℓ1
                        (by simp [urnZeroTime_zero])]
                      simp
                    simp [hd0]
                  · have hd_eq := urnDrawCountAtZeroTime_urnCons_of_zero (s₀ := (u, d))
                      hy0 hn hℓ1 hfin
                    simp [hn1, hd_eq]
                · refine Measurable.ite ?_ measurable_const measurable_const
                  by_cases hn1 : n = 1
                  · simp [hc0, hn1]
                  · simp only [hc0, ↓reduceIte, hn1]
                    exact (measurable_urnDrawCountAtZeroTime (n - 1) ℓ) (measurableSet_singleton k)
              rw [hcongr, hc0]
              simp
            · have hle_step : ∫⁻ y, (if urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) then
                    urnStageLocalTime (urnCons (u, d) y) 1 n k else 0)
                  ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) ≤
                  (∑ ℓ ∈ Finset.Icc u.colors ((addColors j u).colors - 1),
                    ∫⁻ y, (if (if c.val = 0 then
                          (if n = 1 then 0 else urnDrawCountAtZeroTime y (n - 1) ℓ)
                        else (if c.val = ℓ then 1 else 0) + urnDrawCountAtZeroTime y n ℓ) = k then
                        (1 : ℝ≥0∞) else 0)
                      ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)) +
                  ∫⁻ y, (if urnZeroTime y 1 ≤ (T : WithTop ℕ) then
                      urnStageLocalTime y 1 n k else 0)
                    ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
                have hmeas_sum : Measurable fun y : ℕ → UrnState × ℕ =>
                    ∑ ℓ ∈ Finset.Icc u.colors ((addColors j u).colors - 1),
                      if (if c.val = 0 then
                          (if n = 1 then 0 else urnDrawCountAtZeroTime y (n - 1) ℓ)
                        else (if c.val = ℓ then 1 else 0) + urnDrawCountAtZeroTime y n ℓ) = k then
                        (1 : ℝ≥0∞) else 0 := by
                  refine Finset.measurable_sum _ fun ℓ _ => ?_
                  refine Measurable.ite ?_ measurable_const measurable_const
                  simp only [hc0, ↓reduceIte]
                  exact (Measurable.add measurable_const
                    (measurable_urnDrawCountAtZeroTime n ℓ)) (measurableSet_singleton k)
                have hmeas_tail : Measurable fun y : ℕ → UrnState × ℕ =>
                    if urnZeroTime y 1 ≤ (T : WithTop ℕ) then urnStageLocalTime y 1 n k else 0 :=
                  Measurable.ite (measurableSet_urnZeroTime_one_le T)
                    (measurable_urnStageLocalTime 1 n k) measurable_const
                rw [← lintegral_finset_sum_eq _ _ _ (fun ℓ _ => ?_),
                  ← MeasureTheory.lintegral_add_left hmeas_sum]
                · refine MeasureTheory.lintegral_mono_ae ?_
                  filter_upwards [hae0, hae_step, hae_fin] with y hy hstep hfin
                  have hy0 : (y 0).2 ≠ 0 := fun h => hc0 ((congrArg Prod.snd hy).symm.trans h)
                  have hy_cols : (addColors j u).colors ≤ (y ((urnZeroTime y 1).untopD 0)).1.colors := by
                    have hmc : Monotone fun m => (y m).1.colors :=
                      monotone_nat_of_le_succ fun m => (hstep m).1
                    simpa [hy] using hmc (Nat.zero_le ((urnZeroTime y 1).untopD 0))
                  have hzt_iff := urnZeroTime_urnCons_of_ne_zero (s₀ := (u, d)) hy0 le_rfl T
                  by_cases hle : urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ)
                  · have hle' : urnZeroTime y 1 ≤ (T : WithTop ℕ) := hzt_iff.mp hle
                    simp only [hle, hle', ↓reduceIte]
                    unfold urnStageLocalTime
                    have h0_cons : urnColorsAtZeroTime (urnCons (u, d) y) 0 + 1 = u.colors := by
                      rw [urnColorsAtZeroTime_zero_of_eq (s₀ := (u, d)) rfl]
                      dsimp only
                      have := u.one_le; omega
                    have h1_cons : urnColorsAtZeroTime (urnCons (u, d) y) 1 =
                        urnColorsAtZeroTime y 1 := by
                      have hfin1 : urnZeroTime y 1 ≠ ⊤ :=
                        ne_top_of_le_ne_top WithTop.coe_ne_top hle'
                      have huntop := urnZeroTime_untopD_urnCons_of_ne_zero (s₀ := (u, d)) hy0 le_rfl hfin1
                      simp [urnColorsAtZeroTime, huntop, urnCons]
                    have h0_y : urnColorsAtZeroTime y 0 + 1 = (addColors j u).colors := by
                      rw [urnColorsAtZeroTime_zero_of_eq hy]
                      dsimp only
                      have := (addColors j u).one_le; omega
                    have hle_cols : (addColors j u).colors - 1 ≤ urnColorsAtZeroTime y 1 := by
                      unfold urnColorsAtZeroTime
                      omega
                    have hIcc_split : Finset.Icc u.colors (urnColorsAtZeroTime y 1) =
                        Finset.Icc u.colors ((addColors j u).colors - 1) ∪
                          Finset.Icc (addColors j u).colors (urnColorsAtZeroTime y 1) := by
                      ext ℓ
                      simp only [Finset.mem_Icc, Finset.mem_union]
                      have hcols_le : u.colors ≤ (addColors j u).colors := by
                        rw [addColors_colors]; omega
                      omega
                    have hdisj : Disjoint (Finset.Icc u.colors ((addColors j u).colors - 1))
                        (Finset.Icc (addColors j u).colors (urnColorsAtZeroTime y 1)) := by
                      rw [Finset.disjoint_left]
                      intro ℓ h1 h2
                      rw [Finset.mem_Icc] at h1 h2
                      omega
                    rw [h0_cons, h1_cons, h0_y, hIcc_split, Finset.sum_union hdisj]
                    refine add_le_add ?_ ?_
                    · refine le_of_eq (Finset.sum_congr rfl fun ℓ hℓ => ?_)
                      have hd := urnDrawCountAtZeroTime_urnCons_of_ne_zero (s₀ := (u, d)) hy0 hn hfin
                        (ℓ := ℓ)
                      have hy2 : (y 0).2 = c.val := congrArg Prod.snd hy
                      simp [hd, hc0, hy2]
                    · refine le_of_eq (Finset.sum_congr rfl fun ℓ hℓ => ?_)
                      rw [Finset.mem_Icc] at hℓ
                      have hd := urnDrawCountAtZeroTime_urnCons_of_ne_zero (s₀ := (u, d)) hy0 hn hfin
                        (ℓ := ℓ)
                      have hne : (y 0).2 ≠ ℓ := by
                        rw [congrArg Prod.snd hy]
                        omega
                      simp [hd, hne]
                  · simp only [hle, ↓reduceIte]
                    exact bot_le
                · refine Measurable.ite ?_ measurable_const measurable_const
                  simp only [hc0, ↓reduceIte]
                  exact (Measurable.add measurable_const
                    (measurable_urnDrawCountAtZeroTime n ℓ)) (measurableSet_singleton k)
              refine hle_step.trans (add_le_add le_rfl ?_)
              simp only [hc0, ↓reduceIte]
              simpa [Nat.sub_add_cancel hn] using ihT n k hn (addColors j u) c.val
          have hsum_j : ∀ j : ℕ,
              ∑ c : Fin (addColors j u).colors,
                urnDraw ρ hρ (addColors j u) c *
                  ∫⁻ y, (if urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) then
                      urnStageLocalTime (urnCons (u, d) y) 1 n k else 0)
                    ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) ≤
                urnNBSeq ρ hρ n k * (ENNReal.ofReal (j : ℝ) +
                  (((addColors j u).colors - 1 : ℕ) : ℝ≥0∞) / urnTotal ρ (addColors j u) *
                    ENNReal.ofReal (urnG ρ νMean 1 (addColors j u))) := by
            intro j
            have hle1 : ∑ c : Fin (addColors j u).colors,
                urnDraw ρ hρ (addColors j u) c *
                  ∫⁻ y, (if urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) then
                      urnStageLocalTime (urnCons (u, d) y) 1 n k else 0)
                    ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) ≤
                ∑ c : Fin (addColors j u).colors,
                  urnDraw ρ hρ (addColors j u) c *
                    ((∑ ℓ ∈ Finset.Icc u.colors ((addColors j u).colors - 1),
                      ∫⁻ y, (if (if c.val = 0 then
                            (if n = 1 then 0 else urnDrawCountAtZeroTime y (n - 1) ℓ)
                          else (if c.val = ℓ then 1 else 0) + urnDrawCountAtZeroTime y n ℓ) = k then
                          (1 : ℝ≥0∞) else 0)
                        ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)) +
                    (if c.val = 0 then 0 else
                      urnNBSeq ρ hρ n k * ENNReal.ofReal (urnG ρ νMean 1 (addColors j u)))) :=
              Finset.sum_le_sum fun c _ => by gcongr; exact hsplit_inner j c
            refine hle1.trans_eq ?_
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            rw [Finset.sum_comm]
            have hbirth : ∑ ℓ ∈ Finset.Icc u.colors ((addColors j u).colors - 1),
                ∑ c : Fin (addColors j u).colors,
                  urnDraw ρ hρ (addColors j u) c *
                    ∫⁻ y, (if (if c.val = 0 then
                          (if n = 1 then 0 else urnDrawCountAtZeroTime y (n - 1) ℓ)
                        else (if c.val = ℓ then 1 else 0) + urnDrawCountAtZeroTime y n ℓ) = k then
                        (1 : ℝ≥0∞) else 0)
                      ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
                (j : ℝ≥0∞) * urnNBSeq ρ hρ n k := by
              have hterm_ℓ : ∀ ℓ ∈ Finset.Icc u.colors ((addColors j u).colors - 1),
                  ∑ c : Fin (addColors j u).colors,
                    urnDraw ρ hρ (addColors j u) c *
                      ∫⁻ y, (if (if c.val = 0 then
                            (if n = 1 then 0 else urnDrawCountAtZeroTime y (n - 1) ℓ)
                          else (if c.val = ℓ then 1 else 0) + urnDrawCountAtZeroTime y n ℓ) = k then
                          (1 : ℝ≥0∞) else 0)
                        ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
                    urnNBSeq ρ hρ n k := by
                intro ℓ hℓ
                rw [Finset.mem_Icc] at hℓ
                have hℓ1 : 1 ≤ ℓ := le_trans u.one_le hℓ.1
                have hℓu : ℓ < (addColors j u).colors := by
                  have := addColors_colors j u
                  rcases j with _ | j'
                  · omega
                  · omega
                exact urnTrajectoryFrom_birthStep_drawCount_eq hρ hν_summ hρν u j n ℓ k hn hℓ1 hℓu
              rw [Finset.sum_congr rfl hterm_ℓ, Finset.sum_const, Nat.card_Icc]
              have hcard : (addColors j u).colors - 1 + 1 - u.colors = j := by
                have := addColors_colors j u; have := u.one_le; omega
              rw [hcard, nsmul_eq_mul]
            rw [hbirth, urnDraw_nonroot_sum_mul ρ hρ (addColors j u)]
            rw [← ENNReal.ofReal_natCast j]
            ring
          calc ∑' j : ℕ, ν j *
                ∑ c : Fin (addColors j u).colors,
                  urnDraw ρ hρ (addColors j u) c *
                    ∫⁻ y, (if urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) then
                        urnStageLocalTime (urnCons (u, d) y) 1 n k else 0)
                      ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)
              ≤ ∑' j : ℕ, ν j * (urnNBSeq ρ hρ n k * (ENNReal.ofReal (j : ℝ) +
                  (((addColors j u).colors - 1 : ℕ) : ℝ≥0∞) / urnTotal ρ (addColors j u) *
                    ENNReal.ofReal (urnG ρ νMean 1 (addColors j u)))) :=
                tsum_le_tsum fun j => by gcongr; exact hsum_j j
            _ = urnNBSeq ρ hρ n k * ∑' j : ℕ, ν j * (ENNReal.ofReal (j : ℝ) +
                  (((addColors j u).colors - 1 : ℕ) : ℝ≥0∞) / urnTotal ρ (addColors j u) *
                    ENNReal.ofReal (urnG ρ νMean 1 (addColors j u))) := by
                rw [← ENNReal.tsum_mul_left]
                refine tsum_congr fun j => ?_
                ring
            _ = urnNBSeq ρ hρ (n - (0 + 1) + 1) k * ENNReal.ofReal (urnG ρ νMean (0 + 1) u) := by
                rw [Nat.sub_add_cancel hn]
                exact congrArg (urnNBSeq ρ hρ n k * ·) (tsum_urnG_one hρ hν_summ hρν u)
      · have hr' : 1 ≤ r' := Nat.pos_of_ne_zero hr0
        have hih_lim : ∀ (n' k : ℕ), r' ≤ n' → ∀ (u' : UrnState) (d' : ℕ),
            ∫⁻ x, urnStageLocalTime x r' n' k ∂urnTrajectoryFrom ρ hρ ν (u', d') ≤
              urnNBSeq ρ hρ (n' - r' + 1) k * ENNReal.ofReal (urnG ρ νMean r' u') := by
          intro n' k hn' u' d'
          let f : ℕ → (ℕ → UrnState × ℕ) → ℝ≥0∞ := fun T x =>
            if urnZeroTime x 1 ≤ (T : WithTop ℕ) then urnStageLocalTime x r' n' k else 0
          have hmono : Monotone f := by
            intro T₁ T₂ hT x
            dsimp only [f]
            split_ifs with h1 h2 h2
            · exact le_rfl
            · exact absurd (h1.trans (Nat.cast_le.mpr hT)) h2
            · exact bot_le
            · exact le_rfl
          have hsup_eq : ∫⁻ x, urnStageLocalTime x r' n' k ∂urnTrajectoryFrom ρ hρ ν (u', d') =
              ∫⁻ x, (⨆ T : ℕ, f T x) ∂urnTrajectoryFrom ρ hρ ν (u', d') := by
            refine MeasureTheory.lintegral_congr_ae ?_
            filter_upwards [urnTrajectoryFrom_ae_zeroTime_one_ne_top hρ hν_summ hρν u' d'] with x hx
            obtain ⟨T₀, hT₀⟩ := WithTop.ne_top_iff_exists.mp hx
            refine le_antisymm ?_ (iSup_le fun T => by dsimp only [f]; split_ifs <;> [exact le_rfl; exact bot_le])
            exact le_iSup_of_le T₀ (by dsimp only [f]; rw [← hT₀]; simp)
          rw [hsup_eq, MeasureTheory.lintegral_iSup
            (fun T => Measurable.ite (measurableSet_urnZeroTime_one_le T)
              (measurable_urnStageLocalTime r' n' k) measurable_const) hmono]
          exact iSup_le fun T => ihr hr' T n' k hn' u' d'
        intro T
        induction T with
        | zero =>
          intro n k _ u d
          have hae : ∀ᵐ x ∂urnTrajectoryFrom ρ hρ ν (u, d), ¬ urnZeroTime x 1 ≤ ((0 : ℕ) : WithTop ℕ) :=
            Filter.Eventually.of_forall fun x hle => by
              obtain ⟨m, hm, hcnt⟩ := (urnZeroTime_le_coe_iff x le_rfl).mp hle
              obtain rfl : m = 0 := by omega
              rw [urnZeroCount_zero] at hcnt
              omega
          have h0 : ∫⁻ x, (if urnZeroTime x 1 ≤ ((0 : ℕ) : WithTop ℕ) then
              urnStageLocalTime x (r' + 1) n k else 0) ∂urnTrajectoryFrom ρ hρ ν (u, d) = 0 := by
            rw [MeasureTheory.lintegral_eq_zero_iff' ?_]
            · filter_upwards [hae] with x hx
              exact ite_eq_right_iff.mpr fun h => absurd h hx
            · exact (Measurable.ite (measurableSet_urnZeroTime_one_le 0)
                (measurable_urnStageLocalTime (r' + 1) n k) measurable_const).aemeasurable
          rw [h0]
          exact bot_le
        | succ T ihT =>
          intro n k hn u d
          have hmeas_int : Measurable fun x : ℕ → UrnState × ℕ =>
              if urnZeroTime x 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) then
                urnStageLocalTime x (r' + 1) n k else 0 :=
            Measurable.ite (measurableSet_urnZeroTime_one_le (T + 1))
              (measurable_urnStageLocalTime (r' + 1) n k) measurable_const
          rw [lintegral_urnTrajectoryFrom ρ hρ ν (u, d) hmeas_int, tsum_urnStepPMF_mul]
          have hinner : ∀ (j : ℕ) (c : Fin (addColors j u).colors),
              ∫⁻ y, (if urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) then
                  urnStageLocalTime (urnCons (u, d) y) (r' + 1) n k else 0)
                ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) ≤
                if c.val = 0 then
                  urnNBSeq ρ hρ (n - (r' + 1) + 1) k * ENNReal.ofReal (urnG ρ νMean r' (addColors j u))
                else
                  urnNBSeq ρ hρ (n - (r' + 1) + 1) k * ENNReal.ofReal (urnG ρ νMean (r' + 1) (addColors j u)) := by
            intro j c
            have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν (addColors j u, c.val)
            have hae_step := urnTrajectoryFrom_ae_step ρ hρ ν (addColors j u, c.val)
            have hae_fin := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν n (addColors j u) c.val
            have hae_fin_prev := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν (n - 1) (addColors j u) c.val
            by_cases hc0 : c.val = 0
            · simp only [hc0, ↓reduceIte]
              have hcongr : ∫⁻ y, (if urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) then
                    urnStageLocalTime (urnCons (u, d) y) (r' + 1) n k else 0)
                  ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
                  ∫⁻ y, urnStageLocalTime y r' (n - 1) k
                    ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
                refine MeasureTheory.lintegral_congr_ae ?_
                filter_upwards [hae0, hae_step, hae_fin_prev] with y hy hstep hfin
                have hy0 : (y 0).2 = 0 := (congrArg Prod.snd hy).trans hc0
                have hzt := urnZeroTime_urnCons_one_of_zero (s₀ := (u, d)) hy0
                have hle : urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) := by
                  rw [hzt]; exact Nat.cast_le.mpr (Nat.le_add_left 1 T)
                simp only [hle, ↓reduceIte]
                unfold urnStageLocalTime
                have hfin_r' : urnZeroTime y r' ≠ ⊤ :=
                  (urnZeroTime_mono_of_ne_top y (by omega : r' ≤ n - 1) hfin).1
                have hfin_r'1 : urnZeroTime y (r' - 1) ≠ ⊤ :=
                  (urnZeroTime_mono_of_ne_top y (by omega : r' - 1 ≤ r') hfin_r').1
                have hc_prev : urnColorsAtZeroTime (urnCons (u, d) y) r' =
                    urnColorsAtZeroTime y (r' - 1) := by
                  by_cases hr1 : r' = 1
                  · subst hr1
                    have hzt1 := urnZeroTime_urnCons_one_of_zero (s₀ := (u, d)) hy0
                    simp [urnColorsAtZeroTime, hzt1, urnZeroTime_zero,
                      show (1 : WithTop ℕ).untopD 0 = 1 from by
                        rw [show (1 : WithTop ℕ) = WithTop.some 1 from rfl, WithTop.untopD_coe],
                      show (0 : WithTop ℕ).untopD 0 = 0 from by
                        rw [show (0 : WithTop ℕ) = WithTop.some 0 from rfl, WithTop.untopD_coe],
                      urnCons]
                  · obtain ⟨r'', hr''⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r' - 1 ≠ 0)
                    have hr'_eq : r' = (r'' + 1) + 1 := by omega
                    have hr''_ge : 1 ≤ r'' + 1 := by omega
                    have hfin_r'' : urnZeroTime y (r'' + 1) ≠ ⊤ := by
                      rwa [show r'' + 1 = r' - 1 from by omega]
                    rw [hr'_eq]
                    have huntop := urnZeroTime_untopD_urnCons_of_zero (s₀ := (u, d)) hy0
                      hr''_ge hfin_r''
                    simp [urnColorsAtZeroTime, huntop, urnCons,
                      show (r'' + 1) + 1 - 1 = r'' + 1 from by omega]
                have hc_curr : urnColorsAtZeroTime (urnCons (u, d) y) (r' + 1) =
                    urnColorsAtZeroTime y r' := by
                  have huntop := urnZeroTime_untopD_urnCons_of_zero (s₀ := (u, d)) hy0 hr' hfin_r'
                  simp [urnColorsAtZeroTime, huntop, urnCons]
                rw [Nat.add_sub_cancel, hc_prev, hc_curr]
                have hmc : Monotone fun m => (y m).1.colors :=
                  monotone_nat_of_le_succ fun m => (hstep m).1
                have hcols_pos : (addColors j u).colors ≤ (y ((urnZeroTime y (r' - 1)).untopD 0)).1.colors := by
                  simpa [hy] using hmc (Nat.zero_le ((urnZeroTime y (r' - 1)).untopD 0))
                refine Finset.sum_congr rfl fun ℓ hℓ => ?_
                rw [Finset.mem_Icc] at hℓ
                have hℓ1 : 1 ≤ ℓ := by
                  have h1 : 1 ≤ (addColors j u).colors := (addColors j u).one_le
                  have h2 : (addColors j u).colors - 1 ≤ urnColorsAtZeroTime y (r' - 1) := by
                    unfold urnColorsAtZeroTime; omega
                  omega
                have hd := urnDrawCountAtZeroTime_urnCons_of_zero (s₀ := (u, d)) hy0
                  (by omega : 1 ≤ n) hℓ1 hfin (ℓ := ℓ)
                rw [hd]
              rw [← show (addColors j u, c.val) = (addColors j u, 0) from by simp [hc0], hcongr]
              have hle := hih_lim (n - 1) k (by omega) (addColors j u) c.val
              rwa [show (n - 1) - r' + 1 = n - (r' + 1) + 1 by omega] at hle
            · simp only [hc0, ↓reduceIte]
              have hcongr : ∫⁻ y, (if urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) then
                    urnStageLocalTime (urnCons (u, d) y) (r' + 1) n k else 0)
                  ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
                  ∫⁻ y, (if urnZeroTime y 1 ≤ (T : WithTop ℕ) then
                      urnStageLocalTime y (r' + 1) n k else 0)
                    ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
                refine MeasureTheory.lintegral_congr_ae ?_
                filter_upwards [hae0, hae_step, hae_fin] with y hy hstep hfin
                have hy0 : (y 0).2 ≠ 0 := fun h => hc0 ((congrArg Prod.snd hy).symm.trans h)
                have hzt_iff := urnZeroTime_urnCons_of_ne_zero (s₀ := (u, d)) hy0 le_rfl T
                by_cases hle : urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ)
                · have hle' : urnZeroTime y 1 ≤ (T : WithTop ℕ) := hzt_iff.mp hle
                  simp only [hle, hle', ↓reduceIte]
                  unfold urnStageLocalTime
                  have hfin_r' : urnZeroTime y r' ≠ ⊤ :=
                    (urnZeroTime_mono_of_ne_top y (by omega : r' ≤ n) hfin).1
                  have hfin_r'1 : urnZeroTime y (r' + 1) ≠ ⊤ :=
                    (urnZeroTime_mono_of_ne_top y (by omega : r' + 1 ≤ n) hfin).1
                  have hc_prev : urnColorsAtZeroTime (urnCons (u, d) y) r' =
                      urnColorsAtZeroTime y r' := by
                    have huntop := urnZeroTime_untopD_urnCons_of_ne_zero (s₀ := (u, d)) hy0 hr' hfin_r'
                    simp [urnColorsAtZeroTime, huntop, urnCons]
                  have hc_curr : urnColorsAtZeroTime (urnCons (u, d) y) (r' + 1) =
                      urnColorsAtZeroTime y (r' + 1) := by
                    have huntop := urnZeroTime_untopD_urnCons_of_ne_zero (s₀ := (u, d)) hy0
                      (by omega : 1 ≤ r' + 1) hfin_r'1
                    simp [urnColorsAtZeroTime, huntop, urnCons]
                  rw [Nat.add_sub_cancel, hc_prev, hc_curr]
                  have hmc : Monotone fun m => (y m).1.colors :=
                    monotone_nat_of_le_succ fun m => (hstep m).1
                  have hcols_pos : (addColors j u).colors ≤ (y ((urnZeroTime y r').untopD 0)).1.colors := by
                    simpa [hy] using hmc (Nat.zero_le ((urnZeroTime y r').untopD 0))
                  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
                  rw [Finset.mem_Icc] at hℓ
                  have hne : (y 0).2 ≠ ℓ := by
                    rw [congrArg Prod.snd hy]
                    have : (addColors j u).colors - 1 ≤ urnColorsAtZeroTime y r' := by
                      unfold urnColorsAtZeroTime; omega
                    omega
                  rw [urnDrawCountAtZeroTime_urnCons_of_ne_zero (s₀ := (u, d)) hy0 (by omega) hfin]
                  simp [hne]
                · have hle' : ¬ urnZeroTime y 1 ≤ (T : WithTop ℕ) := mt hzt_iff.mpr hle
                  rw [ite_eq_right_iff.mpr fun h => absurd h hle,
                    ite_eq_right_iff.mpr fun h => absurd h hle']
              rw [hcongr]
              exact ihT n k hn (addColors j u) c.val
          have hsum_j : ∀ j : ℕ,
              ∑ c : Fin (addColors j u).colors,
                urnDraw ρ hρ (addColors j u) c *
                  ∫⁻ y, (if urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) then
                      urnStageLocalTime (urnCons (u, d) y) (r' + 1) n k else 0)
                    ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) ≤
                urnNBSeq ρ hρ (n - (r' + 1) + 1) k *
                  ((ENNReal.ofReal ρ / urnTotal ρ (addColors j u)) *
                      ENNReal.ofReal (urnG ρ νMean r' (addColors j u)) +
                    (((addColors j u).colors - 1 : ℕ) : ℝ≥0∞) / urnTotal ρ (addColors j u) *
                      ENNReal.ofReal (urnG ρ νMean (r' + 1) (addColors j u))) := by
            intro j
            have hle1 : ∑ c : Fin (addColors j u).colors,
                urnDraw ρ hρ (addColors j u) c *
                  ∫⁻ y, (if urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) then
                      urnStageLocalTime (urnCons (u, d) y) (r' + 1) n k else 0)
                    ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) ≤
                ∑ c : Fin (addColors j u).colors,
                  urnDraw ρ hρ (addColors j u) c *
                    (if c.val = 0 then
                      urnNBSeq ρ hρ (n - (r' + 1) + 1) k * ENNReal.ofReal (urnG ρ νMean r' (addColors j u))
                    else
                      urnNBSeq ρ hρ (n - (r' + 1) + 1) k * ENNReal.ofReal (urnG ρ νMean (r' + 1) (addColors j u))) :=
              Finset.sum_le_sum fun c _ => by gcongr; exact hinner j c
            refine hle1.trans_eq ?_
            let c₀ : Fin (addColors j u).colors := ⟨0, by have := (addColors j u).one_le; omega⟩
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)]
            have hc₀_val : c₀.val = 0 := rfl
            simp only [hc₀_val, ↓reduceIte]
            have hrest : ∑ c ∈ Finset.univ.erase c₀,
                urnDraw ρ hρ (addColors j u) c *
                  (if c.val = 0 then
                    urnNBSeq ρ hρ (n - (r' + 1) + 1) k * ENNReal.ofReal (urnG ρ νMean r' (addColors j u))
                  else
                    urnNBSeq ρ hρ (n - (r' + 1) + 1) k * ENNReal.ofReal (urnG ρ νMean (r' + 1) (addColors j u))) =
                (((addColors j u).colors - 1 : ℕ) : ℝ≥0∞) / urnTotal ρ (addColors j u) *
                  (urnNBSeq ρ hρ (n - (r' + 1) + 1) k * ENNReal.ofReal (urnG ρ νMean (r' + 1) (addColors j u))) := by
              rw [← urnDraw_nonroot_sum_mul ρ hρ (addColors j u)]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)]
              simp only [hc₀_val, ↓reduceIte, mul_zero, zero_add]
              refine Finset.sum_congr rfl fun c hc => ?_
              have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
              have hcv : c.val ≠ 0 := fun h => hne (Fin.ext h)
              simp [hcv]
            rw [hrest, urnDraw_zero]
            ring
          calc ∑' j : ℕ, ν j *
                ∑ c : Fin (addColors j u).colors,
                  urnDraw ρ hρ (addColors j u) c *
                    ∫⁻ y, (if urnZeroTime (urnCons (u, d) y) 1 ≤ ((T + 1 : ℕ) : WithTop ℕ) then
                        urnStageLocalTime (urnCons (u, d) y) (r' + 1) n k else 0)
                      ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)
              ≤ ∑' j : ℕ, ν j * (urnNBSeq ρ hρ (n - (r' + 1) + 1) k *
                  ((ENNReal.ofReal ρ / urnTotal ρ (addColors j u)) *
                      ENNReal.ofReal (urnG ρ νMean r' (addColors j u)) +
                    (((addColors j u).colors - 1 : ℕ) : ℝ≥0∞) / urnTotal ρ (addColors j u) *
                      ENNReal.ofReal (urnG ρ νMean (r' + 1) (addColors j u)))) :=
                tsum_le_tsum fun j => by gcongr; exact hsum_j j
            _ = urnNBSeq ρ hρ (n - (r' + 1) + 1) k * ∑' j : ℕ, ν j *
                  ((ENNReal.ofReal ρ / urnTotal ρ (addColors j u)) *
                      ENNReal.ofReal (urnG ρ νMean r' (addColors j u)) +
                    (((addColors j u).colors - 1 : ℕ) : ℝ≥0∞) / urnTotal ρ (addColors j u) *
                      ENNReal.ofReal (urnG ρ νMean (r' + 1) (addColors j u))) := by
                rw [← ENNReal.tsum_mul_left]
                refine tsum_congr fun j => ?_
                ring
            _ = urnNBSeq ρ hρ (n - (r' + 1) + 1) k * ENNReal.ofReal (urnG ρ νMean (r' + 1) u) := by
                rw [tsum_urnG_succ hρ hν_summ hρν hr' u]
  intro r hr n k hn u d
  let f : ℕ → (ℕ → UrnState × ℕ) → ℝ≥0∞ := fun T x =>
    if urnZeroTime x 1 ≤ (T : WithTop ℕ) then urnStageLocalTime x r n k else 0
  have hmono : Monotone f := by
    intro T₁ T₂ hT x
    dsimp only [f]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans (Nat.cast_le.mpr hT)) h2
    · exact bot_le
    · exact le_rfl
  have hsup_eq : ∫⁻ x, urnStageLocalTime x r n k ∂urnTrajectoryFrom ρ hρ ν (u, d) =
      ∫⁻ x, (⨆ T : ℕ, f T x) ∂urnTrajectoryFrom ρ hρ ν (u, d) := by
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [urnTrajectoryFrom_ae_zeroTime_one_ne_top hρ hν_summ hρν u d] with x hx
    obtain ⟨T₀, hT₀⟩ := WithTop.ne_top_iff_exists.mp hx
    refine le_antisymm ?_ (iSup_le fun T => by dsimp only [f]; split_ifs <;> [exact le_rfl; exact bot_le])
    exact le_iSup_of_le T₀ (by dsimp only [f]; rw [← hT₀]; simp)
  rw [hsup_eq, MeasureTheory.lintegral_iSup
    (fun T => Measurable.ite (measurableSet_urnZeroTime_one_le T)
      (measurable_urnStageLocalTime r n k) measurable_const) hmono]
  exact iSup_le fun T => htrunc r hr T n k hn u d

private lemma urnNBSeq_one_mean {ρ : ℝ} (hρ : 0 < ρ) :
    ∑' k : ℕ, (k : ℝ≥0∞) * urnNBSeq ρ hρ 1 k = ENNReal.ofReal (1 / ρ) := by
  have hmean : ∑' k : ℕ, (k : ℝ) * (urnYLaw ρ hρ 0 0 k).toReal = 1 / ρ := by
    simpa using urnYLaw_mean hρ 0 0
  have hsumm : Summable fun k : ℕ => (k : ℝ) * (urnYLaw ρ hρ 0 0 k).toReal := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hmean
    revert hmean
    positivity
  have hnonneg : ∀ k : ℕ, 0 ≤ (k : ℝ) * (urnYLaw ρ hρ 0 0 k).toReal := fun k =>
    mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  rw [← hmean, ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm]
  refine tsum_congr fun k => ?_
  have hne_top : urnYLaw ρ hρ 0 0 k ≠ ⊤ := PMF.apply_ne_top _ _
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal hne_top]
  rfl

private noncomputable def urnStepBirthDraws (x : ℕ → UrnState × ℕ) (m : ℕ) : ℝ≥0∞ :=
  if (m : WithTop ℕ) < urnZeroTime x 1 then
    ∑ i ∈ Finset.Icc (x m).1.colors ((x (m + 1)).1.colors - 1),
      (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞)
  else 0

private lemma measurableSet_lt_urnZeroTime_one (m : ℕ) :
    MeasurableSet {x : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime x 1} := by
  have hset : {x : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime x 1} =
      ⋂ k ∈ Finset.range (m + 1), {x | urnZeroTime x 1 ≠ (k : WithTop ℕ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
    constructor
    · intro hlt k hk heq
      rw [heq, Nat.cast_lt] at hlt
      omega
    · intro hne
      rcases eq_or_ne (urnZeroTime x 1) ⊤ with htop | hfin
      · rw [htop, ← WithTop.coe_natCast]
        exact WithTop.coe_lt_top m
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
        rw [← hn, ← WithTop.coe_natCast, WithTop.coe_lt_coe]
        by_contra hle
        exact hne n (Nat.lt_succ_of_le (not_lt.mp hle)) hn.symm
  rw [hset]
  exact Finset.measurableSet_biInter _ fun k _ => (measurableSet_urnZeroTime_eq 1 k).compl

private lemma measurable_urnStepBirthDraws (m : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => urnStepBirthDraws x m) := by
  refine Measurable.ite (measurableSet_lt_urnZeroTime_one m) ?_ measurable_const
  have hfun : (fun x : ℕ → UrnState × ℕ =>
      ∑ i ∈ Finset.Icc (x m).1.colors ((x (m + 1)).1.colors - 1),
        (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞)) =
      fun x => ⨆ N : ℕ, ∑ i ∈ Finset.range N,
        if (x m).1.colors ≤ i ∧ i ≤ (x (m + 1)).1.colors - 1 then
          (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞)
        else 0 := by
    ext x
    have htsum : (∑ i ∈ Finset.Icc (x m).1.colors ((x (m + 1)).1.colors - 1),
        (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞)) =
        ∑' i : ℕ,
          if (x m).1.colors ≤ i ∧ i ≤ (x (m + 1)).1.colors - 1 then
            (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞)
          else 0 := by
      symm
      rw [tsum_eq_sum (s := Finset.Icc (x m).1.colors ((x (m + 1)).1.colors - 1))]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        simp [hi.1, hi.2]
      · intro i hi
        rw [Finset.mem_Icc] at hi
        split_ifs with h
        · exact absurd h hi
        · rfl
    rw [htsum, ENNReal.tsum_eq_iSup_nat]
  rw [hfun]
  refine Measurable.iSup fun N => Finset.measurable_sum _ fun i _ => ?_
  have hm1 : Measurable fun x : ℕ → UrnState × ℕ => (x m).1.colors :=
    (measurable_from_top (f := fun u : UrnState => u.colors)).comp
      (measurable_fst.comp (measurable_pi_apply m))
  have hm2 : Measurable fun x : ℕ → UrnState × ℕ => (x (m + 1)).1.colors - 1 :=
    (measurable_from_top (f := fun u : UrnState => u.colors - 1)).comp
      (measurable_fst.comp (measurable_pi_apply (m + 1)))
  refine Measurable.ite ((measurableSet_le hm1 measurable_const).inter
    (measurableSet_le measurable_const hm2)) ?_ measurable_const
  exact measurable_from_top.comp (measurable_urnDrawCountAtZeroTime 1 i)

private lemma urnTrajectoryFrom_expected_stepBirthDraws {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (m : ℕ) :
    ∀ (u : UrnState) (d : ℕ),
      ∫⁻ x, urnStepBirthDraws x m ∂urnTrajectoryFrom ρ hρ ν (u, d) =
        ENNReal.ofReal ((∑' j : ℕ, (j : ℝ) * (ν j).toReal) / ρ) *
          urnTrajectoryFrom ρ hρ ν (u, d) {x | (m : WithTop ℕ) < urnZeroTime x 1} := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  induction m with
  | zero =>
    intro u d
    have hprob : urnTrajectoryFrom ρ hρ ν (u, d) {x | ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1} = 1 := by
      have hae : ∀ᵐ x ∂urnTrajectoryFrom ρ hρ ν (u, d), ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1 := by
        filter_upwards [urnTrajectoryFrom_ae_zeroTime_one_ne_top hρ hν_summ hρν u d] with x hx
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hx
        have hspec := (urnZeroTime_eq_coe_iff x).mp hn.symm
        rcases n with _ | n'
        · rw [urnZeroCount_zero] at hspec; omega
        · rw [← hn, ← WithTop.coe_natCast 0, WithTop.coe_lt_coe]; omega
      have hset : {x : ℕ → UrnState × ℕ | ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1} =
          {x | ¬ ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1}ᶜ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not]
      have hnull : urnTrajectoryFrom ρ hρ ν (u, d)
          {x | ¬ ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1} = 0 :=
        MeasureTheory.ae_iff.mp hae
      have : MeasureTheory.IsProbabilityMeasure (urnTrajectoryFrom ρ hρ ν (u, d)) := by
        unfold urnTrajectoryFrom; infer_instance
      have hmeas0 : MeasurableSet {x : ℕ → UrnState × ℕ |
          ¬ ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1} :=
        (measurableSet_lt_urnZeroTime_one 0).compl
      rw [hset, MeasureTheory.measure_compl hmeas0 (MeasureTheory.measure_ne_top _ _), hnull, tsub_zero]
      exact MeasureTheory.measure_univ
    rw [hprob, mul_one,
      lintegral_urnTrajectoryFrom ρ hρ ν (u, d) (measurable_urnStepBirthDraws 0),
      tsum_urnStepPMF_mul]
    have hinner : ∀ (j : ℕ) (c : Fin (addColors j u).colors),
        ∫⁻ y, urnStepBirthDraws (urnCons (u, d) y) 0
          ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
          ∑ i ∈ Finset.Icc u.colors ((addColors j u).colors - 1),
            ∑' k : ℕ, (k : ℝ≥0∞) *
              ∫⁻ y, (if (if c.val = 0 then (0 : ℕ)
                  else (if c.val = i then 1 else 0) + urnDrawCountAtZeroTime y 1 i) = k then
                (1 : ℝ≥0∞) else 0)
                ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
      intro j c
      have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν (addColors j u, c.val)
      have hae_fin := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν 1 (addColors j u) c.val
      have hcongr : ∫⁻ y, urnStepBirthDraws (urnCons (u, d) y) 0
          ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
          ∑ i ∈ Finset.Icc u.colors ((addColors j u).colors - 1),
            ∫⁻ y, (urnDrawCountAtZeroTime (urnCons (u, d) y) 1 i : ℝ≥0∞)
              ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
        have hstep1 : ∫⁻ y, urnStepBirthDraws (urnCons (u, d) y) 0
            ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
            ∫⁻ y, (∑ i ∈ Finset.Icc u.colors ((addColors j u).colors - 1),
              (urnDrawCountAtZeroTime (urnCons (u, d) y) 1 i : ℝ≥0∞))
              ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
          refine MeasureTheory.lintegral_congr_ae ?_
          filter_upwards [hae0, hae_fin] with y hy hfin
          have hlt : ((0 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 := by
            by_cases hc0 : c.val = 0
            · have hy0 : (y 0).2 = 0 := (congrArg Prod.snd hy).trans hc0
              rw [urnZeroTime_urnCons_one_of_zero (s₀ := (u, d)) hy0]
              simp
            · have hy0 : (y 0).2 ≠ 0 := fun h => hc0 ((congrArg Prod.snd hy).symm.trans h)
              obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
              have hspec := (urnZeroTime_eq_coe_iff y).mp hn.symm
              have hcons : urnZeroTime (urnCons (u, d) y) 1 = ((n + 1 : ℕ) : WithTop ℕ) := by
                rw [urnZeroTime_eq_coe_iff]
                refine ⟨?_, fun k hk => ?_⟩
                · rw [urnZeroCount_urnCons]; simp [hy0, hspec.1]
                · rcases k with _ | k'
                  · rw [urnZeroCount_zero]; omega
                  · rw [urnZeroCount_urnCons]
                    have hk' := hspec.2 k' (by omega)
                    simp [hy0, hk']
              rw [hcons, Nat.cast_lt]
              omega
          simp only [urnStepBirthDraws, hlt, ↓reduceIte]
          rw [show (urnCons (u, d) y 0).1 = u from rfl,
            show (urnCons (u, d) y 1).1 = addColors j u from by simp [urnCons, hy]]
        rw [hstep1]
        exact lintegral_finset_sum_eq _ _ _ fun i _ =>
          measurable_from_top.comp
            ((measurable_urnDrawCountAtZeroTime 1 i).comp (measurable_urnCons (u, d)))
      rw [hcongr]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      have hi1 : 1 ≤ i := le_trans u.one_le hi.1
      have htsum_k : ∫⁻ y, (urnDrawCountAtZeroTime (urnCons (u, d) y) 1 i : ℝ≥0∞)
          ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
          ∫⁻ y, (∑' k : ℕ, (k : ℝ≥0∞) *
            (if (if c.val = 0 then (0 : ℕ)
                else (if c.val = i then 1 else 0) + urnDrawCountAtZeroTime y 1 i) = k then
              (1 : ℝ≥0∞) else 0))
            ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [hae0, hae_fin] with y hy hfin
        have hts : ∀ m : ℕ, (m : ℝ≥0∞) = ∑' k : ℕ, (k : ℝ≥0∞) * (if m = k then 1 else 0) := by
          intro m
          rw [tsum_eq_single m]
          · simp
          · intro k hk; simp [Ne.symm hk]
        by_cases hc0 : c.val = 0
        · have hy0 : (y 0).2 = 0 := (congrArg Prod.snd hy).trans hc0
          have hd0 : urnDrawCountAtZeroTime (urnCons (u, d) y) 1 i = 0 := by
            rw [urnDrawCountAtZeroTime_urnCons_of_zero (s₀ := (u, d)) hy0 le_rfl hi1
              (by simp [urnZeroTime_zero])]
            simp
          simp [hc0, hd0]
        · have hy0 : (y 0).2 ≠ 0 := fun h => hc0 ((congrArg Prod.snd hy).symm.trans h)
          have hd := urnDrawCountAtZeroTime_urnCons_of_ne_zero (s₀ := (u, d)) hy0 le_rfl hfin (ℓ := i)
          have hy2 : (y 0).2 = c.val := congrArg Prod.snd hy
          rw [hd, hy2]
          simp [hc0]
      rw [htsum_k, MeasureTheory.lintegral_tsum]
      · refine tsum_congr fun k => ?_
        rw [MeasureTheory.lintegral_const_mul]
        refine Measurable.ite ?_ measurable_const measurable_const
        by_cases hc0 : c.val = 0
        · simp [hc0]
        · simp only [hc0, ↓reduceIte]
          exact (Measurable.add measurable_const
            (measurable_urnDrawCountAtZeroTime 1 i)) (measurableSet_singleton k)
      · intro k
        refine AEMeasurable.const_mul ?_ _
        refine Measurable.aemeasurable (Measurable.ite ?_ measurable_const measurable_const)
        by_cases hc0 : c.val = 0
        · simp [hc0]
        · simp only [hc0, ↓reduceIte]
          exact (Measurable.add measurable_const
            (measurable_urnDrawCountAtZeroTime 1 i)) (measurableSet_singleton k)
    simp_rw [hinner]
    have hsum_j : ∀ j : ℕ,
        ∑ c : Fin (addColors j u).colors,
          urnDraw ρ hρ (addColors j u) c *
            ∑ i ∈ Finset.Icc u.colors ((addColors j u).colors - 1),
              ∑' k : ℕ, (k : ℝ≥0∞) *
                ∫⁻ y, (if (if c.val = 0 then (0 : ℕ)
                    else (if c.val = i then 1 else 0) + urnDrawCountAtZeroTime y 1 i) = k then
                  (1 : ℝ≥0∞) else 0)
                  ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
          (j : ℝ≥0∞) * ENNReal.ofReal (1 / ρ) := by
      intro j
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm_i : ∀ i ∈ Finset.Icc u.colors ((addColors j u).colors - 1),
          ∑ c : Fin (addColors j u).colors,
            urnDraw ρ hρ (addColors j u) c *
              ∑' k : ℕ, (k : ℝ≥0∞) *
                ∫⁻ y, (if (if c.val = 0 then (0 : ℕ)
                    else (if c.val = i then 1 else 0) + urnDrawCountAtZeroTime y 1 i) = k then
                  (1 : ℝ≥0∞) else 0)
                  ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
            ENNReal.ofReal (1 / ρ) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hi1 : 1 ≤ i := le_trans u.one_le hi.1
        have hiu : i < (addColors j u).colors := by
          have := addColors_colors j u; rcases j with _ | j' <;> omega
        simp_rw [← ENNReal.tsum_mul_left]
        have hswap : (∑ c : Fin (addColors j u).colors, ∑' k : ℕ,
            urnDraw ρ hρ (addColors j u) c * ((k : ℝ≥0∞) *
              ∫⁻ y, (if (if c.val = 0 then (0 : ℕ)
                  else (if c.val = i then 1 else 0) + urnDrawCountAtZeroTime y 1 i) = k then
                (1 : ℝ≥0∞) else 0)
                ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val))) =
            ∑' k : ℕ, ∑ c : Fin (addColors j u).colors,
              urnDraw ρ hρ (addColors j u) c * ((k : ℝ≥0∞) *
                ∫⁻ y, (if (if c.val = 0 then (0 : ℕ)
                    else (if c.val = i then 1 else 0) + urnDrawCountAtZeroTime y 1 i) = k then
                  (1 : ℝ≥0∞) else 0)
                  ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)) := by
          clear hiu hi1 hi
          induction (Finset.univ : Finset (Fin (addColors j u).colors))
              using Finset.induction_on with
          | empty => simp only [Finset.sum_empty, tsum_zero]
          | insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            rw [ih, tsum_add]
        rw [hswap]
        have hcollapse : ∀ k : ℕ,
            ∑ c : Fin (addColors j u).colors,
              urnDraw ρ hρ (addColors j u) c * ((k : ℝ≥0∞) *
                ∫⁻ y, (if (if c.val = 0 then (0 : ℕ)
                    else (if c.val = i then 1 else 0) + urnDrawCountAtZeroTime y 1 i) = k then
                  (1 : ℝ≥0∞) else 0)
                  ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)) =
              (k : ℝ≥0∞) * urnNBSeq ρ hρ 1 k := by
          intro k
          have hpull : ∀ c : Fin (addColors j u).colors,
              urnDraw ρ hρ (addColors j u) c * ((k : ℝ≥0∞) *
                ∫⁻ y, (if (if c.val = 0 then (0 : ℕ)
                    else (if c.val = i then 1 else 0) + urnDrawCountAtZeroTime y 1 i) = k then
                  (1 : ℝ≥0∞) else 0)
                  ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)) =
                (k : ℝ≥0∞) * (urnDraw ρ hρ (addColors j u) c *
                  ∫⁻ y, (if (if c.val = 0 then (0 : ℕ)
                      else (if c.val = i then 1 else 0) + urnDrawCountAtZeroTime y 1 i) = k then
                    (1 : ℝ≥0∞) else 0)
                    ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)) := by
            intro c; rw [← mul_assoc, mul_comm _ (k : ℝ≥0∞), mul_assoc]
          simp_rw [hpull, ← Finset.mul_sum]
          congr 1
          have hbeq := urnTrajectoryFrom_birthStep_drawCount_eq hρ hν_summ hρν u j 1 i k
            le_rfl hi1 hiu
          simp only [↓reduceIte] at hbeq
          exact hbeq
        simp_rw [hcollapse]
        exact urnNBSeq_one_mean hρ
      rw [Finset.sum_congr rfl hterm_i, Finset.sum_const, Nat.card_Icc]
      have hcard : (addColors j u).colors - 1 + 1 - u.colors = j := by
        have := addColors_colors j u; have := u.one_le; omega
      rw [hcard, nsmul_eq_mul]
    simp_rw [hsum_j]
    have hstep : ∀ j : ℕ, ν j * ((j : ℝ≥0∞) * ENNReal.ofReal (1 / ρ)) =
        ENNReal.ofReal ((1 / ρ) * ((j : ℝ) * (ν j).toReal)) := by
      intro j
      have hνj : ν j = ENNReal.ofReal (ν j).toReal :=
        (ENNReal.ofReal_toReal (PMF.apply_ne_top ν j)).symm
      rw [hνj, ← ENNReal.ofReal_natCast j, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      congr 1
      ring
    simp_rw [hstep]
    have hsumm : Summable fun j : ℕ => (1 / ρ) * ((j : ℝ) * (ν j).toReal) := hν_summ.mul_left _
    have hnonneg : ∀ j : ℕ, 0 ≤ (1 / ρ) * ((j : ℝ) * (ν j).toReal) := fun j =>
      mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm, tsum_mul_left]
    congr 1
    change (1 / ρ) * νMean = νMean / ρ
    ring
  | succ m ihm =>
    intro u d
    rw [lintegral_urnTrajectoryFrom ρ hρ ν (u, d) (measurable_urnStepBirthDraws (m + 1)),
      tsum_urnStepPMF_mul]
    have hinner : ∀ (j : ℕ) (c : Fin (addColors j u).colors),
        ∫⁻ y, urnStepBirthDraws (urnCons (u, d) y) (m + 1)
          ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
          if c.val = 0 then 0
          else ENNReal.ofReal (νMean / ρ) *
            urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) {y | (m : WithTop ℕ) < urnZeroTime y 1} := by
      intro j c
      have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν (addColors j u, c.val)
      have hae_fin := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν 1 (addColors j u) c.val
      by_cases hc0 : c.val = 0
      · have hc0' : (addColors j u, c.val) = (addColors j u, 0) := by simp [hc0]
        rw [hc0'] at hae0 ⊢
        simp only [hc0, ↓reduceIte]
        change ∫⁻ y, ((fun x => urnStepBirthDraws x (m + 1)) ∘ urnCons (u, d)) y
          ∂urnTrajectoryFrom ρ hρ ν (addColors j u, 0) = 0
        rw [MeasureTheory.lintegral_eq_zero_iff'
          ((measurable_urnStepBirthDraws (m + 1)).comp (measurable_urnCons (u, d))).aemeasurable]
        filter_upwards [hae0] with y hy
        have hy0 : (y 0).2 = 0 := congrArg Prod.snd hy
        have hzt := urnZeroTime_urnCons_one_of_zero (s₀ := (u, d)) hy0
        have hnlt : ¬ ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 := by
          rw [hzt]
          change ¬ ((m + 1 : ℕ) : WithTop ℕ) < ((1 : ℕ) : WithTop ℕ)
          rw [Nat.cast_lt]
          omega
        change (if ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 then
          ∑ i ∈ Finset.Icc (urnCons (u, d) y (m + 1)).1.colors
            ((urnCons (u, d) y (m + 1 + 1)).1.colors - 1),
            (urnDrawCountAtZeroTime (urnCons (u, d) y) 1 i : ℝ≥0∞) else 0) = 0
        exact ite_eq_right_iff.mpr fun h => absurd h hnlt
      · simp only [hc0, ↓reduceIte]
        have hcongr : ∫⁻ y, urnStepBirthDraws (urnCons (u, d) y) (m + 1)
            ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
            ∫⁻ y, urnStepBirthDraws y m
              ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
          refine MeasureTheory.lintegral_congr_ae ?_
          have hae_step := urnTrajectoryFrom_ae_step ρ hρ ν (addColors j u, c.val)
          filter_upwards [hae0, hae_step, hae_fin] with y hy hstep hfin
          have hy0 : (y 0).2 ≠ 0 := fun h => hc0 ((congrArg Prod.snd hy).symm.trans h)
          obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
          have hspec := (urnZeroTime_eq_coe_iff y).mp hn.symm
          have hcons : urnZeroTime (urnCons (u, d) y) 1 = ((n + 1 : ℕ) : WithTop ℕ) := by
            rw [urnZeroTime_eq_coe_iff]
            refine ⟨?_, fun k hk => ?_⟩
            · rw [urnZeroCount_urnCons]; simp [hy0, hspec.1]
            · rcases k with _ | k'
              · rw [urnZeroCount_zero]; omega
              · rw [urnZeroCount_urnCons]
                have hk' := hspec.2 k' (by omega)
                simp [hy0, hk']
          have hlt_iff : ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 ↔
              (m : WithTop ℕ) < urnZeroTime y 1 := by
            rw [hcons, ← hn]
            change ((m + 1 : ℕ) : WithTop ℕ) < ((n + 1 : ℕ) : WithTop ℕ) ↔
              ((m : ℕ) : WithTop ℕ) < ((n : ℕ) : WithTop ℕ)
            simp only [Nat.cast_lt]
            omega
          by_cases hlt : (m : WithTop ℕ) < urnZeroTime y 1
          · have hlt' : ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 := hlt_iff.mpr hlt
            change (if ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 then _ else 0) =
              if (m : WithTop ℕ) < urnZeroTime y 1 then _ else 0
            simp only [hlt, hlt', ↓reduceIte, urnCons]
            have hmc : Monotone fun k => (y k).1.colors :=
              monotone_nat_of_le_succ fun k => (hstep k).1
            have hy_cols : (addColors j u).colors ≤ (y m).1.colors := by
              simpa [hy] using hmc (Nat.zero_le m)
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_Icc] at hi
            have hne : (y 0).2 ≠ i := by
              rw [congrArg Prod.snd hy]
              have := c.isLt
              omega
            congr 1
            rw [urnDrawCountAtZeroTime_urnCons_of_ne_zero (s₀ := (u, d)) hy0 le_rfl hfin,
              ite_eq_right_iff.mpr fun h => absurd h hne, zero_add]
          · have hlt' : ¬ ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 :=
              mt hlt_iff.mp hlt
            change (if ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 then _ else 0) =
              if (m : WithTop ℕ) < urnZeroTime y 1 then _ else 0
            rw [ite_eq_right_iff.mpr fun h => absurd h hlt',
              ite_eq_right_iff.mpr fun h => absurd h hlt]
        rw [hcongr]
        dsimp only [νMean]
        exact ihm (addColors j u) c.val
    simp_rw [hinner]
    have hprob : urnTrajectoryFrom ρ hρ ν (u, d) {x | ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1} =
        ∑' j : ℕ, ν j *
          ∑ c : Fin (addColors j u).colors,
            urnDraw ρ hρ (addColors j u) c *
              (if c.val = 0 then (0 : ℝ≥0∞)
              else urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)
                {y | (m : WithTop ℕ) < urnZeroTime y 1}) := by
      rw [← MeasureTheory.lintegral_indicator_one (measurableSet_lt_urnZeroTime_one (m + 1)),
        show (∫⁻ x, {x | ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1}.indicator 1 x
          ∂urnTrajectoryFrom ρ hρ ν (u, d)) =
          ∫⁻ x, {x | ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1}.indicator
            (fun _ => (1 : ℝ≥0∞)) x ∂urnTrajectoryFrom ρ hρ ν (u, d) from rfl,
        lintegral_urnTrajectoryFrom ρ hρ ν (u, d)
          (Measurable.indicator measurable_const (measurableSet_lt_urnZeroTime_one (m + 1))),
        tsum_urnStepPMF_mul]
      refine tsum_congr fun j => ?_
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν (addColors j u, c.val)
      have hae_fin := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν 1 (addColors j u) c.val
      by_cases hc0 : c.val = 0
      · have hc0' : (addColors j u, c.val) = (addColors j u, 0) := by simp [hc0]
        rw [hc0'] at hae0 ⊢
        simp only [hc0, ↓reduceIte]
        change ∫⁻ y, ((fun x => {x : ℕ → UrnState × ℕ |
            ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1}.indicator (fun _ => (1 : ℝ≥0∞)) x) ∘
            urnCons (u, d)) y ∂urnTrajectoryFrom ρ hρ ν (addColors j u, 0) = 0
        rw [MeasureTheory.lintegral_eq_zero_iff'
          ((Measurable.indicator measurable_const
            (measurableSet_lt_urnZeroTime_one (m + 1))).comp (measurable_urnCons (u, d))).aemeasurable]
        filter_upwards [hae0] with y hy
        have hy0 : (y 0).2 = 0 := congrArg Prod.snd hy
        have hzt := urnZeroTime_urnCons_one_of_zero (s₀ := (u, d)) hy0
        have hnot : urnCons (u, d) y ∉ {x : ℕ → UrnState × ℕ |
            ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1} := by
          simp only [Set.mem_ofPred_eq, hzt]
          change ¬ ((m + 1 : ℕ) : WithTop ℕ) < ((1 : ℕ) : WithTop ℕ)
          rw [Nat.cast_lt]
          omega
        exact Set.indicator_of_notMem hnot _
      · simp only [hc0, ↓reduceIte]
        rw [← MeasureTheory.lintegral_indicator_one (measurableSet_lt_urnZeroTime_one m)]
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [hae0, hae_fin] with y hy hfin
        have hy0 : (y 0).2 ≠ 0 := fun h => hc0 ((congrArg Prod.snd hy).symm.trans h)
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
        have hspec := (urnZeroTime_eq_coe_iff y).mp hn.symm
        have hcons : urnZeroTime (urnCons (u, d) y) 1 = ((n + 1 : ℕ) : WithTop ℕ) := by
          rw [urnZeroTime_eq_coe_iff]
          refine ⟨?_, fun k hk => ?_⟩
          · rw [urnZeroCount_urnCons]; simp [hy0, hspec.1]
          · rcases k with _ | k'
            · rw [urnZeroCount_zero]; omega
            · rw [urnZeroCount_urnCons]
              have hk' := hspec.2 k' (by omega)
              simp [hy0, hk']
        have hlt_iff : urnCons (u, d) y ∈
            {x : ℕ → UrnState × ℕ | ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1} ↔
            y ∈ {y : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime y 1} := by
          simp only [Set.mem_ofPred_eq, hcons, ← hn]
          change ((m + 1 : ℕ) : WithTop ℕ) < ((n + 1 : ℕ) : WithTop ℕ) ↔
            ((m : ℕ) : WithTop ℕ) < ((n : ℕ) : WithTop ℕ)
          simp only [Nat.cast_lt]
          omega
        by_cases hmem : urnCons (u, d) y ∈
            {x : ℕ → UrnState × ℕ | ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1}
        · have hmem' : y ∈ {y : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime y 1} :=
            hlt_iff.mp hmem
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
          rfl
        · have hmem' : y ∉ {y : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime y 1} :=
            mt hlt_iff.mpr hmem
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    rw [hprob, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [Finset.mul_sum]
    have hmul : ∀ c : Fin (addColors j u).colors,
        ν j * (urnDraw ρ hρ (addColors j u) c *
          (if c.val = 0 then (0 : ℝ≥0∞)
          else ENNReal.ofReal (νMean / ρ) *
            urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)
              {y | (m : WithTop ℕ) < urnZeroTime y 1})) =
        ENNReal.ofReal (νMean / ρ) * (ν j * (urnDraw ρ hρ (addColors j u) c *
          (if c.val = 0 then (0 : ℝ≥0∞)
          else urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)
            {y | (m : WithTop ℕ) < urnZeroTime y 1}))) := by
      intro c
      split_ifs <;> ring
    simp_rw [hmul, ← Finset.mul_sum]
    rfl

private lemma urnZeroTime_untopD_eq_tsum_lt (x : ℕ → UrnState × ℕ) (hfin : urnZeroTime x 1 ≠ ⊤) :
    (((urnZeroTime x 1).untopD 0 : ℕ) : ℝ≥0∞) =
      ∑' m : ℕ, if (m : WithTop ℕ) < urnZeroTime x 1 then (1 : ℝ≥0∞) else 0 := by
  obtain ⟨T₀, hT₀⟩ := WithTop.ne_top_iff_exists.mp hfin
  rw [← hT₀]
  have hsum : (∑ m ∈ Finset.range T₀, if (m : WithTop ℕ) < WithTop.some T₀ then (1 : ℝ≥0∞) else 0) =
      (T₀ : ℝ≥0∞) := by
    have h1 : ∀ m ∈ Finset.range T₀,
        (if (m : WithTop ℕ) < WithTop.some T₀ then (1 : ℝ≥0∞) else 0) = 1 := by
      intro m hm
      rw [Finset.mem_range] at hm
      exact ite_eq_left_iff.mpr fun h => absurd (by
        rw [← WithTop.coe_natCast m, WithTop.coe_lt_coe] at *; exact hm) h
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  symm
  rw [tsum_eq_sum (s := Finset.range T₀)]
  · rw [hsum]; rfl
  · intro m hm
    rw [Finset.mem_range] at hm
    have hnot : ¬ (m : WithTop ℕ) < WithTop.some T₀ := by
      rw [← WithTop.coe_natCast m, WithTop.coe_lt_coe]; exact hm
    exact ite_eq_right_iff.mpr fun h => absurd h hnot

private lemma urnTrajectoryFrom_expected_zeroTime_one_eq {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (u : UrnState) (d : ℕ) :
    ∫⁻ x, (((urnZeroTime x 1).untopD 0 : ℕ) : ℝ≥0∞) ∂urnTrajectoryFrom ρ hρ ν (u, d) =
      ENNReal.ofReal ((ρ + (u.colors - 1 : ℕ)) /
        (ρ - ∑' j : ℕ, (j : ℝ) * (ν j).toReal)) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hdiff : 0 < ρ - νMean := sub_pos.mpr hρν
  let E : ℝ≥0∞ := ∫⁻ x, (((urnZeroTime x 1).untopD 0 : ℕ) : ℝ≥0∞) ∂urnTrajectoryFrom ρ hρ ν (u, d)
  have hE_le : E ≤ ENNReal.ofReal ((ρ + (u.colors - 1 : ℕ)) / (ρ - νMean)) := by
    let f : ℕ → (ℕ → UrnState × ℕ) → ℝ≥0∞ := fun T x =>
      (((min (T : WithTop ℕ) (urnZeroTime x 1)).untopD 0 : ℕ) : ℝ≥0∞)
    have hmono : Monotone f := by
      intro T₁ T₂ hT x
      dsimp only [f]
      norm_cast
      rw [untopD_min_natCast_eq_sum, untopD_min_natCast_eq_sum]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hT)
    have hsup_eq : E = ∫⁻ x, (⨆ T : ℕ, f T x) ∂urnTrajectoryFrom ρ hρ ν (u, d) := by
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [urnTrajectoryFrom_ae_zeroTime_one_ne_top hρ hν_summ hρν u d] with x hx
      obtain ⟨T₀, hT₀⟩ := WithTop.ne_top_iff_exists.mp hx
      refine le_antisymm ?_ (iSup_le fun T => by
        dsimp only [f]
        norm_cast
        rw [← hT₀, ← WithTop.coe_natCast T, ← WithTop.coe_min]
        exact min_le_right T T₀)
      refine le_iSup_of_le T₀ ?_
      dsimp only [f]
      rw [← hT₀]
      have hmin : min (T₀ : WithTop ℕ) (WithTop.some T₀) = WithTop.some T₀ :=
        min_eq_right (by rw [← WithTop.coe_natCast T₀]; exact le_rfl)
      rw [hmin]
    rw [hsup_eq, MeasureTheory.lintegral_iSup (fun T => measurable_min_urnZeroTime_untopD T) hmono]
    exact iSup_le fun T => urnTrajectoryFrom_min_zeroTime_le hρ hν_summ hρν T u d
  have hE_ne_top : E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE_le
  have hdecomp : E = 1 + (u.colors - 1 : ℕ) * ENNReal.ofReal (1 / ρ) +
      ENNReal.ofReal (νMean / ρ) * E := by
    have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν (u, d)
    have hae_step := urnTrajectoryFrom_ae_step ρ hρ ν (u, d)
    have hae_fin := urnTrajectoryFrom_ae_zeroTime_one_ne_top hρ hν_summ hρν u d
    have hpath : ∫⁻ x, (((urnZeroTime x 1).untopD 0 : ℕ) : ℝ≥0∞) ∂urnTrajectoryFrom ρ hρ ν (u, d) =
        ∫⁻ x, ((1 : ℝ≥0∞) +
          (∑ i ∈ Finset.Icc 1 (u.colors - 1), (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞)) +
          ∑' m : ℕ, urnStepBirthDraws x m) ∂urnTrajectoryFrom ρ hρ ν (u, d) := by
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [hae0, hae_step, hae_fin] with x hx0 hstep hfin
      obtain ⟨T₀, hT₀⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hspec := (urnZeroTime_eq_coe_iff x).mp hT₀.symm
      have hT₀_pos : 1 ≤ T₀ := by
        rcases T₀ with _ | T'
        · rw [urnZeroCount_zero] at hspec; omega
        · omega
      have hmc : Monotone fun m => (x m).1.colors := monotone_nat_of_le_succ fun m => (hstep m).1
      have hT₀_untop : (urnZeroTime x 1).untopD 0 = T₀ := by rw [← hT₀]; rfl
      rw [hT₀_untop]
      have htsum_bd : (∑' m : ℕ, urnStepBirthDraws x m) =
          ∑ m ∈ Finset.range T₀,
            ∑ i ∈ Finset.Icc (x m).1.colors ((x (m + 1)).1.colors - 1),
              (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞) := by
        rw [tsum_eq_sum (s := Finset.range T₀)]
        · refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_range] at hm
          have hlt : (m : WithTop ℕ) < urnZeroTime x 1 := by
            rw [← hT₀, ← WithTop.coe_natCast m, WithTop.coe_lt_coe]; exact hm
          simp [urnStepBirthDraws, hlt]
        · intro m hm
          rw [Finset.mem_range] at hm
          have hnot : ¬ (m : WithTop ℕ) < urnZeroTime x 1 := by
            rw [← hT₀, ← WithTop.coe_natCast m, WithTop.coe_lt_coe]; exact hm
          exact ite_eq_right_iff.mpr fun h => absurd h hnot
      rw [htsum_bd]
      have hbi : (∑ m ∈ Finset.range T₀,
          ∑ i ∈ Finset.Icc (x m).1.colors ((x (m + 1)).1.colors - 1),
            (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞)) =
          ∑ i ∈ Finset.Icc u.colors ((x T₀).1.colors - 1),
            (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞) := by
        clear hE_le hE_ne_top E hT₀_pos hspec hT₀ hT₀_untop htsum_bd
        have hx0_c : (x 0).1.colors = u.colors := by rw [hx0]
        induction T₀ with
        | zero =>
          have h1 : (x 0).1.colors - 1 < u.colors := by
            rw [hx0_c]; have := u.one_le; omega
          simp [Finset.Icc_eq_empty_of_lt h1]
        | succ T ih =>
          rw [Finset.sum_range_succ, ih]
          have h3 : 1 ≤ (x T).1.colors := (x T).1.one_le
          have hdisj : Disjoint (Finset.Icc u.colors ((x T).1.colors - 1))
              (Finset.Icc (x T).1.colors ((x (T + 1)).1.colors - 1)) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            rw [Finset.mem_Icc] at h1 h2; omega
          have hunion : Finset.Icc u.colors ((x T).1.colors - 1) ∪
              Finset.Icc (x T).1.colors ((x (T + 1)).1.colors - 1) =
              Finset.Icc u.colors ((x (T + 1)).1.colors - 1) := by
            ext i; simp only [Finset.mem_union, Finset.mem_Icc]
            have h0 : 1 ≤ u.colors := u.one_le
            have h1 : u.colors ≤ (x T).1.colors := by simpa [hx0_c] using hmc (Nat.zero_le T)
            have h2 : (x T).1.colors ≤ (x (T + 1)).1.colors := (hstep T).1
            have h4 : 1 ≤ (x (T + 1)).1.colors := (x (T + 1)).1.one_le
            omega
          rw [← Finset.sum_union hdisj, hunion]
      rw [hbi]
      have hdisj0 : Disjoint (Finset.Icc 1 (u.colors - 1))
          (Finset.Icc u.colors ((x T₀).1.colors - 1)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        rw [Finset.mem_Icc] at h1 h2; omega
      have hunion0 : Finset.Icc 1 (u.colors - 1) ∪ Finset.Icc u.colors ((x T₀).1.colors - 1) =
          Finset.Icc 1 ((x T₀).1.colors - 1) := by
        ext i; simp only [Finset.mem_union, Finset.mem_Icc]
        have h1 : u.colors ≤ (x T₀).1.colors := by simpa [hx0] using hmc (Nat.zero_le T₀)
        have h2 : 1 ≤ u.colors := u.one_le
        omega
      rw [add_assoc, ← Finset.sum_union hdisj0, hunion0]
      have hsum_eq : ∑ i ∈ Finset.Icc 1 ((x T₀).1.colors - 1),
          (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞) = ((T₀ - 1 : ℕ) : ℝ≥0∞) := by
        have hnat : ∑ i ∈ Finset.Icc 1 ((x T₀).1.colors - 1), urnDrawCountAtZeroTime x 1 i = T₀ - 1 := by
          have hcard : T₀ - 1 = (Finset.Icc 1 (T₀ - 1)).card := by simp
          rw [hcard]
          have hfib : Finset.Icc 1 (T₀ - 1) =
              Finset.biUnion (Finset.Icc 1 ((x T₀).1.colors - 1)) fun i =>
                (Finset.Icc 1 T₀).filter fun s => (x s).2 = i := by
            ext s
            simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · intro hs
              have hs_lt : s < T₀ := by omega
              have hne0 : (x s).2 ≠ 0 := by
                intro heq
                have hcnt_s : urnZeroCount x s = 1 := by
                  have hle1 : 1 ≤ urnZeroCount x s := by
                    unfold urnZeroCount
                    exact Finset.card_pos.mpr
                      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs.1, le_rfl⟩, heq⟩⟩
                  have hle2 : urnZeroCount x s ≤ 1 := by
                    have := hspec.1
                    have hmono_z : Monotone (urnZeroCount x) := monotone_nat_of_le_succ fun m => by
                      rw [urnZeroCount_succ]; omega
                    rw [← this]; exact hmono_z (by omega)
                  omega
                exact hspec.2 s hs_lt hcnt_s
              have hs_lt_cols : (x s).2 < (x T₀).1.colors := by
                rcases s with _ | s'
                · omega
                · have hlt2 := (hstep s').2
                  have hle_c : (x (s' + 1)).1.colors ≤ (x T₀).1.colors := hmc (by omega : s' + 1 ≤ T₀)
                  omega
              have hne0' : 1 ≤ (x s).2 := Nat.pos_of_ne_zero hne0
              exact ⟨(x s).2, ⟨hne0', by omega⟩, ⟨hs.1, by omega⟩, rfl⟩
            · rintro ⟨i, hi, hs, hsi⟩
              refine ⟨hs.1, ?_⟩
              by_contra hge
              have hs_eq : s = T₀ := by omega
              have hxT0 : (x T₀).2 = 0 := by
                by_contra hne
                have hcnt_prev : urnZeroCount x (T₀ - 1) = 1 := by
                  have hsp := hspec.1
                  have h1 : T₀ = (T₀ - 1) + 1 := by omega
                  rw [h1, urnZeroCount_succ, ← h1, ite_eq_right_iff.mpr fun h => absurd h hne] at hsp
                  omega
                exact hspec.2 (T₀ - 1) (by omega) hcnt_prev
              rw [hs_eq, hxT0] at hsi
              omega
          rw [hfib, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp [urnDrawCountAtZeroTime, urnColorCount, hT₀_untop]
          · intro i _ j _ hij
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro s h1 h2
            simp only [Finset.mem_filter] at h1 h2
            exact hij (h1.2.symm.trans h2.2)
        exact_mod_cast hnat
      rw [hsum_eq]
      norm_cast
      omega
    have hm1 : Measurable (fun _ : ℕ → UrnState × ℕ => (1 : ℝ≥0∞)) := measurable_const
    have hm2 : Measurable fun x : ℕ → UrnState × ℕ =>
        ∑ i ∈ Finset.Icc 1 (u.colors - 1), (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞) :=
      Finset.measurable_sum _ fun i _ => measurable_from_top.comp (measurable_urnDrawCountAtZeroTime 1 i)
    have hm3 : Measurable fun x : ℕ → UrnState × ℕ => ∑' m : ℕ, urnStepBirthDraws x m := by
      have hfn : (fun x : ℕ → UrnState × ℕ => ∑' m : ℕ, urnStepBirthDraws x m) =
          fun x => ⨆ N : ℕ, ∑ m ∈ Finset.range N, urnStepBirthDraws x m := by
        ext x; exact ENNReal.tsum_eq_iSup_nat
      rw [hfn]
      exact Measurable.iSup fun N => Finset.measurable_sum _ fun m _ => measurable_urnStepBirthDraws m
    change E = _
    dsimp only [E]
    conv_lhs => rw [hpath]
    rw [show (∫⁻ x, (1 + ∑ i ∈ Finset.Icc 1 (u.colors - 1), (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞) +
        ∑' m : ℕ, urnStepBirthDraws x m) ∂urnTrajectoryFrom ρ hρ ν (u, d)) =
      (∫⁻ x, (1 + ∑ i ∈ Finset.Icc 1 (u.colors - 1), (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞))
        ∂urnTrajectoryFrom ρ hρ ν (u, d)) +
      ∫⁻ x, (∑' m : ℕ, urnStepBirthDraws x m) ∂urnTrajectoryFrom ρ hρ ν (u, d) from
        MeasureTheory.lintegral_add_left (hm1.add hm2) _]
    rw [show (∫⁻ x, (1 + ∑ i ∈ Finset.Icc 1 (u.colors - 1), (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞))
        ∂urnTrajectoryFrom ρ hρ ν (u, d)) =
      (∫⁻ _x, (1 : ℝ≥0∞) ∂urnTrajectoryFrom ρ hρ ν (u, d)) +
      ∫⁻ x, (∑ i ∈ Finset.Icc 1 (u.colors - 1), (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞))
        ∂urnTrajectoryFrom ρ hρ ν (u, d) from
        MeasureTheory.lintegral_add_left hm1 _]
    have hprob1 : (urnTrajectoryFrom ρ hρ ν (u, d)) Set.univ = 1 := by
      unfold urnTrajectoryFrom; simp
    have ht1 : ∫⁻ _x, (1 : ℝ≥0∞) ∂urnTrajectoryFrom ρ hρ ν (u, d) = 1 := by
      rw [MeasureTheory.lintegral_const, hprob1, mul_one]
    have ht2 : ∫⁻ x, (∑ i ∈ Finset.Icc 1 (u.colors - 1), (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞))
        ∂urnTrajectoryFrom ρ hρ ν (u, d) = (u.colors - 1 : ℕ) * ENNReal.ofReal (1 / ρ) := by
      rw [lintegral_finset_sum_eq _ _
        (fun i x => (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞)) fun i _ =>
        measurable_from_top.comp (measurable_urnDrawCountAtZeroTime 1 i)]
      have hterm_i : ∀ i ∈ Finset.Icc 1 (u.colors - 1),
          ∫⁻ x, (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞) ∂urnTrajectoryFrom ρ hρ ν (u, d) =
            ENNReal.ofReal (1 / ρ) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hi1 : 1 ≤ i := hi.1
        have hiu : i < u.colors := by have := u.one_le; omega
        have htsum : ∫⁻ x, (urnDrawCountAtZeroTime x 1 i : ℝ≥0∞) ∂urnTrajectoryFrom ρ hρ ν (u, d) =
            ∫⁻ x, (∑' k : ℕ, (k : ℝ≥0∞) * (if urnDrawCountAtZeroTime x 1 i = k then 1 else 0))
              ∂urnTrajectoryFrom ρ hρ ν (u, d) := by
          refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [tsum_eq_single (urnDrawCountAtZeroTime x 1 i)]
          · simp
          · intro k hk; simp [Ne.symm hk]
        rw [htsum, MeasureTheory.lintegral_tsum]
        · have hk_eq : ∀ k : ℕ,
              ∫⁻ x, (k : ℝ≥0∞) * (if urnDrawCountAtZeroTime x 1 i = k then 1 else 0)
                ∂urnTrajectoryFrom ρ hρ ν (u, d) = (k : ℝ≥0∞) * urnNBSeq ρ hρ 1 k := by
            intro k
            rw [MeasureTheory.lintegral_const_mul]
            · congr 1
              rw [← urnTrajectoryFrom_zeroTime_ne_top_eq_urnNBSeq hρ hν_summ hρν u d 1 i k
                le_rfl hi1 hiu]
              have hmeas : MeasurableSet {x : ℕ → UrnState × ℕ |
                  urnZeroTime x 1 ≠ ⊤ ∧ urnDrawCountAtZeroTime x 1 i = k} :=
                (measurableSet_urnZeroTime_eq_top 1).compl.inter
                  ((measurable_urnDrawCountAtZeroTime 1 i) (measurableSet_singleton k))
              rw [← MeasureTheory.lintegral_indicator_one hmeas]
              refine MeasureTheory.lintegral_congr_ae ?_
              filter_upwards [hae_fin] with x hx
              by_cases hdraw : urnDrawCountAtZeroTime x 1 i = k
              · have hmem : x ∈ {x | urnZeroTime x 1 ≠ ⊤ ∧ urnDrawCountAtZeroTime x 1 i = k} :=
                  ⟨hx, hdraw⟩
                simp [hdraw, Set.indicator_of_mem hmem]
              · have hnotmem : x ∉ {x | urnZeroTime x 1 ≠ ⊤ ∧ urnDrawCountAtZeroTime x 1 i = k} :=
                  fun h => hdraw h.2
                simp [hdraw]
            · exact Measurable.ite ((measurable_urnDrawCountAtZeroTime 1 i) (measurableSet_singleton k))
                measurable_const measurable_const
          simp_rw [hk_eq]
          exact urnNBSeq_one_mean hρ
        · intro k
          exact (Measurable.const_mul (Measurable.ite
            ((measurable_urnDrawCountAtZeroTime 1 i) (measurableSet_singleton k))
            measurable_const measurable_const) _).aemeasurable
      rw [Finset.sum_congr rfl hterm_i, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul]
    have ht3 : ∫⁻ x, (∑' m : ℕ, urnStepBirthDraws x m) ∂urnTrajectoryFrom ρ hρ ν (u, d) =
        ENNReal.ofReal (νMean / ρ) * E := by
      rw [MeasureTheory.lintegral_tsum fun m => (measurable_urnStepBirthDraws m).aemeasurable]
      simp_rw [urnTrajectoryFrom_expected_stepBirthDraws hρ hν_summ hρν]
      rw [ENNReal.tsum_mul_left]
      congr 1
      have htsum_m : (∑' m : ℕ, urnTrajectoryFrom ρ hρ ν (u, d)
          {x | (m : WithTop ℕ) < urnZeroTime x 1}) = E := by
        have hmeas_m : ∀ m : ℕ,
            urnTrajectoryFrom ρ hρ ν (u, d) {x | (m : WithTop ℕ) < urnZeroTime x 1} =
              ∫⁻ x, (if (m : WithTop ℕ) < urnZeroTime x 1 then (1 : ℝ≥0∞) else 0)
                ∂urnTrajectoryFrom ρ hρ ν (u, d) := by
          intro m
          rw [← MeasureTheory.lintegral_indicator_one (measurableSet_lt_urnZeroTime_one m)]
          refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          by_cases hlt : (m : WithTop ℕ) < urnZeroTime x 1
          · have hmem : x ∈ {x : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime x 1} := hlt
            rw [Set.indicator_of_mem hmem]
            dsimp only
            rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
            rfl
          · have hnotmem : x ∉ {x : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime x 1} := hlt
            rw [Set.indicator_of_notMem hnotmem]
            dsimp only
            rw [ite_eq_right_iff.mpr fun h => absurd h hlt]
        simp_rw [hmeas_m]
        rw [← MeasureTheory.lintegral_tsum fun m =>
          (Measurable.ite (measurableSet_lt_urnZeroTime_one m) measurable_const measurable_const).aemeasurable]
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [hae_fin] with x hx
        exact (urnZeroTime_untopD_eq_tsum_lt x hx).symm
      exact htsum_m
    rw [ht1, ht2, ht3]
  have hreal : E.toReal = 1 + (u.colors - 1 : ℕ) * (1 / ρ) + (νMean / ρ) * E.toReal := by
    have h := congrArg ENNReal.toReal hdecomp
    have h1 : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
    have h2 : ((u.colors - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / ρ) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    have h3 : ENNReal.ofReal (νMean / ρ) * E ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_ne_top
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) h3,
      ENNReal.toReal_add h1 h2, ENNReal.toReal_one,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  have hsolve : E.toReal = (ρ + (u.colors - 1 : ℕ)) / (ρ - νMean) := by
    have h1 : (1 - νMean / ρ) * E.toReal = 1 + (u.colors - 1 : ℕ) * (1 / ρ) := by linarith
    have hne : 1 - νMean / ρ ≠ 0 := by
      have : (ρ - νMean) / ρ > 0 := div_pos hdiff hρ
      have : 1 - νMean / ρ = (ρ - νMean) / ρ := by field_simp [hρ.ne']
      linarith
    have h2 : E.toReal = (1 + (u.colors - 1 : ℕ) * (1 / ρ)) / (1 - νMean / ρ) :=
      eq_div_of_mul_eq hne (by linarith)
    rw [h2]
    field_simp [hρ.ne', hdiff.ne']
  change E = _
  rw [← ENNReal.ofReal_toReal hE_ne_top, hsolve]

private noncomputable def urnStepBirthCount (x : ℕ → UrnState × ℕ) (m : ℕ) : ℝ≥0∞ :=
  if (m : WithTop ℕ) < urnZeroTime x 1 then
    (((x (m + 1)).1.colors - (x m).1.colors : ℕ) : ℝ≥0∞)
  else 0

private lemma measurable_urnStepBirthCount (m : ℕ) :
    Measurable (fun x : ℕ → UrnState × ℕ => urnStepBirthCount x m) := by
  refine Measurable.ite (measurableSet_lt_urnZeroTime_one m) ?_ measurable_const
  refine measurable_from_top.comp ?_
  have hm1 : Measurable fun x : ℕ → UrnState × ℕ => (x (m + 1)).1.colors :=
    (measurable_from_top (f := fun u : UrnState => u.colors)).comp
      (measurable_fst.comp (measurable_pi_apply (m + 1)))
  have hm2 : Measurable fun x : ℕ → UrnState × ℕ => (x m).1.colors :=
    (measurable_from_top (f := fun u : UrnState => u.colors)).comp
      (measurable_fst.comp (measurable_pi_apply m))
  exact hm1.sub hm2

private lemma urnTrajectoryFrom_expected_stepBirthCount {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (m : ℕ) :
    ∀ (u : UrnState) (d : ℕ),
      ∫⁻ x, urnStepBirthCount x m ∂urnTrajectoryFrom ρ hρ ν (u, d) =
        ENNReal.ofReal (∑' j : ℕ, (j : ℝ) * (ν j).toReal) *
          urnTrajectoryFrom ρ hρ ν (u, d) {x | (m : WithTop ℕ) < urnZeroTime x 1} := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  induction m with
  | zero =>
    intro u d
    have hprob : urnTrajectoryFrom ρ hρ ν (u, d) {x | ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1} = 1 := by
      have hae : ∀ᵐ x ∂urnTrajectoryFrom ρ hρ ν (u, d), ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1 := by
        filter_upwards [urnTrajectoryFrom_ae_zeroTime_one_ne_top hρ hν_summ hρν u d] with x hx
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hx
        have hspec := (urnZeroTime_eq_coe_iff x).mp hn.symm
        rcases n with _ | n'
        · rw [urnZeroCount_zero] at hspec; omega
        · rw [← hn, ← WithTop.coe_natCast 0, WithTop.coe_lt_coe]; omega
      have hset : {x : ℕ → UrnState × ℕ | ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1} =
          {x | ¬ ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1}ᶜ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not]
      have hnull : urnTrajectoryFrom ρ hρ ν (u, d)
          {x | ¬ ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1} = 0 :=
        MeasureTheory.ae_iff.mp hae
      have : MeasureTheory.IsProbabilityMeasure (urnTrajectoryFrom ρ hρ ν (u, d)) := by
        unfold urnTrajectoryFrom; infer_instance
      have hmeas0 : MeasurableSet {x : ℕ → UrnState × ℕ |
          ¬ ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1} :=
        (measurableSet_lt_urnZeroTime_one 0).compl
      rw [hset, MeasureTheory.measure_compl hmeas0 (MeasureTheory.measure_ne_top _ _), hnull, tsub_zero]
      exact MeasureTheory.measure_univ
    rw [hprob, mul_one,
      lintegral_urnTrajectoryFrom ρ hρ ν (u, d) (measurable_urnStepBirthCount 0),
      tsum_urnStepPMF_mul]
    have hinner : ∀ (j : ℕ) (c : Fin (addColors j u).colors),
        ∫⁻ y, urnStepBirthCount (urnCons (u, d) y) 0
          ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) = (j : ℝ≥0∞) := by
      intro j c
      have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν (addColors j u, c.val)
      have hae_fin := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν 1 (addColors j u) c.val
      have hcongr : ∫⁻ y, urnStepBirthCount (urnCons (u, d) y) 0
          ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
          ∫⁻ _y, (j : ℝ≥0∞) ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [hae0, hae_fin] with y hy hfin
        have hlt : ((0 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 := by
          by_cases hc0 : c.val = 0
          · have hy0 : (y 0).2 = 0 := (congrArg Prod.snd hy).trans hc0
            rw [urnZeroTime_urnCons_one_of_zero (s₀ := (u, d)) hy0]
            simp
          · have hy0 : (y 0).2 ≠ 0 := fun h => hc0 ((congrArg Prod.snd hy).symm.trans h)
            obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
            have hspec := (urnZeroTime_eq_coe_iff y).mp hn.symm
            have hcons : urnZeroTime (urnCons (u, d) y) 1 = ((n + 1 : ℕ) : WithTop ℕ) := by
              rw [urnZeroTime_eq_coe_iff]
              refine ⟨?_, fun k hk => ?_⟩
              · rw [urnZeroCount_urnCons]; simp [hy0, hspec.1]
              · rcases k with _ | k'
                · rw [urnZeroCount_zero]; omega
                · rw [urnZeroCount_urnCons]
                  have hk' := hspec.2 k' (by omega)
                  simp [hy0, hk']
            rw [hcons, Nat.cast_lt]
            omega
        simp only [urnStepBirthCount, hlt, ↓reduceIte]
        rw [show (urnCons (u, d) y 0).1 = u from rfl,
          show (urnCons (u, d) y 1).1 = addColors j u from by simp [urnCons, hy],
          addColors_colors, Nat.add_sub_cancel_left]
      rw [hcongr, MeasureTheory.lintegral_const]
      have hprob1 : (urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)) Set.univ = 1 := by
        unfold urnTrajectoryFrom; simp
      rw [hprob1, mul_one]
    simp_rw [hinner]
    have hsum_j : ∀ j : ℕ,
        (∑ c : Fin (addColors j u).colors, urnDraw ρ hρ (addColors j u) c * (j : ℝ≥0∞)) =
          (j : ℝ≥0∞) := by
      intro j
      rw [← Finset.sum_mul, show ∑ c : Fin (addColors j u).colors, urnDraw ρ hρ (addColors j u) c = 1 from
        (tsum_fintype _).symm.trans (urnDraw ρ hρ (addColors j u)).tsum_coe, one_mul]
    simp_rw [hsum_j]
    have hstep : ∀ j : ℕ, ν j * (j : ℝ≥0∞) = ENNReal.ofReal ((j : ℝ) * (ν j).toReal) := by
      intro j
      have hνj : ν j = ENNReal.ofReal (ν j).toReal :=
        (ENNReal.ofReal_toReal (PMF.apply_ne_top ν j)).symm
      conv_lhs =>
        rw [hνj, ← ENNReal.ofReal_natCast j, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm]
    simp_rw [hstep]
    have hnonneg : ∀ j : ℕ, 0 ≤ (j : ℝ) * (ν j).toReal := fun j =>
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    exact (ENNReal.ofReal_tsum_of_nonneg hnonneg hν_summ).symm
  | succ m ihm =>
    intro u d
    rw [lintegral_urnTrajectoryFrom ρ hρ ν (u, d) (measurable_urnStepBirthCount (m + 1)),
      tsum_urnStepPMF_mul]
    have hinner : ∀ (j : ℕ) (c : Fin (addColors j u).colors),
        ∫⁻ y, urnStepBirthCount (urnCons (u, d) y) (m + 1)
          ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
          if c.val = 0 then 0
          else ENNReal.ofReal νMean *
            urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) {y | (m : WithTop ℕ) < urnZeroTime y 1} := by
      intro j c
      have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν (addColors j u, c.val)
      have hae_fin := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν 1 (addColors j u) c.val
      by_cases hc0 : c.val = 0
      · have hc0' : (addColors j u, c.val) = (addColors j u, 0) := by simp [hc0]
        rw [hc0'] at hae0 ⊢
        simp only [hc0, ↓reduceIte]
        change ∫⁻ y, ((fun x => urnStepBirthCount x (m + 1)) ∘ urnCons (u, d)) y
          ∂urnTrajectoryFrom ρ hρ ν (addColors j u, 0) = 0
        rw [MeasureTheory.lintegral_eq_zero_iff'
          ((measurable_urnStepBirthCount (m + 1)).comp (measurable_urnCons (u, d))).aemeasurable]
        filter_upwards [hae0] with y hy
        have hy0 : (y 0).2 = 0 := congrArg Prod.snd hy
        have hzt := urnZeroTime_urnCons_one_of_zero (s₀ := (u, d)) hy0
        have hnlt : ¬ ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 := by
          rw [hzt]
          change ¬ (((m + 1 : ℕ) : WithTop ℕ) < ((1 : ℕ) : WithTop ℕ))
          rw [Nat.cast_lt]
          omega
        change (if ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 then
          (((urnCons (u, d) y (m + 1 + 1)).1.colors - (urnCons (u, d) y (m + 1)).1.colors : ℕ) : ℝ≥0∞)
          else 0) = 0
        exact ite_eq_right_iff.mpr fun h => absurd h hnlt
      · simp only [hc0, ↓reduceIte]
        have hcongr : ∫⁻ y, urnStepBirthCount (urnCons (u, d) y) (m + 1)
            ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
            ∫⁻ y, urnStepBirthCount y m
              ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
          refine MeasureTheory.lintegral_congr_ae ?_
          filter_upwards [hae0, hae_fin] with y hy hfin
          have hy0 : (y 0).2 ≠ 0 := fun h => hc0 ((congrArg Prod.snd hy).symm.trans h)
          obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
          have hspec := (urnZeroTime_eq_coe_iff y).mp hn.symm
          have hcons : urnZeroTime (urnCons (u, d) y) 1 = ((n + 1 : ℕ) : WithTop ℕ) := by
            rw [urnZeroTime_eq_coe_iff]
            refine ⟨?_, fun k hk => ?_⟩
            · rw [urnZeroCount_urnCons]; simp [hy0, hspec.1]
            · rcases k with _ | k'
              · rw [urnZeroCount_zero]; omega
              · rw [urnZeroCount_urnCons]
                have hk' := hspec.2 k' (by omega)
                simp [hy0, hk']
          have hlt_iff : ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 ↔
              (m : WithTop ℕ) < urnZeroTime y 1 := by
            rw [hcons, ← hn]
            change ((m + 1 : ℕ) : WithTop ℕ) < ((n + 1 : ℕ) : WithTop ℕ) ↔
              ((m : ℕ) : WithTop ℕ) < ((n : ℕ) : WithTop ℕ)
            simp only [Nat.cast_lt]
            omega
          by_cases hlt : (m : WithTop ℕ) < urnZeroTime y 1
          · have hlt' : ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 := hlt_iff.mpr hlt
            change (if ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 then _ else 0) =
              if (m : WithTop ℕ) < urnZeroTime y 1 then _ else 0
            rw [ite_eq_left_iff.mpr fun h => absurd hlt' h,
              ite_eq_left_iff.mpr fun h => absurd hlt h]
            simp [urnCons]
          · have hlt' : ¬ ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 :=
              mt hlt_iff.mp hlt
            change (if ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime (urnCons (u, d) y) 1 then _ else 0) =
              if (m : WithTop ℕ) < urnZeroTime y 1 then _ else 0
            rw [ite_eq_right_iff.mpr fun h => absurd h hlt',
              ite_eq_right_iff.mpr fun h => absurd h hlt]
        rw [hcongr]
        dsimp only [νMean]
        exact ihm (addColors j u) c.val
    simp_rw [hinner]
    have hprob : urnTrajectoryFrom ρ hρ ν (u, d) {x | ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1} =
        ∑' j : ℕ, ν j *
          ∑ c : Fin (addColors j u).colors,
            urnDraw ρ hρ (addColors j u) c *
              (if c.val = 0 then (0 : ℝ≥0∞)
              else urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)
                {y | (m : WithTop ℕ) < urnZeroTime y 1}) := by
      rw [← MeasureTheory.lintegral_indicator_one (measurableSet_lt_urnZeroTime_one (m + 1)),
        show (∫⁻ x, {x | ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1}.indicator 1 x
          ∂urnTrajectoryFrom ρ hρ ν (u, d)) =
          ∫⁻ x, {x | ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1}.indicator
            (fun _ => (1 : ℝ≥0∞)) x ∂urnTrajectoryFrom ρ hρ ν (u, d) from rfl,
        lintegral_urnTrajectoryFrom ρ hρ ν (u, d)
          (Measurable.indicator measurable_const (measurableSet_lt_urnZeroTime_one (m + 1))),
        tsum_urnStepPMF_mul]
      refine tsum_congr fun j => ?_
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν (addColors j u, c.val)
      have hae_fin := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν 1 (addColors j u) c.val
      by_cases hc0 : c.val = 0
      · have hc0' : (addColors j u, c.val) = (addColors j u, 0) := by simp [hc0]
        rw [hc0'] at hae0 ⊢
        simp only [hc0, ↓reduceIte]
        change ∫⁻ y, ((fun x => {x : ℕ → UrnState × ℕ |
            ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1}.indicator (fun _ => (1 : ℝ≥0∞)) x) ∘
            urnCons (u, d)) y ∂urnTrajectoryFrom ρ hρ ν (addColors j u, 0) = 0
        rw [MeasureTheory.lintegral_eq_zero_iff'
          ((Measurable.indicator measurable_const
            (measurableSet_lt_urnZeroTime_one (m + 1))).comp (measurable_urnCons (u, d))).aemeasurable]
        filter_upwards [hae0] with y hy
        have hy0 : (y 0).2 = 0 := congrArg Prod.snd hy
        have hzt := urnZeroTime_urnCons_one_of_zero (s₀ := (u, d)) hy0
        have hnot : urnCons (u, d) y ∉ {x : ℕ → UrnState × ℕ |
            ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1} := by
          simp only [Set.mem_ofPred_eq, hzt]
          change ¬ ((m + 1 : ℕ) : WithTop ℕ) < ((1 : ℕ) : WithTop ℕ)
          rw [Nat.cast_lt]
          omega
        exact Set.indicator_of_notMem hnot _
      · simp only [hc0, ↓reduceIte]
        rw [← MeasureTheory.lintegral_indicator_one (measurableSet_lt_urnZeroTime_one m)]
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [hae0, hae_fin] with y hy hfin
        have hy0 : (y 0).2 ≠ 0 := fun h => hc0 ((congrArg Prod.snd hy).symm.trans h)
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
        have hspec := (urnZeroTime_eq_coe_iff y).mp hn.symm
        have hcons : urnZeroTime (urnCons (u, d) y) 1 = ((n + 1 : ℕ) : WithTop ℕ) := by
          rw [urnZeroTime_eq_coe_iff]
          refine ⟨?_, fun k hk => ?_⟩
          · rw [urnZeroCount_urnCons]; simp [hy0, hspec.1]
          · rcases k with _ | k'
            · rw [urnZeroCount_zero]; omega
            · rw [urnZeroCount_urnCons]
              have hk' := hspec.2 k' (by omega)
              simp [hy0, hk']
        have hlt_iff : urnCons (u, d) y ∈
            {x : ℕ → UrnState × ℕ | ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1} ↔
            y ∈ {y : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime y 1} := by
          simp only [Set.mem_ofPred_eq, hcons, ← hn]
          change ((m + 1 : ℕ) : WithTop ℕ) < ((n + 1 : ℕ) : WithTop ℕ) ↔
            ((m : ℕ) : WithTop ℕ) < ((n : ℕ) : WithTop ℕ)
          simp only [Nat.cast_lt]
          omega
        by_cases hmem : urnCons (u, d) y ∈
            {x : ℕ → UrnState × ℕ | ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1}
        · have hmem' : y ∈ {y : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime y 1} :=
            hlt_iff.mp hmem
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
          rfl
        · have hmem' : y ∉ {y : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime y 1} :=
            mt hlt_iff.mpr hmem
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    rw [hprob, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [Finset.mul_sum]
    have hmul : ∀ c : Fin (addColors j u).colors,
        ν j * (urnDraw ρ hρ (addColors j u) c *
          (if c.val = 0 then (0 : ℝ≥0∞)
          else ENNReal.ofReal νMean *
            urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)
              {y | (m : WithTop ℕ) < urnZeroTime y 1})) =
        ENNReal.ofReal νMean * (ν j * (urnDraw ρ hρ (addColors j u) c *
          (if c.val = 0 then (0 : ℝ≥0∞)
          else urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)
            {y | (m : WithTop ℕ) < urnZeroTime y 1}))) := by
      intro c
      split_ifs <;> ring
    simp_rw [hmul, ← Finset.mul_sum]
    rfl

private lemma urnTrajectoryFrom_expected_deltaN_eq {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) :
    ∀ (r : ℕ), 1 ≤ r → ∀ (u : UrnState) (d : ℕ),
      ∫⁻ x, ((urnColorsAtZeroTime x r - urnColorsAtZeroTime x (r - 1) : ℕ) : ℝ≥0∞)
        ∂urnTrajectoryFrom ρ hρ ν (u, d) =
        ENNReal.ofReal (urnG ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) r u) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hdiff : 0 < ρ - νMean := sub_pos.mpr hρν
  intro r hr
  induction r with
  | zero => omega
  | succ r' ihr =>
    by_cases hr0 : r' = 0
    · subst hr0
      intro u d
      have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν (u, d)
      have hae_step := urnTrajectoryFrom_ae_step ρ hρ ν (u, d)
      have hae_fin := urnTrajectoryFrom_ae_zeroTime_one_ne_top hρ hν_summ hρν u d
      have hpath : ∫⁻ x, ((urnColorsAtZeroTime x 1 - urnColorsAtZeroTime x 0 : ℕ) : ℝ≥0∞)
          ∂urnTrajectoryFrom ρ hρ ν (u, d) =
          ∫⁻ x, (∑' m : ℕ, urnStepBirthCount x m) ∂urnTrajectoryFrom ρ hρ ν (u, d) := by
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [hae0, hae_step, hae_fin] with x hx0 hstep hfin
        obtain ⟨T₀, hT₀⟩ := WithTop.ne_top_iff_exists.mp hfin
        have hT₀_untop : (urnZeroTime x 1).untopD 0 = T₀ := by rw [← hT₀]; rfl
        have hmc : Monotone fun m => (x m).1.colors := monotone_nat_of_le_succ fun m => (hstep m).1
        have htsum_bc : (∑' m : ℕ, urnStepBirthCount x m) =
            ∑ m ∈ Finset.range T₀, (((x (m + 1)).1.colors - (x m).1.colors : ℕ) : ℝ≥0∞) := by
          rw [tsum_eq_sum (s := Finset.range T₀)]
          · refine Finset.sum_congr rfl fun m hm => ?_
            rw [Finset.mem_range] at hm
            have hlt : (m : WithTop ℕ) < urnZeroTime x 1 := by
              rw [← hT₀, ← WithTop.coe_natCast m, WithTop.coe_lt_coe]; exact hm
            simp [urnStepBirthCount, hlt]
          · intro m hm
            rw [Finset.mem_range] at hm
            have hnot : ¬ (m : WithTop ℕ) < urnZeroTime x 1 := by
              rw [← hT₀, ← WithTop.coe_natCast m, WithTop.coe_lt_coe]; exact hm
            exact ite_eq_right_iff.mpr fun h => absurd h hnot
        rw [htsum_bc]
        have htel : (∑ m ∈ Finset.range T₀, (((x (m + 1)).1.colors - (x m).1.colors : ℕ) : ℝ≥0∞)) =
            (((x T₀).1.colors - (x 0).1.colors : ℕ) : ℝ≥0∞) := by
          norm_cast
          clear hT₀ hT₀_untop hfin htsum_bc
          induction T₀ with
          | zero => simp
          | succ T ih =>
            rw [Finset.sum_range_succ, ih]
            have h1 : (x 0).1.colors ≤ (x T).1.colors := hmc (Nat.zero_le T)
            have h2 : (x T).1.colors ≤ (x (T + 1)).1.colors := (hstep T).1
            omega
        rw [htel]
        simp only [urnColorsAtZeroTime, hT₀_untop, urnZeroTime_zero,
          show (0 : WithTop ℕ).untopD 0 = 0 from rfl]
        have h1 : (x 0).1.colors ≤ (x T₀).1.colors := hmc (Nat.zero_le T₀)
        have h2 : 1 ≤ (x 0).1.colors := (x 0).1.one_le
        congr 1
        omega
      rw [hpath, MeasureTheory.lintegral_tsum fun m => (measurable_urnStepBirthCount m).aemeasurable]
      simp_rw [urnTrajectoryFrom_expected_stepBirthCount hρ hν_summ hρν]
      rw [ENNReal.tsum_mul_left]
      have htsum_m : (∑' m : ℕ, urnTrajectoryFrom ρ hρ ν (u, d)
          {x | (m : WithTop ℕ) < urnZeroTime x 1}) =
          ENNReal.ofReal ((ρ + (u.colors - 1 : ℕ)) / (ρ - νMean)) := by
        have hmeas_m : ∀ m : ℕ,
            urnTrajectoryFrom ρ hρ ν (u, d) {x | (m : WithTop ℕ) < urnZeroTime x 1} =
              ∫⁻ x, (if (m : WithTop ℕ) < urnZeroTime x 1 then (1 : ℝ≥0∞) else 0)
                ∂urnTrajectoryFrom ρ hρ ν (u, d) := by
          intro m
          rw [← MeasureTheory.lintegral_indicator_one (measurableSet_lt_urnZeroTime_one m)]
          refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          by_cases hlt : (m : WithTop ℕ) < urnZeroTime x 1
          · have hmem : x ∈ {x : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime x 1} := hlt
            rw [Set.indicator_of_mem hmem]
            dsimp only
            rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
            rfl
          · have hnotmem : x ∉ {x : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime x 1} := hlt
            rw [Set.indicator_of_notMem hnotmem]
            dsimp only
            rw [ite_eq_right_iff.mpr fun h => absurd h hlt]
        simp_rw [hmeas_m]
        rw [← MeasureTheory.lintegral_tsum fun m =>
          (Measurable.ite (measurableSet_lt_urnZeroTime_one m) measurable_const measurable_const).aemeasurable]
        have hcongr : ∫⁻ x, (∑' m : ℕ, if (m : WithTop ℕ) < urnZeroTime x 1 then (1 : ℝ≥0∞) else 0)
            ∂urnTrajectoryFrom ρ hρ ν (u, d) =
            ∫⁻ x, (((urnZeroTime x 1).untopD 0 : ℕ) : ℝ≥0∞) ∂urnTrajectoryFrom ρ hρ ν (u, d) := by
          refine MeasureTheory.lintegral_congr_ae ?_
          filter_upwards [hae_fin] with x hx
          exact (urnZeroTime_untopD_eq_tsum_lt x hx).symm
        rw [hcongr]
        exact urnTrajectoryFrom_expected_zeroTime_one_eq hρ hν_summ hρν u d
      rw [htsum_m, ← ENNReal.ofReal_mul hν0, urnG_one]
      congr 1
      ring
    · have hr' : 1 ≤ r' := Nat.pos_of_ne_zero hr0
      let C : ℝ := (ρ / (ρ - νMean)) ^ r' * νMean
      have hC0 : 0 ≤ C := by positivity
      let deltaAt : ℕ → (ℕ → UrnState × ℕ) → ℝ≥0∞ := fun m x =>
        if urnZeroTime x 1 = ((m + 1 : ℕ) : WithTop ℕ) then
          ((urnColorsAtZeroTime x (r' + 1) - urnColorsAtZeroTime x r' : ℕ) : ℝ≥0∞)
        else 0
      have hmeas_d : ∀ m : ℕ, Measurable (deltaAt m) := fun m =>
        Measurable.ite (measurableSet_urnZeroTime_eq 1 (m + 1))
          (measurable_from_top.comp
            ((measurable_urnColorsAtZeroTime (r' + 1)).sub (measurable_urnColorsAtZeroTime r')))
          measurable_const
      have hm_ind : ∀ (m : ℕ) (u : UrnState) (d : ℕ),
          ∫⁻ x, deltaAt m x ∂urnTrajectoryFrom ρ hρ ν (u, d) =
            ENNReal.ofReal C *
              urnTrajectoryFrom ρ hρ ν (u, d) {x | (m : WithTop ℕ) < urnZeroTime x 1} := by
        intro m
        induction m with
        | zero =>
          intro u d
          have hprob : urnTrajectoryFrom ρ hρ ν (u, d) {x | ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1} = 1 := by
            have hae : ∀ᵐ x ∂urnTrajectoryFrom ρ hρ ν (u, d), ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1 := by
              filter_upwards [urnTrajectoryFrom_ae_zeroTime_one_ne_top hρ hν_summ hρν u d] with x hx
              obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hx
              have hspec := (urnZeroTime_eq_coe_iff x).mp hn.symm
              rcases n with _ | n'
              · rw [urnZeroCount_zero] at hspec; omega
              · rw [← hn, ← WithTop.coe_natCast 0, WithTop.coe_lt_coe]; omega
            have hset : {x : ℕ → UrnState × ℕ | ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1} =
                {x | ¬ ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1}ᶜ := by
              ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not]
            have hnull : urnTrajectoryFrom ρ hρ ν (u, d)
                {x | ¬ ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1} = 0 :=
              MeasureTheory.ae_iff.mp hae
            have : MeasureTheory.IsProbabilityMeasure (urnTrajectoryFrom ρ hρ ν (u, d)) := by
              unfold urnTrajectoryFrom; infer_instance
            have hmeas0 : MeasurableSet {x : ℕ → UrnState × ℕ |
                ¬ ((0 : ℕ) : WithTop ℕ) < urnZeroTime x 1} :=
              (measurableSet_lt_urnZeroTime_one 0).compl
            rw [hset, MeasureTheory.measure_compl hmeas0 (MeasureTheory.measure_ne_top _ _), hnull, tsub_zero]
            exact MeasureTheory.measure_univ
          rw [hprob, mul_one, lintegral_urnTrajectoryFrom ρ hρ ν (u, d) (hmeas_d 0),
            tsum_urnStepPMF_mul]
          have hinner : ∀ (j : ℕ) (c : Fin (addColors j u).colors),
              ∫⁻ y, deltaAt 0 (urnCons (u, d) y)
                ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
                if c.val = 0 then ENNReal.ofReal (urnG ρ νMean r' (addColors j u)) else 0 := by
            intro j c
            have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν (addColors j u, c.val)
            have hae_fin_r' := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν r' (addColors j u) c.val
            have hae_fin_prev := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν (r' - 1) (addColors j u) c.val
            by_cases hc0 : c.val = 0
            · have hc0' : (addColors j u, c.val) = (addColors j u, 0) := by simp [hc0]
              rw [hc0'] at hae0 hae_fin_r' hae_fin_prev ⊢
              simp only [hc0, ↓reduceIte]
              have hcongr : ∫⁻ y, deltaAt 0 (urnCons (u, d) y)
                  ∂urnTrajectoryFrom ρ hρ ν (addColors j u, 0) =
                  ∫⁻ y, ((urnColorsAtZeroTime y r' - urnColorsAtZeroTime y (r' - 1) : ℕ) : ℝ≥0∞)
                    ∂urnTrajectoryFrom ρ hρ ν (addColors j u, 0) := by
                refine MeasureTheory.lintegral_congr_ae ?_
                filter_upwards [hae0, hae_fin_r', hae_fin_prev] with y hy hfin1 hfin0
                have hy0 : (y 0).2 = 0 := congrArg Prod.snd hy
                have hzt := urnZeroTime_urnCons_one_of_zero (s₀ := (u, d)) hy0
                have hc_curr : urnColorsAtZeroTime (urnCons (u, d) y) (r' + 1) =
                    urnColorsAtZeroTime y r' := by
                  have huntop := urnZeroTime_untopD_urnCons_of_zero (s₀ := (u, d)) hy0 hr' hfin1
                  simp [urnColorsAtZeroTime, huntop, urnCons]
                have hc_prev : urnColorsAtZeroTime (urnCons (u, d) y) r' =
                    urnColorsAtZeroTime y (r' - 1) := by
                  by_cases hr1 : r' = 1
                  · subst hr1
                    simp [urnColorsAtZeroTime, hzt, urnZeroTime_zero,
                      show (1 : WithTop ℕ).untopD 0 = 1 from by
                        rw [show (1 : WithTop ℕ) = WithTop.some 1 from rfl, WithTop.untopD_coe],
                      show (0 : WithTop ℕ).untopD 0 = 0 from by
                        rw [show (0 : WithTop ℕ) = WithTop.some 0 from rfl, WithTop.untopD_coe],
                      urnCons]
                  · obtain ⟨r'', hr''⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r' - 1 ≠ 0)
                    have hr'_eq : r' = (r'' + 1) + 1 := by omega
                    have hr''_ge : 1 ≤ r'' + 1 := by omega
                    have hfin_r'' : urnZeroTime y (r'' + 1) ≠ ⊤ := by
                      rwa [show r'' + 1 = r' - 1 from by omega]
                    rw [hr'_eq]
                    have huntop := urnZeroTime_untopD_urnCons_of_zero (s₀ := (u, d)) hy0
                      hr''_ge hfin_r''
                    simp [urnColorsAtZeroTime, huntop, urnCons,
                      show (r'' + 1) + 1 - 1 = r'' + 1 from by omega]
                simp [deltaAt, hzt, hc_curr, hc_prev]
              rw [hcongr]
              exact ihr hr' (addColors j u) 0
            · simp only [hc0, ↓reduceIte]
              change ∫⁻ y, (deltaAt 0 ∘ urnCons (u, d)) y
                ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) = 0
              rw [MeasureTheory.lintegral_eq_zero_iff'
                ((hmeas_d 0).comp (measurable_urnCons (u, d))).aemeasurable]
              filter_upwards [hae0] with y hy
              have hy0 : (y 0).2 ≠ 0 := fun h => hc0 ((congrArg Prod.snd hy).symm.trans h)
              have hne1 : urnZeroTime (urnCons (u, d) y) 1 ≠ ((0 + 1 : ℕ) : WithTop ℕ) := by
                intro heq
                have hspec := (urnZeroTime_eq_coe_iff (urnCons (u, d) y)).mp heq
                have hcnt := hspec.1
                rw [urnZeroCount_urnCons, ite_eq_right_iff.mpr fun h => absurd h hy0, zero_add,
                  urnZeroCount_zero] at hcnt
                omega
              change (if urnZeroTime (urnCons (u, d) y) 1 = ((0 + 1 : ℕ) : WithTop ℕ) then _ else 0) = 0
              exact ite_eq_right_iff.mpr fun h => absurd h hne1
          simp_rw [hinner]
          have hsum_j : ∀ j : ℕ,
              (∑ c : Fin (addColors j u).colors, urnDraw ρ hρ (addColors j u) c *
                (if c.val = 0 then ENNReal.ofReal (urnG ρ νMean r' (addColors j u)) else 0)) =
                ENNReal.ofReal C := by
            intro j
            let c₀ : Fin (addColors j u).colors := ⟨0, by have := (addColors j u).one_le; omega⟩
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)]
            have hrest : ∑ c ∈ Finset.univ.erase c₀,
                urnDraw ρ hρ (addColors j u) c *
                  (if c.val = 0 then ENNReal.ofReal (urnG ρ νMean r' (addColors j u)) else 0) = 0 := by
              refine Finset.sum_eq_zero fun c hc => ?_
              have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
              have hcv : c.val ≠ 0 := fun h => hne (Fin.ext h)
              simp [hcv]
            rw [hrest, add_zero]
            have hc₀_val : c₀.val = 0 := rfl
            simp only [hc₀_val, ↓reduceIte]
            dsimp only [c₀]
            rw [urnDraw_zero ρ hρ (addColors j u), urnTotal_eq_ofReal ρ hρ (addColors j u)]
            have hpos : 0 < ρ + ((addColors j u).colors - 1 : ℕ) := by positivity
            rw [← ENNReal.ofReal_div_of_pos hpos, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            unfold urnG C
            have hne : ρ + ((addColors j u).colors - 1 : ℕ) ≠ 0 := hpos.ne'
            obtain ⟨r'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r' ≠ 0)
            simp only [Nat.succ_sub_one, pow_succ]
            field_simp [hne, hdiff.ne']
          simp_rw [hsum_j, ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
        | succ m ihm =>
          intro u d
          rw [lintegral_urnTrajectoryFrom ρ hρ ν (u, d) (hmeas_d (m + 1)), tsum_urnStepPMF_mul]
          have hinner : ∀ (j : ℕ) (c : Fin (addColors j u).colors),
              ∫⁻ y, deltaAt (m + 1) (urnCons (u, d) y)
                ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
                if c.val = 0 then 0
                else ENNReal.ofReal C *
                  urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) {y | (m : WithTop ℕ) < urnZeroTime y 1} := by
            intro j c
            have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν (addColors j u, c.val)
            have hae_fin1 := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν 1 (addColors j u) c.val
            have hae_fin_r' := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν r' (addColors j u) c.val
            have hae_fin_r'1 := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν (r' + 1) (addColors j u) c.val
            by_cases hc0 : c.val = 0
            · have hc0' : (addColors j u, c.val) = (addColors j u, 0) := by simp [hc0]
              rw [hc0'] at hae0 ⊢
              simp only [hc0, ↓reduceIte]
              change ∫⁻ y, (deltaAt (m + 1) ∘ urnCons (u, d)) y
                ∂urnTrajectoryFrom ρ hρ ν (addColors j u, 0) = 0
              rw [MeasureTheory.lintegral_eq_zero_iff'
                ((hmeas_d (m + 1)).comp (measurable_urnCons (u, d))).aemeasurable]
              filter_upwards [hae0] with y hy
              have hy0 : (y 0).2 = 0 := congrArg Prod.snd hy
              have hzt := urnZeroTime_urnCons_one_of_zero (s₀ := (u, d)) hy0
              have hne : urnZeroTime (urnCons (u, d) y) 1 ≠ ((m + 1 + 1 : ℕ) : WithTop ℕ) := by
                rw [hzt]
                change ((1 : ℕ) : WithTop ℕ) ≠ ((m + 1 + 1 : ℕ) : WithTop ℕ)
                rw [ne_eq, Nat.cast_inj]
                omega
              change (if urnZeroTime (urnCons (u, d) y) 1 = ((m + 1 + 1 : ℕ) : WithTop ℕ) then _ else 0) = 0
              exact ite_eq_right_iff.mpr fun h => absurd h hne
            · simp only [hc0, ↓reduceIte]
              have hcongr : ∫⁻ y, deltaAt (m + 1) (urnCons (u, d) y)
                  ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) =
                  ∫⁻ y, deltaAt m y ∂urnTrajectoryFrom ρ hρ ν (addColors j u, c.val) := by
                refine MeasureTheory.lintegral_congr_ae ?_
                filter_upwards [hae0, hae_fin1, hae_fin_r', hae_fin_r'1] with y hy hfin1 hfinr hfinr1
                have hy0 : (y 0).2 ≠ 0 := fun h => hc0 ((congrArg Prod.snd hy).symm.trans h)
                have hzt_iff : urnZeroTime (urnCons (u, d) y) 1 = ((m + 1 + 1 : ℕ) : WithTop ℕ) ↔
                    urnZeroTime y 1 = ((m + 1 : ℕ) : WithTop ℕ) := by
                  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin1
                  have hspec := (urnZeroTime_eq_coe_iff y).mp hn.symm
                  have hcons : urnZeroTime (urnCons (u, d) y) 1 = ((n + 1 : ℕ) : WithTop ℕ) := by
                    rw [urnZeroTime_eq_coe_iff]
                    refine ⟨?_, fun k hk => ?_⟩
                    · rw [urnZeroCount_urnCons]; simp [hy0, hspec.1]
                    · rcases k with _ | k'
                      · rw [urnZeroCount_zero]; omega
                      · rw [urnZeroCount_urnCons]
                        have hk' := hspec.2 k' (by omega)
                        simp [hy0, hk']
                  rw [hcons, ← hn]
                  change ((n + 1 : ℕ) : WithTop ℕ) = ((m + 1 + 1 : ℕ) : WithTop ℕ) ↔
                    ((n : ℕ) : WithTop ℕ) = ((m + 1 : ℕ) : WithTop ℕ)
                  simp only [Nat.cast_inj]
                  omega
                have hc_prev : urnColorsAtZeroTime (urnCons (u, d) y) r' =
                    urnColorsAtZeroTime y r' := by
                  have huntop := urnZeroTime_untopD_urnCons_of_ne_zero (s₀ := (u, d)) hy0 hr' hfinr
                  simp [urnColorsAtZeroTime, huntop, urnCons]
                have hc_curr : urnColorsAtZeroTime (urnCons (u, d) y) (r' + 1) =
                    urnColorsAtZeroTime y (r' + 1) := by
                  have huntop := urnZeroTime_untopD_urnCons_of_ne_zero (s₀ := (u, d)) hy0
                    (by omega : 1 ≤ r' + 1) hfinr1
                  simp [urnColorsAtZeroTime, huntop, urnCons]
                by_cases heq : urnZeroTime y 1 = ((m + 1 : ℕ) : WithTop ℕ)
                · have heq' : urnZeroTime (urnCons (u, d) y) 1 = ((m + 1 + 1 : ℕ) : WithTop ℕ) :=
                    hzt_iff.mpr heq
                  simp [deltaAt, heq, heq', hc_curr, hc_prev]
                · have heq' : urnZeroTime (urnCons (u, d) y) 1 ≠ ((m + 1 + 1 : ℕ) : WithTop ℕ) :=
                    mt hzt_iff.mp heq
                  change (if urnZeroTime (urnCons (u, d) y) 1 = ((m + 1 + 1 : ℕ) : WithTop ℕ) then _ else 0) =
                    if urnZeroTime y 1 = ((m + 1 : ℕ) : WithTop ℕ) then _ else 0
                  rw [ite_eq_right_iff.mpr fun h => absurd h heq',
                    ite_eq_right_iff.mpr fun h => absurd h heq]
              rw [hcongr]
              exact ihm (addColors j u) c.val
          simp_rw [hinner]
          have hprob : urnTrajectoryFrom ρ hρ ν (u, d) {x | ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1} =
              ∑' j : ℕ, ν j *
                ∑ c : Fin (addColors j u).colors,
                  urnDraw ρ hρ (addColors j u) c *
                    (if c.val = 0 then (0 : ℝ≥0∞)
                    else urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)
                      {y | (m : WithTop ℕ) < urnZeroTime y 1}) := by
            rw [← MeasureTheory.lintegral_indicator_one (measurableSet_lt_urnZeroTime_one (m + 1)),
              show (∫⁻ x, {x | ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1}.indicator 1 x
                ∂urnTrajectoryFrom ρ hρ ν (u, d)) =
                ∫⁻ x, {x | ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1}.indicator
                  (fun _ => (1 : ℝ≥0∞)) x ∂urnTrajectoryFrom ρ hρ ν (u, d) from rfl,
              lintegral_urnTrajectoryFrom ρ hρ ν (u, d)
                (Measurable.indicator measurable_const (measurableSet_lt_urnZeroTime_one (m + 1))),
              tsum_urnStepPMF_mul]
            refine tsum_congr fun j => ?_
            congr 1
            refine Finset.sum_congr rfl fun c _ => ?_
            congr 1
            have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν (addColors j u, c.val)
            have hae_fin := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν 1 (addColors j u) c.val
            by_cases hc0 : c.val = 0
            · have hc0' : (addColors j u, c.val) = (addColors j u, 0) := by simp [hc0]
              rw [hc0'] at hae0 ⊢
              simp only [hc0, ↓reduceIte]
              change ∫⁻ y, ((fun x => {x : ℕ → UrnState × ℕ |
                  ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1}.indicator (fun _ => (1 : ℝ≥0∞)) x) ∘
                  urnCons (u, d)) y ∂urnTrajectoryFrom ρ hρ ν (addColors j u, 0) = 0
              rw [MeasureTheory.lintegral_eq_zero_iff'
                ((Measurable.indicator measurable_const
                  (measurableSet_lt_urnZeroTime_one (m + 1))).comp (measurable_urnCons (u, d))).aemeasurable]
              filter_upwards [hae0] with y hy
              have hy0 : (y 0).2 = 0 := congrArg Prod.snd hy
              have hzt := urnZeroTime_urnCons_one_of_zero (s₀ := (u, d)) hy0
              have hnot : urnCons (u, d) y ∉ {x : ℕ → UrnState × ℕ |
                  ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1} := by
                simp only [Set.mem_ofPred_eq, hzt]
                change ¬ ((m + 1 : ℕ) : WithTop ℕ) < ((1 : ℕ) : WithTop ℕ)
                rw [Nat.cast_lt]
                omega
              exact Set.indicator_of_notMem hnot _
            · simp only [hc0, ↓reduceIte]
              rw [← MeasureTheory.lintegral_indicator_one (measurableSet_lt_urnZeroTime_one m)]
              refine MeasureTheory.lintegral_congr_ae ?_
              filter_upwards [hae0, hae_fin] with y hy hfin
              have hy0 : (y 0).2 ≠ 0 := fun h => hc0 ((congrArg Prod.snd hy).symm.trans h)
              obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
              have hspec := (urnZeroTime_eq_coe_iff y).mp hn.symm
              have hcons : urnZeroTime (urnCons (u, d) y) 1 = ((n + 1 : ℕ) : WithTop ℕ) := by
                rw [urnZeroTime_eq_coe_iff]
                refine ⟨?_, fun k hk => ?_⟩
                · rw [urnZeroCount_urnCons]; simp [hy0, hspec.1]
                · rcases k with _ | k'
                  · rw [urnZeroCount_zero]; omega
                  · rw [urnZeroCount_urnCons]
                    have hk' := hspec.2 k' (by omega)
                    simp [hy0, hk']
              have hlt_iff : urnCons (u, d) y ∈
                  {x : ℕ → UrnState × ℕ | ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1} ↔
                  y ∈ {y : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime y 1} := by
                simp only [Set.mem_ofPred_eq, hcons, ← hn]
                change ((m + 1 : ℕ) : WithTop ℕ) < ((n + 1 : ℕ) : WithTop ℕ) ↔
                  ((m : ℕ) : WithTop ℕ) < ((n : ℕ) : WithTop ℕ)
                simp only [Nat.cast_lt]
                omega
              by_cases hmem : urnCons (u, d) y ∈
                  {x : ℕ → UrnState × ℕ | ((m + 1 : ℕ) : WithTop ℕ) < urnZeroTime x 1}
              · have hmem' : y ∈ {y : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime y 1} :=
                  hlt_iff.mp hmem
                rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
                rfl
              · have hmem' : y ∉ {y : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime y 1} :=
                  mt hlt_iff.mpr hmem
                rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
          rw [hprob, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun j => ?_
          rw [Finset.mul_sum]
          have hmul : ∀ c : Fin (addColors j u).colors,
              ν j * (urnDraw ρ hρ (addColors j u) c *
                (if c.val = 0 then (0 : ℝ≥0∞)
                else ENNReal.ofReal C *
                  urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)
                    {y | (m : WithTop ℕ) < urnZeroTime y 1})) =
              ENNReal.ofReal C * (ν j * (urnDraw ρ hρ (addColors j u) c *
                (if c.val = 0 then (0 : ℝ≥0∞)
                else urnTrajectoryFrom ρ hρ ν (addColors j u, c.val)
                  {y | (m : WithTop ℕ) < urnZeroTime y 1}))) := by
            intro c
            split_ifs <;> ring
          simp_rw [hmul, ← Finset.mul_sum]
      intro u d
      have hae_fin := urnTrajectoryFrom_ae_zeroTime_one_ne_top hρ hν_summ hρν u d
      have hpath : ∫⁻ x, ((urnColorsAtZeroTime x (r' + 1) - urnColorsAtZeroTime x r' : ℕ) : ℝ≥0∞)
          ∂urnTrajectoryFrom ρ hρ ν (u, d) =
          ∫⁻ x, (∑' m : ℕ, deltaAt m x) ∂urnTrajectoryFrom ρ hρ ν (u, d) := by
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [hae_fin] with x hx
        obtain ⟨T₀, hT₀⟩ := WithTop.ne_top_iff_exists.mp hx
        have hspec := (urnZeroTime_eq_coe_iff x).mp hT₀.symm
        have hT₀_pos : 1 ≤ T₀ := by
          rcases T₀ with _ | T'
          · rw [urnZeroCount_zero] at hspec; omega
          · omega
        obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T₀ ≠ 0)
        rw [tsum_eq_single m₀]
        · have heq : urnZeroTime x 1 = ((m₀ + 1 : ℕ) : WithTop ℕ) := by
            rw [← hT₀, hm₀]; rfl
          simp [deltaAt, heq]
        · intro m hm
          have hne : urnZeroTime x 1 ≠ ((m + 1 : ℕ) : WithTop ℕ) := by
            rw [← hT₀, hm₀]
            intro heq
            have : (m₀ + 1 : ℕ) = m + 1 := WithTop.coe_inj.mp heq
            omega
          exact ite_eq_right_iff.mpr fun h => absurd h hne
      simp only [Nat.add_sub_cancel]
      rw [hpath, MeasureTheory.lintegral_tsum fun m => (hmeas_d m).aemeasurable]
      simp_rw [hm_ind]
      rw [ENNReal.tsum_mul_left]
      have htsum_m : (∑' m : ℕ, urnTrajectoryFrom ρ hρ ν (u, d)
          {x | (m : WithTop ℕ) < urnZeroTime x 1}) =
          ENNReal.ofReal ((ρ + (u.colors - 1 : ℕ)) / (ρ - νMean)) := by
        have hmeas_m : ∀ m : ℕ,
            urnTrajectoryFrom ρ hρ ν (u, d) {x | (m : WithTop ℕ) < urnZeroTime x 1} =
              ∫⁻ x, (if (m : WithTop ℕ) < urnZeroTime x 1 then (1 : ℝ≥0∞) else 0)
                ∂urnTrajectoryFrom ρ hρ ν (u, d) := by
          intro m
          rw [← MeasureTheory.lintegral_indicator_one (measurableSet_lt_urnZeroTime_one m)]
          refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          by_cases hlt : (m : WithTop ℕ) < urnZeroTime x 1
          · have hmem : x ∈ {x : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime x 1} := hlt
            rw [Set.indicator_of_mem hmem]
            dsimp only
            rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
            rfl
          · have hnotmem : x ∉ {x : ℕ → UrnState × ℕ | (m : WithTop ℕ) < urnZeroTime x 1} := hlt
            rw [Set.indicator_of_notMem hnotmem]
            dsimp only
            rw [ite_eq_right_iff.mpr fun h => absurd h hlt]
        simp_rw [hmeas_m]
        rw [← MeasureTheory.lintegral_tsum fun m =>
          (Measurable.ite (measurableSet_lt_urnZeroTime_one m) measurable_const measurable_const).aemeasurable]
        have hcongr : ∫⁻ x, (∑' m : ℕ, if (m : WithTop ℕ) < urnZeroTime x 1 then (1 : ℝ≥0∞) else 0)
            ∂urnTrajectoryFrom ρ hρ ν (u, d) =
            ∫⁻ x, (((urnZeroTime x 1).untopD 0 : ℕ) : ℝ≥0∞) ∂urnTrajectoryFrom ρ hρ ν (u, d) := by
          refine MeasureTheory.lintegral_congr_ae ?_
          filter_upwards [hae_fin] with x hx
          exact (urnZeroTime_untopD_eq_tsum_lt x hx).symm
        rw [hcongr]
        exact urnTrajectoryFrom_expected_zeroTime_one_eq hρ hν_summ hρν u d
      rw [htsum_m, ← ENNReal.ofReal_mul hC0]
      congr 1
      unfold urnG C
      simp only [Nat.add_sub_cancel]
      ring

private lemma urnTrajectoryFrom_stageLocalTime_eq {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (u : UrnState) (d k : ℕ) :
    ∫⁻ x, urnStageLocalTime x r n k ∂urnTrajectoryFrom ρ hρ ν (u, d) =
      urnNBSeq ρ hρ (n - r + 1) k *
        ENNReal.ofReal (urnG ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) r u) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hle : ∀ k : ℕ,
      ∫⁻ x, urnStageLocalTime x r n k ∂urnTrajectoryFrom ρ hρ ν (u, d) ≤
        urnNBSeq ρ hρ (n - r + 1) k * ENNReal.ofReal (urnG ρ νMean r u) :=
    fun k => urnTrajectoryFrom_stageLocalTime_le hρ hν_summ hρν r hr n k hrn u d
  have htsum_eq :
      (∑' k : ℕ, ∫⁻ x, urnStageLocalTime x r n k ∂urnTrajectoryFrom ρ hρ ν (u, d)) =
        ∑' k : ℕ, urnNBSeq ρ hρ (n - r + 1) k * ENNReal.ofReal (urnG ρ νMean r u) := by
    rw [← MeasureTheory.lintegral_tsum fun k => (measurable_urnStageLocalTime r n k).aemeasurable]
    have hsum_x : ∀ x : ℕ → UrnState × ℕ,
        (∑' k : ℕ, urnStageLocalTime x r n k) =
          ((urnColorsAtZeroTime x r - urnColorsAtZeroTime x (r - 1) : ℕ) : ℝ≥0∞) := by
      intro x
      unfold urnStageLocalTime
      have hswap : ∀ (S : Finset ℕ) (f : ℕ → ℕ → ℝ≥0∞),
          (∑' k : ℕ, ∑ ℓ ∈ S, f ℓ k) = ∑ ℓ ∈ S, ∑' k : ℕ, f ℓ k := by
        intro S f
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, ih]
      rw [hswap]
      have hinner : ∀ ℓ : ℕ,
          (∑' k : ℕ, if urnDrawCountAtZeroTime x n ℓ = k then (1 : ℝ≥0∞) else 0) = 1 := by
        intro ℓ
        rw [tsum_eq_single (urnDrawCountAtZeroTime x n ℓ)]
        · simp
        · intro k hk
          exact ite_eq_right_iff.mpr fun h => absurd h.symm hk
      simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      congr 1
      omega
    simp_rw [hsum_x]
    rw [urnTrajectoryFrom_expected_deltaN_eq hρ hν_summ hρν r hr u d, ENNReal.tsum_mul_right]
    have hnb1 : ∑' k : ℕ, urnNBSeq ρ hρ (n - r + 1) k = 1 := by
      simpa [urnNBSeq] using urnYLaw_tsum ρ hρ (n - r) 0
    rw [hnb1, one_mul]
  have hfin_rhs :
      (∑' k : ℕ, urnNBSeq ρ hρ (n - r + 1) k * ENNReal.ofReal (urnG ρ νMean r u)) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_right]
    have hnb1 : ∑' k : ℕ, urnNBSeq ρ hρ (n - r + 1) k = 1 := by
      simpa [urnNBSeq] using urnYLaw_tsum ρ hρ (n - r) 0
    rw [hnb1, one_mul]
    exact ENNReal.ofReal_ne_top
  let a : ℕ → ℝ≥0∞ := fun k' =>
    ∫⁻ x, urnStageLocalTime x r n k' ∂urnTrajectoryFrom ρ hρ ν (u, d)
  let b : ℕ → ℝ≥0∞ := fun k' =>
    urnNBSeq ρ hρ (n - r + 1) k' * ENNReal.ofReal (urnG ρ νMean r u)
  refine le_antisymm (hle k) ?_
  by_contra hlt
  have hlt' : a k < b k := lt_of_not_ge hlt
  have hrest_le : (∑' m, if m = k then 0 else a m) ≤ ∑' m, if m = k then 0 else b m :=
    tsum_le_tsum fun m => by split_ifs <;> [exact le_rfl; exact hle m]
  have hrest_a_ne_top : (∑' m, if m = k then 0 else a m) ≠ ⊤ := by
    have hle1 : (∑' m, if m = k then 0 else a m) ≤ ∑' m, a m :=
      tsum_le_tsum fun m => by split_ifs <;> [exact bot_le; exact le_rfl]
    rw [htsum_eq] at hle1
    exact ne_top_of_le_ne_top hfin_rhs hle1
  have hsum_lt : a k + (∑' m, if m = k then 0 else a m) <
      b k + (∑' m, if m = k then 0 else b m) :=
    ENNReal.add_lt_add_of_lt_of_le hrest_a_ne_top hlt' hrest_le
  have ha_eq : a k + (∑' m, if m = k then 0 else a m) = ∑' m, a m := by
    convert (tsum_eq_add_tsum_ite (f := a) k).symm
  have hb_eq : b k + (∑' m, if m = k then 0 else b m) = ∑' m, b m := by
    convert (tsum_eq_add_tsum_ite (f := b) k).symm
  rw [ha_eq, hb_eq, htsum_eq] at hsum_lt
  exact lt_irrefl _ hsum_lt

private lemma finset_Icc_telescope_sum (f : ℕ → ℝ≥0∞) (N : ℕ → ℕ) (hN0 : N 0 = 0)
    (n : ℕ) (hN_mono : ∀ r < n, N r ≤ N (r + 1)) :
    (∑ r ∈ Finset.Icc 1 n, ∑ ℓ ∈ Finset.Icc (N (r - 1) + 1) (N r), f ℓ) =
      ∑ ℓ ∈ Finset.Icc 1 (N n), f ℓ := by
  induction n with
  | zero => simp [hN0]
  | succ n ih =>
    have hmono_n : ∀ r < n, N r ≤ N (r + 1) := fun r hr => hN_mono r (Nat.lt_succ_of_lt hr)
    have hle : N n ≤ N (n + 1) := hN_mono n (Nat.lt_succ_self n)
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih hmono_n, Nat.add_sub_cancel]
    have hunion : Finset.Icc 1 (N (n + 1)) =
        Finset.Icc 1 (N n) ∪ Finset.Icc (N n + 1) (N (n + 1)) := by
      ext ℓ
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (N n)) (Finset.Icc (N n + 1) (N (n + 1))) := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hunion, Finset.sum_union hdisj]

/-- **Lemma 3.3**: Expected local time at draw count `k` after `n` returns to color `0`. -/
theorem urn_expected_localTime_eq {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (n k : ℕ) :
    (∫⁻ x, (∑ ℓ ∈ Finset.Icc 1 (urnColorsAtZeroTime x n),
      if urnDrawCountAtZeroTime x n ℓ = k then (1 : ℝ≥0∞) else 0)
      ∂(urnTrajectory ρ hρ ν)).toReal =
    ∑ ℓ ∈ Finset.Icc 1 n, (urnYLaw ρ hρ n ℓ k).toReal *
      urnDeltaNMean ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) ℓ := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν (initialUrn, 0)
  have hae_step := urnTrajectoryFrom_ae_step ρ hρ ν (initialUrn, 0)
  have hae_fin := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν n initialUrn 0
  have hdecomp :
      ∫⁻ x, (∑ ℓ ∈ Finset.Icc 1 (urnColorsAtZeroTime x n),
        if urnDrawCountAtZeroTime x n ℓ = k then (1 : ℝ≥0∞) else 0)
        ∂(urnTrajectory ρ hρ ν) =
      ∫⁻ x, (∑ r ∈ Finset.Icc 1 n, urnStageLocalTime x r n k)
        ∂urnTrajectoryFrom ρ hρ ν (initialUrn, 0) := by
    unfold urnTrajectory
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hae0, hae_step, hae_fin] with x hx0 hstep hfin
    have hN0 : urnColorsAtZeroTime x 0 = 0 := by
      simp [urnColorsAtZeroTime, urnZeroTime_zero, hx0, initialUrn]
    have hN_mono : ∀ r < n, urnColorsAtZeroTime x r ≤ urnColorsAtZeroTime x (r + 1) := fun r hr =>
      urnColorsAtZeroTime_mono_of_ne_top (fun m => (hstep m).1) (Nat.le_succ r)
        (Nat.succ_le_of_lt hr) hfin
    symm
    exact finset_Icc_telescope_sum
      (fun ℓ => if urnDrawCountAtZeroTime x n ℓ = k then (1 : ℝ≥0∞) else 0)
      (urnColorsAtZeroTime x) hN0 n hN_mono
  rw [hdecomp, lintegral_finset_sum_eq (urnTrajectoryFrom ρ hρ ν (initialUrn, 0))
    (Finset.Icc 1 n) (fun r x => urnStageLocalTime x r n k)
    (fun r _ => measurable_urnStageLocalTime r n k)]
  have hterm : ∀ r ∈ Finset.Icc 1 n,
      ∫⁻ x, urnStageLocalTime x r n k ∂urnTrajectoryFrom ρ hρ ν (initialUrn, 0) =
        urnYLaw ρ hρ n r k * ENNReal.ofReal (urnDeltaNMean ρ νMean r) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [urnTrajectoryFrom_stageLocalTime_eq hρ hν_summ hρν hr.1 hr.2 initialUrn 0 k]
    have hnb : urnNBSeq ρ hρ (n - r + 1) k = urnYLaw ρ hρ n r k := by
      simp [urnNBSeq, urnYLaw]
    have hg : urnG ρ νMean r initialUrn = urnDeltaNMean ρ νMean r :=
      urnG_base_eq_urnDeltaNMean hρ hρν hr.1
    rw [hnb, hg]
  rw [Finset.sum_congr rfl hterm, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    have hnn : 0 ≤ urnDeltaNMean ρ νMean r := by
      rw [← urnG_base_eq_urnDeltaNMean hρ hρν hr.1]
      exact urnG_nonneg hρ hν0 hρν r ⟨1, le_rfl⟩
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn]
  · intro r _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top

/-- **Lemma 3.3 (`ℝ≥0∞` form)**: Exact `lintegral` of the local time at draw count `k`
after `n` returns to color `0`. -/
theorem urn_localTime_lintegral_eq {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ) (n k : ℕ) :
    ∫⁻ x, (∑ ℓ ∈ Finset.Icc 1 (urnColorsAtZeroTime x n),
      if urnDrawCountAtZeroTime x n ℓ = k then (1 : ℝ≥0∞) else 0)
      ∂(urnTrajectory ρ hρ ν) =
    ENNReal.ofReal (∑ ℓ ∈ Finset.Icc 1 n, (urnYLaw ρ hρ n ℓ k).toReal *
      urnDeltaNMean ρ (∑' j : ℕ, (j : ℝ) * (ν j).toReal) ℓ) := by
  let νMean : ℝ := ∑' j : ℕ, (j : ℝ) * (ν j).toReal
  have hν0 : 0 ≤ νMean := tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hle_top :
      ∫⁻ x, (∑ ℓ ∈ Finset.Icc 1 (urnColorsAtZeroTime x n),
        if urnDrawCountAtZeroTime x n ℓ = k then (1 : ℝ≥0∞) else 0)
        ∂(urnTrajectory ρ hρ ν) ≠ ⊤ := by
    have hae0 := urnTrajectoryFrom_ae_zero ρ hρ ν (initialUrn, 0)
    have hae_step := urnTrajectoryFrom_ae_step ρ hρ ν (initialUrn, 0)
    have hae_fin := urnTrajectoryFrom_ae_zeroTime_ne_top hρ hν_summ hρν n initialUrn 0
    have hdecomp :
        ∫⁻ x, (∑ ℓ ∈ Finset.Icc 1 (urnColorsAtZeroTime x n),
          if urnDrawCountAtZeroTime x n ℓ = k then (1 : ℝ≥0∞) else 0)
          ∂(urnTrajectory ρ hρ ν) =
        ∫⁻ x, (∑ r ∈ Finset.Icc 1 n, urnStageLocalTime x r n k)
          ∂urnTrajectoryFrom ρ hρ ν (initialUrn, 0) := by
      unfold urnTrajectory
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [hae0, hae_step, hae_fin] with x hx0 hstep hfin
      have hN0 : urnColorsAtZeroTime x 0 = 0 := by
        simp [urnColorsAtZeroTime, urnZeroTime_zero, hx0, initialUrn]
      have hN_mono : ∀ r < n, urnColorsAtZeroTime x r ≤ urnColorsAtZeroTime x (r + 1) := fun r hr =>
        urnColorsAtZeroTime_mono_of_ne_top (fun m => (hstep m).1) (Nat.le_succ r)
          (Nat.succ_le_of_lt hr) hfin
      symm
      exact finset_Icc_telescope_sum
        (fun ℓ => if urnDrawCountAtZeroTime x n ℓ = k then (1 : ℝ≥0∞) else 0)
        (urnColorsAtZeroTime x) hN0 n hN_mono
    rw [hdecomp, lintegral_finset_sum_eq (urnTrajectoryFrom ρ hρ ν (initialUrn, 0))
      (Finset.Icc 1 n) (fun r x => urnStageLocalTime x r n k)
      (fun r _ => measurable_urnStageLocalTime r n k)]
    refine ENNReal.sum_lt_top.mpr (fun r hr => ?_) |>.ne
    rw [Finset.mem_Icc] at hr
    rw [urnTrajectoryFrom_stageLocalTime_eq hρ hν_summ hρν hr.1 hr.2 initialUrn 0 k]
    exact ENNReal.mul_lt_top (by simp [urnNBSeq]) ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_toReal hle_top, urn_expected_localTime_eq hρ hν_summ hρν n k]

/-- **Proposition 3.4 (summability)**: For `0 < s < (ρ - νMean) / ρ`, the generating
function series of expected local times at draw count `k` is summable. -/
theorem urn_genFun_summable {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < (ρ - ∑' j : ℕ, (j : ℝ) * (ν j).toReal) / ρ) (k : ℕ) :
    Summable (fun n : ℕ => s ^ n *
      (∫⁻ x, (∑ ℓ ∈ Finset.Icc 1 (urnColorsAtZeroTime x n),
        if urnDrawCountAtZeroTime x n ℓ = k then (1 : ℝ≥0∞) else 0)
        ∂(urnTrajectory ρ hρ ν)).toReal) :=
  (urn_genFun_summable_and_eq_of_expected_localTime hρ hν_summ hρν hs0 hs1 k
    (fun n => urn_expected_localTime_eq hρ hν_summ hρν n k)).1

/-- **Proposition 3.4 (generating function)**: Closed form for `∑' n, s^n E[L_n(k)]`
for `0 < s < (ρ - νMean) / ρ`. -/
theorem urn_genFun_eq {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < (ρ - ∑' j : ℕ, (j : ℝ) * (ν j).toReal) / ρ) (k : ℕ) :
    ∑' n : ℕ, s ^ n *
      (∫⁻ x, (∑ ℓ ∈ Finset.Icc 1 (urnColorsAtZeroTime x n),
        if urnDrawCountAtZeroTime x n ℓ = k then (1 : ℝ≥0∞) else 0)
        ∂(urnTrajectory ρ hρ ν)).toReal =
      (∑' j : ℕ, (j : ℝ) * (ν j).toReal) * ρ ^ 2 * s /
        ((ρ - (∑' j : ℕ, (j : ℝ) * (ν j).toReal) - ρ * s) * (ρ + 1 - ρ * s)) *
        (1 / (ρ + 1 - ρ * s)) ^ k :=
  (urn_genFun_summable_and_eq_of_expected_localTime hρ hν_summ hρν hs0 hs1 k
    (fun n => urn_expected_localTime_eq hρ hν_summ hρν n k)).2

end EJP.P25_EJP1460
