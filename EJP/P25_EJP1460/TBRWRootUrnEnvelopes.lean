module

public import EJP.P25_EJP1460.TBRWTypeGrowth

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-! ### Single-urn Step 3B auxiliary lemmas -/

/-- Conditional-expectation identity one step ahead on `trajFrom`, with the integrand
allowed to depend on the whole finite prefix up to time `r` and on the state at time `r+1`. -/
theorem lintegral_trajFrom_next {S : Type*} [Countable S] [MeasurableSpace S]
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

@[expose] noncomputable def colorC (x : ℕ → UrnState × ℕ) (r : ℕ) : ℕ :=
  (x r).1.colors - 1

@[expose] noncomputable def colorA (t : ℝ) (x : ℕ → UrnState × ℕ) (r : ℕ) : ℝ :=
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


@[expose] noncomputable def prefixGoodColor {r : ℕ} (R : ℕ) (c₁ : ℝ)
    (p : Π _ : Finset.Iic r, UrnState × ℕ) : Prop :=
  ∀ (s : ℕ) (hs : s ≤ r), R ≤ s →
    c₁ * (s : ℝ) ≤ (((p ⟨s, Finset.mem_Iic.mpr hs⟩).1.colors - 1 : ℕ) : ℝ)

@[expose] noncomputable def goodColor (x : ℕ → UrnState × ℕ) (R : ℕ) (c₁ : ℝ) (r : ℕ) : Prop :=
  ∀ s : ℕ, R ≤ s → s ≤ r → c₁ * (s : ℝ) ≤ (colorC x s : ℝ)

lemma prefixGoodColor_restrictLe (x : ℕ → UrnState × ℕ) (R r : ℕ) (c₁ : ℝ) :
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


@[expose] noncomputable def goodSet (R : ℕ) (c₁ : ℝ) (r : ℕ) :
    Set (ℕ → UrnState × ℕ) :=
  {x | goodColor x R c₁ r}

@[expose] noncomputable def goodInd (R : ℕ) (c₁ : ℝ) (r : ℕ) :
    (ℕ → UrnState × ℕ) → ℝ≥0∞ :=
  (goodSet R c₁ r).indicator (fun _ => (1 : ℝ≥0∞))

lemma measurable_goodInd (R : ℕ) (c₁ : ℝ) (r : ℕ) :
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

lemma goodColor_mono {x : ℕ → UrnState × ℕ} {R : ℕ} {c₁ : ℝ} {r r' : ℕ}
    (hrr : r ≤ r') (h : goodColor x R c₁ r') : goodColor x R c₁ r := by
  intro s hRs hsr
  exact h s hRs (le_trans hsr hrr)

lemma goodInd_antitone (R : ℕ) (c₁ : ℝ) {r r' : ℕ} (hrr : r ≤ r')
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

lemma measurable_colorA_prod (t : ℝ) (r : ℕ) :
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


lemma goodInd_le_one (R : ℕ) (c₁ : ℝ) (r : ℕ) (x : ℕ → UrnState × ℕ) :
    goodInd R c₁ r x ≤ 1 := by
  by_cases h : goodColor x R c₁ r
  · rw [goodInd, Set.indicator_of_mem (show x ∈ goodSet R c₁ r from h)]
  · rw [goodInd, Set.indicator_of_notMem (show x ∉ goodSet R c₁ r from h)]
    exact bot_le

lemma lintegral_goodInd_le_one (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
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

lemma goodMass_succ_le {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) {m : ℝ}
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


lemma goodMass_le_colorMass (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (t : ℝ) (R : ℕ) (c₁ : ℝ) (r : ℕ) :
    ∫⁻ x, ENNReal.ofReal (colorA t x r) * goodInd R c₁ r x ∂(urnTrajectory ρ hρ ν)
      ≤ ∫⁻ x, ENNReal.ofReal (colorA t x r) ∂(urnTrajectory ρ hρ ν) := by
  refine lintegral_mono fun x => ?_
  have h := mul_le_mul_right (goodInd_le_one R c₁ r x)
    (ENNReal.ofReal (colorA t x r))
  simpa using h

lemma goodMass_base_le {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) {m : ℝ}
    (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    (hm_nonneg : 0 ≤ m) {t : ℝ} (ht : 1 ≤ t) (R : ℕ) (c₁ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (colorA t x R) * goodInd R c₁ R x ∂(urnTrajectory ρ hρ ν)
      ≤ ENNReal.ofReal
        ((R : ℝ) * m * (1 + (t - 1) / ρ) ^ R) :=
  (goodMass_le_colorMass ρ hρ ν t R c₁ R).trans
    (lintegral_colorA_le_pow hρ ν hmean hmean_top hm_nonneg ht R)

lemma goodMass_le_linear {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) {m : ℝ}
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


noncomputable def pmfTruncMean (ν : PMF ℕ) (B : ℕ) : ℝ :=
  ∑' j : ℕ, (ν j).toReal * truncInc B j

private lemma summable_pmfTruncMean (ν : PMF ℕ) (B : ℕ) :
    Summable fun j : ℕ => (ν j).toReal * truncInc B j := by
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg ENNReal.toReal_nonneg (truncInc_nonneg B j)) ?_
    ((summable_pmf_toReal ν).mul_right (B : ℝ))
  intro j
  exact mul_le_mul_of_nonneg_left (truncInc_le_B B j) ENNReal.toReal_nonneg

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

lemma colorC_lower_envelope_tail (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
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

lemma measurable_nonrootShift_map (c : ℕ) :
    Measurable fun V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ =>
      nonrootShift c V :=
  Measurable.of_eval fun w => measurable_pi_apply (⟨c :: w, by simp⟩ : {w : List ℕ // w ≠ []})

lemma shiftUrnArray_joinRoot (x : ℕ → UrnState × ℕ)
    (V : {w : List ℕ // w ≠ []} → ℕ → UrnState × ℕ) (c : ℕ) :
    shiftUrnArray [c] (joinRoot x V) = nonrootShift c V := by
  funext w n
  simp [shiftUrnArray, joinRoot, nonrootShift]

lemma nonrootShift_urnArray_law (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (c : ℕ) :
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

lemma nonrootShift_simBP_law (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (c k : ℕ) :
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

lemma urnSeenNonzero_succ_def (x : ℕ → UrnState × ℕ) (r : ℕ) :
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

lemma urnSeenNonzero_succ_card (x : ℕ → UrnState × ℕ) (r : ℕ) :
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


lemma measurable_urnSeenNonzero_card (r : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => (urnSeenNonzero x r).card := by
  have hcomp : (fun x : ℕ → UrnState × ℕ => (urnSeenNonzero x r).card) =
      (fun p : Π _ : Finset.Iic r, UrnState × ℕ => (prefixSeenNonzero r p).card) ∘
        (Preorder.frestrictLe r) := by
    funext x
    simp [prefixSeenNonzero_restrictLe]
  rw [hcomp]
  exact (Measurable.of_discrete (f := fun p : Π _ : Finset.Iic r, UrnState × ℕ =>
    (prefixSeenNonzero r p).card)).comp (Preorder.measurable_frestrictLe r)

lemma measurableSet_goodColor (R : ℕ) (c1 : ℝ) (r : ℕ) :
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

lemma urnSeenNonzero_lt_tail_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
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

private lemma measurable_colorC (r : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => colorC x r :=
  (Measurable.of_discrete (f := fun p : UrnState × ℕ => p.1.colors - 1)).comp
    (measurable_pi_apply r)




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


lemma colorC_exceed_checkpoint_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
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


lemma colorC_upper_tail_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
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


lemma exists_urnZeroCount_eq_of_le {x : ℕ → UrnState × ℕ} {k N : ℕ}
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

lemma urnZeroTime_rootStopIndex_tail_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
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


lemma offspringList_map_pow_eq_colorA (x : ℕ → UrnState × ℕ) (t : ℝ) (k : ℕ) :
    ((offspringList x k).map fun y => t ^ y).sum =
      colorA t x ((urnZeroTime x k).untopD 0) := by
  rw [offspringList_map_sum_pow]
  simp [urnWeightedA, urnDrawCountAtZeroTime, urnColorsAtZeroTime, colorA, colorC]

lemma colorA_mono_of_step {x : ℕ → UrnState × ℕ}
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


lemma measurableSet_urnZeroTime_le_coe (k T : ℕ) :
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

lemma measurableSet_urnZeroTime_urnStopIndex_le (M T : ℕ) :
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


lemma urnZeroTime_untopD_le_coe {x : ℕ → UrnState × ℕ} {r v : ℕ}
    (hfin : urnZeroTime x r ≠ ⊤)
    (hle : urnZeroTime x r ≤ (v : WithTop ℕ)) :
    (urnZeroTime x r).untopD 0 ≤ v := by
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hT' : urnZeroTime x r = (T : WithTop ℕ) := hT.symm
  rw [hT'] at hle ⊢
  exact WithTop.coe_le_coe.mp hle

lemma urnArrayMeasure_simBP_rootStopIndex_nonempty_le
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


lemma exists_pmfTruncMean_gt {ν : PMF ℕ} {m c : ℝ}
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

lemma summable_of_eventually_le_of_eventually_nonneg {f g : ℕ → ℝ}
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

lemma eventually_floor_add_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : ℕ) :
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

lemma summable_of_eventually_le {f g : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j)
    (hg : Summable g) (hev : ∀ᶠ j in atTop, f j ≤ g j) : Summable f := by
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  have hgshift : Summable fun k : ℕ => g (k + N) :=
    (summable_nat_add_iff N).mpr hg
  have hfshift : Summable fun k : ℕ => f (k + N) :=
    Summable.of_nonneg_of_le (fun k => hf (k + N))
      (fun k => hN (k + N) (Nat.le_add_left N k)) hgshift
  exact (summable_nat_add_iff N).mp hfshift


lemma two_mul_add_one_le_two_pow (k : ℕ) (hk : 3 ≤ k) :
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

lemma sq_le_two_pow (k : ℕ) (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hlin : 2 * k + 1 ≤ 2 ^ k := two_mul_add_one_le_two_pow k (by omega)
      have hstep : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := hstep
        _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih hlin
        _ = 2 ^ (k + 1) := by ring

lemma eventually_mul_nat_le_pow2_floor {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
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

lemma real_pow_eq_exp_log_mul {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x ^ n = Real.exp (Real.log x * (n : ℝ)) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hx]

@[expose] noncomputable def dyadicPow (a : ℝ) (j : ℕ) : ℕ :=
  2 ^ Nat.floor (a * (j : ℝ))

lemma dyadicPow_pos (a : ℝ) (j : ℕ) : 0 < dyadicPow a j :=
  pow_pos (by norm_num) _

lemma dyadicPow_cast (a : ℝ) (j : ℕ) :
    (dyadicPow a j : ℝ) = (2 : ℝ) ^ Nat.floor (a * (j : ℝ)) := by
  simp [dyadicPow]

lemma dyadicPow_ge_exp_pred {a : ℝ} (_ha : 0 ≤ a) (j : ℕ) :
    Real.exp (Real.log 2 * (a * (j : ℝ) - 1)) ≤ (dyadicPow a j : ℝ) := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfloor : a * (j : ℝ) - 1 < (Nat.floor (a * (j : ℝ)) : ℝ) :=
    Nat.sub_one_lt_floor _
  rw [dyadicPow_cast, real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfloor.le hlog)

lemma inv_dyadicPow_le_exp_log {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    ((dyadicPow a j : ℕ) : ℝ)⁻¹ ≤
      Real.exp (Real.log 2) * Real.exp (-(Real.log 2 * a) * (j : ℝ)) := by
  have hlow := dyadicPow_ge_exp_pred ha j
  have hinv := inv_anti₀ (Real.exp_pos (Real.log 2 * (a * (j : ℝ) - 1))) hlow
  rw [← Real.exp_neg] at hinv
  have harg : -(Real.log 2 * (a * (j : ℝ) - 1)) =
      Real.log 2 + (-(Real.log 2 * a) * (j : ℝ)) := by ring
  rw [harg, Real.exp_add] at hinv
  exact hinv

lemma summable_exp_neg_mul {c : ℝ} (hc : 0 < c) :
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

lemma summable_nat_mul_exp_neg {c : ℝ} (hc : 0 < c) :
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

lemma summable_inv_dyadicPow {a : ℝ} (ha : 0 < a) :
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

lemma summable_nat_mul_inv_dyadicPow {a : ℝ} (ha : 0 < a) :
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

lemma eventually_dyadicPow_ge_mul_dyadicPow {a b C : ℝ}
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

lemma summable_two_pow_dyadicPow_mul_rpow {a b r : ℝ}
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

lemma summable_exp_neg_const_mul_log_ratio_dyadic {c a b : ℝ}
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

lemma eventually_mul_dyadicPow_le_dyadicPow {a b c : ℝ}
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

lemma eventually_const_mul_dyadicPow_le_mul_of_gt {a b c C : ℝ}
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

lemma exists_critical_height_parameters {m ρ : ℝ}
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

theorem dyadic_rootLoopCount_tail_summable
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
theorem dyadic_simBP_rootStopIndex_nonempty_summable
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
theorem dyadic_height_tail_summable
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

lemma eventually_heightLogRatio_le_of_dyadic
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


end EJP.P25_EJP1460
