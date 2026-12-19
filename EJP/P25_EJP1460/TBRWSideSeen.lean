module

public import EJP.P25_EJP1460.TBRWSideProbability

public section

namespace EJP.P25_EJP1460

open EJP.Lib.Probability
open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-!
# Side-specific seen-colour lower bound

For a fixed root-child parity side `b`, this module proves that on the good colour
event the root urn sees at least a linear number of distinct colours of side `b`,
with a quantitative tail bound from a weighted supermartingale. Together with the
finite-total-draw bound this yields many active side children with bounded type.
-/

noncomputable def urnSeenSide (b : Bool) (x : ℕ → UrnState × ℕ) (t : ℕ) : Finset ℕ := by
  classical
  exact (urnSeenNonzero x t).filter fun i => sideColor b i

lemma mem_urnSeenSide {b : Bool} {x : ℕ → UrnState × ℕ} {t i : ℕ} :
    i ∈ urnSeenSide b x t ↔
      i ≠ 0 ∧ sideColor b i ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ t ∧ (x m).2 = i := by
  classical
  unfold urnSeenSide
  rw [Finset.mem_filter, mem_urnSeenNonzero]
  tauto

lemma urnSeenSide_mono (b : Bool) (x : ℕ → UrnState × ℕ) {t t' : ℕ} (ht : t ≤ t') :
    urnSeenSide b x t ⊆ urnSeenSide b x t' := by
  classical
  intro i hi
  rw [mem_urnSeenSide] at hi ⊢
  obtain ⟨hne, hcol, m, hm1, hmt, hdraw⟩ := hi
  exact ⟨hne, hcol, m, hm1, le_trans hmt ht, hdraw⟩

lemma urnSeenSide_succ_card (b : Bool) (x : ℕ → UrnState × ℕ) (r : ℕ) :
    (urnSeenSide b x (r + 1)).card =
      (urnSeenSide b x r).card +
        if (x (r + 1)).2 ≠ 0 ∧ sideColor b (x (r + 1)).2 ∧
          (x (r + 1)).2 ∉ urnSeenSide b x r then 1 else 0 := by
  classical
  unfold urnSeenSide
  rw [urnSeenNonzero_succ_def]
  by_cases hd0 : (x (r + 1)).2 = 0
  · have hnot : ¬ ((x (r + 1)).2 ≠ 0 ∧ sideColor b (x (r + 1)).2 ∧
        (x (r + 1)).2 ∉ (urnSeenNonzero x r).filter fun i => sideColor b i) := by
      rintro ⟨hne, _⟩; exact hne hd0
    rw [ite_eq_left hd0, ite_eq_right hnot, add_zero]
  · rw [ite_eq_right hd0]
    by_cases hcol : sideColor b (x (r + 1)).2
    · have hfilt : (insert (x (r + 1)).2 (urnSeenNonzero x r)).filter
          (fun i => sideColor b i) =
          insert (x (r + 1)).2 ((urnSeenNonzero x r).filter fun i => sideColor b i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | h, hc⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h, hc⟩
        · rintro (rfl | ⟨h, hc⟩)
          · exact ⟨Or.inl rfl, hcol⟩
          · exact ⟨Or.inr h, hc⟩
      rw [hfilt]
      by_cases hmem : (x (r + 1)).2 ∈ (urnSeenNonzero x r).filter fun i => sideColor b i
      · rw [Finset.insert_eq_of_mem hmem]
        have hnot : ¬ ((x (r + 1)).2 ≠ 0 ∧ sideColor b (x (r + 1)).2 ∧
            (x (r + 1)).2 ∉ (urnSeenNonzero x r).filter fun i => sideColor b i) :=
          fun h => h.2.2 hmem
        rw [ite_eq_right hnot, add_zero]
      · rw [Finset.card_insert_of_notMem hmem]
        have hyes : (x (r + 1)).2 ≠ 0 ∧ sideColor b (x (r + 1)).2 ∧
            (x (r + 1)).2 ∉ (urnSeenNonzero x r).filter fun i => sideColor b i :=
          ⟨hd0, hcol, hmem⟩
        rw [ite_eq_left hyes]
    · have hfilt : (insert (x (r + 1)).2 (urnSeenNonzero x r)).filter
          (fun i => sideColor b i) =
          (urnSeenNonzero x r).filter fun i => sideColor b i := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | h, hc⟩
          · exact absurd hc hcol
          · exact ⟨h, hc⟩
        · rintro ⟨h, hc⟩
          exact ⟨Or.inr h, hc⟩
      rw [hfilt]
      have hnot : ¬ ((x (r + 1)).2 ≠ 0 ∧ sideColor b (x (r + 1)).2 ∧
          (x (r + 1)).2 ∉ (urnSeenNonzero x r).filter fun i => sideColor b i) := by
        rintro ⟨_, hc, _⟩; exact hcol hc
      rw [ite_eq_right hnot, add_zero]

private noncomputable def prefixSeenSide (b : Bool) (r : ℕ)
    (p : Π _ : Finset.Iic r, UrnState × ℕ) : Finset ℕ := by
  classical
  exact ((Finset.Icc 1 r).image fun m =>
    if h : m ≤ r then (p ⟨m, Finset.mem_Iic.mpr h⟩).2 else 0).filter
    fun i => i ≠ 0 ∧ sideColor b i

private lemma prefixSeenSide_restrictLe (b : Bool) (x : ℕ → UrnState × ℕ) (r : ℕ) :
    prefixSeenSide b r (Preorder.frestrictLe r x) = urnSeenSide b x r := by
  classical
  ext i
  rw [mem_urnSeenSide]
  unfold prefixSeenSide
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, Preorder.frestrictLe_apply]
  constructor
  · rintro ⟨⟨m, ⟨hm1, hmr⟩, hmeq⟩, hne, hcol⟩
    have hle : m ≤ r := hmr
    simp only [hle, dite_true] at hmeq
    exact ⟨hne, hcol, m, hm1, hmr, hmeq⟩
  · rintro ⟨hne, hcol, m, hm1, hmr, hmeq⟩
    refine ⟨⟨m, ⟨hm1, hmr⟩, ?_⟩, hne, hcol⟩
    simp [hmr, hmeq]

lemma card_sideColor_Icc_ge (b : Bool) (C : ℕ) :
    C / 2 ≤ ((Finset.Icc 1 C).filter fun c => sideColor b c).card := by
  classical
  let f : ℕ → ℕ := fun k => if b then 2 * k + 1 else 2 * (k + 1)
  have hinj : Function.Injective f := by
    intro a a' h
    unfold f at h
    cases b <;> simp at h <;> omega
  have hmaps : ∀ k ∈ Finset.range (C / 2),
      f k ∈ (Finset.Icc 1 C).filter fun c => sideColor b c := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk' : k < C / 2 := hk
    have hk2 : 2 * k < C := by
      have hmod := Nat.div_add_mod C 2
      have hmodlt := Nat.mod_lt C (by norm_num : 0 < 2)
      omega
    have hk2' : 2 * k + 2 ≤ C := by
      have hmod := Nat.div_add_mod C 2
      have hmodlt := Nat.mod_lt C (by norm_num : 0 < 2)
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · unfold f
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega
    · unfold f
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega
    · unfold f
      cases b
      · simp [sideColor]
      · simp [sideColor]
  have hcard := Finset.card_le_card_of_injOn f hmaps
    (fun a _ a' _ h => hinj h)
  simpa using hcard

private lemma sum_urnDraw_side_new_ge (ρ : ℝ) (hρ : 0 < ρ) (u : UrnState) (j : ℕ)
    (b : Bool) (S : Finset ℕ) {M : ℕ}
    (h4M : 4 * M ≤ (addColors j u).colors - 1)
    (hzM : S.card < M)
    (hρC : ρ ≤ (((addColors j u).colors - 1 : ℕ) : ℝ)) :
    ENNReal.ofReal (1 / 8 : ℝ) ≤
      ∑ c : Fin (addColors j u).colors,
        urnDraw ρ hρ (addColors j u) c *
          (if c.val ≠ 0 ∧ sideColor b c.val ∧ c.val ∉ S then (1 : ℝ≥0∞) else 0) := by
  classical
  let N := (addColors j u).colors
  let Cj := N - 1
  let P : Fin N → Prop := fun c => c.val ≠ 0 ∧ sideColor b c.val ∧ c.val ∉ S
  have hN1 : 1 ≤ N := (addColors j u).one_le
  let newC : Finset (Fin N) := Finset.univ.filter P
  -- count lower bound for non-root colors of side `b`, avoiding `S`
  let T : Finset ℕ := (Finset.Icc 1 Cj).filter fun c => sideColor b c
  let A : Finset ℕ := T.filter fun c => c ∉ S
  have hTcard : Cj / 2 ≤ T.card := card_sideColor_Icc_ge b Cj
  have hdfilter := Finset.card_filter_add_card_filter_not (s := T) (p := fun c => c ∉ S)
  let B : Finset ℕ := T.filter fun c => ¬ (c ∉ S)
  have hAB : A.card + B.card = T.card := by
    simpa [A, B] using hdfilter
  have hBcard : B.card ≤ S.card := by
    refine Finset.card_le_card ?_
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxS : x ∈ S := by by_contra h; exact hx'.2 h
    exact hxS
  have hMpos : 0 < M := by
    by_contra h
    have hM0 : M = 0 := by omega
    rw [hM0] at hzM
    omega
  have hCj4 : 4 * M ≤ Cj := h4M
  -- map A into newC
  let g : ℕ → Fin N := fun c =>
    if h : c < N then ⟨c, h⟩ else ⟨0, by omega⟩
  have hA_sub : A ⊆ Finset.range N := by
    intro c hc
    have hcT := Finset.mem_filter.mp hc |>.1
    have hcI := Finset.mem_Icc.mp (Finset.mem_filter.mp hcT).1
    exact Finset.mem_range.mpr (by omega)
  have hg_maps : ∀ c ∈ A, g c ∈ newC := by
    intro c hc
    have hcT := Finset.mem_filter.mp hc |>.1
    have hcI := Finset.mem_Icc.mp (Finset.mem_filter.mp hcT).1
    have hcol := (Finset.mem_filter.mp hcT).2
    have hnotS := (Finset.mem_filter.mp hc).2
    have hcN : c < N := by omega
    have hgval : (g c).val = c := by
      simp [g, hcN]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact ⟨by omega, by simpa [hgval] using hcol, by simpa [hgval] using hnotS⟩
  have hg_inj : Set.InjOn g A := by
    intro c₁ hc₁ c₂ hc₂ heq
    have h1 := congrArg Fin.val heq
    have hc1mem := hA_sub hc₁
    have hc2mem := hA_sub hc₂
    have hc1N : c₁ < N := Finset.mem_range.mp hc1mem
    have hc2N : c₂ < N := Finset.mem_range.mp hc2mem
    have h1' : (g c₁).val = c₁ := by simp [g, hc1N]
    have h2' : (g c₂).val = c₂ := by simp [g, hc2N]
    omega
  have hle_new : A.card ≤ newC.card :=
    Finset.card_le_card_of_injOn g hg_maps hg_inj
  have hTbound : Cj ≤ 2 * T.card + 1 := by
    have hdiv := Nat.div_add_mod Cj 2
    have hmod := Nat.mod_lt Cj (by norm_num : 0 < 2)
    omega
  have hnew4 : Cj ≤ 4 * newC.card := by
    omega
  have hnew_pos : 0 < newC.card := by
    have : 0 < Cj / 4 := by omega
    omega
  have hnew_nonneg : 0 ≤ (newC.card : ℝ) := Nat.cast_nonneg _
  have hCjpos : 0 < Cj := by omega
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
  change ENNReal.ofReal (1 / 8 : ℝ) ≤
    ∑ c : Fin N, urnDraw ρ hρ (addColors j u) c *
      (if P c then (1 : ℝ≥0∞) else 0)
  rw [hsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnew_real : (Cj : ℝ) / 4 ≤ (newC.card : ℝ) := by
    have hcast : (Cj : ℝ) ≤ 4 * (newC.card : ℝ) := by exact_mod_cast hnew4
    linarith
  calc (1 / 8 : ℝ) = ((Cj : ℝ) / 4) / (2 * (Cj : ℝ)) := by
        field_simp [show (Cj : ℝ) ≠ 0 by positivity]
        norm_num
    _ ≤ (newC.card : ℝ) / (ρ + (Cj : ℝ)) := by
        refine div_le_div₀ (by positivity) hnew_real (by positivity) ?_
        linarith

private lemma urnStepPMF_side_new_prob_ge (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (u : UrnState) (b : Bool) (S : Finset ℕ) {M : ℕ} (hzM : S.card < M)
    (h4M : 4 * M ≤ u.colors - 1) (hρC : ρ ≤ ((u.colors - 1 : ℕ) : ℝ)) :
    ENNReal.ofReal (1 / 8 : ℝ) ≤
      ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
        (if s'.2 ≠ 0 ∧ sideColor b s'.2 ∧ s'.2 ∉ S then (1 : ℝ≥0∞) else 0) := by
  classical
  let F : UrnState × ℕ → ℝ≥0∞ := fun s' =>
    if s'.2 ≠ 0 ∧ sideColor b s'.2 ∧ s'.2 ∉ S then (1 : ℝ≥0∞) else 0
  have hstep := tsum_urnStepPMF_mul ρ hρ ν u F
  change ENNReal.ofReal (1 / 8 : ℝ) ≤
    ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' * F s'
  rw [hstep]
  have hinner : ∀ j : ℕ, ENNReal.ofReal (1 / 8 : ℝ) ≤
      ∑ c : Fin (addColors j u).colors,
        urnDraw ρ hρ (addColors j u) c * F (addColors j u, c.val) := by
    intro j
    have h4Mj : 4 * M ≤ (addColors j u).colors - 1 := by
      rw [addColors_colors]
      have hu1 := u.one_le
      omega
    have hρCj : ρ ≤ (((addColors j u).colors - 1 : ℕ) : ℝ) := by
      rw [addColors_colors]
      have hsub : u.colors + j - 1 = (u.colors - 1) + j := by
        have hu1 := u.one_le
        omega
      rw [hsub, Nat.cast_add]
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    exact sum_urnDraw_side_new_ge ρ hρ u j b S h4Mj hzM hρCj
  calc (∑' j : ℕ, ν j *
        ∑ c : Fin (addColors j u).colors,
          urnDraw ρ hρ (addColors j u) c * F (addColors j u, c.val))
      ≥ ∑' j : ℕ, ν j * ENNReal.ofReal (1 / 8 : ℝ) := by
        refine tsum_le_tsum fun j => ?_
        exact mul_le_mul_right (hinner j) (ν j)
    _ = ENNReal.ofReal (1 / 8 : ℝ) := by
        rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]

private lemma urnStepPMF_side_weighted_le (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (u : UrnState) (b : Bool) (S : Finset ℕ) {M : ℕ} (hzM : S.card < M)
    (h4M : 4 * M ≤ u.colors - 1) (hρC : ρ ≤ ((u.colors - 1 : ℕ) : ℝ)) :
    (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
        ENNReal.ofReal ((1 / 2 : ℝ) ^
          (S.card + if s'.2 ≠ 0 ∧ sideColor b s'.2 ∧ s'.2 ∉ S then 1 else 0)))
      ≤ ENNReal.ofReal ((15 / 16 : ℝ) * (1 / 2 : ℝ) ^ S.card) := by
  classical
  let half : ℝ≥0∞ := ENNReal.ofReal (1 / 2 : ℝ)
  have hhalf : half = ENNReal.ofReal (1 / 2 : ℝ) := rfl
  have hhalf_sum : half + half = 1 := by
    rw [hhalf, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  let newP : UrnState × ℕ → Prop := fun s' =>
    s'.2 ≠ 0 ∧ sideColor b s'.2 ∧ s'.2 ∉ S
  let B : UrnState × ℕ → ℝ≥0∞ := fun s' => if newP s' then 1 else 0
  let q : UrnState × ℕ → ℝ≥0∞ := fun s' => if newP s' then half else 1
  let P : ℝ≥0∞ := ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' * B s'
  let Q : ℝ≥0∞ := ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' * q s'
  have hPge : ENNReal.ofReal (1 / 8 : ℝ) ≤ P := by
    simpa [P, B, newP] using urnStepPMF_side_new_prob_ge ρ hρ ν u b S hzM h4M hρC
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
  have hhalfPge : ENNReal.ofReal (1 / 16 : ℝ) ≤ half * P := by
    calc ENNReal.ofReal (1 / 16 : ℝ)
        = half * ENNReal.ofReal (1 / 8 : ℝ) := by
            rw [hhalf, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            norm_num
      _ ≤ half * P := mul_le_mul_right hPge half
  have hQle : Q ≤ 1 - ENNReal.ofReal (1 / 16 : ℝ) := by
    refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
    calc Q + ENNReal.ofReal (1 / 16 : ℝ)
        ≤ Q + half * P := by
          have h := add_le_add_left hhalfPge Q
          simpa [add_comm] using h
      _ = 1 := hQeq
  have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 16 : ℝ) =
      ENNReal.ofReal (15 / 16 : ℝ) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub (1 : ℝ) (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    norm_num
  have hQle' : Q ≤ ENNReal.ofReal (15 / 16 : ℝ) := by rwa [hsub] at hQle
  let a : ℝ := (1 / 2 : ℝ) ^ S.card
  have ha0 : 0 ≤ a := pow_nonneg (by norm_num) _
  have hWeq : (∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν u s' *
        ENNReal.ofReal ((1 / 2 : ℝ) ^
          (S.card + if s'.2 ≠ 0 ∧ sideColor b s'.2 ∧ s'.2 ∉ S then 1 else 0)))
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
            (S.card + if s'.2 ≠ 0 ∧ sideColor b s'.2 ∧ s'.2 ∉ S then 1 else 0)))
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
      ≤ ENNReal.ofReal a * ENNReal.ofReal (15 / 16 : ℝ) :=
        mul_le_mul_right hQle' _
    _ = ENNReal.ofReal ((15 / 16 : ℝ) * (1 / 2 : ℝ) ^ S.card) := by
        rw [← ENNReal.ofReal_mul ha0]
        congr 1
        dsimp [a]
        ring

private noncomputable def prefixSideWeight (b : Bool) (R0 : ℕ) (c1 : ℝ) (M r : ℕ)
    (p : Π _ : Finset.Iic r, UrnState × ℕ) : ℝ≥0∞ := by
  classical
  exact if prefixGoodColor R0 c1 p ∧ (prefixSeenSide b r p).card < M then
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (prefixSeenSide b r p).card)
  else 0

private noncomputable def sideSeenWeight (b : Bool) (R0 : ℕ) (c1 : ℝ) (M r : ℕ)
    (x : ℕ → UrnState × ℕ) : ℝ≥0∞ :=
  prefixSideWeight b R0 c1 M r (Preorder.frestrictLe r x)

private noncomputable def prefixSideStepWeight (b : Bool) (R0 : ℕ) (c1 : ℝ) (M r : ℕ)
    (p : Π _ : Finset.Iic r, UrnState × ℕ) (s' : UrnState × ℕ) : ℝ≥0∞ := by
  classical
  exact if prefixGoodColor R0 c1 p ∧ (prefixSeenSide b r p).card < M then
    ENNReal.ofReal ((1 / 2 : ℝ) ^ ((prefixSeenSide b r p).card +
      if s'.2 ≠ 0 ∧ sideColor b s'.2 ∧ s'.2 ∉ prefixSeenSide b r p then 1 else 0))
  else 0

private lemma measurable_prefixSideWeight (b : Bool) (R0 : ℕ) (c1 : ℝ) (M r : ℕ) :
    Measurable fun p : Π _ : Finset.Iic r, UrnState × ℕ =>
      prefixSideWeight b R0 c1 M r p :=
  Measurable.of_discrete

private lemma measurable_sideSeenWeight (b : Bool) (R0 : ℕ) (c1 : ℝ) (M r : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => sideSeenWeight b R0 c1 M r x :=
  (measurable_prefixSideWeight b R0 c1 M r).comp (Preorder.measurable_frestrictLe r)

private noncomputable def sideSeenWeightDirect (b : Bool) (R0 : ℕ) (c1 : ℝ) (M r : ℕ)
    (x : ℕ → UrnState × ℕ) : ℝ≥0∞ := by
  classical
  exact if goodColor x R0 c1 r ∧ (urnSeenSide b x r).card < M then
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (urnSeenSide b x r).card)
  else 0

private lemma sideSeenWeight_eq_direct (b : Bool) (R0 : ℕ) (c1 : ℝ) (M r : ℕ)
    (x : ℕ → UrnState × ℕ) :
    sideSeenWeight b R0 c1 M r x = sideSeenWeightDirect b R0 c1 M r x := by
  classical
  unfold sideSeenWeight sideSeenWeightDirect prefixSideWeight
  rw [prefixSeenSide_restrictLe b, prefixGoodColor_restrictLe]

private lemma sideSeenWeight_succ_le_step (b : Bool) (R0 : ℕ) (c1 : ℝ) (M r : ℕ)
    (x : ℕ → UrnState × ℕ) :
    sideSeenWeight b R0 c1 M (r + 1) x ≤
      prefixSideStepWeight b R0 c1 M r (Preorder.frestrictLe r x) (x (r + 1)) := by
  classical
  rw [sideSeenWeight_eq_direct b]
  unfold sideSeenWeightDirect prefixSideStepWeight
  simp only [prefixSeenSide_restrictLe b x r, prefixGoodColor_restrictLe x R0 r c1]
  by_cases hnext : goodColor x R0 c1 (r + 1) ∧ (urnSeenSide b x (r + 1)).card < M
  · rw [ite_eq_left hnext]
    have hgoodr : goodColor x R0 c1 r := by
      intro s hRs hsr
      exact hnext.1 s hRs (le_trans hsr (Nat.le_succ r))
    have hcardle : (urnSeenSide b x r).card ≤ (urnSeenSide b x (r + 1)).card := by
      have hmono := urnSeenSide_mono b x (Nat.le_succ r)
      exact Finset.card_le_card hmono
    have hcondr : goodColor x R0 c1 r ∧ (urnSeenSide b x r).card < M :=
      ⟨hgoodr, lt_of_le_of_lt hcardle hnext.2⟩
    rw [ite_eq_left hcondr]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [urnSeenSide_succ_card b x r]
  · rw [ite_eq_right hnext]
    exact bot_le


private lemma lintegral_sideSeenWeight_succ_le (b : Bool) (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (R0 M r : ℕ) (c1 : ℝ) (hR0r : R0 ≤ r)
    (h2M : (4 * (M : ℝ)) ≤ c1 * (r : ℝ))
    (hρc : ρ ≤ c1 * (r : ℝ)) :
    ∫⁻ x, sideSeenWeight b R0 c1 M (r + 1) x ∂(urnTrajectory ρ hρ ν)
      ≤ ENNReal.ofReal (15 / 16 : ℝ) *
          ∫⁻ x, sideSeenWeight b R0 c1 M r x ∂(urnTrajectory ρ hρ ν) := by
  classical
  let step : UrnState × ℕ → PMF (UrnState × ℕ) :=
    fun p => urnStepPMF ρ hρ ν p.1
  let s₀ : UrnState × ℕ := (initialUrn, 0)
  let F : (Π _ : Finset.Iic r, UrnState × ℕ) → (UrnState × ℕ) → ℝ≥0∞ :=
    fun p s' => prefixSideStepWeight b R0 c1 M r p s'
  have hFmeas : Measurable fun q :
      (Π _ : Finset.Iic r, UrnState × ℕ) × (UrnState × ℕ) => F q.1 q.2 :=
    Measurable.of_discrete
  have hnext := lintegral_trajFrom_next step s₀ r hFmeas
  have htraj := urnTrajectory_eq_trajFrom' hρ ν
  rw [htraj]
  calc ∫⁻ x, sideSeenWeight b R0 c1 M (r + 1) x ∂(trajFrom step s₀)
      ≤ ∫⁻ x, F (Preorder.frestrictLe r x) (x (r + 1))
          ∂(trajFrom step s₀) :=
        lintegral_mono fun x => sideSeenWeight_succ_le_step b R0 c1 M r x
    _ = ∫⁻ x, (∑' s' : UrnState × ℕ, step (x r) s' *
          F (Preorder.frestrictLe r x) s') ∂(trajFrom step s₀) := by
        rw [hnext]
    _ ≤ ∫⁻ x, ENNReal.ofReal (15 / 16 : ℝ) * sideSeenWeight b R0 c1 M r x
          ∂(trajFrom step s₀) := by
        refine lintegral_mono fun x => ?_
        by_cases hcond : prefixGoodColor R0 c1 (Preorder.frestrictLe r x) ∧
            (prefixSeenSide b r (Preorder.frestrictLe r x)).card < M
        · let p := Preorder.frestrictLe r x
          let S := prefixSeenSide b r p
          let z := S.card
          have hstep_eq : step (x r) = urnStepPMF ρ hρ ν (x r).1 := rfl
          rw [hstep_eq]
          have hprelast : p ⟨r, Finset.mem_Iic.mpr le_rfl⟩ = x r := by
            simp [p, Preorder.frestrictLe_apply]
          have hgoodx : goodColor x R0 c1 r :=
            (prefixGoodColor_restrictLe x R0 r c1).mp hcond.1
          have hgoodC : c1 * (r : ℝ) ≤ (colorC x r : ℝ) :=
            hgoodx r hR0r le_rfl
          have h2Mreal : (4 * (M : ℝ)) ≤ (colorC x r : ℝ) :=
            le_trans h2M hgoodC
          have h2Mnat : 4 * M ≤ colorC x r := by exact_mod_cast h2Mreal
          have h2Mcolors : 4 * M ≤ (x r).1.colors - 1 := by
            simpa [colorC] using h2Mnat
          have hρC : ρ ≤ (((x r).1.colors - 1 : ℕ) : ℝ) := by
            have h := le_trans hρc hgoodC
            simpa [colorC] using h
          have hzM : S.card < M := hcond.2
          have hS : S = urnSeenSide b x r := prefixSeenSide_restrictLe b x r
          have hstepWeight := urnStepPMF_side_weighted_le ρ hρ ν (x r).1 b S hzM h2Mcolors hρC
          have hF_eq : ∀ s' : UrnState × ℕ,
              F (Preorder.frestrictLe r x) s' =
                ENNReal.ofReal ((1 / 2 : ℝ) ^
                  (S.card + if s'.2 ≠ 0 ∧ sideColor b s'.2 ∧ s'.2 ∉ S then 1 else 0)) := by
            intro s'
            unfold F prefixSideStepWeight
            rw [ite_eq_left hcond]
          have hsum_eq : (∑' s' : UrnState × ℕ, step (x r) s' *
                F (Preorder.frestrictLe r x) s') =
              ∑' s' : UrnState × ℕ, urnStepPMF ρ hρ ν (x r).1 s' *
                ENNReal.ofReal ((1 / 2 : ℝ) ^
                  (S.card + if s'.2 ≠ 0 ∧ sideColor b s'.2 ∧ s'.2 ∉ S then 1 else 0)) := by
            refine tsum_congr fun s' => ?_
            rw [hstep_eq, hF_eq s']
          rw [hsum_eq]
          refine hstepWeight.trans_eq ?_
          have hweight_eq : sideSeenWeight b R0 c1 M r x =
              ENNReal.ofReal ((1 / 2 : ℝ) ^ S.card) := by
            rw [sideSeenWeight_eq_direct b]
            unfold sideSeenWeightDirect
            have hgoodx : goodColor x R0 c1 r := by
              rw [← prefixGoodColor_restrictLe x R0 r c1]
              exact hcond.1
            have hcardeq : (urnSeenSide b x r).card = S.card := by rw [hS]
            have hcondx : goodColor x R0 c1 r ∧ (urnSeenSide b x r).card < M :=
              ⟨hgoodx, by rw [hcardeq]; exact hcond.2⟩
            rw [ite_eq_left hcondx, hcardeq]
          rw [hweight_eq]
          rw [show ENNReal.ofReal ((15 / 16 : ℝ) * (1 / 2 : ℝ) ^ S.card) =
              ENNReal.ofReal (15 / 16 : ℝ) *
                ENNReal.ofReal ((1 / 2 : ℝ) ^ S.card) from by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 15 / 16)]]
        · have hFzero : ∀ s' : UrnState × ℕ,
              F (Preorder.frestrictLe r x) s' = 0 := by
            intro s'
            have hnot : ¬ (prefixGoodColor R0 c1 (Preorder.frestrictLe r x) ∧
                (prefixSeenSide b r (Preorder.frestrictLe r x)).card < M) := hcond
            unfold F prefixSideStepWeight
            rw [ite_eq_right hnot]
          simp_rw [hFzero, mul_zero]
          rw [tsum_zero]
          exact bot_le
    _ = ENNReal.ofReal (15 / 16 : ℝ) *
          ∫⁻ x, sideSeenWeight b R0 c1 M r x ∂(trajFrom step s₀) := by
        rw [lintegral_const_mul _ (measurable_sideSeenWeight b R0 c1 M r)]


lemma measurable_urnSeenSide_card b (r : ℕ) :
    Measurable fun x : ℕ → UrnState × ℕ => (urnSeenSide b x r).card := by
  have hcomp : (fun x : ℕ → UrnState × ℕ => (urnSeenSide b x r).card) =
      (fun p : Π _ : Finset.Iic r, UrnState × ℕ => (prefixSeenSide b r p).card) ∘
        (Preorder.frestrictLe r) := by
    funext x
    simp [prefixSeenSide_restrictLe b]
  rw [hcomp]
  exact (Measurable.of_discrete (f := fun p : Π _ : Finset.Iic r, UrnState × ℕ =>
    (prefixSeenSide b r p).card)).comp (Preorder.measurable_frestrictLe r)

private lemma sideSeenWeight_le_one (b : Bool) (R0 : ℕ) (c1 : ℝ) (M r : ℕ)
    (x : ℕ → UrnState × ℕ) :
    sideSeenWeight b R0 c1 M r x ≤ 1 := by
  classical
  rw [sideSeenWeight_eq_direct b]
  unfold sideSeenWeightDirect
  by_cases h : goodColor x R0 c1 r ∧ (urnSeenSide b x r).card < M
  · rw [ite_eq_left h]
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  · rw [ite_eq_right h]
    exact bot_le

private lemma lintegral_sideSeenWeight_le_one (b : Bool) (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (R0 : ℕ) (c1 : ℝ) (M r : ℕ) :
    ∫⁻ x, sideSeenWeight b R0 c1 M r x ∂(urnTrajectory ρ hρ ν) ≤ 1 := by
  calc ∫⁻ x, sideSeenWeight b R0 c1 M r x ∂(urnTrajectory ρ hρ ν)
      ≤ ∫⁻ _x : ℕ → UrnState × ℕ, (1 : ℝ≥0∞) ∂(urnTrajectory ρ hρ ν) :=
        lintegral_mono fun x => sideSeenWeight_le_one b R0 c1 M r x
    _ = 1 := by rw [lintegral_one, measure_univ]

private lemma lintegral_sideSeenWeight_chain_le (b : Bool) (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (R0 M S n : ℕ) (c1 : ℝ)
    (hR0 : ∀ r, S ≤ r → r < S + n → R0 ≤ r)
    (h2M : ∀ r, S ≤ r → r < S + n → (4 * (M : ℝ)) ≤ c1 * (r : ℝ))
    (hρc : ∀ r, S ≤ r → r < S + n → ρ ≤ c1 * (r : ℝ)) :
    ∫⁻ x, sideSeenWeight b R0 c1 M (S + n) x ∂(urnTrajectory ρ hρ ν)
      ≤ (ENNReal.ofReal (15 / 16 : ℝ)) ^ n *
          ∫⁻ x, sideSeenWeight b R0 c1 M S x ∂(urnTrajectory ρ hρ ν) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hih := ih
        (fun r hr hrlt => hR0 r hr (by omega))
        (fun r hr hrlt => h2M r hr (by omega))
        (fun r hr hrlt => hρc r hr (by omega))
      have hlast := lintegral_sideSeenWeight_succ_le b ρ hρ ν R0 M (S + n) c1
        (hR0 (S + n) (by omega) (by omega))
        (h2M (S + n) (by omega) (by omega))
        (hρc (S + n) (by omega) (by omega))
      have hstep : (∫⁻ x, sideSeenWeight b R0 c1 M (S + (n + 1)) x
            ∂(urnTrajectory ρ hρ ν))
          ≤ ENNReal.ofReal (15 / 16 : ℝ) *
            ∫⁻ x, sideSeenWeight b R0 c1 M (S + n) x ∂(urnTrajectory ρ hρ ν) := by
        simpa [Nat.add_assoc] using hlast
      calc ∫⁻ x, sideSeenWeight b R0 c1 M (S + (n + 1)) x ∂(urnTrajectory ρ hρ ν)
          ≤ ENNReal.ofReal (15 / 16 : ℝ) *
              ∫⁻ x, sideSeenWeight b R0 c1 M (S + n) x ∂(urnTrajectory ρ hρ ν) := hstep
        _ ≤ ENNReal.ofReal (15 / 16 : ℝ) *
              ((ENNReal.ofReal (15 / 16 : ℝ)) ^ n *
                ∫⁻ x, sideSeenWeight b R0 c1 M S x ∂(urnTrajectory ρ hρ ν)) :=
              mul_le_mul_right hih _
        _ = (ENNReal.ofReal (15 / 16 : ℝ)) ^ (n + 1) *
                ∫⁻ x, sideSeenWeight b R0 c1 M S x ∂(urnTrajectory ρ hρ ν) := by
              rw [pow_succ]
              ring

lemma urnSeenSide_lt_tail_le (b : Bool) (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    (R0 M S R : ℕ) (c1 : ℝ) (hM : 0 < M) (hSR : S ≤ R)
    (hR0 : ∀ r, S ≤ r → r < R → R0 ≤ r)
    (h2M : ∀ r, S ≤ r → r < R → (4 * (M : ℝ)) ≤ c1 * (r : ℝ))
    (hρc : ∀ r, S ≤ r → r < R → ρ ≤ c1 * (r : ℝ)) :
    (urnTrajectory ρ hρ ν).real
        {x : ℕ → UrnState × ℕ |
          goodColor x R0 c1 R ∧ (urnSeenSide b x R).card < M}
      ≤ (2 : ℝ) ^ (M - 1) * (15 / 16 : ℝ) ^ (R - S) := by
  classical
  let μ := urnTrajectory ρ hρ ν
  let E : Set (ℕ → UrnState × ℕ) :=
    {x | goodColor x R0 c1 R ∧ (urnSeenSide b x R).card < M}
  have hEmeas : MeasurableSet E :=
    (measurableSet_goodColor R0 c1 R).inter
      ((measurable_urnSeenSide_card b R)
        (MeasurableSet.of_discrete (s := {n : ℕ | n < M})))
  let n := R - S
  have hSRn : S + n = R := Nat.add_sub_of_le hSR
  have hchain : ∫⁻ x, sideSeenWeight b R0 c1 M R x ∂μ
      ≤ (ENNReal.ofReal (15 / 16 : ℝ)) ^ n *
          ∫⁻ x, sideSeenWeight b R0 c1 M S x ∂μ := by
    have h := lintegral_sideSeenWeight_chain_le b ρ hρ ν R0 M S n c1
      (fun r hr hrlt => hR0 r hr (by rw [hSRn] at hrlt; exact hrlt))
      (fun r hr hrlt => h2M r hr (by rw [hSRn] at hrlt; exact hrlt))
      (fun r hr hrlt => hρc r hr (by rw [hSRn] at hrlt; exact hrlt))
    rwa [hSRn] at h
  have hInt : ∫⁻ x, sideSeenWeight b R0 c1 M R x ∂μ ≤
      (ENNReal.ofReal (15 / 16 : ℝ)) ^ n := by
    calc ∫⁻ x, sideSeenWeight b R0 c1 M R x ∂μ
        ≤ (ENNReal.ofReal (15 / 16 : ℝ)) ^ n *
            ∫⁻ x, sideSeenWeight b R0 c1 M S x ∂μ := hchain
      _ ≤ (ENNReal.ofReal (15 / 16 : ℝ)) ^ n * 1 :=
            mul_le_mul_right (lintegral_sideSeenWeight_le_one b ρ hρ ν R0 c1 M S) _
      _ = (ENNReal.ofReal (15 / 16 : ℝ)) ^ n := mul_one _
  let c : ℝ := (1 / 2 : ℝ) ^ (M - 1)
  have hc_nonneg : 0 ≤ c := pow_nonneg (by norm_num) _
  have hpoint : ∀ x : ℕ → UrnState × ℕ,
      E.indicator (fun _ => ENNReal.ofReal c) x ≤ sideSeenWeight b R0 c1 M R x := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      rw [sideSeenWeight_eq_direct b]
      unfold sideSeenWeightDirect
      have hcond : goodColor x R0 c1 R ∧ (urnSeenSide b x R).card < M := hx
      rw [ite_eq_left hcond]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard : (urnSeenSide b x R).card ≤ M - 1 := by omega
      exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) hcard
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hconst_le : ENNReal.ofReal c * μ E ≤
      ∫⁻ x, sideSeenWeight b R0 c1 M R x ∂μ := by
    calc ENNReal.ofReal c * μ E
        = ∫⁻ x, E.indicator (fun _ => ENNReal.ofReal c) x ∂μ := by
          rw [lintegral_indicator_const hEmeas (ENNReal.ofReal c), mul_comm]
      _ ≤ ∫⁻ x, sideSeenWeight b R0 c1 M R x ∂μ := lintegral_mono hpoint
  have hInt_le_c_ge : ENNReal.ofReal c * μ E ≤
      (ENNReal.ofReal (15 / 16 : ℝ)) ^ n :=
    hconst_le.trans hInt
  -- solve for μ E via toReal
  have hcpos : 0 < c := pow_pos (by norm_num) _
  have hfin : μ E ≠ ⊤ := measure_ne_top _ _
  have hpowfinite : (ENNReal.ofReal (15 / 16 : ℝ)) ^ n ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    exact pow_le_one₀ bot_le (ENNReal.ofReal_le_one.mpr (by norm_num))
  have hrealMul : c * (μ E).toReal ≤ (15 / 16 : ℝ) ^ n := by
    have hto := ENNReal.toReal_mono hpowfinite hInt_le_c_ge
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nonneg,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 15 / 16)] at hto
    exact hto
  have hbound : (μ E).toReal ≤ (15 / 16 : ℝ) ^ n / c := by
    rw [le_div_iff₀ hcpos]
    linarith
  have hdiv : (15 / 16 : ℝ) ^ n / c = (2 : ℝ) ^ (M - 1) * (15 / 16 : ℝ) ^ n := by
    dsimp [c]
    have hc2 : (1 / 2 : ℝ) ^ (M - 1) = ((2 : ℝ) ^ (M - 1))⁻¹ := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
    rw [hc2, div_inv_eq_mul, mul_comm]
  change (μ E).toReal ≤ (2 : ℝ) ^ (M - 1) * (15 / 16 : ℝ) ^ (R - S)
  calc (μ E).toReal ≤ (15 / 16 : ℝ) ^ n / c := hbound
    _ = (2 : ℝ) ^ (M - 1) * (15 / 16 : ℝ) ^ n := hdiv
    _ = (2 : ℝ) ^ (M - 1) * (15 / 16 : ℝ) ^ (R - S) := by rw [show n = R - S from rfl]


lemma le_urnZeroTime_untopD_of_urnGood {x : ℕ → UrnState × ℕ} (hx : UrnGood x) (m : ℕ) :
    m ≤ (urnZeroTime x m).untopD 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [urnZeroTime_zero]
  · have hfin : urnZeroTime x m ≠ ⊤ := hx.2.2 m hm
    obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hT' : urnZeroTime x m = (T : WithTop ℕ) := hT.symm
    have hcnt : urnZeroCount x T = m := ((urnZeroTime_eq_coe_iff x).mp hT').1
    have hle : m ≤ T := by
      rw [← hcnt]
      exact urnZeroCount_le_self x T
    have hun : (urnZeroTime x m).untopD 0 = T := by
      rw [hT']
      exact WithTop.untopD_coe 0 T
    rwa [hun]

lemma colorCount_pos_le_urnColorsAtZeroTime_of_urnGood {x : ℕ → UrnState × ℕ}
    (hx : UrnGood x) {m i : ℕ} (hpos : 0 < urnColorCount x m i) :
    i ≤ urnColorsAtZeroTime x m := by
  classical
  let T := (urnZeroTime x m).untopD 0
  have hmT : m ≤ T := le_urnZeroTime_untopD_of_urnGood hx m
  have hposT : 0 < urnColorCount x T i :=
    lt_of_lt_of_le hpos (urnColorCount_mono x i hmT)
  unfold urnColorCount at hposT
  rw [Finset.card_pos] at hposT
  obtain ⟨s, hs⟩ := hposT
  simp only [Finset.mem_filter, Finset.mem_Icc] at hs
  have hs1 : 1 ≤ s := hs.1.1
  have hsT : s ≤ T := hs.1.2
  have hdraw : (x s).2 = i := hs.2
  have hlt : (x s).2 < (x s).1.colors := by
    have h := (hx.2.1 (s - 1)).2
    have heq : s - 1 + 1 = s := by omega
    rwa [heq] at h
  have hmono : ∀ a b : ℕ, a ≤ b → (x a).1.colors ≤ (x b).1.colors := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hx.2.1 _).1
  have hcol := hmono s T hsT
  unfold urnColorsAtZeroTime
  change i ≤ (x T).1.colors - 1
  omega

lemma urnSeenSide_subset_rootSideColors {x : ℕ → UrnState × ℕ} (hx : UrnGood x)
    (b : Bool) (m : ℕ) :
    urnSeenSide b x m ⊆ rootSideColors x b m := by
  intro i hi
  rw [mem_urnSeenSide] at hi
  rcases hi with ⟨hne, hcol, t, ht1, htm, hdraw⟩
  have hpos : 0 < urnColorCount x m i := by
    unfold urnColorCount
    rw [Finset.card_pos]
    exact ⟨t, by simp [Finset.mem_filter, Finset.mem_Icc, ht1, htm, hdraw]⟩
  have hle := colorCount_pos_le_urnColorsAtZeroTime_of_urnGood hx hpos
  simp only [rootSideColors, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by omega, hle⟩, hcol⟩

/-- Children on side `b` with bounded positive multiplicity. -/
noncomputable def boundedSideChildren (x : ℕ → UrnState × ℕ) (b : Bool) (m Y0 : ℕ) :
    Finset ℕ := by
  classical
  exact (rootSideColors x b m).filter fun c =>
    1 ≤ urnColorCount x m c ∧ urnColorCount x m c ≤ Y0

/-- Deterministic pigeonhole: if side `b` has seen at least `c0 * m` distinct
colours, then at least `(c0 / 2) * m` side children have multiplicity in `[1, Y0]`
whenever `2 ≤ c0 * (Y0 + 1)`. -/
lemma card_boundedSideChildren_ge {x : ℕ → UrnState × ℕ} (hx : UrnGood x)
    (b : Bool) (m Y0 : ℕ) {c0 : ℝ} (_hc0 : 0 < c0) (_hc0_le : c0 ≤ 1)
    (hY0 : 2 ≤ c0 * ((Y0 : ℝ) + 1))
    (hseen : c0 * (m : ℝ) ≤ ((urnSeenSide b x m).card : ℝ)) :
    c0 / 2 * (m : ℝ) ≤ ((boundedSideChildren x b m Y0).card : ℝ) := by
  classical
  let R := rootSideColors x b m
  let Active := R.filter fun c => 1 ≤ urnColorCount x m c
  let Bound := boundedSideChildren x b m Y0
  let Large := Active.filter fun c => ¬ urnColorCount x m c ≤ Y0
  have hseen_sub : urnSeenSide b x m ⊆ Active := by
    intro i hi
    have hiR := urnSeenSide_subset_rootSideColors hx b m hi
    rw [mem_urnSeenSide] at hi
    rcases hi with ⟨hne, hcol, t, ht1, htm, hdraw⟩
    have hpos : 1 ≤ urnColorCount x m i := by
      unfold urnColorCount
      have hnon : (Finset.Icc 1 m).filter (fun s => (x s).2 = i) |>.Nonempty :=
        ⟨t, by simp [Finset.mem_filter, Finset.mem_Icc, ht1, htm, hdraw]⟩
      exact Finset.card_pos.mpr hnon
    exact Finset.mem_filter.mpr ⟨hiR, hpos⟩
  have hActive_card : c0 * (m : ℝ) ≤ (Active.card : ℝ) :=
    le_trans hseen (by exact_mod_cast Finset.card_le_card hseen_sub)
  have hsum_le : (∑ c ∈ Active, (urnColorCount x m c : ℝ)) ≤ (m : ℝ) := by
    have hnat : ∑ c ∈ Active, urnColorCount x m c ≤ m := by
      let D : Finset ℕ := (Finset.Icc 1 m).filter fun s => (x s).2 ∈ Active
      have hD : D.card = ∑ c ∈ Active, urnColorCount x m c := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := fun s : ℕ => (x s).2) (s := D) (t := Active)
          (fun s hs => (Finset.mem_filter.mp hs).2)
        rw [hfib]
        refine Finset.sum_congr rfl fun c hc => ?_
        unfold urnColorCount
        congr 1
        ext s
        simp only [D, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hsI, _⟩, hdraw⟩
          exact ⟨hsI, hdraw⟩
        · rintro ⟨hsI, hdraw⟩
          have hmem : (x s).2 ∈ Active := by rw [hdraw]; exact hc
          exact ⟨⟨hsI, hmem⟩, hdraw⟩
      rw [← hD]
      calc D.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = m := by rw [Nat.card_Icc]; simp
    exact_mod_cast hnat
  have hActive_sum_split :
      (∑ c ∈ Active, (urnColorCount x m c : ℝ)) =
        (∑ c ∈ Bound, (urnColorCount x m c : ℝ)) +
          (∑ c ∈ Large, (urnColorCount x m c : ℝ)) := by
    have hpartition : Active = Bound ∪ Large := by
      ext c
      simp only [Active, Bound, Large, boundedSideChildren, R, Finset.mem_filter,
        Finset.mem_union]
      constructor
      · rintro ⟨hR, hy⟩
        by_cases hle : urnColorCount x m c ≤ Y0
        · exact Or.inl ⟨hR, hy, hle⟩
        · exact Or.inr ⟨⟨hR, hy⟩, hle⟩
      · rintro (⟨hR, hy, _⟩ | ⟨⟨hR, hy⟩, _⟩)
        · exact ⟨hR, hy⟩
        · exact ⟨hR, hy⟩
    have hdisj : Disjoint Bound Large := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      have h1' := (Finset.mem_filter.mp h1).2.2
      have h2' := (Finset.mem_filter.mp h2).2
      exact h2' h1'
    rw [hpartition, Finset.sum_union hdisj]
  have hBound_sum_le : (∑ c ∈ Bound, (urnColorCount x m c : ℝ)) ≤ (m : ℝ) := by
    have hnn : 0 ≤ ∑ c ∈ Large, (urnColorCount x m c : ℝ) :=
      Finset.sum_nonneg fun c _ => Nat.cast_nonneg _
    linarith
  have hLarge_sum_ge :
      (Large.card : ℝ) * ((Y0 : ℝ) + 1) ≤
        ∑ c ∈ Large, (urnColorCount x m c : ℝ) := by
    have hterm : ∀ c ∈ Large, ((Y0 : ℝ) + 1) ≤ (urnColorCount x m c : ℝ) := by
      intro c hc
      have hnot := (Finset.mem_filter.mp hc).2
      have hgt : Y0 < urnColorCount x m c := Nat.lt_of_not_ge hnot
      have hnat : Y0 + 1 ≤ urnColorCount x m c := by omega
      exact_mod_cast hnat
    calc (Large.card : ℝ) * ((Y0 : ℝ) + 1)
        = ∑ _c ∈ Large, ((Y0 : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ Large, (urnColorCount x m c : ℝ) := Finset.sum_le_sum hterm
  have hpartition_card : Active.card = Bound.card + Large.card := by
    have hpartition : Active = Bound ∪ Large := by
      ext c
      simp only [Active, Bound, Large, boundedSideChildren, R, Finset.mem_filter,
        Finset.mem_union]
      constructor
      · rintro ⟨hR, hy⟩
        by_cases hle : urnColorCount x m c ≤ Y0
        · exact Or.inl ⟨hR, hy, hle⟩
        · exact Or.inr ⟨⟨hR, hy⟩, hle⟩
      · rintro (⟨hR, hy, _⟩ | ⟨⟨hR, hy⟩, _⟩)
        · exact ⟨hR, hy⟩
        · exact ⟨hR, hy⟩
    have hdisj : Disjoint Bound Large := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      have h1' := (Finset.mem_filter.mp h1).2.2
      have h2' := (Finset.mem_filter.mp h2).2
      exact h2' h1'
    rw [hpartition, Finset.card_union_of_disjoint hdisj]
  have hLarge_sum_le : (∑ c ∈ Large, (urnColorCount x m c : ℝ)) ≤ (m : ℝ) := by
    have hBound_nn : 0 ≤ ∑ c ∈ Bound, (urnColorCount x m c : ℝ) :=
      Finset.sum_nonneg fun c _ => Nat.cast_nonneg _
    linarith [hActive_sum_split, hsum_le, hBound_nn]
  have hLarge_le : ((Large.card : ℝ) * ((Y0 : ℝ) + 1)) ≤ (m : ℝ) :=
    le_trans hLarge_sum_ge hLarge_sum_le
  have hY0pos : 0 < (Y0 : ℝ) + 1 := by positivity
  have hLarge_card_le : (Large.card : ℝ) ≤ c0 / 2 * (m : ℝ) := by
    have h1 : (Large.card : ℝ) ≤ (m : ℝ) / ((Y0 : ℝ) + 1) := by
      rw [le_div_iff₀ hY0pos]
      linarith
    have h2 : (m : ℝ) / ((Y0 : ℝ) + 1) ≤ c0 / 2 * (m : ℝ) := by
      have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      have hRe : 1 / ((Y0 : ℝ) + 1) ≤ c0 / 2 := by
        rw [div_le_div_iff₀ hY0pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      calc (m : ℝ) / ((Y0 : ℝ) + 1) = (1 / ((Y0 : ℝ) + 1)) * (m : ℝ) := by ring
        _ ≤ (c0 / 2) * (m : ℝ) := mul_le_mul_of_nonneg_right hRe hm0
    exact le_trans h1 h2
  have hcard_real : (Active.card : ℝ) = (Bound.card : ℝ) + (Large.card : ℝ) := by
    exact_mod_cast hpartition_card
  nlinarith

/-- If `M ≤ #boundedSideChildren`, there is an injective enumeration of `M` bounded
active side children. -/
lemma exists_injective_boundedSideChildren {x : ℕ → UrnState × ℕ}
    (b : Bool) (m Y0 M : ℕ)
    (hM : M ≤ (boundedSideChildren x b m Y0).card) :
    ∃ c : Fin M → ℕ, Function.Injective c ∧ ∀ j : Fin M,
      c j ∈ rootSideColors x b m ∧
        1 ≤ urnColorCount x m (c j) ∧ urnColorCount x m (c j) ≤ Y0 := by
  classical
  obtain ⟨t, ht_sub, ht_card⟩ :=
    Finset.exists_subset_card_eq (s := boundedSideChildren x b m Y0) hM
  let e : t ≃ Fin M := (Finset.equivFin t).trans (finCongr ht_card)
  refine ⟨fun j => (e.symm j).1, ?_, ?_⟩
  · intro j j' h
    have h' : (e.symm j).1 = (e.symm j').1 := h
    have heq : e.symm j = e.symm j' := Subtype.ext h'
    exact e.symm.injective heq
  · intro j
    have hmem : (e.symm j).1 ∈ t := (e.symm j).2
    have hbound := ht_sub hmem
    simp only [boundedSideChildren, Finset.mem_filter] at hbound
    exact ⟨hbound.1, hbound.2.1, hbound.2.2⟩

end EJP.P25_EJP1460
