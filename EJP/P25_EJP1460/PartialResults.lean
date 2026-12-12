module

public import EJP.P25_EJP1460.Defs

/-!
# Biased Tree-Builder Random Walk (TBRW): Partial Results

Proves foundational unconditional lemmas for the $(\rho, \nu)$-biased TBRW defined in
`EJP.P25_EJP1460.Defs`:

1. **Height–depth sandwich and monotonicity (`Lemma 1`):**
   - `walkerDepth_le_treeHeight`: $\lvert S_n \rvert \le \lvert T_n \rvert$ everywhere.
   - `treeHeight_le_treeHeight_grow`, `treeHeight_grow_le`, `walkerDepth_grow`.
   - `stepPMF_ae_bounds`: one-step monotonicity and height–depth bound a.s.
   - `tbrwTrajectory_ae_treeHeight_mono`: $\lvert T_n \rvert$ is a.s. monotone non-decreasing.
   - `tbrwTrajectory_ae_treeHeight_le_max_init_sup`:
     $\lvert T_n \rvert \le \max(\lvert T_0 \rvert, 1 + \max_{k \le n} \lvert S_k \rvert)$ a.s.
2. **One-step upward-jump bound (`Lemma 2`):**
   - `movePMF_upward_eq`: exact probability $d / (d + \rho)$ of stepping to a child.
   - `movePMF_upward_le_one_sub`, `movePMF_upward_le_of_card_le`.
   - `stepPMF_upward_eq`, `walkerChildren_grow_card_ge`, `stepPMF_upward_ge`,
     `stepPMF_upward_toReal_ge`:
     $q := (1 - \nu(0)) / (1 + \rho) \le \mathbb{P}(\lvert S_{n+1} \rvert > \lvert S_n \rvert \mid \mathcal{F}_n)$.
3. **Reflected-random-walk coupling (planned, p. 23):**
   - Probability space: `coupledTrajectory ρ ν : Measure (ℕ → TBRWState × ℕ)` via
     `Kernel.trajMeasure` from `(initialState, 0)` with one-step kernel
     `coupledStepPMF ρ ν : TBRWState × ℕ → PMF (TBRWState × ℕ)`. Given `s' ~ stepPMF ρ ν s`,
     if `walkerDepth s < walkerDepth s'` (prob. $p_{\mathrm{up}}(s) \ge q$), $w$ steps to $w+1$ with
     prob. $q / p_{\mathrm{up}}(s)$ and $w - 1$ (in $\mathbb{N}$) otherwise; if not upward, $w$ steps
     to $w - 1$.
   - Target theorems:
     - `coupledTrajectory_map_fst`:
       `(coupledTrajectory ρ ν).map (fun x n => (x n).1) = tbrwTrajectory ρ ν`
     - `coupledTrajectory_map_snd`:
       `(coupledTrajectory ρ ν).map (fun x n => (x n).2) = reflectedTrajectory ((1 - (ν 0).toReal) / (1 + ρ))`
     - `coupledTrajectory_ae_le_walkerDepth`:
       `∀ᵐ x ∂(coupledTrajectory ρ ν), ∀ n : ℕ, (x n).2 ≤ walkerDepth (x n).1`
     - `tbrwTrajectory_ae_treeHeight_log_lb`:
       for `0 < ρ` and `ν 0 < 1`, `∃ c > 0, ∀ᵐ x ∂(tbrwTrajectory ρ ν), ∀ᶠ n in Filter.atTop, c * Real.log n ≤ treeHeight (x n)`.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

public section

namespace EJP.P25_EJP1460

/-! ### Part 1: Deterministic height–depth sandwich and monotonicity -/

theorem walkerDepth_le_treeHeight (s : TBRWState) : walkerDepth s ≤ treeHeight s :=
  Finset.le_sup (Finset.mem_univ s.2.2)

private lemma depthAux_grow_lt_aux (s : TBRWState) (k : ℕ) :
    ∀ m (i : Fin (s.1 + k + 1)), i.val = m → ∀ (hi : i.val < s.1 + 1),
      depthAux (grow s k).2.1 i = depthAux s.2.1 ⟨i.val, hi⟩ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i hm hi
    subst hm
    by_cases hi0 : i = 0
    · subst hi0
      have h0 : (⟨(0 : Fin (s.1 + k + 1)).val, hi⟩ : Fin (s.1 + 1)) = 0 := by ext; rfl
      rw [h0, depthAux_zero]
      exact depthAux_zero _
    · have hi0' : (⟨i.val, hi⟩ : Fin (s.1 + 1)) ≠ 0 := by
        intro h
        apply hi0
        exact Fin.ext (congrArg (Fin.val (n := s.1 + 1)) h)
      conv_lhs => erw [depthAux.eq_def]
      conv_rhs => erw [depthAux.eq_def]
      split_ifs
      all_goals try contradiction
      have hp_eq : (grow s k).2.1.parent i =
          (s.2.1.parent ⟨i.val, hi⟩).castLE (by dsimp [grow]; omega) := by
        dsimp [grow]
        split_ifs
        rfl
      have hp_lt : ((grow s k).2.1.parent i).val < i.val :=
        (grow s k).2.1.parent_lt i (Fin.pos_iff_ne_zero.mpr hi0)
      have hp_lt' : ((grow s k).2.1.parent i).val < s.1 + 1 := by
        rw [hp_eq, Fin.val_castLE]
        exact (s.2.1.parent ⟨i.val, hi⟩).isLt
      have hrec := ih _ hp_lt ((grow s k).2.1.parent i) rfl hp_lt'
      have hfin : (⟨((grow s k).2.1.parent i).val, hp_lt'⟩ : Fin (s.1 + 1)) =
          s.2.1.parent ⟨i.val, hi⟩ := by
        ext; dsimp only; rw [hp_eq, Fin.val_castLE]
      erw [hrec, hfin]

theorem depthAux_grow_lt (s : TBRWState) (k : ℕ)
    (i : Fin (s.1 + k + 1)) (hi : i.val < s.1 + 1) :
    depthAux (grow s k).2.1 i = depthAux s.2.1 ⟨i.val, hi⟩ :=
  depthAux_grow_lt_aux s k i.val i rfl hi

theorem depthAux_grow_ge (s : TBRWState) (k : ℕ)
    (i : Fin (s.1 + k + 1)) (hi : ¬ i.val < s.1 + 1) :
    depthAux (grow s k).2.1 i = walkerDepth s + 1 := by
  have hi0 : i ≠ 0 := by
    intro h
    apply hi
    simp [h]
  conv_lhs => erw [depthAux.eq_def]
  split_ifs with h0
  · exact absurd h0 hi0
  · have hp_eq : (grow s k).2.1.parent i = s.2.2.castLE (Nat.succ_le_succ (Nat.le_add_right s.1 k)) := by
      dsimp [grow]
      split_ifs
      rfl
    have hlt : (s.2.2.castLE (Nat.succ_le_succ (Nat.le_add_right s.1 k)) : Fin (s.1 + k + 1)).val < s.1 + 1 := by
      rw [Fin.val_castLE]
      exact s.2.2.isLt
    have hrec := depthAux_grow_lt s k (s.2.2.castLE (Nat.succ_le_succ (Nat.le_add_right s.1 k))) hlt
    have hfin : (⟨(s.2.2.castLE (Nat.succ_le_succ (Nat.le_add_right s.1 k)) : Fin (s.1 + k + 1)).val, hlt⟩ : Fin (s.1 + 1)) = s.2.2 := by
      ext; simp
    erw [hp_eq, hrec, hfin]
    rfl

theorem walkerDepth_grow (s : TBRWState) (k : ℕ) :
    walkerDepth (grow s k) = walkerDepth s := by
  have hlt : (s.2.2.castLE (Nat.succ_le_succ (Nat.le_add_right s.1 k)) : Fin (s.1 + k + 1)).val < s.1 + 1 := by
    rw [Fin.val_castLE]
    exact s.2.2.isLt
  have hrec := depthAux_grow_lt s k (s.2.2.castLE (Nat.succ_le_succ (Nat.le_add_right s.1 k))) hlt
  have hfin : (⟨(s.2.2.castLE (Nat.succ_le_succ (Nat.le_add_right s.1 k)) : Fin (s.1 + k + 1)).val, hlt⟩ : Fin (s.1 + 1)) = s.2.2 := by
    ext; simp
  change depthAux (grow s k).2.1 (s.2.2.castLE (Nat.succ_le_succ (Nat.le_add_right s.1 k))) = walkerDepth s
  erw [hrec, hfin]
  rfl

theorem treeHeight_le_treeHeight_grow (s : TBRWState) (k : ℕ) :
    treeHeight s ≤ treeHeight (grow s k) := by
  refine Finset.sup_le fun i _ => ?_
  let i' : Fin (s.1 + k + 1) := i.castLE (by omega)
  have hi' : i'.val < s.1 + 1 := by rw [Fin.val_castLE]; exact i.isLt
  have h := depthAux_grow_lt s k i' hi'
  have heq : (⟨i'.val, hi'⟩ : Fin (s.1 + 1)) = i := by ext; simp [i']
  rw [heq] at h
  rw [← h]
  exact Finset.le_sup (Finset.mem_univ i')

theorem treeHeight_grow_le (s : TBRWState) (k : ℕ) :
    treeHeight (grow s k) ≤ max (treeHeight s) (walkerDepth s + 1) := by
  refine Finset.sup_le fun i _ => ?_
  by_cases hi : i.val < s.1 + 1
  · rw [depthAux_grow_lt s k i hi]
    exact le_max_of_le_left (Finset.le_sup (Finset.mem_univ (⟨i.val, hi⟩ : Fin (s.1 + 1))))
  · rw [depthAux_grow_ge s k i hi]
    exact le_max_right _ _

theorem depthAux_parent_le {n : ℕ} [NeZero n] (T : RootedTree n) (i : Fin n) :
    depthAux T (T.parent i) ≤ depthAux T i := by
  by_cases hi : i = 0
  · subst hi; rw [T.parent_zero]
  · conv_rhs => rw [depthAux.eq_def]
    split_ifs
    exact Nat.le_succ _

private lemma movePMF_support_subset {ρ : ℝ} {s s' : TBRWState}
    (hs' : s' ∈ (movePMF ρ s).support) :
    ∃ (hv : Fin (s.1 + 1)),
      s' = ⟨s.1, s.2.1, hv⟩ ∧
      (hv = s.2.2 ∨ hv = s.2.1.parent s.2.2 ∨ hv ∈ walkerChildren s) := by
  unfold movePMF at hs'
  split_ifs at hs' with hρ
  · dsimp only at hs'
    erw [PMF.support_map] at hs'
    rcases hs' with ⟨u, hu, rfl⟩
    refine ⟨u, rfl, ?_⟩
    rw [PMF.mem_support_iff, PMF.ofFinset_apply] at hu
    by_cases hw : u ∈ insert (s.2.1.parent s.2.2) (walkerChildren s)
    · simp only [Finset.mem_insert] at hw
      rcases hw with hp | hc
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr hc)
    · simp only [Finset.mem_insert, not_or] at hw
      simp [hw.1, hw.2] at hu
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hs'
    exact ⟨s.2.2, hs', Or.inl rfl⟩

theorem stepPMF_ae_bounds (ρ : ℝ) (ν : PMF ℕ) (s : TBRWState) :
    ∀ᵐ s' ∂(stepKernel ρ ν s),
      treeHeight s ≤ treeHeight s' ∧
      treeHeight s' ≤ max (treeHeight s) (walkerDepth s + 1) ∧
      walkerDepth s' ≤ walkerDepth s + 1 := by
  change (stepPMF ρ ν s).toMeasure
    {s' | treeHeight s ≤ treeHeight s' ∧
          treeHeight s' ≤ max (treeHeight s) (walkerDepth s + 1) ∧
          walkerDepth s' ≤ walkerDepth s + 1}ᶜ = 0
  rw [PMF.toMeasure_apply_eq_zero_iff, Set.disjoint_left]
  swap
  · exact MeasurableSet.of_discrete
  intro s' hsup hs'
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hs'
  change s' ∈ (stepPMF ρ ν s).support at hsup
  rw [PMF.mem_support_iff] at hsup
  apply hsup
  unfold stepPMF
  rw [PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun k => ?_
  by_cases hmv : (movePMF ρ (grow s k)) s' = 0
  · simp [hmv]
  · exfalso
    have hsupk : s' ∈ (movePMF ρ (grow s k)).support := by
      rw [PMF.mem_support_iff]; exact hmv
    obtain ⟨hv, hs'_eq, hmem⟩ := movePMF_support_subset hsupk
    subst hs'_eq
    have hH : treeHeight (⟨(grow s k).1, (grow s k).2.1, hv⟩ : TBRWState) =
        treeHeight (grow s k) := by
      unfold treeHeight
      rfl
    have hD : walkerDepth (⟨(grow s k).1, (grow s k).2.1, hv⟩ : TBRWState) ≤
        walkerDepth (grow s k) + 1 := by
      change depthAux (grow s k).2.1 hv ≤ depthAux (grow s k).2.1 (grow s k).2.2 + 1
      rcases hmem with h0 | hp | hc
      · rw [h0]; exact Nat.le_succ _
      · rw [hp]; exact le_trans (depthAux_parent_le _ _) (Nat.le_succ _)
      · simp only [walkerChildren, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [depthAux.eq_def]
        simp only [hc.1, ↓reduceDIte, hc.2]
        exact le_rfl
    have hlo : treeHeight s ≤ treeHeight (⟨(grow s k).1, (grow s k).2.1, hv⟩ : TBRWState) :=
      hH ▸ treeHeight_le_treeHeight_grow s k
    have hhi : treeHeight (⟨(grow s k).1, (grow s k).2.1, hv⟩ : TBRWState) ≤
        max (treeHeight s) (walkerDepth s + 1) :=
      hH ▸ treeHeight_grow_le s k
    have hdw : walkerDepth (⟨(grow s k).1, (grow s k).2.1, hv⟩ : TBRWState) ≤
        walkerDepth s + 1 :=
      walkerDepth_grow s k ▸ hD
    exact absurd ⟨hlo, hhi, hdw⟩ hs'

theorem tbrwTrajectory_ae_step_bounds (ρ : ℝ) (ν : PMF ℕ) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν), ∀ n : ℕ,
      treeHeight (x n) ≤ treeHeight (x (n + 1)) ∧
      treeHeight (x (n + 1)) ≤ max (treeHeight (x n)) (walkerDepth (x n) + 1) ∧
      walkerDepth (x (n + 1)) ≤ walkerDepth (x n) + 1 := by
  rw [ae_all_iff]
  intro n
  let P : TBRWState × TBRWState → Prop := fun p =>
    treeHeight p.1 ≤ treeHeight p.2 ∧
    treeHeight p.2 ≤ max (treeHeight p.1) (walkerDepth p.1 + 1) ∧
    walkerDepth p.2 ≤ walkerDepth p.1 + 1
  have hstep : ∀ s : TBRWState, ∀ᵐ s' ∂(stepKernel ρ ν s), P (s, s') :=
    stepPMF_ae_bounds ρ ν
  have hmeas : MeasurableSet
      {p : (Π _ : Finset.Iic n, TBRWState) × TBRWState |
        P (p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩, p.2)} := by
    have hf : Measurable (fun p : (Π _ : Finset.Iic n, TBRWState) × TBRWState =>
        (p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩, p.2)) :=
      ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
    exact hf (MeasurableSet.of_discrete (s := {q : TBRWState × TBRWState | P q}))
  have hcomp : ∀ᵐ p ∂((tbrwTrajectory ρ ν).map (Preorder.frestrictLe n) ⊗ₘ stepFamily ρ ν n),
      P (p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩, p.2) := by
    refine Measure.ae_compProd_of_ae_ae hmeas (ae_of_all _ fun f => ?_)
    simpa [stepFamily] using hstep (f ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
  have hmap : (tbrwTrajectory ρ ν).map (Preorder.frestrictLe n) ⊗ₘ stepFamily ρ ν n =
      (tbrwTrajectory ρ ν).map (fun x => (Preorder.frestrictLe n x, x (n + 1))) := by
    unfold tbrwTrajectory
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  rw [hmap] at hcomp
  exact ae_of_ae_map
    ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))).aemeasurable hcomp

theorem tbrwTrajectory_ae_treeHeight_mono (ρ : ℝ) (ν : PMF ℕ) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν), Monotone fun n => treeHeight (x n) := by
  filter_upwards [tbrwTrajectory_ae_step_bounds ρ ν] with x hx
  exact monotone_nat_of_le_succ fun n => (hx n).1

theorem tbrwTrajectory_ae_treeHeight_le_max_init_sup (ρ : ℝ) (ν : PMF ℕ) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν), ∀ n : ℕ,
      treeHeight (x n) ≤
        max (treeHeight (x 0)) (1 + (Finset.range (n + 1)).sup (fun k => walkerDepth (x k))) := by
  filter_upwards [tbrwTrajectory_ae_step_bounds ρ ν] with x hxs
  intro n
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    have hhi := (hxs n).2.1
    refine le_trans hhi (max_le (le_trans ih (max_le (le_max_left _ _) ?_)) ?_)
    · refine le_max_of_le_right (Nat.add_le_add_left ?_ 1)
      exact Finset.sup_mono (Finset.range_mono (Nat.le_succ (n + 1)))
    · have hmem : n ∈ Finset.range (n + 1 + 1) := Finset.mem_range.mpr (by omega)
      have hsup : walkerDepth (x n) ≤ (Finset.range (n + 1 + 1)).sup (fun k => walkerDepth (x k)) :=
        Finset.le_sup (f := fun k => walkerDepth (x k)) hmem
      have hsucc : walkerDepth (x n) + 1 ≤
          1 + (Finset.range (n + 1 + 1)).sup (fun k => walkerDepth (x k)) := by omega
      exact le_max_of_le_right hsucc

/-! ### Part 2: One-step upward-jump bound -/

private lemma parent_not_mem_walkerChildren' (s : TBRWState) :
    s.2.1.parent s.2.2 ∉ walkerChildren s := by
  intro h
  simp only [walkerChildren, Finset.mem_filter, Finset.mem_univ, true_and] at h
  rcases h with ⟨h0, hp⟩
  by_cases hv : s.2.2 = 0
  · rw [hv, s.2.1.parent_zero] at h0
    exact h0 rfl
  · have hlt₁ := s.2.1.parent_lt s.2.2 (Fin.pos_iff_ne_zero.mpr hv)
    have hlt₂ := s.2.1.parent_lt (s.2.1.parent s.2.2) (Fin.pos_iff_ne_zero.mpr h0)
    rw [hp] at hlt₂
    exact Nat.lt_asymm hlt₁ hlt₂

private lemma depthAux_child_eq {n : ℕ} [NeZero n] (T : RootedTree n) {v u : Fin n}
    (hu0 : u ≠ 0) (hpu : T.parent u = v) :
    depthAux T u = depthAux T v + 1 := by
  rw [depthAux.eq_def]
  simp only [hu0, ↓reduceDIte, hpu]

theorem movePMF_upward_eq {ρ : ℝ} (hρ : 0 < ρ) (s : TBRWState) :
    (movePMF ρ s).toMeasure {s' | walkerDepth s < walkerDepth s'} =
      ENNReal.ofReal ((walkerChildren s).card / ((walkerChildren s).card + ρ)) := by
  classical
  unfold movePMF
  simp only [hρ, ↓reduceDIte]
  erw [← PMF.toMeasure_map _ _ (measurable_of_countable _)]
  erw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete, PMF.toMeasure_apply_eq_tsum, tsum_fintype, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter
      (fun u : Fin (s.1 + 1) =>
        u ∈ (fun u => (⟨s.1, s.2.1, u⟩ : TBRWState)) ⁻¹' {s' | walkerDepth s < walkerDepth s'}) =
      Finset.univ.filter (fun u : Fin (s.1 + 1) =>
        walkerDepth s < depthAux s.2.1 u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage, Set.mem_ofPred_eq]
    rfl
  erw [hfilt]
  have hsub : walkerChildren s ⊆
      Finset.univ.filter (fun u : Fin (s.1 + 1) => walkerDepth s < depthAux s.2.1 u) := by
    intro u hu
    simp only [walkerChildren, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    change depthAux s.2.1 s.2.2 < depthAux s.2.1 u
    rw [depthAux_child_eq s.2.1 hu.1 hu.2]
    exact Nat.lt_succ_self _
  rw [← Finset.sum_sdiff hsub]
  rw [Finset.sum_eq_zero (fun u hu => by
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hne : u ≠ s.2.1.parent s.2.2 := by
      intro hp
      have hle : depthAux s.2.1 u ≤ depthAux s.2.1 s.2.2 := by
        rw [hp]; exact depthAux_parent_le _ _
      exact Nat.lt_irrefl _ (lt_of_lt_of_le hu.1 hle)
    rw [PMF.ofFinset_apply]
    simp [hne, hu.2]), zero_add]
  trans ∑ _u ∈ walkerChildren s, ENNReal.ofReal (1 / ((walkerChildren s).card + ρ))
  · refine Finset.sum_congr rfl fun u hu => ?_
    have hne : u ≠ s.2.1.parent s.2.2 := fun h => parent_not_mem_walkerChildren' s (h ▸ hu)
    rw [PMF.ofFinset_apply]
    simp [hne, hu]
  · erw [Finset.sum_const, nsmul_eq_mul,
      show ((walkerChildren s).card : ℝ≥0∞) = ENNReal.ofReal ((walkerChildren s).card : ℝ) by
        simp [ENNReal.ofReal_natCast],
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]

theorem movePMF_upward_le_one_sub {ρ : ℝ} (hρ : 0 < ρ) (s : TBRWState) :
    ((movePMF ρ s).toMeasure {s' | walkerDepth s < walkerDepth s'}).toReal ≤
      1 - ρ / ((walkerChildren s).card + ρ) := by
  rw [movePMF_upward_eq hρ s, ENNReal.toReal_ofReal (by positivity)]
  have hpos : (0 : ℝ) < (walkerChildren s).card + ρ := by positivity
  have heq : ((walkerChildren s).card : ℝ) / ((walkerChildren s).card + ρ) =
      1 - ρ / ((walkerChildren s).card + ρ) := by
    field_simp [hpos.ne']
    ring
  exact le_of_eq heq

theorem movePMF_upward_le_of_card_le {ρ : ℝ} (hρ : 0 < ρ) (s : TBRWState)
    {M : ℝ} (hM : ((walkerChildren s).card : ℝ) ≤ M) :
    ((movePMF ρ s).toMeasure {s' | walkerDepth s < walkerDepth s'}).toReal ≤
      1 - ρ / (M + ρ) := by
  refine (movePMF_upward_le_one_sub hρ s).trans ?_
  have hd : (0 : ℝ) < (walkerChildren s).card + ρ := by positivity
  have hMpos : (0 : ℝ) < M + ρ := by linarith
  have hdiv : ρ / (M + ρ) ≤ ρ / ((walkerChildren s).card + ρ) :=
    div_le_div_of_nonneg_left hρ.le hd (by linarith)
  linarith

theorem stepPMF_upward_eq {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (s : TBRWState) :
    (stepPMF ρ ν s).toMeasure {s' | walkerDepth s < walkerDepth s'} =
      ∑' k : ℕ, ν k *
        ENNReal.ofReal ((walkerChildren (grow s k)).card / ((walkerChildren (grow s k)).card + ρ)) := by
  unfold stepPMF
  rw [PMF.toMeasure_apply_eq_tsum]
  trans ∑' (x : TBRWState) (k : ℕ),
      ν k * {s' | walkerDepth s < walkerDepth s'}.indicator (⇑(movePMF ρ (grow s k))) x
  · refine tsum_congr fun x => ?_
    by_cases hx : x ∈ {s' | walkerDepth s < walkerDepth s'}
    · simp [hx, PMF.bind_apply]
    · simp [hx]
  rw [tsum_comm]
  refine tsum_congr fun k => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [← PMF.toMeasure_apply_eq_tsum]
  have hset : {s' | walkerDepth s < walkerDepth s'} =
      {s' | walkerDepth (grow s k) < walkerDepth s'} := by
    ext s'
    simp [walkerDepth_grow s k]
  rw [hset, movePMF_upward_eq hρ (grow s k)]

theorem walkerChildren_grow_card_ge (s : TBRWState) (k : ℕ) :
    k ≤ (walkerChildren (grow s k)).card := by
  let u : Fin k → Fin ((grow s k).1 + 1) := fun j => ⟨s.1 + 1 + j.1, by dsimp [grow]; omega⟩
  have hu_inj : Function.Injective u := by
    intro a b hab
    ext
    have hval := congrArg Fin.val hab
    dsimp [u] at hval
    omega
  have hsub : Finset.univ.image u ⊆ walkerChildren (grow s k) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    simp only [walkerChildren, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro h0
      have hval := congrArg Fin.val h0
      dsimp [u] at hval
      omega
    · dsimp [grow]
      split_ifs with h
      · dsimp [u] at h; omega
      · rfl
  calc
    k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
    _ = (Finset.univ.image u).card := (Finset.card_image_of_injective _ hu_inj).symm
    _ ≤ (walkerChildren (grow s k)).card := Finset.card_le_card hsub

theorem stepPMF_upward_ge {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (s : TBRWState) :
    ENNReal.ofReal (1 / (1 + ρ)) * (1 - ν 0) ≤
      (stepPMF ρ ν s).toMeasure {s' | walkerDepth s < walkerDepth s'} := by
  have htsum_split (f : ℕ → ℝ≥0∞) :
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
  rw [stepPMF_upward_eq hρ ν s]
  erw [← htsum_split (fun k : ℕ =>
    ν k * ENNReal.ofReal ((walkerChildren (grow s k)).card / ((walkerChildren (grow s k)).card + ρ)))]
  have hsum1 : ν 0 + ∑' k : ℕ, ν (k + 1) = 1 := by
    rw [htsum_split (fun k => ν k)]
    exact ν.tsum_coe
  have hsub : ∑' k : ℕ, ν (k + 1) = 1 - ν 0 :=
    ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top (by rwa [add_comm] at hsum1)
  refine le_trans ?_ le_add_self
  rw [← hsub, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  rw [mul_comm (ν (k + 1))]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  apply ENNReal.ofReal_le_ofReal
  have hdk : (1 : ℝ) ≤ ((walkerChildren (grow s (k + 1))).card : ℝ) := by
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    exact_mod_cast hk1.trans (walkerChildren_grow_card_ge s (k + 1))
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)

theorem stepPMF_upward_toReal_ge {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (s : TBRWState) :
    (1 - (ν 0).toReal) / (1 + ρ) ≤
      ((stepPMF ρ ν s).toMeasure {s' | walkerDepth s < walkerDepth s'}).toReal := by
  have hle := ENNReal.toReal_mono (measure_ne_top _ _) (stepPMF_upward_ge hρ ν s)
  have hν0 : ν 0 ≤ 1 := PMF.coe_le_one ν 0
  have hν0_ne : ν 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hν0
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sub_of_le hν0 ENNReal.one_ne_top, ENNReal.toReal_one,
    one_div, inv_mul_eq_div] at hle
  exact hle

/-! ### Part 3: Reflected-random-walk coupling and logarithmic height lower bound -/

private lemma movePMF_support_depth {ρ : ℝ} (hρ : 0 < ρ) {s s' : TBRWState}
    (hs' : s' ∈ (movePMF ρ s).support) :
    walkerDepth s' = walkerDepth s + 1 ∨
    (walkerDepth s' = walkerDepth s ∧ s'.2.2.val = s.2.2.val ∧ s.2.2 = 0) ∨
    (0 < walkerDepth s ∧ walkerDepth s' = walkerDepth s - 1) := by
  unfold movePMF at hs'
  simp only [hρ, ↓reduceDIte] at hs'
  erw [PMF.support_map] at hs'
  rcases hs' with ⟨u, hu, rfl⟩
  rw [PMF.mem_support_iff, PMF.ofFinset_apply] at hu
  by_cases hp : u = s.2.1.parent s.2.2
  · by_cases hv : s.2.2 = 0
    · right; left
      have hu0 : u = 0 := by rw [hp, hv, s.2.1.parent_zero]
      refine ⟨?_, ?_, hv⟩
      · change depthAux s.2.1 u = depthAux s.2.1 s.2.2
        rw [hu0, hv]
      · dsimp only; rw [hu0, hv]
    · right; right
      refine ⟨?_, ?_⟩
      · change 0 < depthAux s.2.1 s.2.2
        rw [depthAux.eq_def]
        simp only [hv, ↓reduceDIte]
        exact Nat.succ_pos _
      · change depthAux s.2.1 u = depthAux s.2.1 s.2.2 - 1
        rw [hp]
        conv_rhs => rw [depthAux.eq_def]
        simp only [hv, ↓reduceDIte, Nat.add_sub_cancel]
  · by_cases hc : u ∈ walkerChildren s
    · left
      simp only [walkerChildren, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      change depthAux s.2.1 u = depthAux s.2.1 s.2.2 + 1
      exact depthAux_child_eq s.2.1 hc.1 hc.2
    · simp [hp, hc] at hu

theorem stepPMF_support_depth {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {s s' : TBRWState}
    (hs' : s' ∈ (stepPMF ρ ν s).support) :
    walkerDepth s' = walkerDepth s + 1 ∨
    (walkerDepth s' = walkerDepth s ∧ s'.2.2.val = s.2.2.val ∧ s.2.2 = 0) ∨
    (0 < walkerDepth s ∧ walkerDepth s' = walkerDepth s - 1) := by
  rw [PMF.mem_support_iff] at hs'
  unfold stepPMF at hs'
  rw [PMF.bind_apply] at hs'
  by_contra hcon
  apply hs'
  refine tsum_eq_zero_iff.mpr fun k => ?_
  by_cases hmv : (movePMF ρ (grow s k)) s' = 0
  · simp [hmv]
  · exfalso
    have hsup : s' ∈ (movePMF ρ (grow s k)).support := by
      rw [PMF.mem_support_iff]; exact hmv
    have hd := movePMF_support_depth hρ hsup
    rw [walkerDepth_grow s k] at hd
    have hval : (grow s k).2.2.val = s.2.2.val := rfl
    have hzero : (grow s k).2.2 = 0 ↔ s.2.2 = 0 := by
      rw [Fin.ext_iff, Fin.ext_iff]
      rfl
    rw [hval, hzero] at hd
    exact hcon hd

theorem stepPMF_support_depth_or {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ} {s s' : TBRWState}
    (hs' : s' ∈ (stepPMF ρ ν s).support) :
    walkerDepth s' = walkerDepth s + 1 ∨ walkerDepth s' = walkerDepth s - 1 := by
  rcases stepPMF_support_depth hρ hs' with h | ⟨h, _, hv0⟩ | ⟨_, h⟩
  · exact Or.inl h
  · right
    have h0 : walkerDepth s = 0 := by
      change depthAux s.2.1 s.2.2 = 0
      rw [hv0, depthAux_zero]
    rw [h, h0]
  · exact Or.inr h

@[expose] noncomputable def bernoulliBool (r : ℝ) : PMF Bool :=
  let p := ENNReal.ofReal (min 1 (max 0 r))
  PMF.ofFinset (fun b => if b then p else 1 - p) Finset.univ
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      exact add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr (min_le_left _ _)))
    (fun b hb => absurd (Finset.mem_univ b) hb)

@[expose] noncomputable def reflectedStepPMF (q : ℝ) (w : ℕ) : PMF ℕ :=
  (bernoulliBool q).map fun b => if b then w + 1 else w - 1

@[expose] noncomputable def reflectedKernel (q : ℝ) : Kernel ℕ ℕ :=
  ⟨fun w => (reflectedStepPMF q w).toMeasure, Measurable.of_discrete⟩

instance (q : ℝ) : IsMarkovKernel (reflectedKernel q) :=
  ⟨fun _ => PMF.toMeasure.isProbabilityMeasure _⟩

@[expose] noncomputable def reflectedFamily (q : ℝ) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, ℕ) ℕ :=
  (reflectedKernel q).comap
    (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

instance (q : ℝ) (n : ℕ) : IsMarkovKernel (reflectedFamily q n) := by
  unfold reflectedFamily; infer_instance

@[expose] noncomputable def reflectedTrajectory (q : ℝ) : Measure (Π _ : ℕ, ℕ) :=
  Kernel.trajMeasure (Measure.dirac 0) (reflectedFamily q)

@[expose] noncomputable def upwardProb (ρ : ℝ) (ν : PMF ℕ) (s : TBRWState) : ℝ :=
  ((stepPMF ρ ν s).toMeasure {s' | walkerDepth s < walkerDepth s'}).toReal

@[expose] noncomputable def coupledStepPMF (ρ : ℝ) (ν : PMF ℕ) (p : TBRWState × ℕ) :
    PMF (TBRWState × ℕ) :=
  let q := (1 - (ν 0).toReal) / (1 + ρ)
  let p_up := upwardProb ρ ν p.1
  (stepPMF ρ ν p.1).bind fun s' =>
    if walkerDepth p.1 < walkerDepth s' then
      (bernoulliBool (q / p_up)).map fun b =>
        (s', if b then p.2 + 1 else p.2 - 1)
    else
      PMF.pure (s', p.2 - 1)

@[expose] noncomputable def coupledKernel (ρ : ℝ) (ν : PMF ℕ) :
    Kernel (TBRWState × ℕ) (TBRWState × ℕ) :=
  ⟨fun p => (coupledStepPMF ρ ν p).toMeasure, Measurable.of_discrete⟩

instance (ρ : ℝ) (ν : PMF ℕ) : IsMarkovKernel (coupledKernel ρ ν) :=
  ⟨fun _ => PMF.toMeasure.isProbabilityMeasure _⟩

@[expose] noncomputable def coupledFamily (ρ : ℝ) (ν : PMF ℕ) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, TBRWState × ℕ) (TBRWState × ℕ) :=
  (coupledKernel ρ ν).comap
    (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

instance (ρ : ℝ) (ν : PMF ℕ) (n : ℕ) : IsMarkovKernel (coupledFamily ρ ν n) := by
  unfold coupledFamily; infer_instance

@[expose] noncomputable def coupledTrajectory (ρ : ℝ) (ν : PMF ℕ) :
    Measure (Π _ : ℕ, TBRWState × ℕ) :=
  Kernel.trajMeasure (Measure.dirac (initialState, 0)) (coupledFamily ρ ν)

theorem coupledStepPMF_map_fst (ρ : ℝ) (ν : PMF ℕ) (p : TBRWState × ℕ) :
    (coupledStepPMF ρ ν p).map Prod.fst = stepPMF ρ ν p.1 := by
  unfold coupledStepPMF
  rw [PMF.map_bind]
  have hfn : (fun s' : TBRWState =>
      (if walkerDepth p.1 < walkerDepth s' then
        (bernoulliBool (((1 - (ν 0).toReal) / (1 + ρ)) / upwardProb ρ ν p.1)).map
          fun b => (s', if b then p.2 + 1 else p.2 - 1)
      else PMF.pure (s', p.2 - 1)).map Prod.fst) = fun s' => PMF.pure s' := by
    ext s' x
    by_cases h : walkerDepth p.1 < walkerDepth s'
    · simp only [h, ↓reduceIte, PMF.map_comp, Function.comp_def]
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      have hsum := PMF.tsum_coe
        (bernoulliBool (((1 - (ν 0).toReal) / (1 + ρ)) / upwardProb ρ ν p.1))
      rw [tsum_fintype, Fintype.sum_bool] at hsum
      by_cases hx : x = s' <;> simp [hx, hsum]
    · simp only [h, ↓reduceIte, PMF.pure_map]
  rw [hfn, PMF.bind_pure]

theorem coupledStepPMF_map_snd {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) (p : TBRWState × ℕ) :
    (coupledStepPMF ρ ν p).map Prod.snd =
      reflectedStepPMF ((1 - (ν 0).toReal) / (1 + ρ)) p.2 := by
  classical
  let q := (1 - (ν 0).toReal) / (1 + ρ)
  let p_up := upwardProb ρ ν p.1
  have hν0 : (ν 0).toReal ≤ 1 := by
    have h1 : ν 0 ≤ 1 := PMF.coe_le_one ν 0
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  have hq0 : 0 ≤ q := by positivity
  have hq_le : q ≤ p_up := stepPMF_upward_toReal_ge hρ ν p.1
  have hp_up_ne : ((stepPMF ρ ν p.1).toMeasure {s' | walkerDepth p.1 < walkerDepth s'}) ≠ ⊤ :=
    measure_ne_top _ _
  have hup_eq : ((stepPMF ρ ν p.1).toMeasure {s' | walkerDepth p.1 < walkerDepth s'}) =
      ENNReal.ofReal p_up := by
    dsimp [p_up, upwardProb]
    exact (ENNReal.ofReal_toReal hp_up_ne).symm
  have hdown_eq : ((stepPMF ρ ν p.1).toMeasure {s' | walkerDepth p.1 < walkerDepth s'}ᶜ) =
      1 - ENNReal.ofReal p_up := by
    rw [← hup_eq, measure_compl MeasurableSet.of_discrete hp_up_ne]
    simp [measure_univ]
  have htsum_up : (∑' s' : TBRWState,
      if walkerDepth p.1 < walkerDepth s' then (stepPMF ρ ν p.1) s' else 0) =
      ENNReal.ofReal p_up := by
    rw [← hup_eq, PMF.toMeasure_apply_eq_tsum]
    refine tsum_congr fun s' => ?_
    by_cases h : walkerDepth p.1 < walkerDepth s' <;> simp [h]
  have htsum_down : (∑' s' : TBRWState,
      if walkerDepth p.1 < walkerDepth s' then 0 else (stepPMF ρ ν p.1) s') =
      1 - ENNReal.ofReal p_up := by
    rw [← hdown_eq, PMF.toMeasure_apply_eq_tsum]
    refine tsum_congr fun s' => ?_
    by_cases h : walkerDepth p.1 < walkerDepth s' <;> simp [h]
  have hber : ∀ (r : ℝ) (w : ℕ),
      ((bernoulliBool r).map fun b => if b then p.2 + 1 else p.2 - 1) w =
      (if w = p.2 + 1 then ENNReal.ofReal (min 1 (max 0 r)) else 0) +
      (if w = p.2 - 1 then (1 - ENNReal.ofReal (min 1 (max 0 r))) else 0) := by
    intro r w
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [bernoulliBool, PMF.ofFinset_apply]
  ext w
  unfold coupledStepPMF reflectedStepPMF
  rw [PMF.map_bind, PMF.bind_apply, hber q w]
  have hstep : ∀ s' : TBRWState,
      ((if walkerDepth p.1 < walkerDepth s' then
          (bernoulliBool (q / p_up)).map fun b => (s', if b then p.2 + 1 else p.2 - 1)
        else PMF.pure (s', p.2 - 1)).map Prod.snd) w =
      if walkerDepth p.1 < walkerDepth s' then
        (if w = p.2 + 1 then ENNReal.ofReal (min 1 (max 0 (q / p_up))) else 0) +
        (if w = p.2 - 1 then (1 - ENNReal.ofReal (min 1 (max 0 (q / p_up)))) else 0)
      else if w = p.2 - 1 then 1 else 0 := by
    intro s'
    by_cases h : walkerDepth p.1 < walkerDepth s'
    · simp only [h, ↓reduceIte]
      rw [PMF.map_comp, Function.comp_def]
      simpa using hber (q / p_up) w
    · simp only [h, ↓reduceIte, PMF.pure_map, PMF.pure_apply]
      by_cases hw : w = p.2 - 1 <;> simp [hw]
  trans ∑' s' : TBRWState, (stepPMF ρ ν p.1) s' *
      if walkerDepth p.1 < walkerDepth s' then
        (if w = p.2 + 1 then ENNReal.ofReal (min 1 (max 0 (q / p_up))) else 0) +
        (if w = p.2 - 1 then (1 - ENNReal.ofReal (min 1 (max 0 (q / p_up)))) else 0)
      else if w = p.2 - 1 then 1 else 0
  · refine tsum_congr fun s' => congrArg ((stepPMF ρ ν p.1) s' * ·) (hstep s')
  have hsplit : (∑' s' : TBRWState, (stepPMF ρ ν p.1) s' *
      if walkerDepth p.1 < walkerDepth s' then
        (if w = p.2 + 1 then ENNReal.ofReal (min 1 (max 0 (q / p_up))) else 0) +
        (if w = p.2 - 1 then (1 - ENNReal.ofReal (min 1 (max 0 (q / p_up)))) else 0)
      else if w = p.2 - 1 then 1 else 0) =
      (∑' s' : TBRWState,
        (if walkerDepth p.1 < walkerDepth s' then (stepPMF ρ ν p.1) s' else 0) *
          ((if w = p.2 + 1 then ENNReal.ofReal (min 1 (max 0 (q / p_up))) else 0) +
           (if w = p.2 - 1 then (1 - ENNReal.ofReal (min 1 (max 0 (q / p_up)))) else 0))) +
      (∑' s' : TBRWState,
        (if walkerDepth p.1 < walkerDepth s' then 0 else (stepPMF ρ ν p.1) s') *
          (if w = p.2 - 1 then 1 else 0)) := by
    rw [← tsum_add]
    refine tsum_congr fun s' => ?_
    split_ifs <;> simp
  rw [hsplit, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, htsum_up, htsum_down]
  have hq1 : q ≤ 1 := by
    dsimp [q]
    have hν0' : 0 ≤ (ν 0).toReal := ENNReal.toReal_nonneg
    exact (div_le_one (by positivity)).mpr (by linarith)
  rw [max_eq_right hq0, min_eq_right hq1]
  by_cases hp0 : p_up = 0
  · have hq_zero : q = 0 := le_antisymm (hq_le.trans hp0.le) hq0
    simp [hp0, hq_zero]
  · have hp_pos : 0 < p_up := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
    have hr1 : q / p_up ≤ 1 := (div_le_one hp_pos).mpr hq_le
    have hr0 : 0 ≤ q / p_up := div_nonneg hq0 hp_pos.le
    rw [max_eq_right hr0, min_eq_right hr1]
    have hp_le1 : p_up ≤ 1 := by
      dsimp [p_up, upwardProb]
      calc ((stepPMF ρ ν p.1).toMeasure {s' | walkerDepth p.1 < walkerDepth s'}).toReal
          ≤ ((stepPMF ρ ν p.1).toMeasure Set.univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
        _ = 1 := by simp [measure_univ]
    have hmul_up : ENNReal.ofReal p_up * ENNReal.ofReal (q / p_up) = ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_mul hp_pos.le, mul_div_cancel₀ _ hp_pos.ne']
    have hmul_down : ENNReal.ofReal p_up * (1 - ENNReal.ofReal (q / p_up)) +
        (1 - ENNReal.ofReal p_up) = 1 - ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0, ← ENNReal.ofReal_sub _ hp_pos.le,
        ← ENNReal.ofReal_mul hp_pos.le, ← ENNReal.ofReal_add (by positivity) (by linarith),
        ← ENNReal.ofReal_sub _ hq0]
      congr 1
      field_simp [hp_pos.ne']
      ring
    have hne : p.2 + 1 ≠ p.2 - 1 := by omega
    by_cases h1 : w = p.2 + 1 <;> by_cases h2 : w = p.2 - 1 <;> simp [h1, h2, hne]
    · subst h1; exact absurd h2 hne
    · exact hmul_up
    · exact hmul_down

private lemma coupledStepPMF_support_le_walkerDepth {ρ : ℝ} (hρ : 0 < ρ) {ν : PMF ℕ}
    {p p' : TBRWState × ℕ} (hp : p.2 ≤ walkerDepth p.1)
    (hp' : p' ∈ (coupledStepPMF ρ ν p).support) :
    p'.2 ≤ walkerDepth p'.1 := by
  rw [PMF.mem_support_iff] at hp'
  unfold coupledStepPMF at hp'
  rw [PMF.bind_apply] at hp'
  by_contra hcon
  apply hp'
  refine tsum_eq_zero_iff.mpr fun s' => ?_
  by_cases hs' : (stepPMF ρ ν p.1) s' = 0
  · simp [hs']
  · have hsup : s' ∈ (stepPMF ρ ν p.1).support := by
      rw [PMF.mem_support_iff]; exact hs'
    suffices hzero : (if walkerDepth p.1 < walkerDepth s' then
        (bernoulliBool (((1 - (ν 0).toReal) / (1 + ρ)) / upwardProb ρ ν p.1)).map
          fun b => (s', if b then p.2 + 1 else p.2 - 1)
      else PMF.pure (s', p.2 - 1)) p' = 0 by
      simp [hzero]
    by_contra hne
    have hsup' : p' ∈ (if walkerDepth p.1 < walkerDepth s' then
        (bernoulliBool (((1 - (ν 0).toReal) / (1 + ρ)) / upwardProb ρ ν p.1)).map
          fun b => (s', if b then p.2 + 1 else p.2 - 1)
      else PMF.pure (s', p.2 - 1)).support := by
      rw [PMF.mem_support_iff]; exact hne
    apply hcon
    by_cases hup : walkerDepth p.1 < walkerDepth s'
    · simp only [hup, ↓reduceIte] at hsup'
      erw [PMF.support_map] at hsup'
      rcases hsup' with ⟨b, _, rfl⟩
      dsimp only
      rcases b with _ | _
      · exact le_trans (Nat.sub_le _ _) (hp.trans hup.le)
      · exact Nat.succ_le_of_lt (lt_of_le_of_lt hp hup)
    · simp only [hup, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hsup'
      subst hsup'
      dsimp only
      rcases stepPMF_support_depth hρ hsup with hd | ⟨hd, _, hv0⟩ | ⟨_, hd⟩
      · exact absurd (by omega) hup
      · have h0 : walkerDepth p.1 = 0 := by
          change depthAux p.1.2.1 p.1.2.2 = 0
          rw [hv0, depthAux_zero]
        have hp0 : p.2 = 0 := Nat.le_zero.mp (hp.trans h0.le)
        rw [hp0, hd, h0]
      · rw [hd]
        exact Nat.sub_le_sub_right hp 1

private def iicJoin {γ : Type*} {b : ℕ} (f : Π _ : Finset.Iic b, γ) (y : γ) :
    Π _ : Finset.Iic (b + 1), γ :=
  fun i => if h : i.1 ≤ b then f ⟨i.1, Finset.mem_Iic.mpr h⟩ else y

private lemma trajMeasure_map_frestrictLe {α β : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [Nonempty α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] [Nonempty β]
    (κ₁ : Kernel α α) [IsMarkovKernel κ₁]
    (κ₂ : Kernel β β) [IsMarkovKernel κ₂]
    (π : α → β) (hπ : ∀ a, (κ₁ a).map π = κ₂ (π a)) (a₀ : α) (b : ℕ) :
    ((Kernel.trajMeasure (X := fun _ => α) (Measure.dirac a₀)
        (fun n => κ₁.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))).map
        (Preorder.frestrictLe b)).map (fun f i => π (f i)) =
      (Kernel.trajMeasure (X := fun _ => β) (Measure.dirac (π a₀))
        (fun n => κ₂.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))).map
        (Preorder.frestrictLe b) := by
  let F₁ : ∀ n : ℕ, Kernel (Π _ : Finset.Iic n, α) α :=
    fun n => κ₁.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)
  let F₂ : ∀ n : ℕ, Kernel (Π _ : Finset.Iic n, β) β :=
    fun n => κ₂.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)
  let μ₁ := Kernel.trajMeasure (X := fun _ => α) (Measure.dirac a₀) F₁
  let μ₂ := Kernel.trajMeasure (X := fun _ => β) (Measure.dirac (π a₀)) F₂
  have hmπ_iic : ∀ c : ℕ, Measurable (fun (f : Π _ : Finset.Iic c, α) i => π (f i)) :=
    fun c => measurable_pi_iff.mpr fun i => (Measurable.of_discrete).comp (measurable_pi_apply i)
  change (μ₁.map (Preorder.frestrictLe b)).map (fun f i => π (f i)) =
    μ₂.map (Preorder.frestrictLe b)
  induction b with
  | zero =>
    have h1 : μ₁.map (Preorder.frestrictLe 0) = Measure.dirac (fun _ => a₀) := by
      dsimp [μ₁]
      rw [Kernel.trajMeasure, Measure.map_dirac _,
        Measure.dirac_bind (Kernel.measurable _), Kernel.traj_map_frestrictLe_apply,
        Kernel.partialTraj_self]
      rfl
    have h2 : μ₂.map (Preorder.frestrictLe 0) = Measure.dirac (fun _ => π a₀) := by
      dsimp [μ₂]
      rw [Kernel.trajMeasure, Measure.map_dirac _,
        Measure.dirac_bind (Kernel.measurable _), Kernel.traj_map_frestrictLe_apply,
        Kernel.partialTraj_self]
      rfl
    rw [h1, h2, Measure.map_dirac _]
  | succ b ih =>
    have hm_join₁ : Measurable (fun p : (Π _ : Finset.Iic b, α) × α => iicJoin p.1 p.2) := by
      refine measurable_pi_iff.mpr fun i => ?_
      dsimp [iicJoin]
      split_ifs
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact measurable_snd
    have hm_join₂ : Measurable (fun p : (Π _ : Finset.Iic b, β) × β => iicJoin p.1 p.2) := by
      refine measurable_pi_iff.mpr fun i => ?_
      dsimp [iicJoin]
      split_ifs
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact measurable_snd
    have hjoin₁ : Preorder.frestrictLe (b + 1) (π := fun _ => α) =
        (fun p : (Π _ : Finset.Iic b, α) × α => iicJoin p.1 p.2) ∘
          (fun x : ℕ → α => (Preorder.frestrictLe b x, x (b + 1))) := by
      ext x i
      dsimp [iicJoin, Preorder.frestrictLe]
      split_ifs with hi
      · rfl
      · have hi' : i.1 = b + 1 := by
          have := Finset.mem_Iic.mp i.2
          omega
        simp [hi']
    have hjoin₂ : Preorder.frestrictLe (b + 1) (π := fun _ => β) =
        (fun p : (Π _ : Finset.Iic b, β) × β => iicJoin p.1 p.2) ∘
          (fun x : ℕ → β => (Preorder.frestrictLe b x, x (b + 1))) := by
      ext x i
      dsimp [iicJoin, Preorder.frestrictLe]
      split_ifs with hi
      · rfl
      · have hi' : i.1 = b + 1 := by
          have := Finset.mem_Iic.mp i.2
          omega
        simp [hi']
    have hmap_join : (fun f : Π _ : Finset.Iic (b + 1), α => fun i => π (f i)) ∘
        (fun p : (Π _ : Finset.Iic b, α) × α => iicJoin p.1 p.2) =
        (fun p : (Π _ : Finset.Iic b, β) × β => iicJoin p.1 p.2) ∘
          (fun p : (Π _ : Finset.Iic b, α) × α => (fun i => π (p.1 i), π p.2)) := by
      ext ⟨f, y⟩ i
      dsimp [iicJoin]
      split_ifs <;> rfl
    have hm_pair : Measurable (fun x : ℕ → α => (Preorder.frestrictLe b x, x (b + 1))) :=
      (Preorder.measurable_frestrictLe b).prodMk (measurable_pi_apply (b + 1))
    have hm_pair₂ : Measurable (fun x : ℕ → β => (Preorder.frestrictLe b x, x (b + 1))) :=
      (Preorder.measurable_frestrictLe b).prodMk (measurable_pi_apply (b + 1))
    have hm_prod_map : Measurable (fun p : (Π _ : Finset.Iic b, α) × α =>
        (fun i => π (p.1 i), π p.2)) :=
      ((hmπ_iic b).comp measurable_fst).prodMk ((Measurable.of_discrete).comp measurable_snd)
    rw [hjoin₁, hjoin₂,
      ← Measure.map_map hm_join₁ hm_pair,
      ← Measure.map_map hm_join₂ hm_pair₂,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.map_map (hmπ_iic (b + 1)) hm_join₁,
      hmap_join,
      ← Measure.map_map hm_join₂ hm_prod_map]
    congr 1
    ext s hs
    rw [Measure.map_apply hm_prod_map hs,
      Measure.compProd_apply (hs.preimage hm_prod_map),
      Measure.compProd_apply hs, ← ih,
      MeasureTheory.lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (hmπ_iic b)]
    refine lintegral_congr fun f => ?_
    have hk : (F₁ b f).map π = F₂ b (fun i => π (f i)) := by
      dsimp [F₁, F₂]
      exact hπ _
    rw [← hk, Measure.map_apply (Measurable.of_discrete) MeasurableSet.of_discrete]
    rfl

private lemma trajMeasure_map_eq {α β : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [Nonempty α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] [Nonempty β]
    (κ₁ : Kernel α α) [IsMarkovKernel κ₁]
    (κ₂ : Kernel β β) [IsMarkovKernel κ₂]
    (π : α → β) (hπ : ∀ a, (κ₁ a).map π = κ₂ (π a)) (a₀ : α) :
    (Kernel.trajMeasure (X := fun _ => α) (Measure.dirac a₀)
        (fun n => κ₁.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))).map
        (fun x n => π (x n)) =
      Kernel.trajMeasure (X := fun _ => β) (Measure.dirac (π a₀))
        (fun n => κ₂.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)) := by
  have hmπ : Measurable (fun (x : ℕ → α) n => π (x n)) :=
    measurable_pi_iff.mpr fun n => (Measurable.of_discrete).comp (measurable_pi_apply n)
  have hmπ_iic : ∀ b : ℕ, Measurable (fun (f : Π _ : Finset.Iic b, α) i => π (f i)) :=
    fun b => measurable_pi_iff.mpr fun i => (Measurable.of_discrete).comp (measurable_pi_apply i)
  have hfrestrict : ∀ b : ℕ,
      ((Kernel.trajMeasure (X := fun _ => α) (Measure.dirac a₀)
          (fun n => κ₁.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))).map
          (fun x n => π (x n))).map (Preorder.frestrictLe b) =
        Kernel.partialTraj (X := fun _ => β)
          (fun n => κ₂.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))
          0 b (fun _ => π a₀) := by
    intro b
    have hcomp : ((Kernel.trajMeasure (X := fun _ => α) (Measure.dirac a₀)
          (fun n => κ₁.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))).map
          (fun x n => π (x n))).map (Preorder.frestrictLe b) =
        ((Kernel.trajMeasure (X := fun _ => α) (Measure.dirac a₀)
          (fun n => κ₁.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))).map
          (Preorder.frestrictLe b)).map (fun f i => π (f i)) := by
      rw [Measure.map_map (Preorder.measurable_frestrictLe b) hmπ,
        Measure.map_map (hmπ_iic b) (Preorder.measurable_frestrictLe b)]
      rfl
    have hμ₂ : Kernel.partialTraj (X := fun _ => β)
          (fun n => κ₂.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))
          0 b (fun _ => π a₀) =
        (Kernel.trajMeasure (X := fun _ => β) (Measure.dirac (π a₀))
          (fun n => κ₂.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))).map
          (Preorder.frestrictLe b) := by
      rw [Kernel.trajMeasure, Measure.map_dirac _,
        Measure.dirac_bind (Kernel.measurable _), Kernel.traj_map_frestrictLe_apply]
      rfl
    rw [hcomp, hμ₂]
    exact trajMeasure_map_frestrictLe κ₁ κ₂ π hπ a₀ b
  conv_rhs =>
    rw [Kernel.trajMeasure, Measure.map_dirac _,
      Measure.dirac_bind (Kernel.measurable _), Kernel.traj_apply]
  have hlim₂ := Kernel.isProjectiveLimit_trajFun (X := fun _ => β)
    (fun n => κ₂.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))
    0 (fun _ => π a₀)
  have hlim₁ : MeasureTheory.IsProjectiveLimit
      ((Kernel.trajMeasure (X := fun _ => α) (Measure.dirac a₀)
          (fun n => κ₁.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))).map
          (fun x n => π (x n)))
      (MeasureTheory.inducedFamily (X := fun _ => β) (fun n => Kernel.partialTraj (X := fun _ => β)
        (fun n => κ₂.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))
        0 n (fun _ => π a₀))) := by
    refine (MeasureTheory.isProjectiveLimit_nat_iff
      (Kernel.isProjectiveMeasureFamily_partialTraj (X := fun _ => β) _ (fun _ => π a₀)) _).mpr
      fun b => ?_
    rw [MeasureTheory.inducedFamily_Iic, hfrestrict b]
  have : ∀ I : Finset ℕ, IsFiniteMeasure (MeasureTheory.inducedFamily (X := fun _ => β)
      (fun n => Kernel.partialTraj (X := fun _ => β)
        (fun n => κ₂.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))
        0 n (fun _ => π a₀)) I) := fun I => by
    have heq : MeasureTheory.inducedFamily (X := fun _ => β)
        (fun n => Kernel.partialTraj (X := fun _ => β)
          (fun n => κ₂.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))
          0 n (fun _ => π a₀)) I =
        ((Kernel.trajMeasure (X := fun _ => β) (Measure.dirac (π a₀))
          (fun n => κ₂.comap (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))).map
          I.restrict) := by
      rw [Kernel.trajMeasure, Measure.map_dirac _,
        Measure.dirac_bind (Kernel.measurable _), Kernel.traj_apply]
      exact (hlim₂ I).symm
    rw [heq]
    infer_instance
  exact (hlim₂.unique hlim₁).symm

theorem coupledTrajectory_map_fst (ρ : ℝ) (ν : PMF ℕ) :
    (coupledTrajectory ρ ν).map (fun x n => (x n).1) = tbrwTrajectory ρ ν := by
  refine trajMeasure_map_eq (coupledKernel ρ ν) (stepKernel ρ ν) Prod.fst (fun p => ?_) (initialState, 0)
  dsimp [coupledKernel, stepKernel]
  rw [PMF.toMeasure_map _ _ (measurable_of_countable _), coupledStepPMF_map_fst]
  rfl

theorem coupledTrajectory_map_snd {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) :
    (coupledTrajectory ρ ν).map (fun x n => (x n).2) =
      reflectedTrajectory ((1 - (ν 0).toReal) / (1 + ρ)) := by
  refine trajMeasure_map_eq (coupledKernel ρ ν)
    (reflectedKernel ((1 - (ν 0).toReal) / (1 + ρ))) Prod.snd (fun p => ?_) (initialState, 0)
  dsimp [coupledKernel, reflectedKernel]
  rw [PMF.toMeasure_map _ _ (measurable_of_countable _), coupledStepPMF_map_snd hρ ν p]

theorem coupledTrajectory_ae_le_walkerDepth {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) :
    ∀ᵐ x ∂(coupledTrajectory ρ ν), ∀ n : ℕ, (x n).2 ≤ walkerDepth (x n).1 := by
  rw [ae_all_iff]
  intro n
  induction n with
  | zero =>
    have h0 : (coupledTrajectory ρ ν).map (fun x => x 0) = Measure.dirac (initialState, 0) := by
      have hfr : (coupledTrajectory ρ ν).map (Preorder.frestrictLe 0) =
          Measure.dirac (fun _ => (initialState, 0)) := by
        unfold coupledTrajectory
        rw [Kernel.trajMeasure, Measure.map_dirac _,
          Measure.dirac_bind (Kernel.measurable _), Kernel.traj_map_frestrictLe_apply,
          Kernel.partialTraj_self]
        rfl
      have hproj : (fun x : Π _ : ℕ, TBRWState × ℕ => x 0) =
          (fun f : Π _ : Finset.Iic 0, TBRWState × ℕ => f ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
            Preorder.frestrictLe 0 := rfl
      have hmap0 : Measure.map ((fun f : Π _ : Finset.Iic 0, TBRWState × ℕ =>
            f ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘ Preorder.frestrictLe 0) (coupledTrajectory ρ ν) =
          Measure.map (fun f : Π _ : Finset.Iic 0, TBRWState × ℕ =>
            f ⟨0, Finset.mem_Iic.mpr le_rfl⟩) (Measure.map (Preorder.frestrictLe 0) (coupledTrajectory ρ ν)) :=
        (Measure.map_map (measurable_pi_apply _) (Preorder.measurable_frestrictLe 0)).symm
      rw [hproj, hmap0, hfr, Measure.map_dirac _]
    have hae : ∀ᵐ x ∂(coupledTrajectory ρ ν), x 0 = (initialState, 0) := by
      have hm : (coupledTrajectory ρ ν) {x | x 0 ≠ (initialState, 0)} = 0 := by
        have hpre : {x : ℕ → TBRWState × ℕ | x 0 ≠ (initialState, 0)} =
            (fun x => x 0) ⁻¹' {(initialState, 0)}ᶜ := rfl
        rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete, h0]
        simp
      exact ae_iff.mpr hm
    filter_upwards [hae] with x hx
    rw [hx]
    simp [walkerDepth_initialState]
  | succ n ih =>
    have hcp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ => TBRWState × ℕ)
      (μ₀ := Measure.dirac (initialState, 0)) (κ := coupledFamily ρ ν) (a := n)
    have hm_pair : Measurable (fun x : ℕ → TBRWState × ℕ => (Preorder.frestrictLe n x, x (n + 1))) :=
      (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
    have hset_meas : MeasurableSet {p : (Π _ : Finset.Iic n, TBRWState × ℕ) × (TBRWState × ℕ) |
        p.2.2 ≤ walkerDepth p.2.1} :=
      (MeasurableSet.of_discrete (s := {q : TBRWState × ℕ | q.2 ≤ walkerDepth q.1})).preimage
        measurable_snd
    have hinv : ∀ᵐ p ∂((coupledTrajectory ρ ν).map (fun x => (Preorder.frestrictLe n x, x (n + 1)))),
        p.2.2 ≤ walkerDepth p.2.1 := by
      unfold coupledTrajectory
      rw [← hcp, Measure.ae_compProd_iff hset_meas]
      have ih_fr : ∀ᵐ f ∂((Kernel.trajMeasure (X := fun _ => TBRWState × ℕ)
            (Measure.dirac (initialState, 0)) (coupledFamily ρ ν)).map
            (Preorder.frestrictLe n)),
          (f ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 ≤ walkerDepth (f ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1 := by
        have hpre : {a : Π _ : Finset.Iic n, TBRWState × ℕ |
              ¬(a ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 ≤ walkerDepth (a ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1} =
            (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' {q : TBRWState × ℕ | ¬q.2 ≤ walkerDepth q.1} := rfl
        rw [ae_iff, hpre, Measure.map_apply (Preorder.measurable_frestrictLe n)
          (MeasurableSet.of_discrete.preimage (measurable_pi_apply _))]
        exact ae_iff.mp ih
      filter_upwards [ih_fr] with f hf
      dsimp [coupledFamily, coupledKernel]
      rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff, Set.disjoint_left]
      · intro p' hp' hcon
        exact hcon (coupledStepPMF_support_le_walkerDepth hρ hf hp')
      · exact MeasurableSet.of_discrete
    rw [ae_map_iff hm_pair.aemeasurable hset_meas] at hinv
    exact hinv

end EJP.P25_EJP1460
