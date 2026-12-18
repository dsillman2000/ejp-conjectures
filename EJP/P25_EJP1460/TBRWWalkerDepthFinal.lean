module

public import EJP.P25_EJP1460.TBRWWalkerDepth

public section

namespace EJP.P25_EJP1460

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

lemma nat_le_pow_two (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
      omega

/-!
# Final assembly for Question 1.5, walker depth

Deterministic visit bounds, bad-root tails, and the fixed-`n` parameter assembly
for `Question_1_5_walker_depth`.
-/

lemma urnPosCount_local (x : ℕ → UrnState × ℕ) (k : ℕ) :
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

lemma urnBoundedColors_nonempty_fiber {x : ℕ → UrnState × ℕ} {T c : ℕ}
    (hc : 1 ≤ urnColorCount x T c) :
    ∃ s ∈ Finset.Icc 1 T, (x s).2 = c := by
  classical
  unfold urnColorCount at hc
  have hpos : ((Finset.Icc 1 T).filter fun m => (x m).2 = c).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨s, hs⟩ := hpos
  exact ⟨s, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩

lemma urnPosCount_le_untopD_zeroTime_sub (x : ℕ → UrnState × ℕ) {k : ℕ}
    (hfin : urnZeroTime x k ≠ ⊤) :
    urnPosCount x k ≤ (urnZeroTime x k).untopD 0 - k := by
  classical
  let T := (urnZeroTime x k).untopD 0
  have hTbound : urnZeroCount x T = k := by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hTeq : T = t := by dsimp [T]; rw [← ht]; exact WithTop.untopD_coe 0 t
    rw [hTeq]
    exact ((urnZeroTime_eq_coe_iff x).mp ht.symm).1
  let NZ : Finset ℕ := (Finset.Icc 1 T).filter fun s => (x s).2 ≠ 0
  have hpos_le : urnPosCount x k ≤ NZ.card := by
    let N := urnColorsAtZeroTime x k
    let Pos : Finset ℕ := (Finset.range N).filter
      fun m => 1 ≤ urnDrawCountAtZeroTime x k (m + 1)
    have hposcard : urnPosCount x k = Pos.card := urnPosCount_local x k
    have hmaps : ∀ m ∈ Pos, ∃ s ∈ NZ, (x s).2 = m + 1 := by
      intro m hm
      simp only [Pos, Finset.mem_filter, Finset.mem_range] at hm
      have hdraw : 1 ≤ urnDrawCountAtZeroTime x k (m + 1) := hm.2
      have hcolor : 1 ≤ urnColorCount x T (m + 1) := by
        unfold urnDrawCountAtZeroTime at hdraw
        have hTeq : (urnZeroTime x k).untopD 0 = T := rfl
        rwa [hTeq] at hdraw
      obtain ⟨s, hsI, hsdraw⟩ := urnBoundedColors_nonempty_fiber hcolor
      refine ⟨s, ?_, hsdraw⟩
      simp only [NZ, Finset.mem_filter]
      refine ⟨hsI, ?_⟩
      rw [hsdraw]
      omega
    let φ : {m // m ∈ Pos} → {s // s ∈ NZ} := fun m =>
      ⟨Classical.choose (hmaps m.1 m.2),
        (Classical.choose_spec (hmaps m.1 m.2)).1⟩
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have hval : (φ a).1 = (φ b).1 := congrArg Subtype.val hab
      have ha_draw : (x (φ a).1).2 = a.1 + 1 :=
        (Classical.choose_spec (hmaps a.1 a.2)).2
      have hb_draw : (x (φ b).1).2 = b.1 + 1 :=
        (Classical.choose_spec (hmaps b.1 b.2)).2
      have hEq : a.1 + 1 = b.1 + 1 := by rw [← ha_draw, hval, hb_draw]
      exact Subtype.ext (Nat.succ.inj hEq)
    have hcard_le : Pos.card ≤ NZ.card := by
      have := Fintype.card_le_of_injective φ hφ_inj
      simpa using this
    rw [hposcard]
    exact hcard_le
  have hpartition : NZ.card + k = T := by
    let Z : Finset ℕ := (Finset.Icc 1 T).filter fun s => (x s).2 = 0
    have hZ : Z.card = urnZeroCount x T := rfl
    have hunion : Z ∪ NZ = Finset.Icc 1 T := by
      ext s
      simp only [Z, NZ, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hz : (x s).2 = 0
        · exact Or.inl ⟨h, hz⟩
        · exact Or.inr ⟨h, hz⟩
    have hdisj : Disjoint Z NZ := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      have hz := (Finset.mem_filter.mp h1).2
      have hnz := (Finset.mem_filter.mp h2).2
      exact hnz hz
    have hc : k + NZ.card = (Finset.Icc 1 T).card := by
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, hZ, hTbound] at hc
      exact hc
    have hIcc : (Finset.Icc 1 T).card = T := by
      rw [Nat.card_Icc]; omega
    omega
  omega

lemma rootVisitCount_ge_of_rootLoop_ge_rootStop
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U)
    {n M : ℕ} (hkpos : 1 ≤ rootStopIndex U M)
    (h : rootStopIndex U M ≤ rootLoopCount (simTBRW U) n) :
    M ≤ rootVisitCount U n := by
  classical
  let x := U []
  let m := rootVisitCount U n
  let k := rootStopIndex U M
  have hk_eq : rootStopIndex U M = urnStopIndex x M := rfl
  have hex : ∃ j : ℕ, M ≤ urnPosCount x j := by
    by_contra hNo
    have hzero : urnStopIndex x M = 0 := by
      simp [urnStopIndex, hNo]
    rw [hk_eq, hzero] at hkpos
    omega
  have hspec : M ≤ urnPosCount x k := by
    have := urnStopIndex_spec (x := x) (M := M) hex
    simpa [k, rootStopIndex, x] using this
  have hzero_ge : k ≤ urnZeroCount x m := by
    have hloop := simTBRW_rootLoopCount_eq hU n
    have h' : rootStopIndex U M ≤ urnZeroCount (U [])
        ((simTrace U n).visits []) := by
      rw [hloop] at h
      exact h
    simpa [k, x, m, rootStopIndex, rootVisitCount] using h' 
  -- conclude using urnZeroTime and urnPosCount bound
  have hfin : urnZeroTime x k ≠ ⊤ := (hU []).2.2 k
  let T := (urnZeroTime x k).untopD 0
  have hTcount : urnZeroCount x T = k := by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hTeq : T = t := by dsimp [T]; rw [← ht]; exact WithTop.untopD_coe 0 t
    rw [hTeq]
    exact ((urnZeroTime_eq_coe_iff x).mp ht.symm).1
  have hTmin : ∀ j < T, urnZeroCount x j ≠ k := by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hTeq : T = t := by dsimp [T]; rw [← ht]; exact WithTop.untopD_coe 0 t
    rw [hTeq]
    intro j hj
    exact ((urnZeroTime_eq_coe_iff x).mp ht.symm).2 j hj
  have hTle : T ≤ m := by
    by_contra hnot
    have hmT : m < T := Nat.lt_of_not_ge hnot
    have hle : urnZeroCount x m ≤ urnZeroCount x T := urnZeroCount_mono x hmT.le
    have hle' : urnZeroCount x m ≤ k := by simpa [hTcount] using hle
    have hzero_eq : urnZeroCount x m = k := le_antisymm hle' hzero_ge
    exact hTmin m hmT hzero_eq
  have hbound := urnPosCount_le_untopD_zeroTime_sub x (k := k) hfin
  change urnPosCount x k ≤ T - k at hbound
  omega

lemma rootVisitCount_lt_of_rootLoop_lt_rootStop
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U)
    {n M R2 : ℕ}
    (hZeroLe : urnZeroTime (U []) (urnStopIndex (U []) M) ≤ (R2 : WithTop ℕ))
    (hlt : rootLoopCount (simTBRW U) n < rootStopIndex U M) :
    rootVisitCount U n ≤ R2 := by
  classical
  let x := U []
  let m := rootVisitCount U n
  let k := urnStopIndex x M
  have hfin : urnZeroTime x k ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hZeroLe
  let T := (urnZeroTime x k).untopD 0
  have hTleR2 : T ≤ R2 := by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hTeq : T = t := by dsimp [T]; rw [← ht]; exact WithTop.untopD_coe 0 t
    have hle : urnZeroTime x k ≤ (R2 : WithTop ℕ) := hZeroLe
    have ht' : urnZeroTime x k = (t : WithTop ℕ) := ht.symm
    rw [ht'] at hle
    have : t ≤ R2 := WithTop.coe_le_coe.mp hle
    rw [hTeq]; exact this
  have hTcount : urnZeroCount x T = k := by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hTeq : T = t := by dsimp [T]; rw [← ht]; exact WithTop.untopD_coe 0 t
    rw [hTeq]
    exact ((urnZeroTime_eq_coe_iff x).mp ht.symm).1
  have hm_lt_T : m < T := by
    by_contra hnot
    have hTle : T ≤ m := Nat.le_of_not_gt hnot
    have hmono := urnZeroCount_mono x hTle
    rw [hTcount] at hmono
    have hloop := simTBRW_rootLoopCount_eq hU n
    have hk : rootStopIndex U M = urnStopIndex x M := rfl
    have hlt' : urnZeroCount x m < k := by
      have h1 : rootLoopCount (simTBRW U) n = urnZeroCount x m := by
        rw [hloop]
        rfl
      change urnZeroCount x m < urnStopIndex x M
      rw [← h1, ← hk]
      exact hlt
    omega
  omega

lemma rootStopIndex_pos_of_unbounded {x : ℕ → UrnState × ℕ} {M : ℕ}
    (hM : 0 < M) (h : ∃ j : ℕ, M ≤ urnPosCount x j) :
    1 ≤ urnStopIndex x M := by
  classical
  by_contra hlt
  have h0 : urnStopIndex x M = 0 := by omega
  have hspec := urnStopIndex_spec h
  rw [h0] at hspec
  have hzero : urnPosCount x 0 = 0 := by
    simp [urnPosCount, offspringList, urnDrawCountAtZeroTime, urnColorCount,
      urnZeroTime_zero]
  omega

lemma sideSeen_bad_measure_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (b : Bool)
    (R0 R2 m_min : ℕ) {cside c1 : ℝ}
    (hcside : 0 < cside) (hc1 : 0 < c1)
    (hm_min_gt2 : 2 < m_min)
    (hR0small : (R0 : ℝ) ≤ (m_min : ℝ) / 4)
    (hmin_c1 : (32 / c1 : ℝ) ≤ (m_min : ℝ))
    (hmin_rho : (4 * ρ / c1 : ℝ) ≤ (m_min : ℝ))
    (hcside_small : cside ≤ c1 / 32) :
    (urnTrajectory ρ hρ ν).real
      {x : ℕ → UrnState × ℕ |
        goodColor x R0 c1 R2 ∧
          ¬ ∀ m ∈ Finset.Icc m_min R2,
            cside * (m : ℝ) ≤ ((urnSeenSide b x m).card : ℝ)}
      ≤ ∑ l ∈ Finset.range (R2 + 1),
          if m_min ≤ 2 * 2 ^ l then
            (2 : ℝ) ^ (Nat.ceil (2 * cside * ((2 ^ l : ℕ) : ℝ)) - 1) *
              (15 / 16 : ℝ) ^ ((2 ^ l : ℕ) - (2 ^ l : ℕ) / 2)
          else 0 := by
  classical
  let μ := urnTrajectory ρ hρ ν
  let Bad : Set (ℕ → UrnState × ℕ) :=
    {x | goodColor x R0 c1 R2 ∧
      ¬ ∀ m ∈ Finset.Icc m_min R2,
        cside * (m : ℝ) ≤ ((urnSeenSide b x m).card : ℝ)}
  let F : ℕ → Set (ℕ → UrnState × ℕ) := fun l =>
    if m_min ≤ 2 * 2 ^ l then
      {x | goodColor x R0 c1 (2 ^ l) ∧
        (urnSeenSide b x (2 ^ l)).card <
          Nat.ceil (2 * cside * ((2 ^ l : ℕ) : ℝ))}
    else ∅
  have hsub : Bad ⊆ ⋃ l ∈ Finset.range (R2 + 1), F l := by
    intro x hx
    rcases hx with ⟨hG2, hfail⟩
    simp only [not_forall, exists_prop, not_le] at hfail
    obtain ⟨m, hmI, hcard_lt⟩ := hfail
    have hm_ge : m_min ≤ m := (Finset.mem_Icc.mp hmI).1
    have hm_le : m ≤ R2 := (Finset.mem_Icc.mp hmI).2
    have hm_pos : 0 < m := by omega
    let l := Nat.log2 m
    let R : ℕ := 2 ^ l
    have hR_le_m : R ≤ m := Nat.log2_self_le (Nat.ne_of_gt hm_pos)
    have hm_lt_2R : m < 2 * R := by
      have h := ((Nat.log2_eq_iff (Nat.ne_of_gt hm_pos)).mp rfl).2
      simpa [R, l, Nat.pow_succ, mul_comm] using h
    have hl_lt : l < R2 + 1 := by
      have hl_le_R : l ≤ R := by
        dsimp [R, l]
        exact nat_le_pow_two m.log2
      omega
    have hcond : m_min ≤ 2 * 2 ^ l := by
      have : m_min ≤ m := hm_ge
      omega
    have hgoodR : goodColor x R0 c1 R := by
      have hRleR2 : R ≤ R2 := le_trans hR_le_m hm_le
      exact goodColor_mono hRleR2 hG2
    have hcard_le : (urnSeenSide b x R).card ≤ (urnSeenSide b x m).card :=
      Finset.card_le_card (urnSeenSide_mono b x hR_le_m)
    have hcard_real : ((urnSeenSide b x R).card : ℝ) <
        2 * cside * (R : ℝ) := by
      have h1 : ((urnSeenSide b x R).card : ℝ) ≤ ((urnSeenSide b x m).card : ℝ) := by
        exact_mod_cast hcard_le
      have h2 : ((urnSeenSide b x m).card : ℝ) < cside * (m : ℝ) := hcard_lt
      have hm_cast : (m : ℝ) < 2 * (R : ℝ) := by exact_mod_cast hm_lt_2R
      have hmul : cside * (m : ℝ) < cside * (2 * (R : ℝ)) :=
        mul_lt_mul_of_pos_left hm_cast hcside
      nlinarith
    let M : ℕ := Nat.ceil (2 * cside * (R : ℝ))
    have hMle : ((urnSeenSide b x R).card : ℝ) < (M : ℝ) := by
      have hceil := Nat.le_ceil (2 * cside * (R : ℝ))
      exact hcard_real.trans_le hceil
    have hcardM : (urnSeenSide b x R).card < M := by
      exact_mod_cast hMle
    have hmem : x ∈ F l := by
      simp only [F, hcond, ↓reduceIte, Set.mem_ofPred_eq]
      exact ⟨hgoodR, hcardM⟩
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨l, Finset.mem_range.mpr hl_lt, hmem⟩
  have hprob : IsProbabilityMeasure μ := by
    dsimp [μ]; infer_instance
  have hBad_le : μ.real Bad ≤
      ∑ l ∈ Finset.range (R2 + 1), μ.real (F l) := by
    calc μ.real Bad ≤ μ.real (⋃ l ∈ Finset.range (R2 + 1), F l) :=
          measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ ∑ l ∈ Finset.range (R2 + 1), μ.real (F l) :=
          measureReal_biUnion_finset_le _ _
  refine hBad_le.trans ?_
  refine Finset.sum_le_sum fun l hl => ?_
  by_cases hcond : m_min ≤ 2 * 2 ^ l
  · simp only [hcond, ↓reduceIte]
    let R : ℕ := 2 ^ l
    let S : ℕ := R / 2
    let M : ℕ := Nat.ceil (2 * cside * (R : ℝ))
    have hR_ge_mmin_half : m_min ≤ 2 * R := by simpa [R] using hcond
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hR_ge1 : 1 ≤ R := hR_pos
    have hR_even : 2 * S = R := by
      have hlne : l ≠ 0 := by
        intro hl0
        have hR1 : R = 1 := by simp [R, hl0]
        rw [hR1] at hR_ge_mmin_half
        omega
      obtain ⟨k, hk⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
      have hpow : R = 2 * 2 ^ k := by
        dsimp [R]
        rw [hk, pow_succ]
        ring
      dsimp [S]
      rw [hpow]
      exact Nat.mul_div_cancel' (dvd_mul_right 2 (2 ^ k))
    have hS_cast : (S : ℝ) = (R : ℝ) / 2 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hR_even
      push_cast at this
      linarith
    have hS_le_R : S ≤ R := by omega
    have hS_ge_mmin_four : (m_min : ℝ) / 4 ≤ (S : ℝ) := by
      have hle : (m_min : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hR_ge_mmin_half
      rw [hS_cast]
      linarith
    have hM_pos : 0 < M := by
      apply Nat.ceil_pos.mpr
      have : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
      positivity
    have hR0cond : ∀ r : ℕ, S ≤ r → r < R → R0 ≤ r := by
      intro r hSr _
      have hR0leS : (R0 : ℝ) ≤ (S : ℝ) :=
        le_trans hR0small hS_ge_mmin_four
      have hnat : R0 ≤ S := by exact_mod_cast hR0leS
      exact le_trans hnat hSr
    have h2Mcond : ∀ r : ℕ, S ≤ r → r < R → 4 * (M : ℝ) ≤ c1 * (r : ℝ) := by
      intro r hSr _
      have hM_lt : (M : ℝ) < 2 * cside * (R : ℝ) + 1 := by
        have := Nat.ceil_lt_add_one (a := 2 * cside * (R : ℝ)) (by positivity)
        simpa [M] using this
      have h4M : 4 * (M : ℝ) ≤ 8 * cside * (R : ℝ) + 4 := by linarith
      have hcs : 8 * cside ≤ c1 / 4 := by
        have := mul_le_mul_of_nonneg_right hcside_small (by norm_num : (0 : ℝ) ≤ 8)
        nlinarith
      have h1 : 8 * cside * (R : ℝ) ≤ (c1 / 4) * (R : ℝ) := by
        exact mul_le_mul_of_nonneg_right hcs (Nat.cast_nonneg R)
      have hRge : (16 / c1 : ℝ) ≤ (R : ℝ) := by
        have h2le : (32 / c1 : ℝ) ≤ 2 * (R : ℝ) := by
          have hmle : (m_min : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hR_ge_mmin_half
          exact le_trans hmin_c1 hmle
        have hrew : (32 / c1 : ℝ) = 2 * (16 / c1 : ℝ) := by ring
        rw [hrew] at h2le
        linarith
      have hc1R : 16 ≤ c1 * (R : ℝ) := by
        have := mul_le_mul_of_nonneg_left hRge hc1.le
        have hcancel : c1 * (16 / c1) = 16 := by field_simp [hc1.ne']
        rw [hcancel] at this
        linarith
      have h2 : (4 : ℝ) ≤ (c1 / 4) * (R : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hc1R (show (0 : ℝ) ≤ 1 / 16 by norm_num)
        field_simp [hc1.ne'] at hmul ⊢
        nlinarith
      have hsum : 4 * (M : ℝ) ≤ (c1 / 2) * (R : ℝ) := by linarith
      have hSreal : (S : ℝ) ≤ (r : ℝ) := by exact_mod_cast hSr
      calc 4 * (M : ℝ) ≤ (c1 / 2) * (R : ℝ) := hsum
        _ = c1 * (S : ℝ) := by rw [hS_cast]; ring
        _ ≤ c1 * (r : ℝ) := mul_le_mul_of_nonneg_left hSreal hc1.le
    have hρcond : ∀ r : ℕ, S ≤ r → r < R → ρ ≤ c1 * (r : ℝ) := by
      intro r hSr _
      have hSge : (ρ / c1 : ℝ) ≤ (S : ℝ) := by
        have h1 : (4 * ρ / c1 : ℝ) = 4 * (ρ / c1) := by ring
        rw [h1] at hmin_rho
        have : (ρ / c1 : ℝ) ≤ (m_min : ℝ) / 4 := by linarith
        exact le_trans this hS_ge_mmin_four
      have hmul := mul_le_mul_of_nonneg_left hSge hc1.le
      have hcancel : c1 * (ρ / c1) = ρ := by field_simp [hc1.ne']
      rw [hcancel] at hmul
      have hSreal : (S : ℝ) ≤ (r : ℝ) := by exact_mod_cast hSr
      exact le_trans hmul (mul_le_mul_of_nonneg_left hSreal hc1.le)
    have hF_eq : F l = {x | goodColor x R0 c1 R ∧
        (urnSeenSide b x R).card < M} := by
      simp only [F, hcond, ↓reduceIte, R, M]
    rw [hF_eq]
    have htail := urnSeenSide_lt_tail_le b ρ hρ ν R0 M S R c1 hM_pos hS_le_R
      hR0cond h2Mcond hρcond
    have hbound_eq : R - S = R - R / 2 := by
      dsimp [S, R]
    calc μ.real {x | goodColor x R0 c1 R ∧ (urnSeenSide b x R).card < M}
        ≤ (2 : ℝ) ^ (M - 1) * (15 / 16 : ℝ) ^ (R - S) := htail
      _ = (2 : ℝ) ^ (Nat.ceil (2 * cside * ((2 ^ l : ℕ) : ℝ)) - 1) *
            (15 / 16 : ℝ) ^ ((2 ^ l : ℕ) - (2 ^ l : ℕ) / 2) := by
          simp [M, R, S]
  · simp only [hcond, ↓reduceIte]
    have hFempty : F l = ∅ := by simp [F, hcond]
    rw [hFempty, measureReal_def, measure_empty]
    simp

lemma log_two_lt_one_local : Real.log 2 < 1 := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).mpr h2e

lemma dyadicPow_le_exp_of_lt_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (j : ℕ) :
    (dyadicPow b j : ℝ) ≤ Real.exp (j : ℝ) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfloor : (Nat.floor (b * (j : ℝ)) : ℝ) ≤ b * (j : ℝ) :=
    Nat.floor_le (mul_nonneg hb0 (Nat.cast_nonneg j))
  have hcast : (dyadicPow b j : ℝ) = (2 : ℝ) ^ Nat.floor (b * (j : ℝ)) :=
    dyadicPow_cast b j
  rw [hcast, real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2)]
  refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonneg_left hfloor hlog2pos.le
  have hlog2le : Real.log 2 ≤ 1 := log_two_lt_one_local.le
  have hbll : Real.log 2 * b ≤ 1 := by
    calc Real.log 2 * b ≤ 1 * b := mul_le_mul_of_nonneg_right hlog2le hb0
      _ = b := one_mul b
      _ ≤ 1 := hb1.le
  have := mul_le_mul_of_nonneg_right hbll (Nat.cast_nonneg j)
  nlinarith [hmul, this]

lemma dyadicPow_le_exp {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    (dyadicPow a j : ℝ) ≤ Real.exp (Real.log 2 * a * (j : ℝ)) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfloor : (Nat.floor (a * (j : ℝ)) : ℝ) ≤ a * (j : ℝ) :=
    Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg j))
  have hcast : (dyadicPow a j : ℝ) = (2 : ℝ) ^ Nat.floor (a * (j : ℝ)) :=
    dyadicPow_cast a j
  rw [hcast, real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2)]
  refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonneg_left hfloor hlog2pos.le
  linarith

lemma dyadicPow_ge_half_exp {a : ℝ} (_ha : 0 ≤ a) (j : ℕ) :
    (1 / 2 : ℝ) * Real.exp (Real.log 2 * a * (j : ℝ)) ≤
      (dyadicPow a j : ℝ) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfloor : a * (j : ℝ) - 1 < (Nat.floor (a * (j : ℝ)) : ℝ) :=
    Nat.sub_one_lt_floor _
  have hcast : (dyadicPow a j : ℝ) = (2 : ℝ) ^ Nat.floor (a * (j : ℝ)) :=
    dyadicPow_cast a j
  rw [hcast, real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2)]
  have hmono : Real.exp (Real.log 2 * (a * (j : ℝ) - 1)) ≤
      Real.exp (Real.log 2 * (Nat.floor (a * (j : ℝ)) : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfloor.le hlog2pos.le)
  have heq : Real.exp (Real.log 2 * (a * (j : ℝ) - 1)) =
      (1 / 2 : ℝ) * Real.exp (Real.log 2 * a * (j : ℝ)) := by
    have harg : Real.log 2 * (a * (j : ℝ) - 1) =
        Real.log 2 * a * (j : ℝ) - Real.log 2 := by ring
    rw [harg, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  linarith

lemma dyadicPow_growth_eventually {a : ℝ} (ha : 0 < a) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ j : ℕ in atTop, C * (j : ℝ) ≤ (dyadicPow a j : ℝ) := by
  have h := eventually_mul_nat_le_pow2_floor (a := a) (C := C) ha hC
  filter_upwards [h] with j hj
  simpa [dyadicPow] using hj

lemma sideSeen_term_le_exp (R : ℕ) {cs : ℝ} (hcs0 : 0 < cs)
    (hcs : cs ≤ Real.log (16 / 15) / (8 * Real.log 2)) (hR : 1 ≤ R) :
    (2 : ℝ) ^ (Nat.ceil (2 * cs * (R : ℝ)) - 1) *
        (15 / 16 : ℝ) ^ (R - R / 2)
      ≤ Real.exp (-(Real.log (16 / 15) / 4) * (R : ℝ)) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogratpos : 0 < Real.log (16 / 15) := by
    apply Real.log_pos
    norm_num
  have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  let M : ℕ := Nat.ceil (2 * cs * (R : ℝ))
  have hMpos : 0 < M := by
    apply Nat.ceil_pos.mpr
    positivity
  have hM_lt : (M : ℝ) < 2 * cs * (R : ℝ) + 1 := by
    simpa [M] using Nat.ceil_lt_add_one (a := 2 * cs * (R : ℝ)) (by positivity)
  have hM1_le : ((M - 1 : ℕ) : ℝ) ≤ 2 * cs * (R : ℝ) := by
    have hMge1 : 1 ≤ M := hMpos
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub hMge1]; norm_num
    rw [hcast]
    linarith
  have hpow2 : (2 : ℝ) ^ (M - 1) ≤
      Real.exp (Real.log 2 * (2 * cs * (R : ℝ))) := by
    rw [real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hM1_le hlog2pos.le
    linarith
  have hSge : (R : ℝ) / 2 ≤ ((R - R / 2 : ℕ) : ℝ) := by
    have hsum : R - R / 2 + R / 2 = R := by omega
    have hcast : ((R - R / 2 : ℕ) : ℝ) + ((R / 2 : ℕ) : ℝ) = (R : ℝ) := by
      exact_mod_cast hsum
    have hdivle : ((R / 2 : ℕ) : ℝ) ≤ (R : ℝ) / 2 := by
      have hnat : 2 * (R / 2) ≤ R := Nat.mul_div_le R 2
      have hcast2 : 2 * ((R / 2 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hnat
      linarith
    linarith
  have hlograt : Real.log (15 / 16 : ℝ) = -Real.log (16 / 15) := by
    rw [show (15 / 16 : ℝ) = (16 / 15)⁻¹ by norm_num, Real.log_inv]
  have hpow15 : (15 / 16 : ℝ) ^ (R - R / 2) ≤
      Real.exp (-(Real.log (16 / 15) / 2) * (R : ℝ)) := by
    have hbasepos : (0 : ℝ) < 15 / 16 := by norm_num
    have hpow_eq : (15 / 16 : ℝ) ^ (R - R / 2) =
        Real.exp (Real.log (15 / 16) * ((R - R / 2 : ℕ) : ℝ)) := by
      rw [real_pow_eq_exp_log_mul hbasepos]
    rw [hpow_eq, hlograt]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hSge hlogratpos.le
    nlinarith
  have hceil_le : 2 * Real.log 2 * cs ≤ Real.log (16 / 15) / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hcs hlog2pos.le
    have hden : Real.log 2 * (Real.log (16 / 15) / (8 * Real.log 2)) =
        Real.log (16 / 15) / 8 := by
      field_simp [hlog2pos.ne']
    rw [hden] at hmul
    linarith
  calc (2 : ℝ) ^ (M - 1) * (15 / 16 : ℝ) ^ (R - R / 2)
      ≤ Real.exp (Real.log 2 * (2 * cs * (R : ℝ))) *
          Real.exp (-(Real.log (16 / 15) / 2) * (R : ℝ)) :=
        mul_le_mul hpow2 hpow15 (pow_nonneg (by norm_num) _) (Real.exp_pos _).le
    _ = Real.exp ((Real.log 2 * (2 * cs) - Real.log (16 / 15) / 2) * (R : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (-(Real.log (16 / 15) / 4) * (R : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hcoef : Real.log 2 * (2 * cs) - Real.log (16 / 15) / 2 ≤
            Real.log (16 / 15) / 4 - Real.log (16 / 15) / 2 := by linarith
        have := mul_le_mul_of_nonneg_right hcoef hRnn
        linarith

lemma tendsto_sideSeen_sum_zero {a b cs : ℝ}
    (ha : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hcs0 : 0 < cs) (hcs : cs ≤ Real.log (16 / 15) / (8 * Real.log 2)) :
    Tendsto (fun j : ℕ =>
      ∑ l ∈ Finset.range (dyadicPow b (j + 1) + 1),
        if dyadicPow a j ≤ 2 * 2 ^ l then
          (2 : ℝ) ^ (Nat.ceil (2 * cs * ((2 ^ l : ℕ) : ℝ)) - 1) *
            (15 / 16 : ℝ) ^ ((2 ^ l : ℕ) - (2 ^ l : ℕ) / 2)
        else 0) atTop (𝓝 0) := by
  classical
  have ha0 : 0 ≤ a := ha.le
  have hb0 : 0 < b := lt_trans ha hab
  have hb0le : 0 ≤ b := hb0.le
  let c0 : ℝ := Real.log (16 / 15) / 4
  have hc0pos : 0 < c0 := by
    dsimp [c0]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 16 / 15)
    positivity
  have hexp1_le : Real.exp 1 ≤ 3 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hbound_ev : ∀ᶠ j : ℕ in atTop,
      (∑ l ∈ Finset.range (dyadicPow b (j + 1) + 1),
        if dyadicPow a j ≤ 2 * 2 ^ l then
          (2 : ℝ) ^ (Nat.ceil (2 * cs * ((2 ^ l : ℕ) : ℝ)) - 1) *
            (15 / 16 : ℝ) ^ ((2 ^ l : ℕ) - (2 ^ l : ℕ) / 2)
        else 0) ≤
      4 * Real.exp (-(2 : ℝ) * (j : ℝ)) := by
    have hgrowth := dyadicPow_growth_eventually (a := a) (C := 6 / c0)
      ha (by positivity)
    filter_upwards [hgrowth, eventually_ge_atTop (1 : ℕ)] with j hj hj1
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hR2_exp : (dyadicPow b (j + 1) : ℝ) + 1 ≤ 4 * Real.exp (j : ℝ) := by
      have hexp_pos : 0 < Real.exp (j : ℝ) := Real.exp_pos _
      have h1 : (1 : ℝ) ≤ Real.exp (j : ℝ) := by
        have := Real.exp_le_exp.mpr (by linarith : (0 : ℝ) ≤ (j : ℝ))
        rwa [Real.exp_zero] at this
      have hle := dyadicPow_le_exp_of_lt_one hb0le hb1 (j + 1)
      have hcastj : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      have hexp_split : Real.exp ((j + 1 : ℕ) : ℝ) =
          Real.exp (j : ℝ) * Real.exp 1 := by
        rw [hcastj, Real.exp_add]
      have hmul : Real.exp (j : ℝ) * Real.exp 1 ≤ 3 * Real.exp (j : ℝ) := by
        have := mul_le_mul_of_nonneg_left hexp1_le (Real.exp_pos (j : ℝ)).le
        linarith
      linarith
    have hmmin_ge : 6 * (j : ℝ) ≤ c0 * (dyadicPow a j : ℝ) := by
      have := hj
      field_simp [hc0pos.ne'] at this
      nlinarith
    have hmmin_exp : Real.exp (-(c0 * (dyadicPow a j : ℝ))) ≤
        Real.exp (-(6 * (j : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      linarith
    have hmmin_exp2 : Real.exp (-(c0 * (dyadicPow a j : ℝ) / 2)) ≤
        Real.exp (-(3 * (j : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      linarith
    have hterm : ∀ l ∈ Finset.range (dyadicPow b (j + 1) + 1),
        (if dyadicPow a j ≤ 2 * 2 ^ l then
          (2 : ℝ) ^ (Nat.ceil (2 * cs * ((2 ^ l : ℕ) : ℝ)) - 1) *
            (15 / 16 : ℝ) ^ ((2 ^ l : ℕ) - (2 ^ l : ℕ) / 2)
        else 0) ≤
          Real.exp (-(c0 * (dyadicPow a j : ℝ) / 2)) := by
      intro l hl
      by_cases hcond : dyadicPow a j ≤ 2 * 2 ^ l
      · simp only [hcond, ↓reduceIte]
        let R : ℕ := 2 ^ l
        have hR_pos : 1 ≤ R := by dsimp [R]; exact Nat.succ_le_of_lt (pow_pos (by norm_num) l)
        have hRx : (dyadicPow a j : ℝ) ≤ 2 * (R : ℝ) := by
          exact_mod_cast hcond
        have hRge : (dyadicPow a j : ℝ) / 2 ≤ (R : ℝ) := by linarith
        have h1 := sideSeen_term_le_exp R hcs0 hcs hR_pos
        have h2 : Real.exp (-(c0) * (R : ℝ)) ≤
            Real.exp (-(c0 * (dyadicPow a j : ℝ) / 2)) := by
          refine Real.exp_le_exp.mpr ?_
          have hmul := mul_le_mul_of_nonneg_left hRge hc0pos.le
          linarith
        exact le_trans h1 h2
      · simp only [hcond, ↓reduceIte]
        exact (Real.exp_pos _).le
    have hsum_le : (∑ l ∈ Finset.range (dyadicPow b (j + 1) + 1),
        if dyadicPow a j ≤ 2 * 2 ^ l then
          (2 : ℝ) ^ (Nat.ceil (2 * cs * ((2 ^ l : ℕ) : ℝ)) - 1) *
            (15 / 16 : ℝ) ^ ((2 ^ l : ℕ) - (2 ^ l : ℕ) / 2)
        else 0) ≤
        (dyadicPow b (j + 1) + 1 : ℕ) * Real.exp (-(c0 * (dyadicPow a j : ℝ) / 2)) := by
      calc _ ≤ ∑ l ∈ Finset.range (dyadicPow b (j + 1) + 1),
            Real.exp (-(c0 * (dyadicPow a j : ℝ) / 2)) :=
          Finset.sum_le_sum hterm
        _ = ((Finset.range (dyadicPow b (j + 1) + 1)).card : ℝ) *
            Real.exp (-(c0 * (dyadicPow a j : ℝ) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((dyadicPow b (j + 1) + 1 : ℕ) : ℝ) *
            Real.exp (-(c0 * (dyadicPow a j : ℝ) / 2)) := by
          rw [Finset.card_range]
    have hsum_le2 : (∑ l ∈ Finset.range (dyadicPow b (j + 1) + 1),
        if dyadicPow a j ≤ 2 * 2 ^ l then
          (2 : ℝ) ^ (Nat.ceil (2 * cs * ((2 ^ l : ℕ) : ℝ)) - 1) *
            (15 / 16 : ℝ) ^ ((2 ^ l : ℕ) - (2 ^ l : ℕ) / 2)
        else 0) ≤
        ((dyadicPow b (j + 1) : ℝ) + 1) *
            Real.exp (-(c0 * (dyadicPow a j : ℝ) / 2)) := by
      refine hsum_le.trans ?_
      have : ((dyadicPow b (j + 1) + 1 : ℕ) : ℝ) =
          (dyadicPow b (j + 1) : ℝ) + 1 := by
        push_cast; rfl
      rw [this]
    have hfac_le : ((dyadicPow b (j + 1) : ℝ) + 1) *
          Real.exp (-(c0 * (dyadicPow a j : ℝ) / 2)) ≤
        (4 * Real.exp (j : ℝ)) * Real.exp (-(3 * (j : ℝ))) :=
      mul_le_mul hR2_exp hmmin_exp2 (Real.exp_pos _).le (by positivity)
    have hexp_eq : (4 * Real.exp (j : ℝ)) * Real.exp (-(3 * (j : ℝ))) =
        4 * Real.exp (-(2 : ℝ) * (j : ℝ)) := by
      calc (4 * Real.exp (j : ℝ)) * Real.exp (-(3 * (j : ℝ)))
          = 4 * (Real.exp (j : ℝ) * Real.exp (-(3 * (j : ℝ)))) := by ring
        _ = 4 * Real.exp ((j : ℝ) + (-(3 * (j : ℝ)))) := by rw [← Real.exp_add]
        _ = 4 * Real.exp (-(2 : ℝ) * (j : ℝ)) := by
            congr 2
            ring
    exact hsum_le2.trans (hfac_le.trans_eq hexp_eq)
  have hzero : Tendsto (fun j : ℕ => 4 * Real.exp (-(2 : ℝ) * (j : ℝ)))
      atTop (𝓝 0) := by
    have h :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ) (2 : ℝ) (by norm_num)).comp
        tendsto_natCast_atTop_atTop
    have h' : Tendsto (fun j : ℕ => Real.exp (-(2 : ℝ) * (j : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using h
    simpa [mul_comm] using h'.const_mul 4
  have hnonneg_ev : ∀ᶠ j : ℕ in atTop, 0 ≤
      ∑ l ∈ Finset.range (dyadicPow b (j + 1) + 1),
        if dyadicPow a j ≤ 2 * 2 ^ l then
          (2 : ℝ) ^ (Nat.ceil (2 * cs * ((2 ^ l : ℕ) : ℝ)) - 1) *
            (15 / 16 : ℝ) ^ ((2 ^ l : ℕ) - (2 ^ l : ℕ) / 2)
        else 0 := by
    filter_upwards with j
    refine Finset.sum_nonneg fun l _ => ?_
    split_ifs
    · positivity
    · norm_num
  exact squeeze_zero' hnonneg_ev hbound_ev hzero

lemma mem_sideEvents_of_good
    {U : List ℕ → ℕ → UrnState × ℕ} (hU : ValidUrnArray U)
    {n H m_min R2 Mhi R0 : ℕ} {c0 c1 : ℝ}
    (hm_min_pos : 0 < m_min)
    (hrootUnb : ∃ j : ℕ, m_min ≤ urnPosCount (U []) j)
    (hdepth : walkerDepth (simTBRW U n) < H)
    (hnotFew : ¬ rootLoopCount (simTBRW U) n < rootStopIndex U m_min)
    (hnotUpper : ¬ rootStopIndex U Mhi ≤ rootLoopCount (simTBRW U) n)
    (hUrnGood : UrnGood (U []))
    (hExtra : depthStep3BGood R0 c1 R2 Mhi (U []))
    (hseen : ∀ b : Bool, ∀ m ∈ Finset.Icc m_min R2,
      c0 * (m : ℝ) ≤ ((urnSeenSide b (U []) m).card : ℝ)) :
    U ∈ (⋃ t ∈ Finset.range (n + 1),
          ⋃ m ∈ Finset.Icc m_min R2,
            depthSideEvent true n (depthStopKFun Mhi) H m_min R2 c0
              (depthStep3BGood R0 c1 R2 Mhi) t m) ∪
        (⋃ t ∈ Finset.range (n + 1),
          ⋃ m ∈ Finset.Icc m_min R2,
            depthSideEvent false n (depthStopKFun Mhi) H m_min R2 c0
              (depthStep3BGood R0 c1 R2 Mhi) t m) := by
  classical
  have hltUpper : rootLoopCount (simTBRW U) n < rootStopIndex U Mhi :=
    Nat.lt_of_not_ge hnotUpper
  have hm_ge : m_min ≤ rootVisitCount U n := by
    have hkpos : 1 ≤ rootStopIndex U m_min :=
      rootStopIndex_pos_of_unbounded hm_min_pos hrootUnb
    have hle : rootStopIndex U m_min ≤ rootLoopCount (simTBRW U) n :=
      Nat.le_of_not_gt hnotFew
    exact rootVisitCount_ge_of_rootLoop_ge_rootStop hU hkpos hle
  have hm_le : rootVisitCount U n ≤ R2 := by
    have hZeroLe : urnZeroTime (U []) (urnStopIndex (U []) Mhi) ≤
        (R2 : WithTop ℕ) := hExtra.2
    exact rootVisitCount_lt_of_rootLoop_lt_rootStop hU hZeroLe hltUpper
  let w := (simTrace U n).addr (simTrace U n).tbrw.2.2.val
  have hside_exists : U ∈ (⋃ t ∈ Finset.range (n + 1),
          ⋃ m ∈ Finset.Icc m_min R2,
            depthSideEvent true n (depthStopKFun Mhi) H m_min R2 c0
              (depthStep3BGood R0 c1 R2 Mhi) t m) ∨
      U ∈ (⋃ t ∈ Finset.range (n + 1),
          ⋃ m ∈ Finset.Icc m_min R2,
            depthSideEvent false n (depthStopKFun Mhi) H m_min R2 c0
              (depthStep3BGood R0 c1 R2 Mhi) t m) := by
    by_cases hside : isSide true w
    · have hclosed : ¬ isSide false w := by
        intro hf
        exact not_isSide_true_and_false w ⟨hside, hf⟩
      right
      have hgood : depthRootGood false m_min R2 c0
          (depthStep3BGood R0 c1 R2 Mhi) (U []) :=
        ⟨hUrnGood, hExtra, hseen false⟩
      exact mem_depthSideEvent_union_of_good (U := U) hU false hclosed hltUpper
        hdepth hm_ge hm_le hgood
    · left
      have hgood : depthRootGood true m_min R2 c0
          (depthStep3BGood R0 c1 R2 Mhi) (U []) :=
        ⟨hUrnGood, hExtra, hseen true⟩
      exact mem_depthSideEvent_union_of_good (U := U) hU true hside hltUpper
        hdepth hm_ge hm_le hgood
  exact hside_exists

lemma depth_side_union_le_concrete
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (b : Bool)
    (n H m_min R2 Mhi R0 : ℕ) (c0 c1 : ℝ) (M : ℕ) {Breal C Cmass : ℝ}
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    {m : ℝ} (hmean : (leafMean ν).toReal = m) (hmean_top : leafMean ν ≠ ⊤)
    (hm : 0 < m) {t : ℝ} (ht : 1 ≤ t) (hCge1 : 1 ≤ C)
    (hrow : ∀ (d i : ℕ),
      (∑' k : ℕ, (k : ℝ≥0∞) * urnMatrixPow ρ hρ ν d i k) ≤
        ENNReal.ofReal (C * t ^ i))
    (hR0R2 : R0 ≤ R2) (hR01 : 1 ≤ R0)
    (hc1 : 0 < c1) (hη : (t - 1) / c1 < 1)
    (hCmass_nn : 0 ≤ Cmass)
    (hCmass_big : 2 * m ≤ (1 - (t - 1) / c1) * Cmass)
    (hCmass_base : (R0 : ℝ) * m * (1 + (t - 1) / ρ) ^ R0 ≤ Cmass * (R0 : ℝ))
    (hc0 : 0 < c0) (hc0le : c0 ≤ 1) (Y0 : ℕ)
    (hY0 : 2 ≤ c0 * ((Y0 : ℝ) + 1))
    (hM : (M : ℝ) ≤ c0 / 2 * (m_min : ℝ))
    (hB_nonneg : 0 ≤ Breal)
    (hUniform : ∀ y : Fin M → ℕ, (∀ j, 1 ≤ y j) → (∀ j, y j ≤ Y0) →
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∏ j : Fin M,
            ‖MeasureTheory.charFun
              ((bpTrajectory ρ hρ ν (y j)).map
                (fun Z => (bpTotalSum Z : ℝ))) θ‖ ≤ Breal) :
    let μU := urnArrayMeasure ρ hρ ν
    μU.real (⋃ t ∈ Finset.range (n + 1),
        ⋃ m0 ∈ Finset.Icc m_min R2,
          depthSideEvent b n (depthStopKFun Mhi) H m_min R2 c0
            (depthStep3BGood R0 c1 R2 Mhi) t m0) ≤
      Breal * (1 + 2 * C * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) *
        (Cmass * (R2 : ℝ))) := by
  classical
  intro μU
  let kFun := depthStopKFun Mhi
  let Extra := depthStep3BGood R0 c1 R2 Mhi
  have hkFun : Measurable kFun := measurable_depthStopKFun Mhi
  have hExtra : MeasurableSet {x : ℕ → UrnState × ℕ | Extra x} :=
    measurableSet_depthStep3BGood R0 c1 R2 Mhi
  have hunion := depth_side_union_le (ρ := ρ) hρ ν b n kFun hkFun H m_min R2 Y0
    c0 Extra hExtra M hc0 hc0le hY0 hM (Breal := Breal) hB_nonneg hUniform
  have hsum_eq := sum_depthRootCandSet_real_eq_lintegral (ρ := ρ) hρ ν b n kFun
    hkFun H m_min R2 c0 Extra hExtra
  have hint_le := lintegral_candTimes_good_le (ρ := ρ) hρ ν b n H m_min R2 Mhi R0
    c0 c1 C Cmass hν_summ hρν hmean hmean_top hm ht hCge1 hrow hR0R2 hR01
    hc1 hη hCmass_nn hCmass_big hCmass_base
  have hint_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hint_le
  have hsum_le : (∑ s ∈ Finset.range (n + 1),
        ((urnTrajectory ρ hρ ν).prod
          (Measure.infinitePi fun _ : RestIdx b => urnTrajectory ρ hρ ν)).real
          (depthRootCandSet b n kFun H m_min R2 c0 Extra s))
      ≤ 1 + 2 * C * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) *
        (Cmass * (R2 : ℝ)) := by
    calc (∑ s ∈ Finset.range (n + 1),
        ((urnTrajectory ρ hρ ν).prod
          (Measure.infinitePi fun _ : RestIdx b => urnTrajectory ρ hρ ν)).real
          (depthRootCandSet b n kFun H m_min R2 c0 Extra s))
        = (∫⁻ U : List ℕ → ℕ → UrnState × ℕ,
            ({U | depthRootGood b m_min R2 c0 Extra (U [])}.indicator
              (fun _ => (1 : ℝ≥0∞)) U) *
              ((candTimes b U n (kFun (U [])) H m_min).card : ℝ≥0∞)
            ∂(urnArrayMeasure ρ hρ ν)).toReal := hsum_eq
      _ ≤ (ENNReal.ofReal
            (1 + 2 * C * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) *
              (Cmass * (R2 : ℝ)))).toReal := hint_toReal
      _ = 1 + 2 * C * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) *
            (Cmass * (R2 : ℝ)) := by
          rw [ENNReal.toReal_ofReal]
          have hCnn : 0 ≤ C := le_trans zero_le_one hCge1
          have hc1inv : 0 ≤ 1 / c1 := by positivity
          have hHnn : 0 ≤ (((H + 1 : ℕ)) : ℝ) := Nat.cast_nonneg _
          have hR2nn : 0 ≤ (R2 : ℝ) := Nat.cast_nonneg _
          positivity
  calc μU.real (⋃ t ∈ Finset.range (n + 1),
        ⋃ m0 ∈ Finset.Icc m_min R2,
          depthSideEvent b n kFun H m_min R2 c0 Extra t m0)
      ≤ Breal * ∑ t ∈ Finset.range (n + 1),
          ((urnTrajectory ρ hρ ν).prod
            (Measure.infinitePi fun _ : RestIdx b => urnTrajectory ρ hρ ν)).real
            (depthRootCandSet b n kFun H m_min R2 c0 Extra t) := hunion
    _ ≤ Breal * (1 + 2 * C * (1 + 1 / c1) * (((H + 1 : ℕ)) : ℝ) *
        (Cmass * (R2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le hB_nonneg

lemma few_visits_bad_measure_le
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ) (δ : ℝ)
    (hν_summ : Summable fun j : ℕ => (j : ℝ) * (ν j).toReal)
    (hρν : (∑' j : ℕ, (j : ℝ) * (ν j).toReal) < ρ)
    (j : ℕ) :
    let μU := urnArrayMeasure ρ hρ ν
    let Mlow := dyadicPow (1 / 2 - 2 * δ) j
    let Dlow := dyadicPow (1 / 2 - δ / 2) j
    μU.real {U : List ℕ → ℕ → UrnState × ℕ |
      rootLoopCount (simTBRW U) (2 ^ j) < rootStopIndex U Mlow} ≤
      μU.real {U | simBP U (rootStopIndex U Mlow) Dlow ≠ []} +
      μU.real {U | (2 ^ j : ℕ) < rootStopIndex U Mlow +
        2 * ∑ d ∈ Finset.range Dlow,
          (simBP U (rootStopIndex U Mlow) d).sum} := by
  classical
  intro μU Mlow Dlow
  let μroot := urnTrajectory ρ hρ ν
  let μnr := Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} =>
    urnTrajectory ρ hρ ν
  let F1a : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | simBP U (rootStopIndex U Mlow) Dlow ≠ []}
  let F1b : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | (2 ^ j : ℕ) < rootStopIndex U Mlow +
      2 * ∑ d ∈ Finset.range Dlow,
        (simBP U (rootStopIndex U Mlow) d).sum}
  let BadValid : Set (List ℕ → ℕ → UrnState × ℕ) := {U | ¬ ValidUrnArray U}
  let Bad : Set (List ℕ → ℕ → UrnState × ℕ) :=
    {U | rootLoopCount (simTBRW U) (2 ^ j) < rootStopIndex U Mlow}
  have hprobU : IsProbabilityMeasure μU := by
    dsimp [μU]; infer_instance
  have hBadValid : μU BadValid = 0 := by
    have h := ae_validUrnArray (ρ := ρ) hρ (ν := ν) hν_summ hρν
    rw [ae_iff] at h
    simpa [BadValid, μU] using h
  have hsub : Bad ⊆ (F1a ∪ F1b ∪ BadValid) := by
    intro U hU
    by_cases hvalid : ValidUrnArray U
    · by_cases h1 : U ∈ F1a
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : U ∈ F1b
        · exact Or.inl (Or.inr h2)
        · have hnil : simBP U (rootStopIndex U Mlow) Dlow = [] := by
            by_contra hne
            exact h1 hne
          have hle_sum : rootStopIndex U Mlow +
              2 * ∑ d ∈ Finset.range Dlow,
                (simBP U (rootStopIndex U Mlow) d).sum ≤ 2 ^ j := by
            have hnot := h2
            simp only [F1b, Set.mem_ofPred_eq, not_lt] at hnot
            exact hnot
          have hbad_lt : rootLoopCount (simTBRW U) (2 ^ j) <
              rootStopIndex U Mlow := hU
          have htime := simTBRW_rootLoopTime_le_of_simBP_eq_nil hvalid
            (rootStopIndex U Mlow) Dlow hnil
          obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htime.1
          have ht_untop : (rootLoopTime (simTBRW U) (rootStopIndex U Mlow)).untopD 0 = t := by
            rw [← ht]; rfl
          have ht_le : t ≤ rootStopIndex U Mlow +
              2 * ∑ d ∈ Finset.range Dlow,
                (simBP U (rootStopIndex U Mlow) d).sum := by
            rw [← ht_untop]; exact htime.2
          have ht_le_n : t ≤ 2 ^ j := le_trans ht_le hle_sum
          have hτle : rootLoopTime (simTBRW U) (rootStopIndex U Mlow) ≤
              ((2 ^ j : ℕ) : WithTop ℕ) := by
            rw [← ht]
            exact WithTop.coe_le_coe.mpr ht_le_n
          have hge : rootStopIndex U Mlow ≤ rootLoopCount (simTBRW U) (2 ^ j) :=
            rootLoopCount_ge_of_rootLoopTime_le hτle
          exact absurd hbad_lt (not_lt.mpr hge)
    · exact Or.inr hvalid
  have hmeas : μU.real Bad ≤ μU.real (F1a ∪ F1b ∪ BadValid) :=
    measureReal_mono hsub (measure_ne_top μU _)
  have hdecomp : μU.real (F1a ∪ F1b ∪ BadValid) ≤
      μU.real F1a + μU.real F1b := by
    have hBadReal : μU.real BadValid = 0 := by
      rw [measureReal_def, hBadValid]
      simp
    have h1 : μU.real (F1a ∪ F1b ∪ BadValid) ≤
        μU.real (F1a ∪ F1b) + μU.real BadValid := measureReal_union_le _ _
    rw [hBadReal, add_zero] at h1
    have h2 : μU.real (F1a ∪ F1b) ≤ μU.real F1a + μU.real F1b :=
      measureReal_union_le _ _
    exact h1.trans h2
  have hFa : μU.real F1a = μU.real {U : List ℕ → ℕ → UrnState × ℕ |
      simBP U (rootStopIndex U Mlow) Dlow ≠ []} := rfl
  have hFb : μU.real F1b = μU.real {U : List ℕ → ℕ → UrnState × ℕ |
      (2 ^ j : ℕ) < rootStopIndex U Mlow +
        2 * ∑ d ∈ Finset.range Dlow,
          (simBP U (rootStopIndex U Mlow) d).sum} := rfl
  calc μU.real Bad
      ≤ μU.real (F1a ∪ F1b ∪ BadValid) := hmeas
    _ ≤ μU.real F1a + μU.real F1b := hdecomp
    _ = _ := by rw [hFa, hFb]

lemma few_visits_bad_tendsto_zero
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
    Tendsto (fun j : ℕ =>
      (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ |
          rootLoopCount (simTBRW U) (2 ^ j) <
            rootStopIndex U (dyadicPow (1 / 2 - 2 * δ) j)})
      atTop (𝓝 0) := by
  classical
  let μU := urnArrayMeasure ρ hρ ν
  let a : ℕ → ℝ := fun j : ℕ =>
    μU.real {U : List ℕ → ℕ → UrnState × ℕ |
      simBP U (rootStopIndex U (dyadicPow (1 / 2 - 2 * δ) j))
        (dyadicPow (1 / 2 - δ / 2) j) ≠ []}
  have hsuma : Summable a := by
    simpa [a, μU] using
      dyadic_F1a_summable ρ hρ ν hν0 hmean hsecond hmean_top hsecond_top
        hm hcrit hν_summ hρν hαt ht1m htsq htge1 hc1pos htc1 hc1m hδ hδlt
  let b := fun j : ℕ =>
    μU.real {U : List ℕ → ℕ → UrnState × ℕ |
      (2 : ℕ) ^ j < rootStopIndex U (dyadicPow (1 / 2 - 2 * δ) j) +
        2 * ∑ d ∈ Finset.range (dyadicPow (1 / 2 - δ / 2) j),
          (simBP U (rootStopIndex U (dyadicPow (1 / 2 - 2 * δ) j)) d).sum}
  have hsumb : Summable b := by
    simpa [b, μU] using
      dyadic_F1b_summable ρ hρ ν hν0 hmean hsecond hmean_top hsecond_top
        hm hcrit hν_summ hρν hαt ht1m htsq htge1 hc1pos htc1 hc1m hδ hδlt
  have hbound : ∀ j : ℕ,
      μU.real {U : List ℕ → ℕ → UrnState × ℕ |
        rootLoopCount (simTBRW U) (2 ^ j) <
          rootStopIndex U (dyadicPow (1 / 2 - 2 * δ) j)} ≤ a j + b j := by
    intro j
    have h := few_visits_bad_measure_le ρ hρ ν δ hν_summ hρν j
    simpa [a, b, μU] using h
  have hzero : Tendsto (fun j : ℕ => a j + b j) atTop (𝓝 0) := by
    have h := hsuma.add hsumb
    simpa using h.tendsto_atTop_zero
  exact squeeze_zero' (Eventually.of_forall fun j => measureReal_nonneg) 
    (Eventually.of_forall hbound) hzero

set_option maxHeartbeats 2000000 in
lemma main_term_tendsto_zero
    (δ : ℝ) (hδ : 0 < δ) (hδlt : δ < 1 / 32)
    {cside c0R c1 C Cint m η qtail : ℝ}
    (hcside0 : 0 < cside) (hcside_le1 : cside ≤ 1)
    (hc0R : 0 < c0R) (hc1 : 0 < c1) (hC : 0 < C) (hCint : 0 < Cint)
    (hm : 0 < m) (h1η : 0 < 1 - η) (hqt : 1 < qtail)
    (hrate : Real.log qtail * c0R ≤ Real.log 2 * δ / 8) :
    let Mlow : ℕ → ℕ := fun j => dyadicPow (1 / 2 - 2 * δ) j
    let Mcard : ℕ → ℕ := fun j =>
      Nat.floor (cside / 2 * (Mlow j : ℝ))
    let Hseq : ℕ → ℕ := fun j => 4 * dyadicPow (1 / 2 - 16 * δ) j
    let R2hi : ℕ → ℕ := fun j => dyadicPow (1 / 2 + 3 * δ) (j + 1)
    let R0 : ℕ → ℕ := fun j =>
      Nat.floor (c0R * ((j + 1 : ℕ) : ℝ)) + 1
    let Cmass : ℕ → ℝ := fun j =>
      max (2 * m / (1 - η)) (max 1 (m * qtail ^ (R0 j)))
    Tendsto (fun j : ℕ =>
      (Cint * (Real.log (Mcard j : ℝ)) ^ 26 / (Mcard j : ℝ) ^ 2) *
        (1 + 2 * C * (1 + 1 / c1) * (((Hseq j + 1 : ℕ)) : ℝ) *
          (Cmass j * (R2hi j : ℝ))))
      atTop (𝓝 0) := by
  classical
  intro Mlow Mcard Hseq R2hi R0 Cmass
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha_low_pos : 0 < (1 / 2 - 2 * δ : ℝ) := by linarith
  have ha_low0 : 0 ≤ (1 / 2 - 2 * δ : ℝ) := ha_low_pos.le
  have haH_pos : 0 < (1 / 2 - 16 * δ : ℝ) := by linarith
  have haH0 : 0 ≤ (1 / 2 - 16 * δ : ℝ) := haH_pos.le
  have haR2_pos : 0 < (1 / 2 + 3 * δ : ℝ) := by linarith
  have haR2_0 : 0 ≤ (1 / 2 + 3 * δ : ℝ) := haR2_pos.le
  have haR2_lt1 : (1 / 2 + 3 * δ : ℝ) < 1 := by linarith
  have ha_low_lt1 : (1 / 2 - 2 * δ : ℝ) < 1 := by linarith
  let Aconst : ℝ := 2 * m / (1 - η)
  have hAnn : 0 ≤ Aconst := by dsimp [Aconst]; positivity
  let Bconst : ℝ := max Aconst (max 1 (m * Real.exp (Real.log qtail * (c0R + 1))))
  have hBnn : 0 ≤ Bconst := le_trans hAnn (le_max_left _ _)
  have hBge1 : (1 : ℝ) ≤ Bconst := by
    have hmax1 : (1 : ℝ) ≤ max 1 (m * Real.exp (Real.log qtail * (c0R + 1))) :=
      le_max_left _ _
    have hmax2 : max 1 (m * Real.exp (Real.log qtail * (c0R + 1))) ≤ Bconst := by
      dsimp [Bconst]
      exact le_max_right _ _
    exact le_trans hmax1 hmax2
  have hBpos : 0 < Bconst := by linarith
  have hqt_pos : 0 < qtail := lt_of_lt_of_le zero_lt_one hqt.le
  have hlogqt_pos : 0 < Real.log qtail := Real.log_pos hqt
  let kexp : ℝ := Real.log 2 * δ / 8
  have hkexp_pos : 0 < kexp := by dsimp [kexp]; positivity
  have hR0_bound : ∀ j : ℕ,
      (R0 j : ℝ) ≤ c0R * (j : ℝ) + (c0R + 1) := by
    intro j
    have hfloor : (Nat.floor (c0R * ((j + 1 : ℕ) : ℝ)) : ℝ) ≤
        c0R * ((j + 1 : ℕ) : ℝ) :=
      Nat.floor_le (mul_nonneg hc0R.le (Nat.cast_nonneg _))
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    dsimp [R0]
    push_cast
    rw [hcast] at hfloor
    linarith
  have hqtail_pow_le : ∀ j : ℕ,
      qtail ^ (R0 j) ≤
        Real.exp (Real.log qtail * (c0R + 1)) * Real.exp (kexp * (j : ℝ)) := by
    intro j
    have harg_le : Real.log qtail * (R0 j : ℝ) ≤
        Real.log qtail * (c0R * (j : ℝ) + (c0R + 1)) :=
      mul_le_mul_of_nonneg_left (hR0_bound j) hlogqt_pos.le
    have hsplit : Real.exp (Real.log qtail * (c0R * (j : ℝ) + (c0R + 1))) =
        Real.exp (Real.log qtail * (c0R + 1)) *
          Real.exp (Real.log qtail * c0R * (j : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hratej : Real.log qtail * c0R * (j : ℝ) ≤ kexp * (j : ℝ) := by
      have := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg j)
      dsimp [kexp]
      nlinarith
    calc qtail ^ (R0 j)
        = Real.exp (Real.log qtail * (R0 j : ℝ)) := by
            rw [real_pow_eq_exp_log_mul hqt_pos]
      _ ≤ Real.exp (Real.log qtail * (c0R * (j : ℝ) + (c0R + 1))) :=
            Real.exp_le_exp.mpr harg_le
      _ = Real.exp (Real.log qtail * (c0R + 1)) *
            Real.exp (Real.log qtail * c0R * (j : ℝ)) := hsplit
      _ ≤ Real.exp (Real.log qtail * (c0R + 1)) * Real.exp (kexp * (j : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hratej)
              (Real.exp_pos _).le
  have hCmass_le : ∀ j : ℕ,
      Cmass j ≤ Bconst * Real.exp (kexp * (j : ℝ)) := by
    intro j
    have hexp_ge1 : 1 ≤ Real.exp (kexp * (j : ℝ)) := by
      have harg : 0 ≤ kexp * (j : ℝ) :=
        mul_nonneg hkexp_pos.le (Nat.cast_nonneg j)
      have := Real.exp_le_exp.mpr harg
      simpa using this
    have hBle : Bconst ≤ Bconst * Real.exp (kexp * (j : ℝ)) := by
      calc Bconst = Bconst * 1 := (mul_one _).symm
        _ ≤ Bconst * Real.exp (kexp * (j : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_ge1 hBnn
    have hA_le : Aconst ≤ Bconst * Real.exp (kexp * (j : ℝ)) :=
      le_trans (le_max_left _ _) hBle
    have h1_le : (1 : ℝ) ≤ Bconst * Real.exp (kexp * (j : ℝ)) := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ Bconst * Real.exp (kexp * (j : ℝ)) :=
            mul_le_mul hBge1 hexp_ge1 zero_le_one hBnn
    have hmq_le : m * qtail ^ (R0 j) ≤ Bconst * Real.exp (kexp * (j : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left (hqtail_pow_le j) hm.le
      have hfac_le : m * Real.exp (Real.log qtail * (c0R + 1)) ≤ Bconst := by
        have hinner : m * Real.exp (Real.log qtail * (c0R + 1)) ≤
            max 1 (m * Real.exp (Real.log qtail * (c0R + 1))) := le_max_right _ _
        have hmid : max 1 (m * Real.exp (Real.log qtail * (c0R + 1))) ≤ Bconst := by
          dsimp [Bconst]
          exact le_max_right _ _
        exact le_trans hinner hmid
      calc m * qtail ^ (R0 j)
          ≤ m * (Real.exp (Real.log qtail * (c0R + 1)) *
              Real.exp (kexp * (j : ℝ))) := hmul
        _ = (m * Real.exp (Real.log qtail * (c0R + 1))) *
              Real.exp (kexp * (j : ℝ)) := by ring
        _ ≤ Bconst * Real.exp (kexp * (j : ℝ)) :=
            mul_le_mul_of_nonneg_right hfac_le (Real.exp_pos _).le
    dsimp [Cmass]
    exact max_le hA_le (max_le h1_le hmq_le)
  have hH_le : ∀ j : ℕ,
      (((Hseq j + 1 : ℕ)) : ℝ) ≤
        8 * Real.exp (Real.log 2 * (1 / 2 - 16 * δ) * (j : ℝ)) := by
    intro j
    have hdyad1 : 1 ≤ dyadicPow (1 / 2 - 16 * δ) j :=
      Nat.succ_le_of_lt (dyadicPow_pos _ j)
    have hnat : Hseq j + 1 ≤ 8 * dyadicPow (1 / 2 - 16 * δ) j := by
      dsimp [Hseq]
      omega
    have hreal : (((Hseq j + 1 : ℕ)) : ℝ) ≤
        8 * (dyadicPow (1 / 2 - 16 * δ) j : ℝ) := by exact_mod_cast hnat
    refine hreal.trans ?_
    exact mul_le_mul_of_nonneg_left (dyadicPow_le_exp haH0 j) (by norm_num)
  have hR2_le : ∀ j : ℕ,
      (R2hi j : ℝ) ≤ 4 * Real.exp (Real.log 2 * (1 / 2 + 3 * δ) * (j : ℝ)) := by
    intro j
    have h := dyadicPow_le_exp haR2_0 (j + 1)
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    have hsplit : Real.exp (Real.log 2 * (1 / 2 + 3 * δ) * ((j + 1 : ℕ) : ℝ)) =
        Real.exp (Real.log 2 * (1 / 2 + 3 * δ) * (j : ℝ)) *
          Real.exp (Real.log 2 * (1 / 2 + 3 * δ)) := by
      rw [hcast, ← Real.exp_add]
      congr 1
      ring
    have hcoef_lt1 : Real.log 2 * (1 / 2 + 3 * δ) < 1 := by
      have hlog2le : Real.log 2 ≤ 1 := log_two_lt_one_local.le
      have hmul : Real.log 2 * (1 / 2 + 3 * δ) ≤
          1 * (1 / 2 + 3 * δ) :=
        mul_le_mul_of_nonneg_right hlog2le haR2_0
      linarith
    have hcoef_le : Real.exp (Real.log 2 * (1 / 2 + 3 * δ)) ≤ 4 := by
      have h1 : Real.exp (Real.log 2 * (1 / 2 + 3 * δ)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr hcoef_lt1.le
      have h2 : Real.exp 1 ≤ 3 := by
        have := Real.exp_one_lt_d9
        linarith
      linarith
    have hbase : (R2hi j : ℝ) ≤
        Real.exp (Real.log 2 * (1 / 2 + 3 * δ) * ((j + 1 : ℕ) : ℝ)) := by
      simpa [R2hi] using h
    rw [hsplit] at hbase
    calc (R2hi j : ℝ)
        ≤ Real.exp (Real.log 2 * (1 / 2 + 3 * δ) * (j : ℝ)) *
            Real.exp (Real.log 2 * (1 / 2 + 3 * δ)) := hbase
      _ ≤ Real.exp (Real.log 2 * (1 / 2 + 3 * δ) * (j : ℝ)) * 4 :=
            mul_le_mul_of_nonneg_left hcoef_le (Real.exp_pos _).le
      _ = 4 * Real.exp (Real.log 2 * (1 / 2 + 3 * δ) * (j : ℝ)) := by ring
  let Lcoef : ℝ := Real.log 2 * (1 / 2 - 16 * δ) +
    Real.log 2 * (1 / 2 + 3 * δ) + kexp
  have hLcoef_pos : 0 < Lcoef := by
    have h1 : 0 < Real.log 2 * (1 / 2 - 16 * δ) :=
      mul_pos hlog2pos haH_pos
    have h2 : 0 < Real.log 2 * (1 / 2 + 3 * δ) :=
      mul_pos hlog2pos haR2_pos
    dsimp [Lcoef]
    linarith
  have hAlg_le : ∀ j : ℕ,
      1 + 2 * C * (1 + 1 / c1) * (((Hseq j + 1 : ℕ)) : ℝ) *
        (Cmass j * (R2hi j : ℝ)) ≤
      (1 + 2 * C * (1 + 1 / c1) * 32 * Bconst) *
        Real.exp (Lcoef * (j : ℝ)) := by
    intro j
    have hKnn : 0 ≤ 2 * C * (1 + 1 / c1) := by
      have hc1inv : 0 ≤ 1 / c1 := by positivity
      positivity
    have hexp_ge1 : 1 ≤ Real.exp (Lcoef * (j : ℝ)) := by
      have harg : 0 ≤ Lcoef * (j : ℝ) :=
        mul_nonneg hLcoef_pos.le (Nat.cast_nonneg j)
      have := Real.exp_le_exp.mpr harg
      simpa using this
    have hCmass_nn' : 0 ≤ Cmass j := by
      dsimp [Cmass]
      exact le_trans hAnn (le_max_left _ _)
    have hHprod_nn : 0 ≤ (((Hseq j + 1 : ℕ)) : ℝ) *
        (Cmass j * (R2hi j : ℝ)) := by
      have hR2nn : 0 ≤ (R2hi j : ℝ) := Nat.cast_nonneg _
      positivity
    have hprod_bound : (((Hseq j + 1 : ℕ)) : ℝ) *
        (Cmass j * (R2hi j : ℝ)) ≤
        32 * Bconst * Real.exp (Lcoef * (j : ℝ)) := by
      let E1 : ℝ := Real.exp (Real.log 2 * (1 / 2 - 16 * δ) * (j : ℝ))
      let E2 : ℝ := Real.exp (Real.log 2 * (1 / 2 + 3 * δ) * (j : ℝ))
      let E3 : ℝ := Real.exp (kexp * (j : ℝ))
      have hstep1 : (((Hseq j + 1 : ℕ)) : ℝ) ≤ 8 * E1 := hH_le j
      have hstep2 : Cmass j ≤ Bconst * E3 := hCmass_le j
      have hstep3 : (R2hi j : ℝ) ≤ 4 * E2 := hR2_le j
      have hCR : Cmass j * (R2hi j : ℝ) ≤ (Bconst * E3) * (4 * E2) := by
        refine mul_le_mul hstep2 hstep3 ?_ ?_
        · exact Nat.cast_nonneg _
        · positivity
      have hprod1 : (((Hseq j + 1 : ℕ)) : ℝ) *
          (Cmass j * (R2hi j : ℝ)) ≤ (8 * E1) * ((Bconst * E3) * (4 * E2)) := by
        refine mul_le_mul hstep1 hCR ?_ ?_
        · positivity
        · positivity
      refine hprod1.trans_eq ?_
      have hEeq : E1 * E3 * E2 = Real.exp (Lcoef * (j : ℝ)) := by
        dsimp [E1, E2, E3, Lcoef]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc (8 * E1) * ((Bconst * E3) * (4 * E2))
          = 32 * Bconst * (E1 * E3 * E2) := by ring
        _ = 32 * Bconst * Real.exp (Lcoef * (j : ℝ)) := by rw [hEeq]
    have hKprod : (2 * C * (1 + 1 / c1)) *
          ((((Hseq j + 1 : ℕ)) : ℝ) * (Cmass j * (R2hi j : ℝ))) ≤
        (2 * C * (1 + 1 / c1)) *
          (32 * Bconst * Real.exp (Lcoef * (j : ℝ))) :=
      mul_le_mul_of_nonneg_left hprod_bound hKnn
    have hlhs_eq : 1 + 2 * C * (1 + 1 / c1) *
          (((Hseq j + 1 : ℕ)) : ℝ) * (Cmass j * (R2hi j : ℝ)) =
        1 + (2 * C * (1 + 1 / c1)) *
          ((((Hseq j + 1 : ℕ)) : ℝ) * (Cmass j * (R2hi j : ℝ))) := by ring
    rw [hlhs_eq]
    have hstep2 : 1 + (2 * C * (1 + 1 / c1)) *
          (32 * Bconst * Real.exp (Lcoef * (j : ℝ))) ≤
        (1 + 2 * C * (1 + 1 / c1) * 32 * Bconst) *
          Real.exp (Lcoef * (j : ℝ)) := by
      have hcoefeq : (1 + 2 * C * (1 + 1 / c1) * 32 * Bconst) *
            Real.exp (Lcoef * (j : ℝ)) =
          Real.exp (Lcoef * (j : ℝ)) +
            (2 * C * (1 + 1 / c1) * 32 * Bconst) *
              Real.exp (Lcoef * (j : ℝ)) := by ring
      rw [hcoefeq]
      have hcoefeq2 : (2 * C * (1 + 1 / c1)) *
            (32 * Bconst * Real.exp (Lcoef * (j : ℝ))) =
          (2 * C * (1 + 1 / c1) * 32 * Bconst) *
            Real.exp (Lcoef * (j : ℝ)) := by ring
      rw [hcoefeq2] at hKprod
      linarith [hKprod, hexp_ge1]
    have hpre : 1 + (2 * C * (1 + 1 / c1)) *
          ((((Hseq j + 1 : ℕ)) : ℝ) * (Cmass j * (R2hi j : ℝ))) ≤
        1 + (2 * C * (1 + 1 / c1)) *
          (32 * Bconst * Real.exp (Lcoef * (j : ℝ))) := by
      linarith [hKprod]
    exact hpre.trans hstep2
  have hgrowth := dyadicPow_growth_eventually (a := 1 / 2 - 2 * δ)
    (C := 16 / cside) ha_low_pos (by positivity)
  let cdec : ℝ := Real.log 2 * (71 * δ / 8)
  have hcdec_pos : 0 < cdec := by dsimp [cdec]; positivity
  have hcdec_eq : Lcoef - 2 * Real.log 2 * (1 / 2 - 2 * δ) = -cdec := by
    dsimp [Lcoef, kexp, cdec]
    ring
  have hbound_ev : ∀ᶠ j : ℕ in atTop,
      (Cint * (Real.log (Mcard j : ℝ)) ^ 26 / (Mcard j : ℝ) ^ 2) *
        (1 + 2 * C * (1 + 1 / c1) * (((Hseq j + 1 : ℕ)) : ℝ) *
          (Cmass j * (R2hi j : ℝ))) ≤
        ((Cint * (64 / cside ^ 2) *
          (1 + 2 * C * (1 + 1 / c1) * 32 * Bconst)) *
          (j : ℝ) ^ 26) * Real.exp (-(cdec * (j : ℝ))) := by
    filter_upwards [hgrowth, eventually_ge_atTop (1 : ℕ)] with j hgj hj1
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hMlow_ge : (16 / cside : ℝ) ≤ (Mlow j : ℝ) := by
      have := hgj
      have hdiv : (16 / cside : ℝ) * (j : ℝ) ≥ (16 / cside : ℝ) * 1 := by
        exact mul_le_mul_of_nonneg_left hj1R (by positivity)
      linarith
    have hMlow_pos : 0 < (Mlow j : ℝ) := lt_of_lt_of_le (by positivity) hMlow_ge
    let x : ℝ := cside / 2 * (Mlow j : ℝ)
    have hxdef : x = cside / 2 * (Mlow j : ℝ) := rfl
    have hx_ge8 : 8 ≤ x := by
      have h1 : (cside / 2) * (16 / cside : ℝ) ≤ x := by
        rw [hxdef]
        exact mul_le_mul_of_nonneg_left hMlow_ge (by positivity)
      have h2 : (cside / 2) * (16 / cside : ℝ) = 8 := by
        field_simp [hcside0.ne']
        norm_num
      linarith
    have hx_ge2 : 2 ≤ x := by linarith
    have hfloor_ge : x / 2 ≤ (Mcard j : ℝ) := by
      have hlt : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
      have : x / 2 ≤ x - 1 := by linarith
      have hfloorcast : (Nat.floor x : ℝ) = (Mcard j : ℝ) := by
        simp [Mcard, x, Mlow]
      linarith
    have hMcard_low : (cside / 8) *
        Real.exp (Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ)) ≤ (Mcard j : ℝ) := by
      have hhalf := dyadicPow_ge_half_exp ha_low0 j
      have hx_low : (cside / 4) *
          Real.exp (Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ)) ≤ x := by
        rw [hxdef]
        have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ cside / 2)
        have hcoef : (cside / 2) *
            (1 / 2 * Real.exp (Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ))) =
            (cside / 4) *
              Real.exp (Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ)) := by ring
        rwa [hcoef] at hmul
      refine le_trans ?_ hfloor_ge
      have := div_le_div_of_nonneg_right hx_low (by norm_num : (0 : ℝ) ≤ 2)
      have heq : ((cside / 4) *
            Real.exp (Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ))) / 2 =
          (cside / 8) * Real.exp (Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ)) := by
        ring
      linarith
    have hMcard_pos : (0 : ℝ) < (Mcard j : ℝ) := by
      have hlowpos : 0 < (cside / 8) *
          Real.exp (Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ)) := by positivity
      linarith
    have hMcard_ge1 : (1 : ℝ) ≤ (Mcard j : ℝ) := by
      have hlt : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
      have hfloorcast : (Nat.floor x : ℝ) = (Mcard j : ℝ) := by
        simp [Mcard, x, Mlow]
      linarith
    have hMcard_le_Mlow : (Mcard j : ℝ) ≤ (Mlow j : ℝ) := by
      have hfloor : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by positivity)
      have hxle : x ≤ (Mlow j : ℝ) := by
        rw [hxdef]
        have : cside / 2 ≤ 1 := by linarith
        nlinarith [hMlow_pos]
      have hfloorcast : (Nat.floor x : ℝ) = (Mcard j : ℝ) := by
        simp [Mcard, x, Mlow]
      linarith
    have hMcard_le_exp : (Mcard j : ℝ) ≤
        Real.exp (Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ)) :=
      hMcard_le_Mlow.trans (dyadicPow_le_exp ha_low0 j)
    have hlog_Mcard_le : Real.log (Mcard j : ℝ) ≤ (j : ℝ) := by
      have hlog := Real.log_le_log hMcard_pos hMcard_le_exp
      rw [Real.log_exp] at hlog
      have hlog2le : Real.log 2 ≤ 1 := log_two_lt_one_local.le
      have ha_le1 : (1 / 2 - 2 * δ : ℝ) ≤ 1 := by linarith
      have hmul : Real.log 2 * (1 / 2 - 2 * δ) ≤ 1 * 1 := by
        refine mul_le_mul hlog2le ha_le1 ha_low0 (by norm_num)
      have hmulj := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg j)
      nlinarith
    have hlog_Mcard_nn : 0 ≤ Real.log (Mcard j : ℝ) :=
      Real.log_nonneg hMcard_ge1
    have hlogpow_le : (Real.log (Mcard j : ℝ)) ^ 26 ≤ (j : ℝ) ^ 26 :=
      pow_le_pow_left₀ hlog_Mcard_nn hlog_Mcard_le 26
    have hden_sq : ((cside / 8) *
        Real.exp (Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ))) ^ 2 ≤
        (Mcard j : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hMcard_low 2
    have hlower_pos : 0 < (cside / 8) *
        Real.exp (Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ)) := by positivity
    have hinv_le : (1 : ℝ) / (Mcard j : ℝ) ^ 2 ≤ (64 / cside ^ 2) *
        Real.exp (-(2 * Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ))) := by
      have h1 := one_div_le_one_div_of_le (sq_pos_of_pos hlower_pos) hden_sq
      have hden_pos_m : 0 < (Mcard j : ℝ) ^ 2 := sq_pos_of_pos hMcard_pos
      refine h1.trans_eq ?_
      have hexp_pos : 0 < Real.exp (Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ)) :=
        Real.exp_pos _
      have hleft :
          (1 : ℝ) / ((cside / 8) *
              Real.exp (Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ))) ^ 2 =
          64 / cside ^ 2 *
            Real.exp (-(2 * Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ))) := by
        have hsqexp : (Real.exp (Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ))) ^ 2 =
            Real.exp (2 * Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ)) := by
          rw [sq, ← Real.exp_add]
          congr 1; ring
        rw [mul_pow, hsqexp, div_mul_eq_div_div]
        rw [show (1 : ℝ) / ((cside / 8) ^ 2) =
            64 / cside ^ 2 by field_simp; ring]
        rw [div_eq_mul_inv, ← Real.exp_neg]
      exact hleft
    have hB_le : Cint * (Real.log (Mcard j : ℝ)) ^ 26 / (Mcard j : ℝ) ^ 2 ≤
        Cint * (64 / cside ^ 2) * (j : ℝ) ^ 26 *
          Real.exp (-(2 * Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ))) := by
      have hlogpow_nn : 0 ≤ (Real.log (Mcard j : ℝ)) ^ 26 :=
        pow_nonneg hlog_Mcard_nn 26
      have hstep : Cint * (Real.log (Mcard j : ℝ)) ^ 26 /
            (Mcard j : ℝ) ^ 2 =
          Cint * ((Real.log (Mcard j : ℝ)) ^ 26 * (1 / (Mcard j : ℝ) ^ 2)) := by
        field_simp [ne_of_gt hMcard_pos]
      rw [hstep]
      have h1 := mul_le_mul_of_nonneg_left hinv_le hlogpow_nn
      have h2 := mul_le_mul_of_nonneg_right hlogpow_le
        (by positivity : (0 : ℝ) ≤ (64 / cside ^ 2) *
          Real.exp (-(2 * Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ))))
      have h3 := h1.trans h2
      calc Cint * ((Real.log (Mcard j : ℝ)) ^ 26 * (1 / (Mcard j : ℝ) ^ 2))
          ≤ Cint * ((j : ℝ) ^ 26 * ((64 / cside ^ 2) *
              Real.exp (-(2 * Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ))))) :=
            mul_le_mul_of_nonneg_left h3 hCint.le
        _ = Cint * (64 / cside ^ 2) * (j : ℝ) ^ 26 *
              Real.exp (-(2 * Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ))) := by ring
    have hAlgj := hAlg_le j
    have hCmass_nn' : 0 ≤ Cmass j := by
      dsimp [Cmass]
      exact le_trans hAnn (le_max_left _ _)
    have hAlg_lhs_nn : 0 ≤ 1 + 2 * C * (1 + 1 / c1) *
        (((Hseq j + 1 : ℕ)) : ℝ) * (Cmass j * (R2hi j : ℝ)) := by
      have hR2nn : 0 ≤ (R2hi j : ℝ) := Nat.cast_nonneg _
      have hc1inv : 0 ≤ 1 / c1 := by positivity
      positivity
    have hBnnj : 0 ≤ Cint * (Real.log (Mcard j : ℝ)) ^ 26 /
        (Mcard j : ℝ) ^ 2 := by
      apply div_nonneg
      · exact mul_nonneg hCint.le (pow_nonneg hlog_Mcard_nn 26)
      · positivity
    have hstep : (Cint * (Real.log (Mcard j : ℝ)) ^ 26 / (Mcard j : ℝ) ^ 2) *
          (1 + 2 * C * (1 + 1 / c1) * (((Hseq j + 1 : ℕ)) : ℝ) *
            (Cmass j * (R2hi j : ℝ))) ≤
        (Cint * (64 / cside ^ 2) * (j : ℝ) ^ 26 *
          Real.exp (-(2 * Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ)))) *
        ((1 + 2 * C * (1 + 1 / c1) * 32 * Bconst) *
          Real.exp (Lcoef * (j : ℝ))) := by
      refine mul_le_mul hB_le hAlgj hAlg_lhs_nn ?_
      positivity
    refine hstep.trans_eq ?_
    have hExp_prod :
        Real.exp (-(2 * Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ))) *
          Real.exp (Lcoef * (j : ℝ)) =
        Real.exp (-(cdec * (j : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      calc -(2 * Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ)) +
            Lcoef * (j : ℝ)
          = (Lcoef - 2 * Real.log 2 * (1 / 2 - 2 * δ)) * (j : ℝ) := by ring
        _ = (-cdec) * (j : ℝ) := by rw [hcdec_eq]
        _ = -(cdec * (j : ℝ)) := by ring
    calc (Cint * (64 / cside ^ 2) * (j : ℝ) ^ 26 *
          Real.exp (-(2 * Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ)))) *
        ((1 + 2 * C * (1 + 1 / c1) * 32 * Bconst) *
          Real.exp (Lcoef * (j : ℝ)))
        = (Cint * (64 / cside ^ 2) * (j : ℝ) ^ 26 *
            (1 + 2 * C * (1 + 1 / c1) * 32 * Bconst)) *
            (Real.exp (-(2 * Real.log 2 * (1 / 2 - 2 * δ) * (j : ℝ))) *
              Real.exp (Lcoef * (j : ℝ))) := by ring
      _ = ((Cint * (64 / cside ^ 2) *
            (1 + 2 * C * (1 + 1 / c1) * 32 * Bconst)) *
            (j : ℝ) ^ 26) * Real.exp (-(cdec * (j : ℝ))) := by
          rw [hExp_prod]
          ring
  let constMain : ℝ := Cint * (64 / cside ^ 2) *
    (1 + 2 * C * (1 + 1 / c1) * 32 * Bconst)
  have hconst_nn : 0 ≤ constMain := by
    have hc1inv : 0 ≤ 1 / c1 := by positivity
    dsimp [constMain]
    positivity
  have hzero_base : Tendsto (fun j : ℕ =>
      (j : ℝ) ^ 26 * Real.exp (-(cdec * (j : ℝ)))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (26 : ℝ) cdec hcdec_pos).comp tendsto_natCast_atTop_atTop
    have h' : (fun j : ℕ => (j : ℝ) ^ (26 : ℝ) * Real.exp (-cdec * (j : ℝ))) =
        fun j : ℕ => (j : ℝ) ^ 26 * Real.exp (-(cdec * (j : ℝ))) := by
      funext j
      rw [show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      congr 2
      ring
    simpa [Function.comp_def, h'] using h
  have hzero : Tendsto (fun j : ℕ =>
      constMain * ((j : ℝ) ^ 26 * Real.exp (-(cdec * (j : ℝ)))))
      atTop (𝓝 0) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hzero_base.const_mul constMain
  have hnonneg : ∀ j : ℕ, 0 ≤
      (Cint * (Real.log (Mcard j : ℝ)) ^ 26 / (Mcard j : ℝ) ^ 2) *
        (1 + 2 * C * (1 + 1 / c1) * (((Hseq j + 1 : ℕ)) : ℝ) *
          (Cmass j * (R2hi j : ℝ))) := by
    intro j
    have h26 : 0 ≤ (Real.log (Mcard j : ℝ)) ^ 26 := by
      have : (Real.log (Mcard j : ℝ)) ^ 26 =
          ((Real.log (Mcard j : ℝ)) ^ 13) ^ 2 := by ring
      rw [this]
      exact sq_nonneg _
    have hBnn : 0 ≤ Cint * (Real.log (Mcard j : ℝ)) ^ 26 /
        (Mcard j : ℝ) ^ 2 :=
      div_nonneg (mul_nonneg hCint.le h26) (sq_nonneg _)
    have hCmass_nn' : 0 ≤ Cmass j := by
      dsimp [Cmass]
      exact le_trans hAnn (le_max_left _ _)
    have hR2nn : 0 ≤ (R2hi j : ℝ) := Nat.cast_nonneg _
    have hc1inv : 0 ≤ 1 / c1 := by positivity
    have hAlgnn : 0 ≤ 1 + 2 * C * (1 + 1 / c1) *
        (((Hseq j + 1 : ℕ)) : ℝ) * (Cmass j * (R2hi j : ℝ)) := by
      positivity
    exact mul_nonneg hBnn hAlgnn
  have hbound_ev' : ∀ᶠ j : ℕ in atTop,
      (Cint * (Real.log (Mcard j : ℝ)) ^ 26 / (Mcard j : ℝ) ^ 2) *
        (1 + 2 * C * (1 + 1 / c1) * (((Hseq j + 1 : ℕ)) : ℝ) *
          (Cmass j * (R2hi j : ℝ))) ≤
      constMain * ((j : ℝ) ^ 26 * Real.exp (-(cdec * (j : ℝ)))) := by
    filter_upwards [hbound_ev] with j hj
    simpa [constMain, mul_assoc] using hj
  exact squeeze_zero' (Eventually.of_forall hnonneg) hbound_ev' hzero

lemma measureReal_root_preimage
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {S : Set (ℕ → UrnState × ℕ)} (hS : MeasurableSet S) :
    (urnArrayMeasure ρ hρ ν).real
        {U : List ℕ → ℕ → UrnState × ℕ | U [] ∈ S} =
      (urnTrajectory ρ hρ ν).real S := by
  let μU := urnArrayMeasure ρ hρ ν
  let μroot := urnTrajectory ρ hρ ν
  have hmap : μU.map (fun U : List ℕ → ℕ → UrnState × ℕ => U []) = μroot := by
    dsimp [μU, μroot]
    unfold urnArrayMeasure
    exact Measure.infinitePi_map_eval (fun _ : List ℕ => urnTrajectory ρ hρ ν) []
  have hpre : (fun U : List ℕ → ℕ → UrnState × ℕ => U []) ⁻¹' S =
      {U : List ℕ → ℕ → UrnState × ℕ | U [] ∈ S} := rfl
  change μU.real {U : List ℕ → ℕ → UrnState × ℕ | U [] ∈ S} = μroot.real S
  rw [measureReal_def, measureReal_def, ← hmap,
    Measure.map_apply (measurable_pi_apply ([] : List ℕ)) hS]
  rw [hpre]

lemma dyadicPow_succ_le {b : ℝ} (hb : 0 ≤ b) (j : ℕ) :
    dyadicPow b j ≤ dyadicPow b (j + 1) := by
  unfold dyadicPow
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.floor_mono
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hbc : 0 ≤ b := hb
  have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact mul_le_mul_of_nonneg_left this hb

lemma rpow_lt_four_dyadicPow {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {j n : ℕ} (hn_upper : n < 2 ^ (j + 1)) :
    (n : ℝ) ^ a < (4 * dyadicPow a j : ℕ) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow2pos : (0 : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by positivity
  have h1 : (n : ℝ) ^ a < ((2 ^ (j + 1) : ℕ) : ℝ) ^ a := by
    apply Real.rpow_lt_rpow (Nat.cast_nonneg n)
    · exact_mod_cast hn_upper
    · exact ha0
  have hncast : (((2 ^ (j + 1) : ℕ)) : ℝ) =
      Real.exp (Real.log 2 * ((j + 1 : ℕ) : ℝ)) := by
    have hnat : (((2 ^ (j + 1) : ℕ)) : ℝ) = (2 : ℝ) ^ (j + 1) := by
      norm_num [Nat.cast_pow]
    rw [hnat]
    exact real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2) (j + 1)
  have h2 : (((2 ^ (j + 1) : ℕ)) : ℝ) ^ a =
      Real.exp (Real.log 2 * ((j + 1 : ℕ) : ℝ) * a) := by
    rw [Real.rpow_def_of_pos hpow2pos, hncast, Real.log_exp]
  have hunit : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), hlog4]
  have hfloor_gt : a * (j : ℝ) - 1 < (Nat.floor (a * (j : ℝ)) : ℝ) :=
    Nat.sub_one_lt_floor _
  have hcastj : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  have harg_lt : Real.log 2 * ((j + 1 : ℕ) : ℝ) * a <
      2 * Real.log 2 + Real.log 2 * (Nat.floor (a * (j : ℝ)) : ℝ) := by
    have hkey : ((j + 1 : ℕ) : ℝ) * a <
        2 + (Nat.floor (a * (j : ℝ)) : ℝ) := by
      rw [hcastj]
      nlinarith [hfloor_gt, ha1]
    have hmul := mul_lt_mul_of_pos_left hkey hlog2pos
    nlinarith
  have h3 : (((2 ^ (j + 1) : ℕ)) : ℝ) ^ a <
      Real.exp (2 * Real.log 2) *
        Real.exp (Real.log 2 * (Nat.floor (a * (j : ℝ)) : ℝ)) := by
    rw [h2, ← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    linarith
  have hdyad : (dyadicPow a j : ℝ) =
      Real.exp (Real.log 2 * (Nat.floor (a * (j : ℝ)) : ℝ)) := by
    have hcast := dyadicPow_cast a j
    rw [hcast]
    exact real_pow_eq_exp_log_mul (by norm_num : (0 : ℝ) < 2) _
  have h4 : (4 : ℝ) * (dyadicPow a j : ℝ) =
      Real.exp (2 * Real.log 2) *
        Real.exp (Real.log 2 * (Nat.floor (a * (j : ℝ)) : ℝ)) := by
    rw [hunit, hdyad]
  have hnat : ((4 * dyadicPow a j : ℕ) : ℝ) = 4 * (dyadicPow a j : ℝ) := by
    push_cast; ring
  rw [hnat]
  calc (n : ℝ) ^ a < (((2 ^ (j + 1) : ℕ)) : ℝ) ^ a := h1
    _ < Real.exp (2 * Real.log 2) *
        Real.exp (Real.log 2 * (Nat.floor (a * (j : ℝ)) : ℝ)) := h3
    _ = 4 * (dyadicPow a j : ℝ) := h4.symm

lemma walkerDepth_lt_of_depthLogRatio_lt {s : TBRWState} {n : ℕ} {a : ℝ}
    (hn : 1 < n)
    (h : depthLogRatio s n < a) :
    (walkerDepth s : ℝ) < (n : ℝ) ^ a := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnne : (n : ℝ) ≠ 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact this)
  cases Nat.eq_zero_or_pos (walkerDepth s) with
  | inl hzero =>
      rw [hzero]
      push_cast
      exact Real.rpow_pos_of_pos hnpos a
  | inr hpos =>
      have hdepth1 : (1 : ℝ) ≤ (max 1 (walkerDepth s : ℝ)) := le_max_left _ _
      have hmax : max 1 (walkerDepth s : ℝ) = (walkerDepth s : ℝ) := by
        have : (1 : ℝ) ≤ (walkerDepth s : ℝ) := by exact_mod_cast hpos
        exact max_eq_right this
      unfold depthLogRatio at h
      rw [hmax] at h
      have hmul : Real.log (walkerDepth s : ℝ) < a * Real.log (n : ℝ) := by
        have := (div_lt_iff₀ hlogpos).mp h
        nlinarith
      have hwdpos : (0 : ℝ) < (walkerDepth s : ℝ) := by exact_mod_cast hpos
      have hexp : Real.exp (Real.log (walkerDepth s : ℝ)) <
          Real.exp (a * Real.log (n : ℝ)) := Real.exp_lt_exp.mpr hmul
      rw [Real.exp_log hwdpos] at hexp
      rw [Real.rpow_def_of_pos hnpos, mul_comm]
      exact hexp

lemma measureReal_tbrwTrajectory_preimage
    (ρ : ℝ) (hρ : 0 < ρ) (ν : PMF ℕ)
    {S : Set (ℕ → TBRWState)} (hS : MeasurableSet S) :
    (tbrwTrajectory ρ ν).real S =
      (urnArrayMeasure ρ hρ ν).real (simTBRW ⁻¹' S) := by
  rw [measureReal_def, measureReal_def]
  congr 1
  rw [← simTBRW_law ρ hρ ν]
  exact Measure.map_apply measurable_simTBRW hS

lemma tendsto_nat_log2_atTop : Tendsto (fun n : ℕ => Nat.log2 n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro k
  refine ⟨2 ^ k, fun n hn => ?_⟩
  have hnpos : 0 < n := by
    have : 0 < 2 ^ k := pow_pos (by norm_num) k
    omega
  exact (Nat.le_log2 (Nat.ne_of_gt hnpos)).mpr hn

end EJP.P25_EJP1460
