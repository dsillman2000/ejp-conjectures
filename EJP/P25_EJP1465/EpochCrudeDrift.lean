module

public import EJP.P25_EJP1465.EpochGatedBound
public import EJP.P25_EJP1465.EpochStructure

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace EJP.P25_EJP1465

private theorem l2_opNorm_discAdjMatrix_le_N {N : ℕ} (s : State N) :
    ‖discAdjMatrix s‖ ≤ (N : ℝ) := by
  refine (l2_opNorm_le_frobenius (discAdjMatrix s)).trans ?_
  rw [Real.sqrt_le_left (Nat.cast_nonneg N)]
  calc
    ∑ i : Fin N, ∑ j : Fin N, (discAdjMatrix s i j) ^ 2
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          unfold discAdjMatrix
          split_ifs <;> norm_num
    _ = (N : ℝ) ^ 2 := by
          simp [sq]

private theorem discCard_le_choose' {N : ℕ} (s : State N) :
    (s.discordantEdges.card : ℝ) ≤ (Nat.choose N 2 : ℝ) := by
  have hsub : s.discordantEdges ⊆ s.toSimpleGraph.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    have hmem : e ∈ s.edges := (Finset.mem_filter.mp he).1
    induction e using Sym2.ind with
    | _ a b => exact hmem
  have h1 : s.discordantEdges.card ≤ s.toSimpleGraph.edgeFinset.card :=
    Finset.card_le_card hsub
  have h2 : s.toSimpleGraph.edgeFinset.card ≤ Nat.choose N 2 := by
    simpa using SimpleGraph.card_edgeFinset_le_card_choose_two (G := s.toSimpleGraph)
  exact_mod_cast h1.trans h2

private theorem deletionCoef_le_crude {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q)
    {ε η γ γt : ℝ} {s : State N}
    (hs : ¬ bootstrapStop q ε η γ γt N s)
    (hN : 2 ≤ N) (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ)) :
    (1 - q) / (s.discordantEdges.card : ℝ) ≤
      4 / (ε * η * (1 - η) * (N : ℝ) ^ 2) := by
  have hnotSparse : ¬ Sparse N ε s := fun h => hs (Or.inr (Or.inl h))
  have hnotNear : ¬ NearBoundary N η s := fun h => hs (Or.inr (Or.inr (Or.inl h)))
  have hgood : GoodGraph N γ γt s := by
    by_contra hng
    exact hs (Or.inr (Or.inr (Or.inr hng)))
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hp_ge : ε ≤ edgeDensity N s := by
    have h1 : ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) := not_lt.mp hnotSparse
    unfold edgeDensity
    rwa [le_div_iff₀ hCpos]
  have hd_ge_p := discCard_ge_of_goodGraph_not_nearBoundary hgood hnotNear hη.le hγ0 hγ hN hNbig
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1mη : (0 : ℝ) < 1 - η := by linarith
  have hfac_nonneg : (0 : ℝ) ≤ (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
  have hd_ge : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤ (s.discordantEdges.card : ℝ) := by
    calc ε * (N : ℝ) ^ 2 * η * (1 - η) / 4
        = ε * ((N : ℝ) ^ 2 * η * (1 - η) / 4) := by ring
      _ ≤ edgeDensity N s * ((N : ℝ) ^ 2 * η * (1 - η) / 4) :=
          mul_le_mul_of_nonneg_right hp_ge hfac_nonneg
      _ = edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by ring
      _ ≤ (s.discordantEdges.card : ℝ) := hd_ge_p
  have hd_pos : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by
    have hpos : (0 : ℝ) < ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
    linarith
  have hden_pos : (0 : ℝ) < ε * η * (1 - η) * (N : ℝ) ^ 2 := by positivity
  have h1mq : 1 - q ≤ 1 := by linarith
  calc (1 - q) / (s.discordantEdges.card : ℝ)
      ≤ 1 / (s.discordantEdges.card : ℝ) := by
        exact div_le_div_of_nonneg_right h1mq hd_pos.le
    _ ≤ 1 / (ε * (N : ℝ) ^ 2 * η * (1 - η) / 4) := by
        exact one_div_le_one_div_of_le (by positivity) hd_ge
    _ = 4 / (ε * η * (1 - η) * (N : ℝ) ^ 2) := by
        field_simp

/-- **Crude structural drift bound.** Off the stopping region the discordant graph has
`d >= ε N² η(1−η)/4` and operator norm at most `N`, so the gated drift per step is at most
`8/(ε η (1−η) N)`. Over `L` steps this gives `8L/(ε η (1−η) N)` for both the operator-norm
drift and the per-vertex degree drift. -/
theorem stoppedEpochDriftControl_crude {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η γ γt : ℝ} (hN : 2 ≤ N) (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (L : ℕ) (ω : Fin (L + 1) → State N) :
    StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q L
      (8 * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ)))
      (8 * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ))) ω := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by exact_mod_cast Nat.choose_pos hN
  have h1mη : (0 : ℝ) < 1 - η := by linarith
  have hstep_nonneg : (0 : ℝ) ≤ 8 / (ε * η * (1 - η) * (N : ℝ)) := by positivity
  constructor
  · calc ‖∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
          else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
            (discAdjMatrix (ω n.castSucc) -
              (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
                onesMatrix N)‖
        ≤ ∑ n : Fin L,
            ‖if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
              else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
                (discAdjMatrix (ω n.castSucc) -
                  (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
                    onesMatrix N)‖ := norm_sum_le _ _
      _ ≤ ∑ _n : Fin L, (8 / (ε * η * (1 - η) * (N : ℝ))) := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases h : bootstrapStop q ε η γ γt N (ω n.castSucc)
          · simp [h, hstep_nonneg]
          · simp only [h, ite_false]
            set s := ω n.castSucc
            have hne := discordantEdges_nonempty_of_not_bootstrapStop h
            obtain ⟨hc0, _⟩ := deletionCoef_bounds q hq0 hq1 s hne
            have hc_le := deletionCoef_le_crude q hq0 h hN hε hη hη1 hγ0 hγ hNbig
            have hdC : (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) ≤ 1 := by
              rw [div_le_one hCpos]
              exact discCard_le_choose' s
            have hdC0 : (0 : ℝ) ≤ (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) := by
              positivity
            have hmat : ‖discAdjMatrix s -
                ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N‖ ≤
                2 * (N : ℝ) := by
              calc ‖discAdjMatrix s -
                    ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N‖
                  ≤ ‖discAdjMatrix s‖ +
                    ‖((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N‖ :=
                    norm_sub_le _ _
                _ = ‖discAdjMatrix s‖ +
                    |(s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)| * ‖onesMatrix N‖ := by
                    rw [norm_smul, Real.norm_eq_abs]
                _ = ‖discAdjMatrix s‖ +
                    ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ‖onesMatrix N‖ := by
                    rw [abs_of_nonneg hdC0]
                _ ≤ (N : ℝ) + 1 * (N : ℝ) := by
                    have h1 := l2_opNorm_discAdjMatrix_le_N s
                    have h2 : ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) *
                        ‖onesMatrix N‖ ≤ 1 * (N : ℝ) :=
                      mul_le_mul hdC l2_opNorm_onesMatrix_le (norm_nonneg _) zero_le_one
                    linarith
                _ = 2 * (N : ℝ) := by ring
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
            calc ((1 - q) / (s.discordantEdges.card : ℝ)) *
                  ‖discAdjMatrix s -
                    ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N‖
                ≤ (4 / (ε * η * (1 - η) * (N : ℝ) ^ 2)) * (2 * (N : ℝ)) :=
                  mul_le_mul hc_le hmat (norm_nonneg _) (by positivity)
              _ = 8 / (ε * η * (1 - η) * (N : ℝ)) := by
                  field_simp
                  ring
      _ = 8 * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ)) := by
          simp
          ring
  · intro v
    calc |∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
          else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
            (discRowSum (ω n.castSucc) v -
              ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                ((N : ℝ) - 1))|
        ≤ ∑ n : Fin L,
            |if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
              else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
                (discRowSum (ω n.castSucc) v -
                  ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                    ((N : ℝ) - 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n : Fin L, (8 / (ε * η * (1 - η) * (N : ℝ))) := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases h : bootstrapStop q ε η γ γt N (ω n.castSucc)
          · simp [h, hstep_nonneg]
          · simp only [h, ite_false]
            set s := ω n.castSucc
            have hne := discordantEdges_nonempty_of_not_bootstrapStop h
            obtain ⟨hc0, _⟩ := deletionCoef_bounds q hq0 hq1 s hne
            have hc_le := deletionCoef_le_crude q hq0 h hN hε hη hη1 hγ0 hγ hNbig
            obtain ⟨hrow0, hrow1⟩ := discRowSum_bounds s v
            have hdC : (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) ≤ 1 := by
              rw [div_le_one hCpos]
              exact discCard_le_choose' s
            have hdC0 : (0 : ℝ) ≤ (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) := by
              positivity
            have hNm1_nonneg : (0 : ℝ) ≤ (N : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
              linarith
            have hterm2_le : ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) *
                ((N : ℝ) - 1) ≤ (N : ℝ) := by
              calc ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1)
                  ≤ 1 * ((N : ℝ) - 1) := mul_le_mul_of_nonneg_right hdC hNm1_nonneg
                _ ≤ (N : ℝ) := by linarith
            have hterm2_nonneg : (0 : ℝ) ≤
                ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1) :=
              mul_nonneg hdC0 hNm1_nonneg
            have hdiff : |discRowSum s v -
                ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1)| ≤
                2 * (N : ℝ) := by
              rw [abs_le]
              constructor <;> linarith
            rw [abs_mul, abs_of_nonneg hc0]
            calc ((1 - q) / (s.discordantEdges.card : ℝ)) *
                  |discRowSum s v -
                    ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1)|
                ≤ (4 / (ε * η * (1 - η) * (N : ℝ) ^ 2)) * (2 * (N : ℝ)) :=
                  mul_le_mul hc_le hdiff (abs_nonneg _) (by positivity)
              _ = 8 / (ε * η * (1 - η) * (N : ℝ)) := by
                  field_simp
                  ring
      _ = 8 * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ)) := by
          simp
          ring

end EJP.P25_EJP1465
