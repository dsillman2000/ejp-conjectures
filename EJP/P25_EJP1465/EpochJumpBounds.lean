module

public import EJP.P25_EJP1465.EpochFreedman

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace EJP.P25_EJP1465

/-- Characterization of the support of one voter step. -/
theorem stepPMF_support {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) {t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    t = s ∨ ∃ e ∈ s.discordantEdges,
      t = s.adoptOne e ∨ t = s.adoptZero e ∨ t = s.deleteEdge e := by
  unfold stepPMF at ht
  by_cases hne : s.discordantEdges.Nonempty
  · rw [dite_eq_left hne] at ht
    rw [PMF.mem_support_bind_iff] at ht
    obtain ⟨e, he, ht⟩ := ht
    rw [PMF.mem_support_bind_iff] at ht
    obtain ⟨i, -, ht⟩ := ht
    rw [PMF.mem_support_pure_iff] at ht
    right
    refine ⟨e, ?_, ?_⟩
    · rwa [EJP.Lib.Probability.mem_support_uniformOfFinset] at he
    · fin_cases i
      · exact Or.inl ht
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr ht)
  · rw [dite_eq_right hne] at ht
    left
    simpa using ht

/-- Along one supported step the edge count changes by at most one. -/
theorem edges_card_support_bounds {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) {t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    t.edges.card ≤ s.edges.card ∧ s.edges.card ≤ t.edges.card + 1 := by
  rcases stepPMF_support q hq0 hq1 s ht with h | ⟨e, he, h | h | h⟩
  · subst h; omega
  · subst h; simp [State.adoptOne]
  · subst h; simp [State.adoptZero]
  · subst h
    have hed : e ∈ s.edges := (Finset.mem_filter.mp he).1
    rw [State.edges_card_deleteEdge s hed]
    omega

/-- Along one supported step the density changes by at most `1 / C(N,2)`. -/
theorem abs_edgeDensity_sub_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) {t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support)
    (hN : 2 ≤ N) :
    |edgeDensity N t - edgeDensity N s| ≤ 1 / (Nat.choose N 2 : ℝ) := by
  obtain ⟨h1, h2⟩ := edges_card_support_bounds q hq0 hq1 s ht
  have hC : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    have : 0 < Nat.choose N 2 := Nat.choose_pos hN
    exact_mod_cast this
  rw [edgeDensity_sub]
  rw [abs_div, abs_of_pos hC]
  apply div_le_div_of_nonneg_right _ hC.le
  have h1' : (t.edges.card : ℝ) ≤ (s.edges.card : ℝ) := by exact_mod_cast h1
  have h2' : (s.edges.card : ℝ) ≤ (t.edges.card : ℝ) + 1 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- The all-ones matrix has spectral norm at most `N`. -/
theorem l2_opNorm_onesMatrix_le {N : ℕ} : ‖onesMatrix N‖ ≤ (N : ℝ) := by
  refine (l2_opNorm_le_frobenius (onesMatrix N)).trans ?_
  rw [show (∑ i : Fin N, ∑ j : Fin N, (onesMatrix N i j) ^ 2) = (N : ℝ) ^ 2 by
    simp [onesMatrix, Matrix.of_apply, sq]]
  exact le_of_eq (Real.sqrt_sq (Nat.cast_nonneg N))

/-- A scalar matrix has spectral norm at most the absolute value of its entry. -/
theorem norm_scalarMatrix_le (x : ℝ) : ‖scalarMatrix x‖ ≤ |x| := by
  refine (l2_opNorm_le_frobenius (scalarMatrix x)).trans ?_
  rw [show (∑ i : Fin 1, ∑ j : Fin 1, (scalarMatrix x i j) ^ 2) = x ^ 2 by
    simp [scalarMatrix, sq]]
  exact le_of_eq (Real.sqrt_sq_eq_abs x)

/-- The discordant row sum is nonnegative and at most `N`. -/
theorem discRowSum_bounds {N : ℕ} (s : State N) (v : Fin N) :
    0 ≤ discRowSum s v ∧ discRowSum s v ≤ (N : ℝ) := by
  constructor
  · unfold discRowSum
    exact Finset.sum_nonneg fun j _ => by
      unfold discAdjMatrix; split_ifs <;> norm_num
  · unfold discRowSum
    calc ∑ j : Fin N, discAdjMatrix s v j ≤ ∑ _j : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          unfold discAdjMatrix; split_ifs <;> norm_num
      _ = (N : ℝ) := by simp

/-- The deletion coefficient lies in `[0,1]` off absorption. -/
theorem deletionCoef_bounds {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) :
    0 ≤ (1 - q) / (s.discordantEdges.card : ℝ) ∧
      (1 - q) / (s.discordantEdges.card : ℝ) ≤ 1 := by
  have hd : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by
    exact_mod_cast hne.card_pos
  constructor
  · exact div_nonneg (by linarith) hd.le
  · rw [div_le_one hd]
    have : (1 : ℝ) ≤ (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
    linarith

/-- The absolute degree difference is at most `N`. -/
theorem abs_degree_sub_le {N : ℕ} (s t : State N) (v : Fin N) :
    |(t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)| ≤ (N : ℝ) := by
  have ht : (t.toSimpleGraph.degree v : ℝ) < (N : ℝ) := by
    simpa using (show ((t.toSimpleGraph.degree v : ℕ) : ℝ) < ((Fintype.card (Fin N) : ℕ) : ℝ) from by
      exact_mod_cast t.toSimpleGraph.degree_lt_card_verts v)
  have hs : (s.toSimpleGraph.degree v : ℝ) < (N : ℝ) := by
    simpa using (show ((s.toSimpleGraph.degree v : ℕ) : ℝ) < ((Fintype.card (Fin N) : ℕ) : ℝ) from by
      exact_mod_cast s.toSimpleGraph.degree_lt_card_verts v)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (t.toSimpleGraph.degree v),
    Nat.cast_nonneg (α := ℝ) (s.toSimpleGraph.degree v)]

/-- Jump bound for the degree increment. -/
theorem norm_incDegH_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (v : Fin N) (hN : 2 ≤ N)
    {t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ‖incDegH q v s t‖ ≤ 2 * (N : ℝ) + 2 := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hC : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    have : 0 < Nat.choose N 2 := Nat.choose_pos hN
    exact_mod_cast this
  have hCN : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    Nat.cast_choose_two (K := ℝ) N
  have hd : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by
    exact_mod_cast hne.card_pos
  set c : ℝ := (1 - q) / (s.discordantEdges.card : ℝ) with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef]; exact div_nonneg (by linarith) hd.le
  have hc1 : c ≤ 1 := by
    rw [hcdef, div_le_one hd]
    have : (1 : ℝ) ≤ (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
    linarith
  obtain ⟨hrow0, hrow1⟩ := discRowSum_bounds s v
  have hdeg := abs_degree_sub_le s t v
  have hdp := abs_edgeDensity_sub_le q hq0 hq1 s ht hN
  have hstep1 : ((N : ℝ) - 1) * |edgeDensity N t - edgeDensity N s| ≤ 1 := by
    have hle : ((N : ℝ) - 1) * (1 / (Nat.choose N 2 : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hC]
      nlinarith [hN', hNpos.le, hCN]
    nlinarith [hdp, Nat.cast_nonneg (α := ℝ) N, hNpos.le]
  have hdC : c * (s.discordantEdges.card : ℝ) = 1 - q := by
    rw [hcdef]; field_simp
  have hdrift : |c * (discRowSum s v -
      (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1))| ≤ (N : ℝ) + 1 := by
    have hsplit : |discRowSum s v -
        (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)| ≤
        |discRowSum s v| + |(s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)| := by
      have h := abs_add_le (discRowSum s v)
        (-((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)))
      simpa [sub_eq_add_neg] using h
    rw [abs_mul, abs_of_nonneg hc0]
    calc c * |discRowSum s v -
          (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)|
        = |discRowSum s v - (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)| * c := by ring
      _ ≤ (|discRowSum s v| + |(s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)|) * c :=
          mul_le_mul_of_nonneg_right hsplit hc0
      _ = |discRowSum s v| * c + |(s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)| * c := by ring
      _ ≤ (N : ℝ) + 1 := by
          have h1 : |discRowSum s v| * c ≤ (N : ℝ) := by
            rw [abs_of_nonneg hrow0]
            nlinarith [hc0, hc1, hrow0, hrow1, hNpos.le]
          have hz : |(s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)| = 
              (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1) := by
            rw [abs_of_nonneg]
            have hNm1 : (0:ℝ) ≤ (N:ℝ) - 1 := by linarith
            positivity
          have h2 : |(s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)| * c ≤ 1 := by
            rw [hz, show (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1) * c =
                ((N : ℝ) - 1) * (c * (s.discordantEdges.card : ℝ)) / (Nat.choose N 2 : ℝ) by ring]
            rw [hdC, div_le_one hC]
            nlinarith [hN', hNpos.le]
          linarith
  have hnorm : ‖incDegH q v s t‖ ≤ |incDegH q v s t 0 0| := by
    simpa only [incDegH, scalarMatrix] using norm_scalarMatrix_le
      ((t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
        - ((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s) + _)
  refine hnorm.trans ?_
  have hmain : |(t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
      - ((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s)| ≤ (N : ℝ) + 1 := by
    calc |(t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
          - (((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s))|
        ≤ |(t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)|
          + |((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s)| := abs_sub _ _
      _ ≤ (N : ℝ) + 1 := by
          rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ (N:ℝ) - 1)]
          nlinarith [hdeg, hstep1]
  have hxdef : incDegH q v s t 0 0 =
      ((t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
        - ((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s))
      + c * (discRowSum s v - (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)) := by
    rw [hcdef]
    simp [incDegH, scalarMatrix]
  rw [hxdef]
  calc |_ + c * _| ≤ _ + _ := abs_add_le _ _
    _ ≤ ((N : ℝ) + 1) + ((N : ℝ) + 1) := by
        gcongr
    _ = 2 * (N : ℝ) + 2 := by ring

/-- Jump bound for the centered-adjacency increment. -/
theorem norm_incA_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 2 ≤ N)
    {t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ‖incA q s t‖ ≤ 2 * (N : ℝ) + 6 := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hC : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    have : 0 < Nat.choose N 2 := Nat.choose_pos hN
    exact_mod_cast this
  have hCN : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    Nat.cast_choose_two (K := ℝ) N
  have hd : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by
    exact_mod_cast hne.card_pos
  obtain ⟨hc0, hc1⟩ := deletionCoef_bounds q hq0 hq1 s hne
  have hdp := abs_edgeDensity_sub_le q hq0 hq1 s ht hN
  set c : ℝ := (1 - q) / (s.discordantEdges.card : ℝ) with hcdef
  have hc0' : 0 ≤ c := by rw [hcdef]; exact hc0
  have hc1' : c ≤ 1 := by rw [hcdef]; exact hc1
  have hdC : c * (s.discordantEdges.card : ℝ) = 1 - q := by
    rw [hcdef]; field_simp
  have hdiff : ‖adjMatrix t - adjMatrix s‖ ≤ 2 * (N : ℝ) := by
    calc ‖adjMatrix t - adjMatrix s‖ ≤ ‖adjMatrix t‖ + ‖adjMatrix s‖ := norm_sub_le _ _
      _ ≤ (N : ℝ) + (N : ℝ) := add_le_add (l2_opNorm_adjMatrix_le t) (l2_opNorm_adjMatrix_le s)
      _ = 2 * (N : ℝ) := by ring
  have hNC : (N : ℝ) / (Nat.choose N 2 : ℝ) ≤ 2 := by
    rw [hCN]
    have hden : (0:ℝ) < (N:ℝ) * ((N:ℝ) - 1) / 2 := by
      have : (0:ℝ) < (N:ℝ) - 1 := by linarith
      positivity
    rw [div_le_iff₀ hden]
    nlinarith [hN', hNpos.le]
  have hvar : ‖(edgeDensity N t - edgeDensity N s) • onesMatrix N‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hprod : |edgeDensity N t - edgeDensity N s| * ‖onesMatrix N‖ ≤
        (1 / (Nat.choose N 2 : ℝ)) * (N : ℝ) :=
      mul_le_mul hdp l2_opNorm_onesMatrix_le (norm_nonneg _) (by positivity)
    calc |edgeDensity N t - edgeDensity N s| * ‖onesMatrix N‖
        ≤ (1 / (Nat.choose N 2 : ℝ)) * (N : ℝ) := hprod
      _ = (N : ℝ) / (Nat.choose N 2 : ℝ) := by ring
      _ ≤ 2 := hNC
  have hdrift : ‖c • (discAdjMatrix s -
      ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N)‖ ≤ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0']
    have hAd : ‖discAdjMatrix s‖ ≤ 2 * (s.discordantEdges.card : ℝ) :=
      l2_opNorm_discAdjMatrix_le s
    have hsplit : ‖discAdjMatrix s -
        ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N‖ ≤
        ‖discAdjMatrix s‖ + ‖((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N‖ :=
      norm_sub_le _ _
    have hJ2 : ‖((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N‖ ≤
        (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * (N : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      exact l2_opNorm_onesMatrix_le
    have hkey : c * (2 * (s.discordantEdges.card : ℝ) +
        (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * (N : ℝ)) ≤ 4 := by
      have h1 : c * (2 * (s.discordantEdges.card : ℝ)) ≤ 2 := by
        rw [show c * (2 * (s.discordantEdges.card : ℝ)) =
            2 * (c * (s.discordantEdges.card : ℝ)) by ring, hdC]
        linarith
      have h2 : c * ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * (N : ℝ)) ≤ 2 := by
        rw [show c * ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * (N : ℝ)) =
            (c * (s.discordantEdges.card : ℝ)) * (N : ℝ) / (Nat.choose N 2 : ℝ) by ring]
        rw [hdC, div_le_iff₀ hC]
        nlinarith [hN', hNpos.le, hCN]
      nlinarith [h1, h2]
    have hsum : ‖discAdjMatrix s‖ + ‖((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N‖
        ≤ 2 * (s.discordantEdges.card : ℝ) +
          (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * (N : ℝ) := by
      linarith [hAd, hJ2]
    nlinarith [hsplit, hsum, hkey, hc0']
  have hdecomp : incA q s t = (adjMatrix t - adjMatrix s) -
      (edgeDensity N t - edgeDensity N s) • onesMatrix N +
      c • (discAdjMatrix s - ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N) := by
    rw [hcdef]; rfl
  rw [hdecomp]
  calc ‖(adjMatrix t - adjMatrix s) - (edgeDensity N t - edgeDensity N s) • onesMatrix N
        + c • (discAdjMatrix s - ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N)‖
      ≤ ‖(adjMatrix t - adjMatrix s) - (edgeDensity N t - edgeDensity N s) • onesMatrix N‖
        + ‖c • (discAdjMatrix s - ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N)‖ :=
        norm_add_le _ _
    _ ≤ (‖adjMatrix t - adjMatrix s‖ + ‖(edgeDensity N t - edgeDensity N s) • onesMatrix N‖) + 4 := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ (2 * (N : ℝ) + 2) + 4 := by gcongr
    _ = 2 * (N : ℝ) + 6 := by ring

/-! ## Concrete Freedman witnesses and the mass-bound assembly -/

/-- The degree increment has a proved jump bound, so the Freedman witness needs no
external hypothesis. -/
noncomputable def witnessDegHProved {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hN : 2 ≤ N) (v : Fin N) :
    FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 1 :=
  witnessDegH v (2 * (N : ℝ) + 2) (by positivity)
    (fun s t' hs ht' => norm_incDegH_le q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) v hN ht')

/-- The centered-adjacency increment has a proved jump bound. -/
noncomputable def witnessAProved {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hN : 2 ≤ N) :
    FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 N :=
  witnessA (2 * (N : ℝ) + 6) (by positivity)
    (fun s t' hs ht' => norm_incA_le q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) hN ht')

set_option maxHeartbeats 1000000 in
/-- Freedman tail for the degree increment with the jump bound discharged. -/
theorem mass_eventDegH_le' {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γ γt : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement) (hN : 2 ≤ N) (v : Fin N) (L : ℕ)
    (s0 : State N) {t : ℝ} (ht : 0 < t) :
    EJP.Lib.Probability.massOf
      (EJP.Lib.Probability.pathPMF (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * Real.exp (-(t ^ 2) /
          (2 * ((L : ℝ) * (2 * (N : ℝ) + 2) ^ 2 + (2 * (N : ℝ) + 2) * t / 3))) := by
  exact mass_eventDegH_le (N := N) hF v L s0 (RD := 2 * (N : ℝ) + 2) (by positivity)
    (fun s t' hs ht' => norm_incDegH_le q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) v hN ht') ht

set_option maxHeartbeats 1000000 in
/-- Freedman tail for the centered-adjacency increment with the jump bound discharged. -/
theorem mass_eventA_le' {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γ γt : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement) (hN : 2 ≤ N) (L : ℕ)
    (s0 : State N) {t : ℝ} (ht : 0 < t) :
    EJP.Lib.Probability.massOf
      (EJP.Lib.Probability.pathPMF (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * (N : ℝ) * Real.exp (-(t ^ 2) /
          (2 * ((L : ℝ) * (2 * (N : ℝ) + 6) ^ 2 + (2 * (N : ℝ) + 6) * t / 3))) := by
  exact mass_eventA_le (N := N) hF L s0 (RA := 2 * (N : ℝ) + 6) (by positivity)
    (fun s t' hs ht' => norm_incA_le q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) hN ht') ht

/-! ## The five bad events and the epoch mass-bound assembly -/

/-- The centered-adjacency bad event. -/
@[expose] def evA {N : ℕ} (q : ℝ) {ε η γ γt : ℝ} (L : ℕ) (t : ℝ)
    (ω : Fin (L + 1) → State N) : Prop :=
  t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
    (ω (Fin.castSucc n)) (ω n.succ)‖

/-- The degree bad event. -/
@[expose] def evDegH {N : ℕ} (q : ℝ) {ε η γ γt : ℝ} (v : Fin N) (L : ℕ) (t : ℝ)
    (ω : Fin (L + 1) → State N) : Prop :=
  t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
    (ω (Fin.castSucc n)) (ω n.succ)‖

/-- The centered spin-product bad event. -/
@[expose] def evPhiPhi {N : ℕ} (q : ℝ) {ε η γ γt : ℝ} (L : ℕ) (t : ℝ)
    (ω : Fin (L + 1) → State N) : Prop :=
  t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incPhiPhi q)
    (ω (Fin.castSucc n)) (ω n.succ)‖

/-- The mean-phi bad event. -/
@[expose] def evMuPhi {N : ℕ} (q : ℝ) {ε η γ γt : ℝ} (i : Fin N) (L : ℕ) (t : ℝ)
    (ω : Fin (L + 1) → State N) : Prop :=
  t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incMuPhi q i)
    (ω (Fin.castSucc n)) (ω n.succ)‖

/-- The row-Z bad event. -/
@[expose] def evRowZ {N : ℕ} (q : ℝ) {ε η γ γt : ℝ} (a : Fin N → ℝ) (v : Fin N)
    (L : ℕ) (t : ℝ) (ω : Fin (L + 1) → State N) : Prop :=
  t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incRowZ q a v)
    (ω (Fin.castSucc n)) (ω n.succ)‖

/-- The `A` good event family. -/
@[expose] def bAOf (q : ℝ) (ε η γ γt : ℝ) (L : ℕ → ℕ) (tA : ℕ → ℝ) :
    ∀ N, (Fin (L N + 1) → State N) → Prop :=
  fun N ω => ¬ evA (ε := ε) (η := η) (γ := γ) (γt := γt) q (L N) (tA N) ω

/-- The degree good event family. -/
@[expose] def bDOf (q : ℝ) (ε η γ γt : ℝ) (vD : (N : ℕ) → Fin N) (L : ℕ → ℕ) (tD : ℕ → ℝ) :
    ∀ N, (Fin (L N + 1) → State N) → Prop :=
  fun N ω => ¬ evDegH (ε := ε) (η := η) (γ := γ) (γt := γt) q (vD N) (L N) (tD N) ω

/-- The `P` good event family. -/
@[expose] def bPOf (q : ℝ) (ε η γ γt : ℝ) (L : ℕ → ℕ) (tP : ℕ → ℝ) :
    ∀ N, (Fin (L N + 1) → State N) → Prop :=
  fun N ω => ¬ evPhiPhi (ε := ε) (η := η) (γ := γ) (γt := γt) q (L N) (tP N) ω

/-- The `M` good event family. -/
@[expose] def bMOf (q : ℝ) (ε η γ γt : ℝ) (iM : (N : ℕ) → Fin N) (L : ℕ → ℕ) (tM : ℕ → ℝ) :
    ∀ N, (Fin (L N + 1) → State N) → Prop :=
  fun N ω => ¬ evMuPhi (ε := ε) (η := η) (γ := γ) (γt := γt) q (iM N) (L N) (tM N) ω

/-- The `R` good event family. -/
@[expose] def bROf (q : ℝ) (ε η γ γt : ℝ) (aR : (N : ℕ) → Fin N → ℝ) (vR : (N : ℕ) → Fin N)
    (L : ℕ → ℕ) (tR : ℕ → ℝ) :
    ∀ N, (Fin (L N + 1) → State N) → Prop :=
  fun N ω => ¬ evRowZ (ε := ε) (η := η) (γ := γ) (γt := γt) q (aR N) (vR N) (L N) (tR N) ω

/-- **From five Freedman tail bounds to the epoch concentration mass bound.** The
deterministic teleology (`hTele`) is still an input; the five probabilistic bounds are
discharged. -/
theorem epochConcGoodMassBound_of_five_freedman
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γmax γtmax : ℝ}
    {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {tA tD tP tM tR : ℕ → ℝ} {errA errD errP errM errR : ℕ → ℝ}
    {vD : (N : ℕ) → Fin N} {iM : (N : ℕ) → Fin N}
    {aR : (N : ℕ) → Fin N → ℝ} {vR : (N : ℕ) → Fin N}
    (hA : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evA (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (L N) (tA N) ω)) ≤ errA N)
    (hD : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evDegH (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (vD N) (L N) (tD N) ω)) ≤ errD N)
    (hP : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evPhiPhi (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (L N) (tP N) ω)) ≤ errP N)
    (hM : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evMuPhi (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (iM N) (L N) (tM N) ω)) ≤ errM N)
    (hR : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evRowZ (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (aR N) (vR N) (L N) (tR N) ω)) ≤ errR N)
    (hTele : ∀ (k N : ℕ) (s0 : State N) (ω : Fin (L N + 1) → State N),
      ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))) →
        ¬ EpochMartingaleGood
          (bAOf q ε η γmax γtmax L tA N)
          (bDOf q ε η γmax γtmax vD L tD N)
          (bPOf q ε η γmax γtmax L tP N)
          (bMOf q ε η γmax γtmax iM L tM N)
          (bROf q ε η γmax γtmax aR vR L tR N) ω) :
    EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L
      (fun N => errA N + errD N + errP N + errM N + errR N) := by
  classical
  refine epochConcGoodMassBound_of_five
    (bA := bAOf q ε η γmax γtmax L tA)
    (bD := bDOf q ε η γmax γtmax vD L tD)
    (bP := bPOf q ε η γmax γtmax L tP)
    (bM := bMOf q ε η γmax γtmax iM L tM)
    (bR := bROf q ε η γmax γtmax aR vR L tR)
    hTele ?_
  intro k N s0 hgood hstop
  have hu := massOf_not_epochMartingaleGood_le
    (μ := EJP.Lib.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
    (bAOf q ε η γmax γtmax L tA N) (bDOf q ε η γmax γtmax vD L tD N)
    (bPOf q ε η γmax γtmax L tP N) (bMOf q ε η γmax γtmax iM L tM N)
    (bROf q ε η γmax γtmax aR vR L tR N)
  have hsetA : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ bAOf q ε η γmax γtmax L tA N ω) =
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        evA (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (L N) (tA N) ω) := by
    apply Finset.filter_congr; intro ω _; simp [bAOf]
  have hsetD : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ bDOf q ε η γmax γtmax vD L tD N ω) =
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        evDegH (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (vD N) (L N) (tD N) ω) := by
    apply Finset.filter_congr; intro ω _; simp [bDOf]
  have hsetP : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ bPOf q ε η γmax γtmax L tP N ω) =
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        evPhiPhi (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (L N) (tP N) ω) := by
    apply Finset.filter_congr; intro ω _; simp [bPOf]
  have hsetM : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ bMOf q ε η γmax γtmax iM L tM N ω) =
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        evMuPhi (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (iM N) (L N) (tM N) ω) := by
    apply Finset.filter_congr; intro ω _; simp [bMOf]
  have hsetR : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ bROf q ε η γmax γtmax aR vR L tR N ω) =
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        evRowZ (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (aR N) (vR N) (L N) (tR N) ω) := by
    apply Finset.filter_congr; intro ω _; simp [bROf]
  rw [hsetA, hsetD, hsetP, hsetM, hsetR] at hu
  linarith [hu, hA N s0, hD N s0, hP N s0, hM N s0, hR N s0]

/-- **Assembly with the `A` and `D` tails discharged.** The two increments whose jump
bounds are proved (`incA` and `incDegH`) contribute their explicit Freedman tails; the
other three remain as mass-bound hypotheses. -/
theorem epochConcGoodMassBound_of_five_freedman_two_proved
    (hF : External.DiscreteMatrixFreedmanStatement) (hN : ∀ N, 2 ≤ N)
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γmax γtmax : ℝ}
    {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {tA tD : ℕ → ℝ} (htA : ∀ N, 0 < tA N) (htD : ∀ N, 0 < tD N)
    {errP errM errR : ℕ → ℝ}
    {vD : (N : ℕ) → Fin N} {iM : (N : ℕ) → Fin N}
    {aR : (N : ℕ) → Fin N → ℝ} {vR : (N : ℕ) → Fin N}
    (hP : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evPhiPhi (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (L N) (tP N) ω)) ≤ errP N)
    (hM : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evMuPhi (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (iM N) (L N) (tM N) ω)) ≤ errM N)
    (hR : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evRowZ (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (aR N) (vR N) (L N) (tR N) ω)) ≤ errR N)
    (hTele : ∀ (k N : ℕ) (s0 : State N) (ω : Fin (L N + 1) → State N),
      ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))) →
        ¬ EpochMartingaleGood
          (bAOf q ε η γmax γtmax L tA N)
          (bDOf q ε η γmax γtmax vD L tD N)
          (bPOf q ε η γmax γtmax L tP N)
          (bMOf q ε η γmax γtmax iM L tM N)
          (bROf q ε η γmax γtmax aR vR L tR N) ω) :
    EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L
      (fun N => 2 * (N : ℝ) * Real.exp (-(tA N ^ 2) /
          (2 * ((L N : ℝ) * (2 * (N : ℝ) + 6) ^ 2 + (2 * (N : ℝ) + 6) * tA N / 3)))
        + 2 * Real.exp (-(tD N ^ 2) /
          (2 * ((L N : ℝ) * (2 * (N : ℝ) + 2) ^ 2 + (2 * (N : ℝ) + 2) * tD N / 3)))
        + errP N + errM N + errR N) := by
  classical
  refine epochConcGoodMassBound_of_five_freedman
    (errA := fun N => 2 * (N : ℝ) * Real.exp (-(tA N ^ 2) /
      (2 * ((L N : ℝ) * (2 * (N : ℝ) + 6) ^ 2 + (2 * (N : ℝ) + 6) * tA N / 3))))
    (errD := fun N => 2 * Real.exp (-(tD N ^ 2) /
      (2 * ((L N : ℝ) * (2 * (N : ℝ) + 2) ^ 2 + (2 * (N : ℝ) + 2) * tD N / 3))))
    (vD := vD) (iM := iM) (aR := aR) (vR := vR) ?_ ?_ hP hM hR hTele
  · intro N s0
    have hset : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evA (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (L N) (tA N) ω) =
        Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          tA N ≤ ‖∑ n : Fin (L N),
            stoppedIncrement (bootstrapStop q ε η γmax γtmax N) (incA q)
              (ω (Fin.castSucc n)) (ω n.succ)‖) := by
      apply Finset.filter_congr
      intro ω _
      simp [evA]
    rw [hset]
    exact mass_eventA_le' (N := N) hF (hN N) (L N) s0 (htA N)
  · intro N s0
    have hset : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evDegH (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (vD N) (L N) (tD N) ω) =
        Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          tD N ≤ ‖∑ n : Fin (L N),
            stoppedIncrement (bootstrapStop q ε η γmax γtmax N) (incDegH q (vD N))
              (ω (Fin.castSucc n)) (ω n.succ)‖) := by
      apply Finset.filter_congr
      intro ω _
      simp [evDegH]
    rw [hset]
    exact mass_eventDegH_le' (N := N) hF (hN N) (vD N) (L N) s0 (htD N)

/-! ## Reachability along a path -/

/-- One step of the stopped kernel drops at most one edge. -/
theorem stoppedStep_edges_card_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {stop : State N → Prop} [DecidablePred stop] (s : State N) {t : State N}
    (ht : t ∈ (stoppedStep q hq0 hq1 stop s).support) :
    s.edges.card ≤ t.edges.card + 1 := by
  by_cases hs : stop s
  · rw [stoppedStep_of_stop q hq0 hq1 hs] at ht
    rw [PMF.mem_support_pure_iff] at ht
    subst ht
    omega
  · rw [stoppedStep_of_not_stop q hq0 hq1 hs] at ht
    exact (edges_card_support_bounds q hq0 hq1 s ht).2

/-- Along a supported path of `L` steps the edge count drops by at most `L`. -/
theorem pathPMF_edges_card_reachable {α : Type*} (K : α → PMF α) (L : ℕ) (s0 : α)
    (e : α → ℕ) (hstep : ∀ s t, t ∈ (K s).support → e s ≤ e t + 1)
    {ω : Fin (L + 1) → α} (hω : ω ∈ (EJP.Lib.Probability.pathPMF K L s0).support) :
    e s0 ≤ e (ω (Fin.last L)) + L := by
  induction L generalizing s0 with
  | zero =>
      rw [EJP.Lib.Probability.pathPMF_zero] at hω
      rw [PMF.mem_support_pure_iff] at hω
      subst hω
      simp
  | succ L ih =>
      rw [EJP.Lib.Probability.pathPMF_succ] at hω
      obtain ⟨s1, hs1, hω⟩ :=
        (PMF.mem_support_bind_iff (p := K s0)
          (f := fun s1 => (EJP.Lib.Probability.pathPMF K L s1).map
            (fun ω => Fin.cons s0 ω)) (b := ω)).mp hω
      obtain ⟨ω', hω', hcons⟩ :=
        (PMF.mem_support_map_iff (f := fun ω => Fin.cons s0 ω)
          (p := EJP.Lib.Probability.pathPMF K L s1) (b := ω)).mp hω
      rw [← hcons, Fin.cons_last]
      have h1 : e s0 ≤ e s1 + 1 := hstep s0 s1 hs1
      have h2 : e s1 ≤ e (ω' (Fin.last L)) + L := ih s1 hω'
      omega

/-- Paths that violate the edge-drop budget have zero mass. -/
theorem massOf_pathPMF_not_reachable_eq_zero {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {stop : State N → Prop} [DecidablePred stop] (L : ℕ) (s0 : State N) :
    EJP.Lib.Probability.massOf
      (EJP.Lib.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s0)
      (Finset.univ.filter (fun ω : Fin (L + 1) → State N =>
        ¬ EpochReachable L s0 (ω (Fin.last L)))) = 0 := by
  unfold EJP.Lib.Probability.massOf
  refine Finset.sum_eq_zero fun ω hω => ?_
  rw [Finset.mem_filter] at hω
  have hp : EJP.Lib.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s0 ω = 0 := by
    rw [PMF.apply_eq_zero_iff]
    intro hsupp
    exact hω.2 (by
      unfold EpochReachable
      exact pathPMF_edges_card_reachable (stoppedStep q hq0 hq1 stop) L s0
        (fun s => s.edges.card)
        (fun s t ht => stoppedStep_edges_card_le q hq0 hq1 s ht) hsupp)
  rw [hp]
  simp

/-! ## Exact telescoping of the increments -/

/-- The finite telescope: consecutive differences over `Fin L` sum to the endpoint
difference. -/
theorem sum_sub_succ_castSucc {G : Type*} [AddCommGroup G] (L : ℕ)
    (f : Fin (L + 1) → G) :
    ∑ n : Fin L, (f n.succ - f n.castSucc) = f (Fin.last L) - f 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ n : Fin L, f n.succ) = (∑ i : Fin (L + 1), f i) - f 0 := by
    rw [Fin.sum_univ_succ f]
    abel
  have h2 : (∑ n : Fin L, f n.castSucc) = (∑ i : Fin (L + 1), f i) - f (Fin.last L) := by
    rw [Fin.sum_univ_castSucc f]
    abel
  rw [h1, h2]
  abel

/-- The centered-adjacency increment telescopes to the endpoint perturbation plus the
discordant-edge drift. -/
theorem sum_incA_eq {N : ℕ} (q : ℝ) (L : ℕ) (ω : Fin (L + 1) → State N) :
    ∑ n : Fin L, incA q (ω n.castSucc) (ω n.succ) =
      ((adjMatrix (ω (Fin.last L)) - edgeDensity N (ω (Fin.last L)) • onesMatrix N) -
        (adjMatrix (ω 0) - edgeDensity N (ω 0) • onesMatrix N)) +
      ∑ n : Fin L,
        ((1 - q) / ((ω (Fin.castSucc n)).discordantEdges.card : ℝ)) •
          (discAdjMatrix (ω (Fin.castSucc n)) -
            (((ω (Fin.castSucc n)).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
              onesMatrix N) := by
  have hterm : ∀ n : Fin L, incA q (ω n.castSucc) (ω n.succ) =
      ((adjMatrix (ω n.succ) - edgeDensity N (ω n.succ) • onesMatrix N) -
        (adjMatrix (ω n.castSucc) - edgeDensity N (ω n.castSucc) • onesMatrix N)) +
      ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
        (discAdjMatrix (ω n.castSucc) -
          (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
            onesMatrix N) := by
    intro n
    simp only [incA]
    module
  calc ∑ n : Fin L, incA q (ω n.castSucc) (ω n.succ)
      = ∑ n : Fin L,
          (((adjMatrix (ω n.succ) - edgeDensity N (ω n.succ) • onesMatrix N) -
            (adjMatrix (ω n.castSucc) - edgeDensity N (ω n.castSucc) • onesMatrix N)) +
          ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
            (discAdjMatrix (ω n.castSucc) -
              (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
                onesMatrix N)) := by
        exact Finset.sum_congr rfl (fun n _ => hterm n)
    _ = (∑ n : Fin L,
          ((adjMatrix (ω n.succ) - edgeDensity N (ω n.succ) • onesMatrix N) -
            (adjMatrix (ω n.castSucc) - edgeDensity N (ω n.castSucc) • onesMatrix N))) +
        ∑ n : Fin L,
          ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
            (discAdjMatrix (ω n.castSucc) -
              (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
                onesMatrix N) := Finset.sum_add_distrib
    _ = _ := by
        let F : Fin (L + 1) → Matrix (Fin N) (Fin N) ℝ :=
          fun k => adjMatrix (ω k) - edgeDensity N (ω k) • onesMatrix N
        have hfun : (∑ n : Fin L,
            (adjMatrix (ω n.succ) - edgeDensity N (ω n.succ) • onesMatrix N -
              (adjMatrix (ω n.castSucc) - edgeDensity N (ω n.castSucc) • onesMatrix N)))
            = ∑ n : Fin L, (F n.succ - F n.castSucc) := rfl
        rw [hfun, sum_sub_succ_castSucc]

/-- A `1 × 1` matrix is determined by its single entry. -/
theorem scalarMatrix_apply_zero {M : Matrix (Fin 1) (Fin 1) ℝ} :
    scalarMatrix (M 0 0) = M := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

/-- A finite sum of scalar matrices is the scalar matrix of the summed entries. -/
theorem sum_scalarMatrix {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∑ i, scalarMatrix (x i) = scalarMatrix (∑ i, x i) := by
  ext a b
  fin_cases a
  fin_cases b
  simp [scalarMatrix]

/-- The degree increment telescopes to the endpoint perturbation plus the discordant
degree drift. -/
theorem sum_incDegH_eq {N : ℕ} (q : ℝ) (L : ℕ) (v : Fin N) (ω : Fin (L + 1) → State N) :
    ∑ n : Fin L, incDegH q v (ω n.castSucc) (ω n.succ) =
      scalarMatrix
        (((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
          ((ω 0).toSimpleGraph.degree v : ℝ) -
          ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0)) +
          ∑ n : Fin L,
            ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
              (discRowSum (ω n.castSucc) v -
                ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                  ((N : ℝ) - 1))) := by
  have hdeg : (∑ n : Fin L,
      (((ω n.succ).toSimpleGraph.degree v : ℝ) - ((ω n.castSucc).toSimpleGraph.degree v : ℝ)))
      = ((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) - ((ω 0).toSimpleGraph.degree v : ℝ) := by
    have := sum_sub_succ_castSucc L (fun k : Fin (L + 1) => ((ω k).toSimpleGraph.degree v : ℝ))
    simpa using this
  have hdp : (∑ n : Fin L, (edgeDensity N (ω n.succ) - edgeDensity N (ω n.castSucc)))
      = edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0) := by
    have := sum_sub_succ_castSucc L (fun k : Fin (L + 1) => edgeDensity N (ω k))
    simpa using this
  have hterm : ∀ n : Fin L, incDegH q v (ω n.castSucc) (ω n.succ) =
      scalarMatrix
        ((((ω n.succ).toSimpleGraph.degree v : ℝ) - ((ω n.castSucc).toSimpleGraph.degree v : ℝ)) -
          ((N : ℝ) - 1) * (edgeDensity N (ω n.succ) - edgeDensity N (ω n.castSucc)) +
          ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
            (discRowSum (ω n.castSucc) v -
              ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                ((N : ℝ) - 1))) := by
    intro n
    rw [show incDegH q v (ω n.castSucc) (ω n.succ) =
        scalarMatrix (incDegH q v (ω n.castSucc) (ω n.succ) 0 0) from
      (scalarMatrix_apply_zero).symm]
    congr 1
  have hscalar : (∑ n : Fin L,
      ((((ω n.succ).toSimpleGraph.degree v : ℝ) - ((ω n.castSucc).toSimpleGraph.degree v : ℝ)) -
        ((N : ℝ) - 1) * (edgeDensity N (ω n.succ) - edgeDensity N (ω n.castSucc)) +
        ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
          (discRowSum (ω n.castSucc) v -
            ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
              ((N : ℝ) - 1))))
      = ((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) - ((ω 0).toSimpleGraph.degree v : ℝ) -
        ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0)) +
        ∑ n : Fin L,
          ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
            (discRowSum (ω n.castSucc) v -
              ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                ((N : ℝ) - 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdeg, hdp]
  calc ∑ n : Fin L, incDegH q v (ω n.castSucc) (ω n.succ)
      = ∑ n : Fin L, scalarMatrix
          ((((ω n.succ).toSimpleGraph.degree v : ℝ) - ((ω n.castSucc).toSimpleGraph.degree v : ℝ)) -
            ((N : ℝ) - 1) * (edgeDensity N (ω n.succ) - edgeDensity N (ω n.castSucc)) +
            ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
              (discRowSum (ω n.castSucc) v -
                ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                  ((N : ℝ) - 1))) := by
        exact Finset.sum_congr rfl (fun n _ => hterm n)
    _ = _ := by
        rw [sum_scalarMatrix, hscalar]

/-- The centered spin-product increment telescopes to the endpoint difference plus the
Laplacian and diagonal drifts. -/
theorem sum_incPhiPhi_eq {N : ℕ} (q : ℝ) (L : ℕ) (ω : Fin (L + 1) → State N) :
    ∑ n : Fin L, incPhiPhi q (ω n.castSucc) (ω n.succ) =
      (phiMatrix (ω (Fin.last L)) - phiMatrix (ω 0)) +
      ∑ n : Fin L,
        ((q / (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) •
            (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *
                phiMatrix (ω n.castSucc) +
              phiMatrix (ω n.castSucc) *
                EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc))) -
          ((2 * q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
            (piPerp N * Matrix.diagonal (discDeg (ω n.castSucc)) * piPerp N)) := by
  let D : Fin L → Matrix (Fin N) (Fin N) ℝ := fun n =>
    (q / (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) •
        (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *
            phiMatrix (ω n.castSucc) +
          phiMatrix (ω n.castSucc) *
            EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc))) -
      ((2 * q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
        (piPerp N * Matrix.diagonal (discDeg (ω n.castSucc)) * piPerp N)
  have hterm : ∀ n : Fin L, incPhiPhi q (ω n.castSucc) (ω n.succ) =
      (phiMatrix (ω n.succ) - phiMatrix (ω n.castSucc)) + D n := by
    intro n
    simp only [incPhiPhi, D]
    module
  calc ∑ n : Fin L, incPhiPhi q (ω n.castSucc) (ω n.succ)
      = ∑ n : Fin L, ((phiMatrix (ω n.succ) - phiMatrix (ω n.castSucc)) + D n) :=
        Finset.sum_congr rfl (fun n _ => hterm n)
    _ = (∑ n : Fin L, (phiMatrix (ω n.succ) - phiMatrix (ω n.castSucc))) + ∑ n : Fin L, D n :=
        Finset.sum_add_distrib
    _ = (phiMatrix (ω (Fin.last L)) - phiMatrix (ω 0)) + ∑ n : Fin L, D n := by
        let F : Fin (L + 1) → Matrix (Fin N) (Fin N) ℝ := fun k => phiMatrix (ω k)
        have hF : (∑ n : Fin L, (phiMatrix (ω n.succ) - phiMatrix (ω n.castSucc)))
            = ∑ n : Fin L, (F n.succ - F n.castSucc) := rfl
        rw [hF, sum_sub_succ_castSucc]
    _ = (phiMatrix (ω (Fin.last L)) - phiMatrix (ω 0)) +
        ∑ n : Fin L,
          ((q / (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) •
              (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *
                  phiMatrix (ω n.castSucc) +
                phiMatrix (ω n.castSucc) *
                  EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc))) -
            ((2 * q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
              (piPerp N * Matrix.diagonal (discDeg (ω n.castSucc)) * piPerp N)) := rfl

/-- The mean-phi increment telescopes to the endpoint difference plus the drift. -/
theorem sum_incMuPhi_eq {N : ℕ} (q : ℝ) (L : ℕ) (i : Fin N) (ω : Fin (L + 1) → State N) :
    ∑ n : Fin L, incMuPhi q i (ω n.castSucc) (ω n.succ) =
      scalarMatrix
        (stateMeanSpin (ω (Fin.last L)) * statePhiVec (ω (Fin.last L)) i -
          stateMeanSpin (ω 0) * statePhiVec (ω 0) i +
          ∑ n : Fin L,
            ((q / (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) *
                stateMeanSpin (ω n.castSucc) *
                (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *ᵥ
                  statePhiVec (ω n.castSucc)) i -
              ((2 * q) / ((N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) *
                (discDeg (ω n.castSucc) i -
                  (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) / (N : ℝ)))) := by
  let D : Fin L → ℝ := fun n =>
    (q / (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) * stateMeanSpin (ω n.castSucc) *
        (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *ᵥ
          statePhiVec (ω n.castSucc)) i -
      ((2 * q) / ((N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) *
        (discDeg (ω n.castSucc) i -
          (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) / (N : ℝ))
  have htel : (∑ n : Fin L,
      (stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) i -
        stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i))
      = stateMeanSpin (ω (Fin.last L)) * statePhiVec (ω (Fin.last L)) i -
        stateMeanSpin (ω 0) * statePhiVec (ω 0) i := by
    have := sum_sub_succ_castSucc L
      (fun k : Fin (L + 1) => stateMeanSpin (ω k) * statePhiVec (ω k) i)
    simpa using this
  have hterm : ∀ n : Fin L, incMuPhi q i (ω n.castSucc) (ω n.succ) =
      scalarMatrix
        ((stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) i -
            stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i) + D n) := by
    intro n
    simp only [incMuPhi, D]
    ring
  calc ∑ n : Fin L, incMuPhi q i (ω n.castSucc) (ω n.succ)
      = ∑ n : Fin L, scalarMatrix
          ((stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) i -
              stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i) + D n) :=
        Finset.sum_congr rfl (fun n _ => hterm n)
    _ = scalarMatrix (∑ n : Fin L,
          ((stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) i -
              stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i) + D n)) :=
        sum_scalarMatrix _
    _ = scalarMatrix
        (stateMeanSpin (ω (Fin.last L)) * statePhiVec (ω (Fin.last L)) i -
          stateMeanSpin (ω 0) * statePhiVec (ω 0) i +
          ∑ n : Fin L, D n) := by
        rw [Finset.sum_add_distrib, htel]
    _ = _ := rfl

/-- The row-Z increment telescopes to the endpoint difference plus the drift. -/
theorem sum_incRowZ_eq {N : ℕ} (q : ℝ) (L : ℕ) (a : Fin N → ℝ) (v : Fin N)
    (ω : Fin (L + 1) → State N) :
    ∑ n : Fin L, incRowZ q a v (ω n.castSucc) (ω n.succ) =
      scalarMatrix
        (rowZ a v (ω (Fin.last L)) - rowZ a v (ω 0) +
          ∑ n : Fin L,
            ((q / (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) *
                (spinVec (ω n.castSucc) v *
                    (∑ i, a i *
                      (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *ᵥ
                        statePhiVec (ω n.castSucc)) i) +
                  (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *ᵥ
                    statePhiVec (ω n.castSucc)) v *
                    (∑ i, a i * statePhiVec (ω n.castSucc) i)) -
              ((2 * q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
                discDeg (ω n.castSucc) v *
                (a v - (1 / (N : ℝ)) * ∑ i, a i))) := by
  let D : Fin L → ℝ := fun n =>
    (q / (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) *
        (spinVec (ω n.castSucc) v *
            (∑ i, a i *
              (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *ᵥ
                statePhiVec (ω n.castSucc)) i) +
          (EJP.P25_EJP1465.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *ᵥ
            statePhiVec (ω n.castSucc)) v *
            (∑ i, a i * statePhiVec (ω n.castSucc) i)) -
      ((2 * q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
        discDeg (ω n.castSucc) v * (a v - (1 / (N : ℝ)) * ∑ i, a i)
  have htel : (∑ n : Fin L, (rowZ a v (ω n.succ) - rowZ a v (ω n.castSucc)))
      = rowZ a v (ω (Fin.last L)) - rowZ a v (ω 0) := by
    have := sum_sub_succ_castSucc L (fun k : Fin (L + 1) => rowZ a v (ω k))
    simpa using this
  have hterm : ∀ n : Fin L, incRowZ q a v (ω n.castSucc) (ω n.succ) =
      scalarMatrix ((rowZ a v (ω n.succ) - rowZ a v (ω n.castSucc)) + D n) := by
    intro n
    simp only [incRowZ, D]
    ring
  calc ∑ n : Fin L, incRowZ q a v (ω n.castSucc) (ω n.succ)
      = ∑ n : Fin L, scalarMatrix ((rowZ a v (ω n.succ) - rowZ a v (ω n.castSucc)) + D n) :=
        Finset.sum_congr rfl (fun n _ => hterm n)
    _ = scalarMatrix (∑ n : Fin L,
          ((rowZ a v (ω n.succ) - rowZ a v (ω n.castSucc)) + D n)) :=
        sum_scalarMatrix _
    _ = scalarMatrix (rowZ a v (ω (Fin.last L)) - rowZ a v (ω 0) + ∑ n : Fin L, D n) := by
        rw [Finset.sum_add_distrib, htel]
    _ = _ := rfl

/-- The spectral norm of a scalar matrix is exactly the absolute value of its entry. -/
theorem norm_scalarMatrix (x : ℝ) : ‖scalarMatrix x‖ = |x| := by
  have h : scalarMatrix x = x • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [scalarMatrix]
  rw [h, norm_smul, Real.norm_eq_abs, norm_one, mul_one]

/-- The deterministic drift control: the cumulative discordant-edge drift is bounded in
operator norm, and the cumulative degree drift is bounded uniformly in the vertex. -/
@[expose] def EpochDriftControl {N : ℕ} (q : ℝ) (L : ℕ) (ΔA Δd : ℝ)
    (ω : Fin (L + 1) → State N) : Prop :=
  ‖∑ n : Fin L,
      ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
        (discAdjMatrix (ω n.castSucc) -
          (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
            onesMatrix N)‖ ≤ ΔA ∧
    ∀ v : Fin N,
      |∑ n : Fin L,
        ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
          (discRowSum (ω n.castSucc) v -
            ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
              ((N : ℝ) - 1))| ≤ Δd

/-- **The epoch teleology from the `A` and `D` martingale bounds and the drift control.**
If the cumulative centered-adjacency sum is below `tA`, the degree sum below `tD`, and the
drift sums are bounded by `ΔA`, `Δd`, then the endpoint is `EpochConcGood` with tolerances
`tA + ΔA` and `tD + Δd`. -/
theorem epochConcGood_of_incA_incDegH {N : ℕ} (q : ℝ) (L : ℕ)
    (ω : Fin (L + 1) → State N) (s0 : State N) {δA δd tA tD ΔA Δd : ℝ}
    (hstart : ω 0 = s0)
    (hA : ¬ (tA ≤ ‖∑ n : Fin L, incA q (ω n.castSucc) (ω n.succ)‖))
    (hD : ∀ v : Fin N,
      ¬ (tD ≤ ‖∑ n : Fin L, incDegH q v (ω n.castSucc) (ω n.succ)‖))
    (hdrift : EpochDriftControl q L ΔA Δd ω)
    (hδA : tA + ΔA ≤ δA) (hδd : tD + Δd ≤ δd) :
    EpochConcGood δA δd s0 (ω (Fin.last L)) := by
  have hstartA : adjMatrix (ω 0) = adjMatrix s0 := by rw [hstart]
  have hstartP : edgeDensity N (ω 0) = edgeDensity N s0 := by rw [hstart]
  constructor
  · have htel := sum_incA_eq q L ω
    have hrepr : (adjMatrix (ω (Fin.last L)) -
          edgeDensity N (ω (Fin.last L)) • onesMatrix N) -
          (adjMatrix (ω 0) - edgeDensity N (ω 0) • onesMatrix N) =
        (∑ n : Fin L, incA q (ω n.castSucc) (ω n.succ)) -
          (∑ n : Fin L,
            ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
              (discAdjMatrix (ω n.castSucc) -
                (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
                  onesMatrix N)) := by
      rw [htel]
      module
    have hnorm : ‖(adjMatrix (ω (Fin.last L)) -
          edgeDensity N (ω (Fin.last L)) • onesMatrix N) -
          (adjMatrix (ω 0) - edgeDensity N (ω 0) • onesMatrix N)‖ ≤ tA + ΔA := by
      rw [hrepr]
      calc ‖(∑ n : Fin L, incA q (ω n.castSucc) (ω n.succ)) -
            (∑ n : Fin L,
              ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
                (discAdjMatrix (ω n.castSucc) -
                  (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
                    onesMatrix N))‖
          ≤ ‖∑ n : Fin L, incA q (ω n.castSucc) (ω n.succ)‖ +
            ‖∑ n : Fin L,
              ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
                (discAdjMatrix (ω n.castSucc) -
                  (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
                    onesMatrix N)‖ := norm_sub_le _ _
        _ ≤ tA + ΔA := by
            have hlt : ‖∑ n : Fin L, incA q (ω n.castSucc) (ω n.succ)‖ < tA := not_le.mp hA
            linarith [hdrift.1]
    have hgoal : (adjMatrix (ω (Fin.last L)) - adjMatrix s0 -
        (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) • onesMatrix N) =
        (adjMatrix (ω (Fin.last L)) - edgeDensity N (ω (Fin.last L)) • onesMatrix N) -
          (adjMatrix (ω 0) - edgeDensity N (ω 0) • onesMatrix N) := by
      rw [hstartA, hstartP]
      module
    change ‖adjMatrix (ω (Fin.last L)) - adjMatrix s0 -
        (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) • onesMatrix N‖ ≤ δA
    rw [hgoal]
    exact hnorm.trans hδA
  · intro v
    have htel := sum_incDegH_eq q L v ω
    -- compare the telescoped scalar with the endpoint degree expression
    have hx : (∑ n : Fin L, incDegH q v (ω n.castSucc) (ω n.succ)) 0 0 =
        (((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) - ((ω 0).toSimpleGraph.degree v : ℝ) -
          ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0))) +
        (∑ n : Fin L,
          ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
            (discRowSum (ω n.castSucc) v -
              ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                ((N : ℝ) - 1))) := by
      rw [htel]
      simp [scalarMatrix]
    have hnorm : |(∑ n : Fin L, incDegH q v (ω n.castSucc) (ω n.succ)) 0 0| < tD := by
      have hlt : ‖∑ n : Fin L, incDegH q v (ω n.castSucc) (ω n.succ)‖ < tD := not_le.mp (hD v)
      rw [htel, norm_scalarMatrix] at hlt
      rw [htel]
      simpa [scalarMatrix] using hlt
    -- combine
    have hcomb : |((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
        ((ω 0).toSimpleGraph.degree v : ℝ) -
        ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0))| ≤ tD + Δd := by
      let X := ((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
        ((ω 0).toSimpleGraph.degree v : ℝ) -
        ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0))
      let Y := ∑ n : Fin L,
        ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
          (discRowSum (ω n.castSucc) v -
            ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1))
      have hlt : |X + Y| < tD := by
        rw [hx] at hnorm
        exact hnorm
      have htri : |X| ≤ |X + Y| + |Y| := by
        have h : X = (X + Y) - Y := by ring
        calc |X| = |(X + Y) - Y| := by
              conv_lhs => rw [h]
          _ ≤ |X + Y| + |Y| := abs_sub (X + Y) Y
      linarith [htri, le_of_lt hlt, hdrift.2 v]
    have hfinal : |((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
        (s0.toSimpleGraph.degree v : ℝ) - (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) *
          ((N : ℝ) - 1)| ≤ δd := by
      have hrewrite : ((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
          (s0.toSimpleGraph.degree v : ℝ) - (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) *
            ((N : ℝ) - 1) =
          ((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) - ((ω 0).toSimpleGraph.degree v : ℝ) -
            ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0)) := by
        rw [hstart]
        ring_nf
      rw [hrewrite]
      exact hcomb.trans hδd
    exact hfinal

end EJP.P25_EJP1465

