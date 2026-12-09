module

public import EJP.P25_EJP1465.EpochJumpBounds

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace EJP.P25_EJP1465

/-- Every consecutive pair of a supported path is a supported kernel step. -/
theorem pathPMF_step_mem_support {α : Type*} (K : α → PMF α) {L : ℕ} {s0 : α}
    {ω : Fin (L + 1) → α} (hω : ω ∈ (EJP.Lib.Probability.pathPMF K L s0).support)
    (n : Fin L) : ω n.succ ∈ (K (ω n.castSucc)).support := by
  induction L generalizing s0 with
  | zero => exact Fin.elim0 n
  | succ L ih =>
      rw [EJP.Lib.Probability.pathPMF_succ] at hω
      obtain ⟨s1, hs1, hω⟩ :=
        (PMF.mem_support_bind_iff (p := K s0)
          (f := fun s1 => (EJP.Lib.Probability.pathPMF K L s1).map
            (fun ω => Fin.cons s0 ω)) (b := ω)).mp hω
      obtain ⟨ω', hω', hcons⟩ :=
        (PMF.mem_support_map_iff (f := fun ω => Fin.cons s0 ω)
          (p := EJP.Lib.Probability.pathPMF K L s1) (b := ω)).mp hω
      rw [← hcons]
      refine Fin.cases ?_ (fun k => ?_) n
      · have h0 : ω' 0 = s1 := EJP.Lib.Probability.pathPMF_support_zero K L s1 hω'
        simpa [Fin.cons_succ, Fin.cons_zero, h0] using hs1
      · have hk := ih hω' k
        simpa [Fin.cons_succ, Fin.cons_zero] using hk

/-- **Stopped telescoping.** On a supported stopped path, the stopped increments of
`(f t - f s) + drift s` sum to the endpoint difference plus the drift of the active
steps. -/
theorem sum_stoppedIncrement_eq {N d : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {stop : State N → Prop} [DecidablePred stop]
    (f drift : State N → Matrix (Fin d) (Fin d) ℝ) (L : ℕ) (s0 : State N)
    {ω : Fin (L + 1) → State N}
    (hsupp : ω ∈ (EJP.Lib.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s0).support) :
    ∑ n : Fin L,
      stoppedIncrement stop (fun s t => (f t - f s) + drift s) (ω n.castSucc) (ω n.succ)
      = (f (ω (Fin.last L)) - f (ω 0)) +
        ∑ n : Fin L,
          if stop (ω n.castSucc) then 0 else drift (ω n.castSucc) := by
  have hterm : ∀ n : Fin L,
      stoppedIncrement stop (fun s t => (f t - f s) + drift s) (ω n.castSucc) (ω n.succ)
        = (f (ω n.succ) - f (ω n.castSucc)) +
          (if stop (ω n.castSucc) then 0 else drift (ω n.castSucc)) := by
    intro n
    by_cases hs : stop (ω n.castSucc)
    · have hstep := pathPMF_step_mem_support (stoppedStep q hq0 hq1 stop) hsupp n
      rw [stoppedStep_of_stop q hq0 hq1 hs] at hstep
      rw [PMF.mem_support_pure_iff] at hstep
      rw [stoppedIncrement_of_stop hs, hstep]
      simp [hs]
    · rw [stoppedIncrement_of_not_stop hs]
      simp [hs]
  calc ∑ n : Fin L,
        stoppedIncrement stop (fun s t => (f t - f s) + drift s) (ω n.castSucc) (ω n.succ)
      = ∑ n : Fin L,
          ((f (ω n.succ) - f (ω n.castSucc)) +
            (if stop (ω n.castSucc) then 0 else drift (ω n.castSucc))) :=
        Finset.sum_congr rfl (fun n _ => hterm n)
    _ = (∑ n : Fin L, (f (ω n.succ) - f (ω n.castSucc))) +
        ∑ n : Fin L, (if stop (ω n.castSucc) then 0 else drift (ω n.castSucc)) :=
        Finset.sum_add_distrib
    _ = (f (ω (Fin.last L)) - f (ω 0)) +
        ∑ n : Fin L, (if stop (ω n.castSucc) then 0 else drift (ω n.castSucc)) := by
        let F : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ := fun k => f (ω k)
        have hF : (∑ n : Fin L, (f (ω n.succ) - f (ω n.castSucc)))
            = ∑ n : Fin L, (F n.succ - F n.castSucc) := rfl
        rw [hF, sum_sub_succ_castSucc]

/-- The stopped drift control: the gated cumulative discordant-edge drift is bounded in
operator norm, and the gated cumulative degree drift is bounded uniformly in the vertex. -/
@[expose] def StoppedEpochDriftControl {N : ℕ} (q : ℝ) (L : ℕ) {ε η γ γt : ℝ}
    (ΔA Δd : ℝ) (ω : Fin (L + 1) → State N) : Prop :=
  ‖∑ n : Fin L,
      if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
      else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
        (discAdjMatrix (ω n.castSucc) -
          (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
            onesMatrix N)‖ ≤ ΔA ∧
    ∀ v : Fin N,
      |∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
          (discRowSum (ω n.castSucc) v -
            ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
              ((N : ℝ) - 1))| ≤ Δd

/-- Scalar matrices are additive. -/
theorem scalarMatrix_add' (a b : ℝ) :
    scalarMatrix a + scalarMatrix b = scalarMatrix (a + b) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [scalarMatrix]

/-- Scalar matrices are subtractive. -/
theorem scalarMatrix_sub' (a b : ℝ) :
    scalarMatrix a - scalarMatrix b = scalarMatrix (a - b) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [scalarMatrix]

/-- **Stopped epoch teleology from the `A` and `D` martingale bounds and the gated drift
control.** This is the deterministic content of `hTele` for the stopped chain: the
good-start and path-support hypotheses enter through `hstart` and `hsupp`. -/
theorem epochConcGood_of_stopped_incA_incDegH {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η γ γt : ℝ} (L : ℕ) (ω : Fin (L + 1) → State N) (s0 : State N)
    {δA δd tA tD ΔA Δd : ℝ}
    (hstart : ω 0 = s0)
    (hsupp : ω ∈ (EJP.Lib.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    (hA : ¬ (tA ≤ ‖∑ n : Fin L,
      stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q) (ω n.castSucc) (ω n.succ)‖))
    (hD : ∀ v : Fin N, ¬ (tD ≤ ‖∑ n : Fin L,
      stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v) (ω n.castSucc) (ω n.succ)‖))
    (hdrift : StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q L ΔA Δd ω)
    (hδA : tA + ΔA ≤ δA) (hδd : tD + Δd ≤ δd) :
    EpochConcGood δA δd s0 (ω (Fin.last L)) := by
  have hstartA : adjMatrix (ω 0) = adjMatrix s0 := by rw [hstart]
  have hstartP : edgeDensity N (ω 0) = edgeDensity N s0 := by rw [hstart]
  constructor
  · let fA : State N → Matrix (Fin N) (Fin N) ℝ :=
      fun s => adjMatrix s - edgeDensity N s • onesMatrix N
    let driftA : State N → Matrix (Fin N) (Fin N) ℝ :=
      fun s => ((1 - q) / (s.discordantEdges.card : ℝ)) •
        (discAdjMatrix s - ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
          onesMatrix N)
    have hfamA : (fun s t => (fA t - fA s) + driftA s) = incA q := by
      funext s t
      simp only [fA, driftA, incA]
      module
    have htel := sum_stoppedIncrement_eq q hq0 hq1 fA driftA L s0 hsupp
    rw [hfamA] at htel
    have hrepr : fA (ω (Fin.last L)) - fA (ω 0) =
        (∑ n : Fin L,
          stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
            (ω n.castSucc) (ω n.succ)) -
        (∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftA (ω n.castSucc)) := by
      rw [htel]
      abel
    have hnorm : ‖fA (ω (Fin.last L)) - fA (ω 0)‖ ≤ tA + ΔA := by
      rw [hrepr]
      calc ‖(∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
            (ω n.castSucc) (ω n.succ)) -
          (∑ n : Fin L,
            if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftA (ω n.castSucc))‖
          ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
              (ω n.castSucc) (ω n.succ)‖ +
            ‖∑ n : Fin L,
              if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftA (ω n.castSucc)‖ :=
            norm_sub_le _ _
        _ ≤ tA + ΔA := by
            have hlt : ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
                (ω n.castSucc) (ω n.succ)‖ < tA := not_le.mp hA
            have hdr : ‖∑ n : Fin L,
                if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftA (ω n.castSucc)‖ ≤ ΔA := by
              simpa only [driftA] using hdrift.1
            linarith
    have hgoal : (adjMatrix (ω (Fin.last L)) - adjMatrix s0 -
        (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) • onesMatrix N) =
        fA (ω (Fin.last L)) - fA (ω 0) := by
      simp only [fA]
      rw [hstartA, hstartP]
      module
    change ‖adjMatrix (ω (Fin.last L)) - adjMatrix s0 -
        (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) • onesMatrix N‖ ≤ δA
    rw [hgoal]
    exact hnorm.trans hδA
  · intro v
    let fD : State N → Matrix (Fin 1) (Fin 1) ℝ :=
      fun s => scalarMatrix (((s.toSimpleGraph.degree v : ℝ)) -
        ((N : ℝ) - 1) * edgeDensity N s)
    let driftD : State N → Matrix (Fin 1) (Fin 1) ℝ :=
      fun s => scalarMatrix (((1 - q) / (s.discordantEdges.card : ℝ)) *
        (discRowSum s v - ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) *
          ((N : ℝ) - 1)))
    have hfamD : (fun s t => (fD t - fD s) + driftD s) = incDegH q v := by
      funext s t
      simp only [fD, driftD, incDegH, scalarMatrix_sub', scalarMatrix_add']
      ring
    have htel := sum_stoppedIncrement_eq q hq0 hq1 fD driftD L s0 hsupp
    rw [hfamD] at htel
    have hrepr : fD (ω (Fin.last L)) - fD (ω 0) =
        (∑ n : Fin L,
          stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
            (ω n.castSucc) (ω n.succ)) -
        (∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftD (ω n.castSucc)) := by
      rw [htel]
      abel
    have hstep_supp := pathPMF_step_mem_support
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) hsupp
    have hnorm : |(fD (ω (Fin.last L)) - fD (ω 0)) 0 0| ≤ tD + Δd := by
      rw [hrepr]
      simp only [Matrix.sub_apply]
      have hlt : |(∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
            (ω n.castSucc) (ω n.succ)) 0 0| < tD := by
        have hlt' : ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
            (ω n.castSucc) (ω n.succ)‖ < tD := not_le.mp (hD v)
        have hsc : (∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
            (ω n.castSucc) (ω n.succ)) =
            scalarMatrix ((∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N)
              (incDegH q v) (ω n.castSucc) (ω n.succ)) 0 0) := by
          ext i j
          fin_cases i
          fin_cases j
          simp [scalarMatrix]
        rw [hsc, norm_scalarMatrix] at hlt'
        exact hlt'
      let X : Fin L → ℝ := fun n =>
        ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
          (discRowSum (ω n.castSucc) v -
            ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1))
      have hdr : |(∑ n : Fin L,
            if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftD (ω n.castSucc)) 0 0| ≤ Δd := by
        have hsummand : ∀ n : Fin L,
            (if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftD (ω n.castSucc)) =
            scalarMatrix (if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else X n) := by
          intro n
          split_ifs with h
          · rfl
          · simp only [driftD, X]
        have hY : (∑ n : Fin L,
            if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftD (ω n.castSucc)) =
            scalarMatrix (∑ n : Fin L,
              if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else X n) := by
          rw [Finset.sum_congr rfl (fun n _ => hsummand n), sum_scalarMatrix]
        rw [hY]
        simp only [scalarMatrix]
        simpa only [X] using hdrift.2 v
      have htri : |(∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
            (ω n.castSucc) (ω n.succ)) 0 0 -
          (∑ n : Fin L,
            if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftD (ω n.castSucc)) 0 0| ≤
          |(∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
            (ω n.castSucc) (ω n.succ)) 0 0| +
          |(∑ n : Fin L,
            if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftD (ω n.castSucc)) 0 0| :=
        abs_sub _ _
      linarith [htri, le_of_lt hlt, hdr]
    have hfinal : |((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
        (s0.toSimpleGraph.degree v : ℝ) - (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) *
          ((N : ℝ) - 1)| ≤ δd := by
      have hval : (fD (ω (Fin.last L)) - fD (ω 0)) 0 0 =
          (((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
            ((ω 0).toSimpleGraph.degree v : ℝ) -
            ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0))) := by
        simp [fD, scalarMatrix]
        ring
      rw [hval] at hnorm
      have hrewrite : ((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
          (s0.toSimpleGraph.degree v : ℝ) - (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) *
            ((N : ℝ) - 1) =
          ((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) - ((ω 0).toSimpleGraph.degree v : ℝ) -
            ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0)) := by
        rw [hstart]
        ring_nf
      rw [hrewrite]
      exact hnorm.trans hδd
    exact hfinal

/-- Finite union bound: the mass of "some `P i` holds" is at most the sum of the masses. -/
theorem massOf_exists_le_sum {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (p : PMF α) (P : ι → α → Prop) [∀ i, DecidablePred (P i)]
    [DecidablePred fun a => ∃ i, P i a] :
    EJP.Lib.Probability.massOf p (Finset.univ.filter (fun a => ∃ i, P i a)) ≤
      ∑ i, EJP.Lib.Probability.massOf p (Finset.univ.filter (P i)) := by
  classical
  have hbiUnion : Finset.univ.filter (fun a => ∃ i, P i a) =
      Finset.univ.biUnion (fun i => Finset.univ.filter (P i)) := by
    ext a
    simp [Finset.mem_biUnion]
  rw [hbiUnion]
  have h : ∀ s : Finset ι,
      EJP.Lib.Probability.massOf p (s.biUnion (fun i => Finset.univ.filter (P i))) ≤
        ∑ i ∈ s, EJP.Lib.Probability.massOf p (Finset.univ.filter (P i)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [EJP.Lib.Probability.massOf]
    | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        calc EJP.Lib.Probability.massOf p
              (Finset.univ.filter (P a) ∪ s.biUnion (fun i => Finset.univ.filter (P i)))
            ≤ EJP.Lib.Probability.massOf p (Finset.univ.filter (P a)) +
              EJP.Lib.Probability.massOf p
                (s.biUnion (fun i => Finset.univ.filter (P i))) :=
              EJP.Lib.Probability.massOf_union_le _ _ _
          _ ≤ EJP.Lib.Probability.massOf p (Finset.univ.filter (P a)) +
              ∑ i ∈ s, EJP.Lib.Probability.massOf p (Finset.univ.filter (P i)) := by
              linarith [ih]
  simpa using h Finset.univ

/-- The good degree event family, uniform in the vertex. -/
@[expose] def bDOfAll (q : ℝ) (ε η γ γt : ℝ) (L : ℕ → ℕ) (tD : ℕ → ℝ) :
    ∀ N, (Fin (L N + 1) → State N) → Prop :=
  fun N ω => ∀ v : Fin N,
    ¬ evDegH (ε := ε) (η := η) (γ := γ) (γt := γt) q v (L N) (tD N) ω

/-- **Assembly with the degree event uniform in the vertex.** The five mass bounds are
stated for the bad sets (the complements of the good event families), exactly as produced
by the Freedman tail lemmas; the degree bound is for the union over all vertices. -/
theorem epochConcGoodMassBound_of_five_freedman_all
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γmax γtmax : ℝ}
    {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {tA tD tP tM tR : ℕ → ℝ} {errA errD errP errM errR : ℕ → ℝ}
    {iM : (N : ℕ) → Fin N} {aR : (N : ℕ) → Fin N → ℝ} {vR : (N : ℕ) → Fin N}
    (hA : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bAOf q ε η γmax γtmax L tA N ω)) ≤ errA N)
    (hD : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bDOfAll q ε η γmax γtmax L tD N ω)) ≤ errD N)
    (hP : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bPOf q ε η γmax γtmax L tP N ω)) ≤ errP N)
    (hM : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bMOf q ε η γmax γtmax iM L tM N ω)) ≤ errM N)
    (hR : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bROf q ε η γmax γtmax aR vR L tR N ω)) ≤ errR N)
    (hTele : ∀ (k N : ℕ) (s0 : State N) (ω : Fin (L N + 1) → State N),
      ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))) →
        ¬ EpochMartingaleGood
          (bAOf q ε η γmax γtmax L tA N)
          (bDOfAll q ε η γmax γtmax L tD N)
          (bPOf q ε η γmax γtmax L tP N)
          (bMOf q ε η γmax γtmax iM L tM N)
          (bROf q ε η γmax γtmax aR vR L tR N) ω) :
    EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L
      (fun N => errA N + errD N + errP N + errM N + errR N) := by
  classical
  refine epochConcGoodMassBound_of_five
    (bA := bAOf q ε η γmax γtmax L tA)
    (bD := bDOfAll q ε η γmax γtmax L tD)
    (bP := bPOf q ε η γmax γtmax L tP)
    (bM := bMOf q ε η γmax γtmax iM L tM)
    (bR := bROf q ε η γmax γtmax aR vR L tR)
    hTele ?_
  intro k N s0 hgood hstop
  have hu := massOf_not_epochMartingaleGood_le
    (μ := EJP.Lib.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
    (bAOf q ε η γmax γtmax L tA N) (bDOfAll q ε η γmax γtmax L tD N)
    (bPOf q ε η γmax γtmax L tP N) (bMOf q ε η γmax γtmax iM L tM N)
    (bROf q ε η γmax γtmax aR vR L tR N)
  linarith [hu, hA N s0, hD N s0, hP N s0, hM N s0, hR N s0]

/-- **`hTele` from the stopped teleology.** On a supported stopped path with the same
start, the conjunction of the five good events implies `EpochConcGood`, provided the
gated drift control and the threshold inequalities hold. -/
theorem hTele_of_stopped_incA_incDegH {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η γ γt : ℝ} (L : ℕ) (ω : Fin (L + 1) → State N) (s0 : State N)
    {δA δd tA tD ΔA Δd : ℝ}
    (hstart : ω 0 = s0)
    (hsupp : ω ∈ (EJP.Lib.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    (hdrift : StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q L ΔA Δd ω)
    (hδA : tA + ΔA ≤ δA) (hδd : tD + Δd ≤ δd)
    (bP bM bR : (Fin (L + 1) → State N) → Prop) :
    EpochMartingaleGood
      (bAOf q ε η γ γt L (fun _ => tA) N)
      (bDOfAll q ε η γ γt L (fun _ => tD) N) bP bM bR ω →
    EpochConcGood δA δd s0 (ω (Fin.last L)) := by
  intro hgood
  refine epochConcGood_of_stopped_incA_incDegH q hq0 hq1 L ω s0 hstart hsupp ?_ ?_ hdrift hδA hδd
  · simpa [bAOf, evA] using hgood.1
  · intro v
    simpa [bDOfAll, evDegH] using hgood.2.1 v

/-- **End-to-end epoch concentration mass bound.** The five bad-set mass bounds and the
supported `hTele` implication give `EpochConcGoodMassBound`, with the gated drift control
and the threshold inequalities as the only extra hypotheses. The passage from the
supported implication to the full path space uses `massOf_filter_mono_support`. -/
theorem epochConcGoodMassBound_of_five_freedman_support
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γmax γtmax : ℝ}
    {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {tA tD tP tM tR : ℕ → ℝ} {errA errD errP errM errR : ℕ → ℝ}
    {iM : (N : ℕ) → Fin N} {aR : (N : ℕ) → Fin N → ℝ} {vR : (N : ℕ) → Fin N}
    {ΔA Δd : ℕ → ℕ → ℝ}
    (hA : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bAOf q ε η γmax γtmax L tA N ω)) ≤ errA N)
    (hD : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bDOfAll q ε η γmax γtmax L tD N ω)) ≤ errD N)
    (hP : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bPOf q ε η γmax γtmax L tP N ω)) ≤ errP N)
    (hM : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bMOf q ε η γmax γtmax iM L tM N ω)) ≤ errM N)
    (hR : ∀ (N : ℕ) (s0 : State N),
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bROf q ε η γmax γtmax aR vR L tR N ω)) ≤ errR N)
    (hdrift : ∀ (k N : ℕ) (s0 : State N) (ω : Fin (L N + 1) → State N),
      ω ∈ (EJP.Lib.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0).support →
      StoppedEpochDriftControl (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (L N)
        (ΔA N k) (Δd N k) ω)
    (hδA : ∀ (N k : ℕ), tA N + ΔA N k ≤ δA N k)
    (hδd : ∀ (N k : ℕ), tD N + Δd N k ≤ δd N k) :
    EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L
      (fun N => errA N + errD N + errP N + errM N + errR N) := by
  classical
  intro k N s0 hgood hstop
  have hu := massOf_not_epochMartingaleGood_le
    (μ := EJP.Lib.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
    (bAOf q ε η γmax γtmax L tA N) (bDOfAll q ε η γmax γtmax L tD N)
    (bPOf q ε η γmax γtmax L tP N) (bMOf q ε η γmax γtmax iM L tM N)
    (bROf q ε η γmax γtmax aR vR L tR N)
  have hupper : EJP.Lib.Probability.massOf
      (EJP.Lib.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ EpochMartingaleGood
          (bAOf q ε η γmax γtmax L tA N) (bDOfAll q ε η γmax γtmax L tD N)
          (bPOf q ε η γmax γtmax L tP N) (bMOf q ε η γmax γtmax iM L tM N)
          (bROf q ε η γmax γtmax aR vR L tR N) ω)) ≤
      errA N + errD N + errP N + errM N + errR N := by
    linarith [hu, hA N s0, hD N s0, hP N s0, hM N s0, hR N s0]
  calc EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N)))))
      ≤ EJP.Lib.Probability.massOf
          (EJP.Lib.Probability.pathPMF
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
          (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
            ¬ EpochMartingaleGood
              (bAOf q ε η γmax γtmax L tA N) (bDOfAll q ε η γmax γtmax L tD N)
              (bPOf q ε η γmax γtmax L tP N) (bMOf q ε η γmax γtmax iM L tM N)
              (bROf q ε η γmax γtmax aR vR L tR N) ω)) := by
        apply EJP.Lib.Probability.massOf_filter_mono_support
        intro ω hω hECG hEMG
        exact hECG (hTele_of_stopped_incA_incDegH q hq0 hq1 (L N) ω s0
          (EJP.Lib.Probability.pathPMF_support_zero
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0 hω)
          hω (hdrift k N s0 ω hω) (hδA N k) (hδd N k)
          (bPOf q ε η γmax γtmax L tP N) (bMOf q ε η γmax γtmax iM L tM N)
          (bROf q ε η γmax γtmax aR vR L tR N) hEMG)
    _ ≤ errA N + errD N + errP N + errM N + errR N := hupper

end EJP.P25_EJP1465
