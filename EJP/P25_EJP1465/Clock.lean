module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import EJP.Lib.Probability.PMF
public import EJP.Lib.Probability.Binomial
public import EJP.Lib.RandomWalk.LazySSRW
public import EJP.P25_EJP1465.Dynamics

open scoped BigOperators ENNReal NNReal

public section

namespace EJP.P25_EJP1465

/-!
# Coupled walk–deletion lower bound (P25_EJP1465)

A shadow lazy walk (the minority count) and a deletion counter are coupled to
the voter chain on a finite state space. If the shadow walk stays in the
interior and at least $\binom N2$ deletions occur, every edge is gone and both
opinions remain, so the final state lies in $A_N$.
-/

/-- The finite coupled state: voter state, shadow walk site, deletion count. -/
abbrev Coupled (N : ℕ) := State N × Fin (N + 1) × Fin (Nat.choose N 2 + 1)

/-- Start of the coupled chain. -/
@[expose] noncomputable def coupledStart (N : ℕ) : Coupled N :=
  (State.balancedInit N, ⟨N / 2, by omega⟩, ⟨0, by omega⟩)

/-- The coupled one-step transition. -/
@[expose] noncomputable def coupledStep {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Coupled N → PMF (Coupled N)
  | (s, w, d) =>
    if hs : s.IsAbsorbed then PMF.pure (s, w, d)
    else
      let hne : s.discordantEdges.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
        simpa [State.IsAbsorbed] using hs)
      (EJP.Lib.Probability.uniformOfFinset s.discordantEdges hne).bind (fun e =>
        (outcomePMF q hq0 hq1).bind (fun i =>
          PMF.pure (match i with
            | 0 => (s.adoptOne e, ⟨min N (w.1 + 1), by omega⟩, d)
            | 1 => (s.adoptZero e, ⟨w.1 - 1, by omega⟩, d)
            | _ => (s.deleteEdge e, w, ⟨min (Nat.choose N 2) (d.1 + 1), by omega⟩))))

/-- The coupled chain after `n` steps. -/
@[expose] noncomputable def coupledChain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) : PMF (Coupled N) :=
  EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n (coupledStart N)

/-! ### Basic mass lemmas -/

/-- Mass of a point mass on a finite set. -/
theorem massOf_pure_eq {α : Type*} [Fintype α] [DecidableEq α] (a : α) (s : Finset α) :
    EJP.Lib.Probability.massOf (PMF.pure a) s = if a ∈ s then 1 else 0 := by
  unfold EJP.Lib.Probability.massOf
  by_cases ha : a ∈ s
  · rw [Finset.sum_eq_single_of_mem a ha]
    · simp [PMF.pure_apply, ha]
    · intro b _ hb
      simp [PMF.pure_apply, hb]
  · simp only [ha, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b hb
    have : b ≠ a := fun h => ha (h ▸ hb)
    simp [PMF.pure_apply, this]

/-- Mass of a pushforward. -/
theorem massOf_map_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : PMF α) (f : α → β) (T : Finset β) :
    EJP.Lib.Probability.massOf (p.map f) T =
      EJP.Lib.Probability.massOf p (Finset.univ.filter (fun a => f a ∈ T)) := by
  classical
  rw [← PMF.bind_pure_comp, EJP.Lib.Probability.massOf_bind]
  unfold EJP.Lib.Probability.massOf
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  have := massOf_pure_eq (f a) T
  simp only [Function.comp_apply]
  unfold EJP.Lib.Probability.massOf at this
  rw [this]
  split_ifs <;> simp

/-- Mass is monotone along sets which agree on the support. -/
theorem massOf_le_of_support {α : Type*} [Fintype α] [DecidableEq α] (p : PMF α)
    {S T : Finset α} (h : ∀ a ∈ p.support, a ∈ S → a ∈ T) :
    EJP.Lib.Probability.massOf p S ≤ EJP.Lib.Probability.massOf p T := by
  unfold EJP.Lib.Probability.massOf
  calc ∑ a ∈ S, (p a).toReal = ∑ a ∈ S.filter (fun a => a ∈ T), (p a).toReal := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro a haS haT
        have : p a = 0 := by
          by_contra hne
          exact haT (Finset.mem_filter.mpr ⟨haS, h a ((PMF.mem_support_iff _ _).mpr hne) haS⟩)
        simp [this]
    _ ≤ ∑ a ∈ T, (p a).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => (Finset.mem_filter.mp ha).2)
          (fun a _ _ => ENNReal.toReal_nonneg)

/-- The `0` outcome has mass $q/2$. -/
theorem outcomePMF_zero (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (outcomePMF q hq0 hq1 (0 : Fin 3)).toReal = q / 2 := by
  unfold outcomePMF
  simp
  change ((NNReal.mk (q / 2) (by positivity) : NNReal) : ENNReal).toReal = q / 2
  exact ENNReal.coe_toReal _

/-- The `1` outcome has mass $q/2$. -/
theorem outcomePMF_one (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (outcomePMF q hq0 hq1 (1 : Fin 3)).toReal = q / 2 := by
  unfold outcomePMF
  simp
  change ((NNReal.mk (q / 2) (by positivity) : NNReal) : ENNReal).toReal = q / 2
  exact ENNReal.coe_toReal _

/-! ### Step structure and support invariant -/

/-- A nonempty discordant-edge set forces both opinions to be present. -/
theorem zCount_interior_of_discordant {N : ℕ} (s : State N) {e : Sym2 (Fin N)}
    (he : s.isDiscordant e = true) : 0 < s.zCount ∧ s.zCount < N := by
  revert he
  refine Sym2.ind ?_ e
  intro u v he
  simp only [State.isDiscordant_mk] at he
  by_cases hu : u ∈ s.ones <;> by_cases hv : v ∈ s.ones <;> simp [hu, hv] at he
  · refine ⟨Finset.card_pos.mpr ⟨u, hu⟩, ?_⟩
    have : s.ones.card < (Finset.univ : Finset (Fin N)).card :=
      Finset.card_lt_card ⟨Finset.subset_univ _, fun h => hv (h (Finset.mem_univ v))⟩
    simpa [State.zCount] using this
  · refine ⟨Finset.card_pos.mpr ⟨v, hv⟩, ?_⟩
    have : s.ones.card < (Finset.univ : Finset (Fin N)).card :=
      Finset.card_lt_card ⟨Finset.subset_univ _, fun h => hu (h (Finset.mem_univ u))⟩
    simpa [State.zCount] using this

theorem coupledStep_absorbed {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (w d) (hs : s.IsAbsorbed) :
    coupledStep q hq0 hq1 (s, w, d) = PMF.pure (s, w, d) := by
  simp [coupledStep, hs]

theorem coupledStep_nonabsorbed {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (w d) (hs : ¬ s.IsAbsorbed) :
    coupledStep q hq0 hq1 (s, w, d) =
      (EJP.Lib.Probability.uniformOfFinset s.discordantEdges
        (Finset.nonempty_iff_ne_empty.mpr (by simpa [State.IsAbsorbed] using hs))).bind (fun e =>
        (outcomePMF q hq0 hq1).bind (fun i =>
          PMF.pure (match i with
            | 0 => (s.adoptOne e, (⟨min N (w.1 + 1), by omega⟩ : Fin (N + 1)), d)
            | 1 => (s.adoptZero e, (⟨w.1 - 1, by omega⟩ : Fin (N + 1)), d)
            | _ => (s.deleteEdge e, w,
                (⟨min (Nat.choose N 2) (d.1 + 1), by omega⟩ : Fin (Nat.choose N 2 + 1)))))) := by
  simp [coupledStep, hs]

theorem stepPMF_nonabsorbed {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hs : ¬ s.IsAbsorbed) :
    stepPMF q hq0 hq1 s =
      (EJP.Lib.Probability.uniformOfFinset s.discordantEdges
        (Finset.nonempty_iff_ne_empty.mpr (by simpa [State.IsAbsorbed] using hs))).bind (fun e =>
        (outcomePMF q hq0 hq1).bind (fun i =>
          PMF.pure (match i with
            | 0 => s.adoptOne e
            | 1 => s.adoptZero e
            | _ => s.deleteEdge e))) := by
  have hne : s.discordantEdges.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    simpa [State.IsAbsorbed] using hs)
  simp [stepPMF, hne]
  rfl

theorem coupledStep_map_fst {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (c : Coupled N) :
    (coupledStep q hq0 hq1 c).map Prod.fst = stepPMF q hq0 hq1 c.1 := by
  obtain ⟨s, w, d⟩ := c
  by_cases hs : s.IsAbsorbed
  · rw [coupledStep_absorbed q hq0 hq1 s w d hs, PMF.pure_map, stepPMF_fixed_of_absorbed q hq0 hq1 s hs]
  · rw [coupledStep_nonabsorbed q hq0 hq1 s w d hs, PMF.map_bind, stepPMF_nonabsorbed q hq0 hq1 s hs]
    congr 1
    funext e
    rw [PMF.map_bind]
    congr 1
    funext i
    rw [PMF.pure_map]
    fin_cases i <;> rfl

/-- The voter-state marginal of the coupled chain is the voter chain. -/
theorem coupledChain_fst_marginal {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    (coupledChain (N := N) q hq0 hq1 n).map Prod.fst =
      chainPMF q hq0 hq1 (State.balancedInit N) n := by
  induction n with
  | zero => simp [coupledChain, chainPMF, EJP.Lib.Probability.iterateKernel, coupledStart, PMF.pure_map]
  | succ n ih =>
    have h1 : coupledChain (N := N) q hq0 hq1 (n + 1) =
        (coupledChain q hq0 hq1 n).bind (coupledStep q hq0 hq1) := rfl
    have h2 : chainPMF q hq0 hq1 (State.balancedInit N) (n + 1) =
        (chainPMF q hq0 hq1 (State.balancedInit N) n).bind (stepPMF q hq0 hq1) := rfl
    rw [h1, h2, PMF.map_bind, ← ih, PMF.bind_map]
    congr 1
    funext c
    exact coupledStep_map_fst q hq0 hq1 c

/-- Invariant of the coupled chain: the walk coordinate always equals the opinion-1 count, and
before absorption the remaining edges plus deletions account for all edges. -/
def CoupledInv {N : ℕ} (c : Coupled N) : Prop :=
  c.1.zCount = c.2.1.1 ∧ (¬ c.1.IsAbsorbed → c.1.edges.card + c.2.2.1 = Nat.choose N 2)

theorem coupledInv_step {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c c' : Coupled N) (hc : CoupledInv c) (hc' : c' ∈ (coupledStep q hq0 hq1 c).support) :
    CoupledInv c' := by
  obtain ⟨s, w, d⟩ := c
  obtain ⟨hz, hcard⟩ := hc
  simp only at hz hcard
  by_cases hs : s.IsAbsorbed
  · rw [coupledStep_absorbed q hq0 hq1 s w d hs, PMF.mem_support_pure_iff] at hc'
    subst hc'
    exact ⟨hz, fun h => absurd hs h⟩
  · have hcard' := hcard hs
    rw [coupledStep_nonabsorbed q hq0 hq1 s w d hs, PMF.mem_support_bind_iff] at hc'
    obtain ⟨e, he_supp, hi⟩ := hc'
    have he : e ∈ s.discordantEdges :=
      (EJP.Lib.Probability.mem_support_uniformOfFinset s.discordantEdges
        (Finset.nonempty_iff_ne_empty.mpr (by simpa [State.IsAbsorbed] using hs)) e).mp he_supp
    rw [PMF.mem_support_bind_iff] at hi
    obtain ⟨i, _, hi⟩ := hi
    rw [PMF.mem_support_pure_iff] at hi
    have heE : e ∈ s.edges := (Finset.mem_filter.mp he).1
    have heD : s.isDiscordant e = true := (Finset.mem_filter.mp he).2
    obtain ⟨hpos, hltN⟩ := zCount_interior_of_discordant s heD
    have hcardpos : 0 < s.edges.card := Finset.card_pos.mpr ⟨_, heE⟩
    fin_cases i
    · have hi' : c' = (s.adoptOne e,
          (⟨min N (w.1 + 1), by omega⟩ : Fin (N + 1)), d) := hi
      subst hi'
      refine ⟨?_, fun _ => ?_⟩
      · show (s.adoptOne _).zCount = min N (w.1 + 1)
        rw [State.zCount_adoptOne s heD]; omega
      · exact hcard'
    · have hi' : c' = (s.adoptZero e,
          (⟨w.1 - 1, by omega⟩ : Fin (N + 1)), d) := hi
      subst hi'
      refine ⟨?_, fun _ => ?_⟩
      · show (s.adoptZero _).zCount = w.1 - 1
        rw [State.zCount_adoptZero s heD]; omega
      · exact hcard'
    · have hi' : c' = (s.deleteEdge e, w,
          (⟨min (Nat.choose N 2) (d.1 + 1), by omega⟩ : Fin (Nat.choose N 2 + 1))) := hi
      subst hi'
      refine ⟨hz, fun _ => ?_⟩
      show (s.deleteEdge _).edges.card + min (Nat.choose N 2) (d.1 + 1) = Nat.choose N 2
      rw [State.edges_card_deleteEdge s heE]; omega

theorem coupledInv_chain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    ∀ c ∈ (coupledChain (N := N) q hq0 hq1 n).support, CoupledInv c := by
  induction n with
  | zero =>
    intro c hc
    simp only [coupledChain, EJP.Lib.Probability.iterateKernel, PMF.mem_support_pure_iff] at hc
    subst hc
    refine ⟨?_, fun _ => ?_⟩
    · simp [coupledStart, State.balancedInit_zCount]
    · simp [coupledStart, State.balancedInit, State.completeEdges_card]
  | succ n ih =>
    intro c hc
    have h1 : coupledChain (N := N) q hq0 hq1 (n + 1) =
        (coupledChain q hq0 hq1 n).bind (coupledStep q hq0 hq1) := rfl
    rw [h1, PMF.mem_support_bind_iff] at hc
    obtain ⟨a, ha, hc⟩ := hc
    exact coupledInv_step q hq0 hq1 a c (ih a ha) hc

/-- Support invariant of the coupled chain. -/
theorem coupled_support_invariant {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ)
    (c : Coupled N) (hc : c ∈ (coupledChain q hq0 hq1 n).support) :
    (¬ c.1.IsAbsorbed → c.1.zCount = c.2.1.1 ∧
        c.1.edges.card + c.2.2.1 = Nat.choose N 2) ∧
      (c.1.IsAbsorbed → 0 < c.2.1.1 → c.2.1.1 < N → EventA c.1) := by
  obtain ⟨hz, hcard⟩ := coupledInv_chain q hq0 hq1 n c hc
  refine ⟨fun h => ⟨hz, hcard h⟩, fun habs hw0 hwN => ?_⟩
  have hpos : 0 < c.1.zMin := by
    unfold State.zMin
    rw [State.zCount] at hz
    rw [hz]
    omega
  exact ⟨not_connected_of_absorbed_of_zMin_pos habs hpos, hpos⟩

/-! ### Walk lower bound -/

/-- Coupled states whose walk coordinate lies in the interior. -/
@[expose] noncomputable def wInterior (N : ℕ) : Finset (Coupled N) := by
  classical
  exact Finset.univ.filter (fun c : Coupled N => 0 < c.2.1.1 ∧ c.2.1.1 < N)

theorem iterateKernel_succ_left {α : Type*} (K : α → PMF α) (c : α) (n : ℕ) :
    EJP.Lib.Probability.iterateKernel K (n + 1) c =
      (K c).bind (EJP.Lib.Probability.iterateKernel K n) := by
  have h := EJP.Lib.Probability.iterateKernel_bind_iterateKernel K c 1 n
  rw [show EJP.Lib.Probability.iterateKernel K 1 c = K c by
    simp [EJP.Lib.Probability.iterateKernel]] at h
  rw [show n + 1 = 1 + n by omega, ← h]

theorem survProb_succ_eq (N : ℕ) (α : ℝ) (n x : ℕ) :
    EJP.Lib.RandomWalk.survProb N α (n + 1) x =
      EJP.Lib.RandomWalk.step N α (fun y => EJP.Lib.RandomWalk.survProb N α n y) x := by
  unfold EJP.Lib.RandomWalk.survProb
  rw [Function.iterate_succ_apply']

/-- From every coupled state, the interior mass dominates the lazy-walk survival probability. -/
theorem coupled_walk_ge {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    ∀ c : Coupled N, EJP.Lib.RandomWalk.survProb N (1 - q) n c.2.1.1 ≤
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n c) (wInterior N) := by
  induction n with
  | zero =>
    intro c
    obtain ⟨s, w, d⟩ := c
    classical
    simp only [EJP.Lib.Probability.iterateKernel, massOf_pure_eq, wInterior,
      EJP.Lib.RandomWalk.survProb, Function.iterate_zero, id, EJP.Lib.RandomWalk.interiorIndicator,
      Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp
  | succ n ih =>
    intro c
    obtain ⟨s, w, d⟩ := c
    rw [iterateKernel_succ_left]
    by_cases hs : s.IsAbsorbed
    · rw [coupledStep_absorbed q hq0 hq1 s w d hs, PMF.pure_bind]
      exact le_trans (EJP.Lib.RandomWalk.survProb_antitone (by linarith) (by linarith) _
        (Nat.le_succ n)) (ih (s, w, d))
    · rw [coupledStep_nonabsorbed q hq0 hq1 s w d hs, PMF.bind_bind]
      apply EJP.Lib.Probability.massOf_uniformOfFinset_bind_ge
      intro e _
      rw [PMF.bind_bind]
      simp only [PMF.pure_bind]
      rw [EJP.Lib.Probability.massOf_bind, Fin.sum_univ_three]
      show EJP.Lib.RandomWalk.survProb N (1 - q) (n + 1) w.1 ≤
        (outcomePMF q hq0 hq1 0).toReal * EJP.Lib.Probability.massOf
          (EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n
            (s.adoptOne e,
              (⟨min N (w.1 + 1), by omega⟩ : Fin (N + 1)), d)) (wInterior N) +
        (outcomePMF q hq0 hq1 1).toReal * EJP.Lib.Probability.massOf
          (EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n
            (s.adoptZero e,
              (⟨w.1 - 1, by omega⟩ : Fin (N + 1)), d)) (wInterior N) +
        (outcomePMF q hq0 hq1 2).toReal * EJP.Lib.Probability.massOf
          (EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n
            (s.deleteEdge e, w,
              (⟨min (Nat.choose N 2) (d.1 + 1), by omega⟩ : Fin (Nat.choose N 2 + 1))))
          (wInterior N)
      have h0 := ih (s.adoptOne e, (⟨min N (w.1 + 1), by omega⟩ : Fin (N + 1)), d)
      have h1 := ih (s.adoptZero e, (⟨w.1 - 1, by omega⟩ : Fin (N + 1)), d)
      have h2 := ih (s.deleteEdge e, w,
        (⟨min (Nat.choose N 2) (d.1 + 1), by omega⟩ : Fin (Nat.choose N 2 + 1)))
      simp only at h0 h1 h2
      rw [outcomePMF_zero, outcomePMF_one, outcomePMF_two, survProb_succ_eq]
      have hm0 := EJP.Lib.Probability.massOf_nonneg
        (EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n
          (s.adoptOne e,
            (⟨min N (w.1 + 1), by omega⟩ : Fin (N + 1)), d)) (wInterior N)
      have hm1 := EJP.Lib.Probability.massOf_nonneg
        (EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n
          (s.adoptZero e,
            (⟨w.1 - 1, by omega⟩ : Fin (N + 1)), d)) (wInterior N)
      have hm2 := EJP.Lib.Probability.massOf_nonneg
        (EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n
          (s.deleteEdge e, w,
            (⟨min (Nat.choose N 2) (d.1 + 1), by omega⟩ : Fin (Nat.choose N 2 + 1))))
        (wInterior N)
      have hqh : 0 ≤ q / 2 := by positivity
      have h1q : 0 ≤ 1 - q := by linarith
      unfold EJP.Lib.RandomWalk.step
      split_ifs with hw
      · have e1 : min N (w.1 + 1) = w.1 + 1 := by omega
        have h0' := (le_of_eq (by rw [e1] : EJP.Lib.RandomWalk.survProb N (1 - q) n (w.1 + 1) =
          EJP.Lib.RandomWalk.survProb N (1 - q) n (min N (w.1 + 1)))).trans h0
        beta_reduce
        have := mul_le_mul_of_nonneg_left h0' hqh
        have := mul_le_mul_of_nonneg_left h1 hqh
        have := mul_le_mul_of_nonneg_left h2 h1q
        nlinarith
      · have := mul_nonneg hqh hm0
        have := mul_nonneg hqh hm1
        have := mul_nonneg h1q hm2
        linarith

/-! ### Binomial recurrences -/

theorem binomProb_nonneg' (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ EJP.Lib.Probability.binomProb n p k := by
  unfold EJP.Lib.Probability.binomProb
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem binomProb_succ_zero (n : ℕ) (p : ℝ) :
    EJP.Lib.Probability.binomProb (n + 1) p 0 =
      (1 - p) * EJP.Lib.Probability.binomProb n p 0 := by
  simp [EJP.Lib.Probability.binomProb, pow_succ]
  ring

theorem binomProb_succ_succ (n : ℕ) (p : ℝ) (j : ℕ) :
    EJP.Lib.Probability.binomProb (n + 1) p (j + 1) =
      p * EJP.Lib.Probability.binomProb n p j +
        (1 - p) * EJP.Lib.Probability.binomProb n p (j + 1) := by
  unfold EJP.Lib.Probability.binomProb
  rw [Nat.choose_succ_succ, Nat.cast_add]
  by_cases h : j + 1 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : j + 1 + m - j = m + 1 := by omega
    have e2 : j + 1 + m - (j + 1) = m := by omega
    have e3 : j + 1 + m + 1 - (j + 1) = m + 1 := by omega
    rw [e1, e2, e3]
    ring
  · have hc : Nat.choose n (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have e3 : n + 1 - (j + 1) = n - j := by omega
    rw [hc, e3]
    by_cases hjn : j = n
    · subst hjn
      simp [pow_succ]
      ring
    · have : Nat.choose n j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]

/-! ### Deletion counter lower tail -/

/-- Not-yet-absorbed coupled states whose deletion counter equals `j`. -/
@[expose] noncomputable def notAbsAt (N j : ℕ) : Finset (Coupled N) := by
  classical
  exact Finset.univ.filter (fun c : Coupled N => ¬ c.1.IsAbsorbed ∧ c.2.2.1 = j)

/-- Not-yet-absorbed coupled states whose deletion counter is one below `j`. -/
@[expose] noncomputable def notAbsBelow (N j : ℕ) : Finset (Coupled N) := by
  classical
  exact Finset.univ.filter (fun c : Coupled N => ¬ c.1.IsAbsorbed ∧ c.2.2.1 + 1 = j)

theorem mem_notAbsAt {N j : ℕ} (c : Coupled N) :
    c ∈ notAbsAt N j ↔ ¬ c.1.IsAbsorbed ∧ c.2.2.1 = j := by
  classical
  simp [notAbsAt]

theorem mem_notAbsBelow {N j : ℕ} (c : Coupled N) :
    c ∈ notAbsBelow N j ↔ ¬ c.1.IsAbsorbed ∧ c.2.2.1 + 1 = j := by
  classical
  simp [notAbsBelow]

theorem massOf_eq_sum_ite {α : Type*} [Fintype α] [DecidableEq α] (p : PMF α) (S : Finset α) :
    EJP.Lib.Probability.massOf p S = ∑ c, (p c).toReal * (if c ∈ S then 1 else 0) := by
  unfold EJP.Lib.Probability.massOf
  simp [mul_ite, Finset.sum_ite_mem]

/-- One-step bound on the deletion-count masses. -/
theorem coupledStep_notAbsAt_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : ℕ)
    (hj : j < Nat.choose N 2) (c : Coupled N) :
    EJP.Lib.Probability.massOf (coupledStep q hq0 hq1 c) (notAbsAt N j) ≤
      q * (if c ∈ notAbsAt N j then 1 else 0) +
        (1 - q) * (if c ∈ notAbsBelow N j then 1 else 0) := by
  classical
  obtain ⟨s, w, d⟩ := c
  by_cases hs : s.IsAbsorbed
  · rw [coupledStep_absorbed q hq0 hq1 s w d hs, massOf_pure_eq]
    have h1 : (s, w, d) ∉ notAbsAt N j := by rw [mem_notAbsAt]; exact fun h => h.1 hs
    have h2 : (s, w, d) ∉ notAbsBelow N j := by rw [mem_notAbsBelow]; exact fun h => h.1 hs
    simp [h1, h2]
  · rw [coupledStep_nonabsorbed q hq0 hq1 s w d hs]
    apply EJP.Lib.Probability.massOf_uniformOfFinset_bind_le
    intro e _
    rw [EJP.Lib.Probability.massOf_bind, Fin.sum_univ_three]
    show (outcomePMF q hq0 hq1 0).toReal * EJP.Lib.Probability.massOf (PMF.pure
          (s.adoptOne e,
            (⟨min N (w.1 + 1), by omega⟩ : Fin (N + 1)), d)) (notAbsAt N j) +
        (outcomePMF q hq0 hq1 1).toReal * EJP.Lib.Probability.massOf (PMF.pure
          (s.adoptZero e,
            (⟨w.1 - 1, by omega⟩ : Fin (N + 1)), d)) (notAbsAt N j) +
        (outcomePMF q hq0 hq1 2).toReal * EJP.Lib.Probability.massOf (PMF.pure
          (s.deleteEdge e, w,
            (⟨min (Nat.choose N 2) (d.1 + 1), by omega⟩ : Fin (Nat.choose N 2 + 1))))
          (notAbsAt N j) ≤ _
    rw [outcomePMF_zero, outcomePMF_one, outcomePMF_two, massOf_pure_eq, massOf_pure_eq,
      massOf_pure_eq]
    have hqh : 0 ≤ q / 2 := by positivity
    have h1q : 0 ≤ 1 - q := by linarith
    by_cases hd : d.1 = j
    · have hmem : (s, w, d) ∈ notAbsAt N j := by rw [mem_notAbsAt]; exact ⟨hs, hd⟩
      have hnb : (s, w, d) ∉ notAbsBelow N j := by rw [mem_notAbsBelow]; intro h; have h2 := h.2; simp only at h2; omega
      have hx2 : (s.deleteEdge e, w,
            (⟨min (Nat.choose N 2) (d.1 + 1), by omega⟩ : Fin (Nat.choose N 2 + 1))) ∉
            notAbsAt N j := by
        rw [mem_notAbsAt]; intro h
        have := h.2
        simp only at this
        omega
      simp only [hmem, hnb, hx2, ite_true, ite_false]
      split_ifs <;> nlinarith
    · have hmem : (s, w, d) ∉ notAbsAt N j := by rw [mem_notAbsAt]; intro h; exact hd h.2
      have hx0 : (s.adoptOne e,
            (⟨min N (w.1 + 1), by omega⟩ : Fin (N + 1)), d) ∉ notAbsAt N j := by
        rw [mem_notAbsAt]; intro h; exact hd h.2
      have hx1 : (s.adoptZero e,
            (⟨w.1 - 1, by omega⟩ : Fin (N + 1)), d) ∉ notAbsAt N j := by
        rw [mem_notAbsAt]; intro h; exact hd h.2
      simp only [hmem, hx0, hx1, ite_false]
      by_cases hb : (s, w, d) ∈ notAbsBelow N j
      · simp only [hb, ite_true]
        split_ifs <;> nlinarith
      · have hx2 : (s.deleteEdge e, w,
            (⟨min (Nat.choose N 2) (d.1 + 1), by omega⟩ : Fin (Nat.choose N 2 + 1))) ∉
            notAbsAt N j := by
          rw [mem_notAbsAt]; intro h
          have h2 := h.2
          simp only at h2
          apply hb
          rw [mem_notAbsBelow]
          exact ⟨hs, by show d.1 + 1 = j; omega⟩
        simp only [hb, hx2, ite_false]
        nlinarith

theorem massOf_bind_notAbsAt_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : ℕ)
    (hj : j < Nat.choose N 2) (μ : PMF (Coupled N)) :
    EJP.Lib.Probability.massOf (μ.bind (coupledStep q hq0 hq1)) (notAbsAt N j) ≤
      q * EJP.Lib.Probability.massOf μ (notAbsAt N j) +
        (1 - q) * EJP.Lib.Probability.massOf μ (notAbsBelow N j) := by
  classical
  rw [EJP.Lib.Probability.massOf_bind, massOf_eq_sum_ite μ (notAbsAt N j),
    massOf_eq_sum_ite μ (notAbsBelow N j), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  have h := coupledStep_notAbsAt_le q hq0 hq1 j hj c
  have hp : 0 ≤ (μ c).toReal := ENNReal.toReal_nonneg
  calc (μ c).toReal * EJP.Lib.Probability.massOf (coupledStep q hq0 hq1 c) (notAbsAt N j)
      ≤ (μ c).toReal * (q * (if c ∈ notAbsAt N j then 1 else 0) +
        (1 - q) * (if c ∈ notAbsBelow N j then 1 else 0)) := mul_le_mul_of_nonneg_left h hp
    _ = _ := by ring

/-- The unabsorbed mass at deletion count `j` is bounded by the binomial mass. -/
theorem notAbsAt_mass_le_binom {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    ∀ j < Nat.choose N 2,
      EJP.Lib.Probability.massOf (coupledChain (N := N) q hq0 hq1 n) (notAbsAt N j) ≤
        EJP.Lib.Probability.binomProb n (1 - q) j := by
  classical
  induction n with
  | zero =>
    intro j hj
    have hstart : coupledChain (N := N) q hq0 hq1 0 = PMF.pure (coupledStart N) := rfl
    rw [hstart, massOf_pure_eq]
    by_cases hj0 : j = 0
    · subst hj0
      simp [EJP.Lib.Probability.binomProb]
      split_ifs <;> norm_num
    · have : coupledStart N ∉ notAbsAt N j := by
        rw [mem_notAbsAt]
        intro h
        have h2 := h.2
        simp [coupledStart] at h2
        omega
      simp only [this, ↓reduceIte]
      exact binomProb_nonneg' _ _ (by linarith) (by linarith) _
  | succ n ih =>
    intro j hj
    have h1 : coupledChain (N := N) q hq0 hq1 (n + 1) =
        (coupledChain q hq0 hq1 n).bind (coupledStep q hq0 hq1) := rfl
    rw [h1]
    refine le_trans (massOf_bind_notAbsAt_le q hq0 hq1 j hj _) ?_
    have hqq : 0 ≤ q := hq0
    have h1q : 0 ≤ 1 - q := by linarith
    cases j with
    | zero =>
      have hempty : notAbsBelow N 0 = ∅ := by
        ext c; simp [mem_notAbsBelow]
      rw [hempty, binomProb_succ_zero]
      have := mul_le_mul_of_nonneg_left (ih 0 hj) hqq
      simp [EJP.Lib.Probability.massOf] at this ⊢
      linarith
    | succ j =>
      have heq : notAbsBelow N (j + 1) = notAbsAt N j := by
        ext c; simp [mem_notAbsBelow, mem_notAbsAt]
      rw [heq, binomProb_succ_succ]
      have a := mul_le_mul_of_nonneg_left (ih (j + 1) hj) hqq
      have b := mul_le_mul_of_nonneg_left (ih j (by omega)) h1q
      have e : 1 - (1 - q) = q := by ring
      rw [e]
      linarith

/-! ### Final lower bound -/

/-- Interior mass of the coupled chain from the balanced start. -/
theorem coupledChain_walk_ge {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    EJP.Lib.RandomWalk.survProb N (1 - q) n (N / 2) ≤
      EJP.Lib.Probability.massOf (coupledChain (N := N) q hq0 hq1 n) (wInterior N) := by
  have := coupled_walk_ge (N := N) q hq0 hq1 n (coupledStart N)
  simpa [coupledStart, coupledChain] using this

theorem edges_card_pos_of_not_absorbed {N : ℕ} (s : State N) (hs : ¬ s.IsAbsorbed) :
    0 < s.edges.card := by
  have hne : s.discordantEdges.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    simpa [State.IsAbsorbed] using hs)
  obtain ⟨e, he⟩ := hne
  exact Finset.card_pos.mpr ⟨e, (Finset.mem_filter.mp he).1⟩

/-- The unabsorbed mass is at most the binomial lower tail. -/
theorem coupledChain_notAbsorbed_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    EJP.Lib.Probability.massOf (coupledChain (N := N) q hq0 hq1 n)
      (Finset.univ.filter (fun c : Coupled N => ¬ c.1.IsAbsorbed)) ≤
    ∑ k ∈ Finset.range (Nat.choose N 2), EJP.Lib.Probability.binomProb n (1 - q) k := by
  classical
  set μ := coupledChain (N := N) q hq0 hq1 n with hμ
  set NAd : Finset (Coupled N) :=
    (Finset.univ.filter (fun c : Coupled N => ¬ c.1.IsAbsorbed)).filter
      (fun c => c.2.2.1 < Nat.choose N 2) with hNAd
  have hsup : EJP.Lib.Probability.massOf μ
      (Finset.univ.filter (fun c : Coupled N => ¬ c.1.IsAbsorbed)) ≤
      EJP.Lib.Probability.massOf μ NAd := by
    apply massOf_le_of_support
    intro c hc hcS
    have hnot : ¬ c.1.IsAbsorbed := (Finset.mem_filter.mp hcS).2
    have hinv := (coupled_support_invariant q hq0 hq1 n c hc).1 hnot
    have hpos := edges_card_pos_of_not_absorbed c.1 hnot
    exact Finset.mem_filter.mpr ⟨hcS, by omega⟩
  refine le_trans hsup ?_
  have hfib := Finset.sum_fiberwise_of_maps_to (s := NAd) (t := Finset.range (Nat.choose N 2))
    (g := fun c : Coupled N => c.2.2.1)
    (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2) (fun c => (μ c).toReal)
  unfold EJP.Lib.Probability.massOf
  rw [← hfib]
  apply Finset.sum_le_sum
  intro j hj
  have hjC := Finset.mem_range.mp hj
  have hset : NAd.filter (fun c => c.2.2.1 = j) = notAbsAt N j := by
    ext c
    simp only [hNAd, Finset.mem_filter, Finset.mem_univ, true_and, mem_notAbsAt]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  rw [hset]
  exact notAbsAt_mass_le_binom q hq0 hq1 n j hjC

/-- **Lower bound for segregation.** Walk survival minus the binomial lower tail of the
deletion count bounds $P(A_N)$ from below. -/
theorem probA_ge_survProb_sub_binom {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    EJP.Lib.RandomWalk.survProb N (1 - q) n (N / 2) -
      ∑ k ∈ Finset.range (Nat.choose N 2), EJP.Lib.Probability.binomProb n (1 - q) k ≤
    probA N q hq0 hq1 := by
  classical
  set μ := coupledChain (N := N) q hq0 hq1 n with hμ
  set AA : Finset (Coupled N) := Finset.univ.filter
    (fun c : Coupled N => c.1.IsAbsorbed ∧ 0 < c.2.1.1 ∧ c.2.1.1 < N) with hAA
  set NA : Finset (Coupled N) :=
    Finset.univ.filter (fun c : Coupled N => ¬ c.1.IsAbsorbed) with hNA
  have h1 := coupledChain_walk_ge (N := N) q hq0 hq1 n
  have h2 : EJP.Lib.Probability.massOf μ (wInterior N) ≤
      EJP.Lib.Probability.massOf μ AA + EJP.Lib.Probability.massOf μ NA := by
    have hsub : wInterior N ⊆ AA ∪ NA := by
      intro c hc
      have hc' : 0 < c.2.1.1 ∧ c.2.1.1 < N := by simpa [wInterior] using hc
      by_cases habs : c.1.IsAbsorbed
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, habs, hc'⟩)
      · exact Finset.mem_union_right _ (by simp [hNA, habs])
    have hdisj : Disjoint AA NA := by
      rw [Finset.disjoint_left]
      intro c hA hN
      simp only [hAA, hNA, Finset.mem_filter, Finset.mem_univ, true_and] at hA hN
      exact hN hA.1
    calc EJP.Lib.Probability.massOf μ (wInterior N)
        ≤ EJP.Lib.Probability.massOf μ (AA ∪ NA) :=
          EJP.Lib.Probability.massOf_le_massOf μ hsub
      _ = _ := by
          unfold EJP.Lib.Probability.massOf
          rw [Finset.sum_union hdisj]
  have h3 : EJP.Lib.Probability.massOf μ AA ≤
      EJP.Lib.Probability.massOf
        (chainPMF q hq0 hq1 (State.balancedInit N) n)
        (Finset.univ.filter (fun s : State N => s.IsAbsorbed ∧ EventA s)) := by
    rw [← coupledChain_fst_marginal q hq0 hq1 n, massOf_map_eq]
    apply massOf_le_of_support
    intro c hc hcA
    have hcA' := (Finset.mem_filter.mp hcA).2
    have hev := (coupled_support_invariant q hq0 hq1 n c hc).2 hcA'.1 hcA'.2.1 hcA'.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcA'.1, hev⟩⟩
  have h4 := probA_ge_chain (N := N) q hq0 hq1 n
  have h5 := coupledChain_notAbsorbed_le (N := N) q hq0 hq1 n
  linarith

/-! ### Arbitrary-start upper bounds for $\varepsilon$-consensus (Proposition 3.3) -/

/-- Coupled initial state for complete graph with arbitrary opinion-1 set `ones`. -/
@[expose] noncomputable def coupledStartFrom (N : ℕ) (ones : Finset (Fin N)) : Coupled N :=
  (State.completeInit N ones,
    ⟨ones.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ ones)⟩,
    ⟨0, by omega⟩)

/-- First-coordinate marginal of `iterateKernel coupledStep` from any initial state. -/
theorem coupledChainFrom_fst_marginal {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c₀ : Coupled N) (n : ℕ) :
    (EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n c₀).map Prod.fst =
      chainPMF q hq0 hq1 c₀.1 n := by
  induction n with
  | zero => simp [chainPMF, EJP.Lib.Probability.iterateKernel, PMF.pure_map]
  | succ n ih =>
    have h1 : EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) (n + 1) c₀ =
        (EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n c₀).bind
          (coupledStep q hq0 hq1) := rfl
    have h2 : chainPMF q hq0 hq1 c₀.1 (n + 1) =
        (chainPMF q hq0 hq1 c₀.1 n).bind (stepPMF q hq0 hq1) := rfl
    rw [h1, h2, PMF.map_bind, ← ih, PMF.bind_map]
    congr 1
    funext c
    exact coupledStep_map_fst q hq0 hq1 c

/-- Unconditional edge-plus-deletion conservation along the coupled chain. -/
theorem coupledEdgesSum_chain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c₀ : Coupled N) (h0 : c₀.1.zCount = c₀.2.1.1 ∧ c₀.1.edges.card + c₀.2.2.1 = Nat.choose N 2)
    (n : ℕ) :
    ∀ c ∈ (EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n c₀).support,
      c.1.zCount = c.2.1.1 ∧ c.1.edges.card + c.2.2.1 = Nat.choose N 2 := by
  induction n with
  | zero =>
    intro c hc
    simp only [EJP.Lib.Probability.iterateKernel, PMF.mem_support_pure_iff] at hc
    subst hc
    exact h0
  | succ n ih =>
    intro c hc
    have h1 : EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) (n + 1) c₀ =
        (EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n c₀).bind
          (coupledStep q hq0 hq1) := rfl
    rw [h1, PMF.mem_support_bind_iff] at hc
    obtain ⟨a, ha, hc⟩ := hc
    obtain ⟨hz, hsum⟩ := ih a ha
    obtain ⟨s, w, d⟩ := a
    dsimp only at hz hsum
    by_cases hs : s.IsAbsorbed
    · rw [coupledStep_absorbed q hq0 hq1 s w d hs, PMF.mem_support_pure_iff] at hc
      subst hc
      exact ⟨hz, hsum⟩
    · rw [coupledStep_nonabsorbed q hq0 hq1 s w d hs, PMF.mem_support_bind_iff] at hc
      obtain ⟨e, he, hc⟩ := hc
      have he' := (EJP.Lib.Probability.mem_support_uniformOfFinset _ _ e).mp he
      have heE : e ∈ s.edges := (Finset.mem_filter.mp he').1
      have heD : s.isDiscordant e = true := (Finset.mem_filter.mp he').2
      have hpos : 0 < s.edges.card := Finset.card_pos.mpr ⟨e, heE⟩
      have hzw : 0 < w.1 ∧ w.1 < N := by
        have := zCount_interior_of_discordant s heD
        omega
      rw [PMF.mem_support_bind_iff] at hc
      obtain ⟨i, _, hi⟩ := hc
      rw [PMF.mem_support_pure_iff] at hi
      subst hi
      fin_cases i
      · refine ⟨?_, hsum⟩
        show (s.adoptOne e).zCount = min N (w.1 + 1)
        rw [State.zCount_adoptOne s heD]; omega
      · refine ⟨?_, hsum⟩
        show (s.adoptZero e).zCount = w.1 - 1
        rw [State.zCount_adoptZero s heD]; omega
      · refine ⟨hz, ?_⟩
        show (s.deleteEdge e).edges.card + min (Nat.choose N 2) (d.1 + 1) = Nat.choose N 2
        rw [State.edges_card_deleteEdge s heE]; omega

/-- From any coupled state with `zCount = w`, the non-absorbed mass after `n` steps is
at most the killed lazy-walk survival probability. -/
theorem coupled_notAbsorbed_le_survProb {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    ∀ c : Coupled N, c.1.zCount = c.2.1.1 →
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n c)
        (Finset.univ.filter (fun c' : Coupled N => ¬ c'.1.IsAbsorbed)) ≤
      EJP.Lib.RandomWalk.survProb N (1 - q) n c.2.1.1 := by
  classical
  induction n with
  | zero =>
    intro c hc
    obtain ⟨s, w, d⟩ := c
    dsimp only at hc
    simp only [EJP.Lib.Probability.iterateKernel, massOf_pure_eq,
      EJP.Lib.RandomWalk.survProb, Function.iterate_zero, id, EJP.Lib.RandomWalk.interiorIndicator,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hs : s.IsAbsorbed
    · simp only [hs, not_true_eq_false, ↓reduceIte]
      split_ifs <;> norm_num
    · have hne : s.discordantEdges.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
        simpa [State.IsAbsorbed] using hs)
      obtain ⟨e, he⟩ := hne
      have heD : s.isDiscordant e = true := (Finset.mem_filter.mp he).2
      have hzw := zCount_interior_of_discordant s heD
      have hw : 0 < w.1 ∧ w.1 < N := by omega
      simp [hs, hw]
  | succ n ih =>
    intro c hc
    obtain ⟨s, w, d⟩ := c
    dsimp only at hc
    rw [iterateKernel_succ_left]
    by_cases hs : s.IsAbsorbed
    · rw [coupledStep_absorbed q hq0 hq1 s w d hs, PMF.pure_bind]
      have hfix : ∀ k : ℕ, EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) k (s, w, d) =
          PMF.pure (s, w, d) := by
        intro k
        induction k with
        | zero => rfl
        | succ m ihm =>
          rw [show EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) (m + 1) (s, w, d) =
            (EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) m (s, w, d)).bind
              (coupledStep q hq0 hq1) from rfl, ihm, PMF.pure_bind]
          exact coupledStep_absorbed q hq0 hq1 s w d hs
      rw [hfix n, massOf_pure_eq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, not_true_eq_false, ↓reduceIte]
      exact EJP.Lib.RandomWalk.survProb_nonneg (by linarith) (by linarith) (n + 1) w.1
    · have hne : s.discordantEdges.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
        simpa [State.IsAbsorbed] using hs)
      obtain ⟨e₀, he₀⟩ := hne
      have heD₀ : s.isDiscordant e₀ = true := (Finset.mem_filter.mp he₀).2
      have hzw₀ := zCount_interior_of_discordant s heD₀
      have hw : 0 < w.1 ∧ w.1 < N := by omega
      rw [coupledStep_nonabsorbed q hq0 hq1 s w d hs, PMF.bind_bind]
      apply EJP.Lib.Probability.massOf_uniformOfFinset_bind_le
      intro e he
      have heD : s.isDiscordant e = true := (Finset.mem_filter.mp he).2
      rw [PMF.bind_bind]
      simp only [PMF.pure_bind]
      rw [EJP.Lib.Probability.massOf_bind, Fin.sum_univ_three]
      have h0 := ih (s.adoptOne e, (⟨min N (w.1 + 1), by omega⟩ : Fin (N + 1)), d) (by
        show (s.adoptOne e).zCount = min N (w.1 + 1)
        rw [State.zCount_adoptOne s heD]; omega)
      have h1 := ih (s.adoptZero e, (⟨w.1 - 1, by omega⟩ : Fin (N + 1)), d) (by
        show (s.adoptZero e).zCount = w.1 - 1
        rw [State.zCount_adoptZero s heD]; omega)
      have h2 := ih (s.deleteEdge e, w,
        (⟨min (Nat.choose N 2) (d.1 + 1), by omega⟩ : Fin (Nat.choose N 2 + 1))) hc
      simp only at h0 h1 h2
      rw [outcomePMF_zero, outcomePMF_one, outcomePMF_two, survProb_succ_eq]
      unfold EJP.Lib.RandomWalk.step
      simp only [hw, and_self, ↓reduceIte]
      have e1 : min N (w.1 + 1) = w.1 + 1 := by omega
      have h0' := h0.trans (le_of_eq (by rw [e1]))
      have hqh : 0 ≤ q / 2 := by positivity
      have h1q : 0 ≤ 1 - q := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h0' hqh, mul_le_mul_of_nonneg_left h1 hqh,
        mul_le_mul_of_nonneg_left h2 h1q]

/-- Upper tail bound on the deletion counter of the coupled chain. -/
theorem coupled_delGe_le_binom {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c₀ : Coupled N) (hc₀ : c₀.2.2.1 = 0) (n : ℕ) :
    ∀ m : ℕ,
      EJP.Lib.Probability.massOf
        (EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n c₀)
        (Finset.univ.filter (fun c : Coupled N => m ≤ c.2.2.1)) ≤
      ∑ k ∈ Finset.Ico m (n + 1), EJP.Lib.Probability.binomProb n (1 - q) k := by
  classical
  induction n with
  | zero =>
    intro m
    simp only [EJP.Lib.Probability.iterateKernel, massOf_pure_eq,
      Finset.mem_filter, Finset.mem_univ, true_and, hc₀]
    cases m with
    | zero =>
      rw [Nat.Ico_zero_eq_range, Finset.sum_range_one]
      unfold EJP.Lib.Probability.binomProb
      simp
    | succ j =>
      exact Finset.sum_nonneg (fun k _ => binomProb_nonneg' 0 (1 - q) (by linarith) (by linarith) k)
  | succ n ih =>
    intro m
    cases m with
    | zero =>
      have huniv : EJP.Lib.Probability.massOf
          (EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) (n + 1) c₀)
          (Finset.univ.filter (fun c : Coupled N => 0 ≤ c.2.2.1)) ≤ 1 := by
        calc EJP.Lib.Probability.massOf _ _
            ≤ EJP.Lib.Probability.massOf _ Finset.univ :=
              EJP.Lib.Probability.massOf_le_massOf _ (Finset.filter_subset _ _)
          _ = 1 := EJP.Lib.Probability.massOf_univ _
      have hsum : ∑ k ∈ Finset.Ico 0 (n + 1 + 1),
          EJP.Lib.Probability.binomProb (n + 1) (1 - q) k = 1 := by
        rw [Nat.Ico_zero_eq_range]
        exact EJP.Lib.Probability.sum_binomProb (n + 1) (1 - q)
      linarith
    | succ j =>
      set μ := EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n c₀
      set Sj : Finset (Coupled N) := Finset.univ.filter (fun c : Coupled N => j ≤ c.2.2.1)
      set Sj1 : Finset (Coupled N) := Finset.univ.filter (fun c : Coupled N => j + 1 ≤ c.2.2.1)
      have hkern : EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) (n + 1) c₀ =
          μ.bind (coupledStep q hq0 hq1) := rfl
      rw [hkern, EJP.Lib.Probability.massOf_bind]
      have hstep_le : ∀ c : Coupled N,
          EJP.Lib.Probability.massOf (coupledStep q hq0 hq1 c) Sj1 ≤
            q * (if c ∈ Sj1 then 1 else 0) + (1 - q) * (if c ∈ Sj then 1 else 0) := by
        intro c
        obtain ⟨s, w, d⟩ := c
        by_cases hge : j + 1 ≤ d.1
        · have hc1 : (s, w, d) ∈ Sj1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
          have hc0 : (s, w, d) ∈ Sj := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
          simp only [hc1, hc0, ↓reduceIte, mul_one]
          calc EJP.Lib.Probability.massOf (coupledStep q hq0 hq1 (s, w, d)) Sj1
              ≤ EJP.Lib.Probability.massOf (coupledStep q hq0 hq1 (s, w, d)) Finset.univ :=
                EJP.Lib.Probability.massOf_le_massOf _ (Finset.filter_subset _ _)
            _ = 1 := EJP.Lib.Probability.massOf_univ _
            _ = q + (1 - q) := by ring
        · by_cases hs : s.IsAbsorbed
          · rw [coupledStep_absorbed q hq0 hq1 s w d hs, massOf_pure_eq]
            have hnot1 : (s, w, d) ∉ Sj1 := by simp [Sj1]; omega
            simp only [hnot1, ↓reduceIte, mul_zero, zero_add]
            have h1q : 0 ≤ 1 - q := by linarith
            positivity
          · rw [coupledStep_nonabsorbed q hq0 hq1 s w d hs]
            apply EJP.Lib.Probability.massOf_uniformOfFinset_bind_le
            intro e _
            rw [EJP.Lib.Probability.massOf_bind, Fin.sum_univ_three]
            rw [outcomePMF_zero, outcomePMF_one, outcomePMF_two]
            rw [massOf_pure_eq, massOf_pure_eq, massOf_pure_eq]
            have h0_mem : (s.adoptOne e, (⟨min N (w.1 + 1), by omega⟩ : Fin (N + 1)), d) ∉ Sj1 := by
              simp [Sj1]; omega
            have h1_mem : (s.adoptZero e, (⟨w.1 - 1, by omega⟩ : Fin (N + 1)), d) ∉ Sj1 := by
              simp [Sj1]; omega
            simp only [h0_mem, h1_mem, ↓reduceIte, mul_zero, zero_add]
            by_cases heq : d.1 = j
            · have hc1 : (s, w, d) ∉ Sj1 := by simp [Sj1]; omega
              have hc0 : (s, w, d) ∈ Sj := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
              simp only [hc1, hc0, ↓reduceIte, mul_zero, zero_add, mul_one]
              split_ifs <;> linarith
            · have hlt : d.1 < j := by omega
              have h2_mem : (s.deleteEdge e, w,
                  (⟨min (Nat.choose N 2) (d.1 + 1), by omega⟩ : Fin (Nat.choose N 2 + 1))) ∉ Sj1 := by
                simp only [Sj1, Finset.mem_filter, Finset.mem_univ, true_and]
                omega
              have hc1 : (s, w, d) ∉ Sj1 := by simp [Sj1]; omega
              have hc0 : (s, w, d) ∉ Sj := by simp [Sj]; omega
              simp [h2_mem, hc1, hc0]
      have hsum_le : ∑ c : Coupled N,
          (μ c).toReal * EJP.Lib.Probability.massOf (coupledStep q hq0 hq1 c) Sj1 ≤
          q * EJP.Lib.Probability.massOf μ Sj1 + (1 - q) * EJP.Lib.Probability.massOf μ Sj := by
        calc ∑ c : Coupled N, (μ c).toReal * EJP.Lib.Probability.massOf (coupledStep q hq0 hq1 c) Sj1
            ≤ ∑ c : Coupled N, (μ c).toReal *
                (q * (if c ∈ Sj1 then 1 else 0) + (1 - q) * (if c ∈ Sj then 1 else 0)) := by
              apply Finset.sum_le_sum
              intro c _
              exact mul_le_mul_of_nonneg_left (hstep_le c) ENNReal.toReal_nonneg
          _ = q * (∑ c : Coupled N, if c ∈ Sj1 then (μ c).toReal else 0) +
                (1 - q) * (∑ c : Coupled N, if c ∈ Sj then (μ c).toReal else 0) := by
              simp only [mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro c _
                split_ifs <;> ring
              · rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro c _
                split_ifs <;> ring
          _ = q * EJP.Lib.Probability.massOf μ Sj1 + (1 - q) * EJP.Lib.Probability.massOf μ Sj := by
              simp [EJP.Lib.Probability.massOf, Finset.sum_ite_mem]
      have ih1 := ih (j + 1)
      have ih0 := ih j
      have hpascal : q * (∑ k ∈ Finset.Ico (j + 1) (n + 1), EJP.Lib.Probability.binomProb n (1 - q) k) +
          (1 - q) * (∑ k ∈ Finset.Ico j (n + 1), EJP.Lib.Probability.binomProb n (1 - q) k) =
          ∑ k ∈ Finset.Ico (j + 1) (n + 1 + 1), EJP.Lib.Probability.binomProb (n + 1) (1 - q) k := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hreindex : ∑ k ∈ Finset.Ico (j + 1) (n + 1 + 1),
            EJP.Lib.Probability.binomProb (n + 1) (1 - q) k =
            ∑ x ∈ Finset.Ico j (n + 1), EJP.Lib.Probability.binomProb (n + 1) (1 - q) (x + 1) := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
          have hsub : n + 1 + 1 - (j + 1) = n + 1 - j := by omega
          rw [hsub]
          apply Finset.sum_congr rfl; intro x _
          congr 1; omega
        rw [hreindex]
        have hsplit : ∑ x ∈ Finset.Ico j (n + 1), EJP.Lib.Probability.binomProb (n + 1) (1 - q) (x + 1) =
            ∑ x ∈ Finset.Ico j (n + 1),
              ((1 - q) * EJP.Lib.Probability.binomProb n (1 - q) x +
                q * EJP.Lib.Probability.binomProb n (1 - q) (x + 1)) := by
          apply Finset.sum_congr rfl; intro x _
          rw [binomProb_succ_succ]
          have e : 1 - (1 - q) = q := by ring
          rw [e]
        rw [hsplit, Finset.sum_add_distrib]
        have htail : ∑ x ∈ Finset.Ico j (n + 1), q * EJP.Lib.Probability.binomProb n (1 - q) (x + 1) =
            ∑ k ∈ Finset.Ico (j + 1) (n + 1), q * EJP.Lib.Probability.binomProb n (1 - q) k := by
          by_cases hjn : j ≤ n
          · have h1 : Finset.Ico j (n + 1) = insert n (Finset.Ico j n) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            have h2 : ∑ x ∈ Finset.Ico j n, q * EJP.Lib.Probability.binomProb n (1 - q) (x + 1) =
                ∑ k ∈ Finset.Ico (j + 1) (n + 1), q * EJP.Lib.Probability.binomProb n (1 - q) k := by
              rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
              have hsub : n + 1 - (j + 1) = n - j := by omega
              rw [hsub]
              apply Finset.sum_congr rfl; intro x _
              congr 2; omega
            rw [h1, Finset.sum_insert (by simp), ← h2]
            have hzero : EJP.Lib.Probability.binomProb n (1 - q) (n + 1) = 0 := by
              simp [EJP.Lib.Probability.binomProb]
            simp [hzero]
          · have hI1 : Finset.Ico j (n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
            have hI2 : Finset.Ico (j + 1) (n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
            simp [hI1, hI2]
        rw [htail]
        ring
      have hq0' : 0 ≤ q := hq0
      have h1q' : 0 ≤ 1 - q := by linarith
      nlinarith [mul_le_mul_of_nonneg_left ih1 hq0', mul_le_mul_of_nonneg_left ih0 h1q']

/-- **Lower bound for $\varepsilon$-consensus (finite $N$).** Starting from the complete graph
with arbitrary `ones`, `probEpsConsensus` is at least $1$ minus the walk survival probability
and the binomial upper tail of deletions. -/
theorem probEpsConsensus_ge_one_sub_survProb_sub_binom {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ones : Finset (Fin N)) (ε : ℝ) (n m : ℕ)
    (hm : (m : ℝ) ≤ ε * (1 - ε) * (N : ℝ) ^ 2) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    1 - EJP.Lib.RandomWalk.survProb N (1 - q) n ones.card -
      ∑ k ∈ Finset.Ico m (n + 1), EJP.Lib.Probability.binomProb n (1 - q) k ≤
    probEpsConsensus N q hq0 hq1 ones ε := by
  classical
  set c₀ := coupledStartFrom N ones
  set μ := EJP.Lib.Probability.iterateKernel (coupledStep q hq0 hq1) n c₀
  set CE : Finset (Coupled N) := Finset.univ.filter
    (fun c : Coupled N => c.1.IsAbsorbed ∧ EventCEps ε c.1)
  set AG : Finset (Coupled N) := Finset.univ.filter
    (fun c : Coupled N => c.1.IsAbsorbed ∧ ¬ EventCEps ε c.1)
  set NA : Finset (Coupled N) := Finset.univ.filter
    (fun c : Coupled N => ¬ c.1.IsAbsorbed)
  have huniv : EJP.Lib.Probability.massOf μ Finset.univ = 1 := EJP.Lib.Probability.massOf_univ μ
  have hpart : EJP.Lib.Probability.massOf μ Finset.univ ≤
      EJP.Lib.Probability.massOf μ CE + EJP.Lib.Probability.massOf μ AG +
        EJP.Lib.Probability.massOf μ NA := by
    have hsub : Finset.univ ⊆ CE ∪ AG ∪ NA := by
      intro c _
      by_cases habs : c.1.IsAbsorbed
      · by_cases heps : EventCEps ε c.1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, habs, heps⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, habs, heps⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, habs⟩)
    have hdisj1 : Disjoint (CE ∪ AG) NA := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [CE, AG, NA, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
      rcases hc1 with h | h <;> exact hc2 h.1
    have hdisj2 : Disjoint CE AG := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [CE, AG, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
      exact hc2.2 hc1.2
    calc EJP.Lib.Probability.massOf μ Finset.univ
        ≤ EJP.Lib.Probability.massOf μ (CE ∪ AG ∪ NA) := EJP.Lib.Probability.massOf_le_massOf μ hsub
      _ = EJP.Lib.Probability.massOf μ (CE ∪ AG) + EJP.Lib.Probability.massOf μ NA := by
          unfold EJP.Lib.Probability.massOf
          exact Finset.sum_union hdisj1
      _ = EJP.Lib.Probability.massOf μ CE + EJP.Lib.Probability.massOf μ AG +
            EJP.Lib.Probability.massOf μ NA := by
          unfold EJP.Lib.Probability.massOf
          rw [Finset.sum_union hdisj2]
  have hCE : EJP.Lib.Probability.massOf μ CE ≤ probEpsConsensus N q hq0 hq1 ones ε := by
    have h1 : EJP.Lib.Probability.massOf μ CE ≤
        EJP.Lib.Probability.massOf (chainPMF q hq0 hq1 (State.completeInit N ones) n)
          (absCEps N ε) := by
      rw [show State.completeInit N ones = c₀.1 from rfl,
        ← coupledChainFrom_fst_marginal q hq0 hq1 c₀ n, massOf_map_eq]
      apply EJP.Lib.Probability.massOf_le_massOf
      intro c hc
      simpa [CE, absCEps] using hc
    exact le_trans h1 (probEpsConsensus_ge_chain q hq0 hq1 ones ε n)
  have hNA : EJP.Lib.Probability.massOf μ NA ≤
      EJP.Lib.RandomWalk.survProb N (1 - q) n ones.card := by
    exact coupled_notAbsorbed_le_survProb q hq0 hq1 n c₀ rfl
  have hAG : EJP.Lib.Probability.massOf μ AG ≤
      ∑ k ∈ Finset.Ico m (n + 1), EJP.Lib.Probability.binomProb n (1 - q) k := by
    have hsup : EJP.Lib.Probability.massOf μ AG ≤
        EJP.Lib.Probability.massOf μ (Finset.univ.filter (fun c : Coupled N => m ≤ c.2.2.1)) := by
      apply massOf_le_of_support
      intro c hc hcAG
      have hcAG' := (Finset.mem_filter.mp hcAG).2
      have hinv := coupledEdgesSum_chain q hq0 hq1 c₀
        ⟨rfl, by simp [c₀, coupledStartFrom, State.completeInit_edges_card]⟩ n c hc
      have hmiss := State.edges_card_add_zMin_le_of_absorbed c.1 hcAG'.1
      have hdel : c.1.zMin * (N - c.1.zMin) ≤ c.2.2.1 := by omega
      have hzmin_gt : ε * (N : ℝ) < (c.1.zMin : ℝ) := by
        have := hcAG'.2
        unfold EventCEps at this
        linarith
      have hzmin_le : c.1.zMin ≤ N / 2 := by
        unfold State.zMin
        have hle : c.1.ones.card ≤ N := by simpa using Finset.card_le_univ c.1.ones
        omega
      have hzmin_le_half : (c.1.zMin : ℝ) ≤ (N : ℝ) / 2 := by
        have : (c.1.zMin : ℝ) ≤ (N / 2 : ℕ) := by exact_mod_cast hzmin_le
        have : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
          have : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
          have : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
          linarith
        linarith
      have hprod : ε * (1 - ε) * (N : ℝ) ^ 2 ≤ (c.1.zMin : ℝ) * ((N : ℝ) - (c.1.zMin : ℝ)) := by
        have hdiff : 0 ≤ (c.1.zMin : ℝ) - ε * (N : ℝ) := by linarith
        have hsum : (c.1.zMin : ℝ) + ε * (N : ℝ) ≤ (N : ℝ) := by linarith
        nlinarith
      have hdel_r : (m : ℝ) ≤ (c.2.2.1 : ℝ) := by
        have h1 : (c.1.zMin : ℝ) * ((N : ℝ) - (c.1.zMin : ℝ)) ≤ (c.2.2.1 : ℝ) := by
          have hsub_le : c.1.zMin ≤ N := by omega
          have : ((c.1.zMin * (N - c.1.zMin) : ℕ) : ℝ) ≤ (c.2.2.1 : ℝ) := by exact_mod_cast hdel
          rwa [Nat.cast_mul, Nat.cast_sub hsub_le] at this
        linarith
      have hdel_nat : m ≤ c.2.2.1 := by exact_mod_cast hdel_r
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdel_nat⟩
    exact le_trans hsup (coupled_delGe_le_binom q hq0 hq1 c₀ rfl n m)
  linarith

end EJP.P25_EJP1465
