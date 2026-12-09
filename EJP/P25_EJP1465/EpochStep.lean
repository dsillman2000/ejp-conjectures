module

public import EJP.P25_EJP1465.EpochDeterministic
public import EJP.P25_EJP1465.EpochMartingales
public import EJP.Lib.Probability.PathPMF

open scoped BigOperators Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace EJP.P25_EJP1465

/-!
# One-epoch bootstrap from the concentration event

The final assembly of the deterministic endpoint closure, the path-space concentration
mass bound, and the endpoint marginal. It discharges `OneEpochBootstrapProp` modulo the
five Freedman applications (packaged as `EpochConcGoodMassBound`) and the Gronwall
schedule inequalities.
-/

set_option maxHeartbeats 1000000 in
/-- **One-epoch bootstrap, conditional on the concentration mass bound.** On the good
event, the endpoint is in `G_{k+1}`; off it, the mass is controlled by the concentration
bound. -/
theorem oneEpochBootstrapProp_of_epochConcGood {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γmax γtmax : ℝ} {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ}
    {L : ℕ → ℕ} {err : ℕ → ℝ}
    (hConc : EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L err)
    (hGronwall : ∀ (k : ℕ) (N : ℕ) (s0 s' : State N),
      EpochConcGood (δA N k) (δd N k) s0 s' →
        γs N k * edgeDensity N s0 * N + δA N k ≤ γs N (k + 1) * edgeDensity N s' * N ∧
        γts N k * edgeDensity N s0 * N + δd N k ≤
          γts N (k + 1) * edgeDensity N s' * N) :
    OneEpochBootstrapProp q hq0 hq1 ε η γmax γtmax γs γts L err := by
  intro k N s0 hgood hnotstop
  let K : State N → PMF (State N) :=
    stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)
  have hmap : (EJP.Lib.Probability.pathPMF K (L N) s0).map
      (fun ω => ω (Fin.last (L N))) =
      EJP.Lib.Probability.iterateKernel K (L N) s0 :=
    EJP.Lib.Probability.pathPMF_map_last K (L N) s0
  rw [← hmap, EJP.P25_EJP1465.massOf_map_eq]
  set bad : Finset (State N) :=
    Finset.univ.filter (fun t : State N =>
      ¬ GoodGraph N (γs N (k + 1)) (γts N (k + 1)) t) with hbad
  set μ : PMF (Fin (L N + 1) → State N) :=
    EJP.Lib.Probability.pathPMF K (L N) s0 with hμ
  set A : Finset (Fin (L N + 1) → State N) :=
    Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
      ω (Fin.last (L N)) ∈ bad) with hA
  set B : Finset (Fin (L N + 1) → State N) :=
    Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
      ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N)))) with hB
  have hsub : A ⊆ B := by
    intro ω hω
    simp only [hA, hB, hbad, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    intro hconc
    obtain ⟨h1, h2⟩ := hGronwall k N s0 (ω (Fin.last (L N))) hconc
    exact hω (endpoint_goodGraph_of_epochConcGood hgood hconc h1 h2)
  calc EJP.Lib.Probability.massOf μ A
      ≤ EJP.Lib.Probability.massOf μ B :=
        EJP.Lib.Probability.massOf_le_massOf _ hsub
    _ ≤ err N := by
        rw [hB, hμ]
        exact hConc k N s0 hgood hnotstop

end EJP.P25_EJP1465
