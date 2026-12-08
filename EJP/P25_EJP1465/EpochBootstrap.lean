module

public import EJP.P25_EJP1465.Conjectures
public import EJP.P25_EJP1465.NearBoundary
public import EJP.P25_EJP1465.MatrixL2

open scoped BigOperators Matrix.Norms.L2Operator

public section

namespace EJP.P25_EJP1465

/-!
# Epoch bootstrap interfaces (Part B, top-down)

This file starts the top-down Lean formalization recommended by the Gemini/Neon review:
the good-graph invariant, the sparse/near-boundary stopping predicates, and the stopped
kernel used by the multi-epoch bootstrap. It intentionally stops short of the
multi-epoch induction; the next step is to prove the epoch transition from the audited
Part B estimates.

The operator norm is mathlib's scoped `Matrix.Norms.L2Operator` norm (see
`EJP/P25_EJP1465/MatrixL2.lean`), not the default `linftyOpNorm`.
-/

/-- Edge density `p = |E| / C(N,2)`. -/
noncomputable def edgeDensity (N : ℕ) (s : State N) : ℝ :=
  (s.edges.card : ℝ) / (Nat.choose N 2 : ℝ)

/-- The `0/1` adjacency matrix of the surviving graph. -/
noncomputable def adjMatrix {N : ℕ} (s : State N) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if s(i, j) ∈ s.edges then 1 else 0

/-- The good-graph invariant: degree regularity plus a spectral operator-norm bound. -/
def GoodGraph (N : ℕ) (γ γt : ℝ) (s : State N) : Prop :=
  let p := edgeDensity N s
  (∀ v : Fin N,
      |(s.toSimpleGraph.degree v : ℝ) - p * ((N : ℝ) - 1)| ≤ γt * p * N) ∧
    ‖adjMatrix s - p • (Matrix.of fun _ _ => (1 : ℝ))‖ ≤ γ * p * N

/-- The sparse stopping region: fewer than `ε C(N,2)` surviving edges. -/
def Sparse (N : ℕ) (ε : ℝ) (s : State N) : Prop :=
  (s.edges.card : ℝ) < ε * (Nat.choose N 2 : ℝ)

/-- The near-boundary stopping region: `Z^min ≤ η N`. -/
def NearBoundary (N : ℕ) (η : ℝ) (s : State N) : Prop :=
  (s.zMin : ℝ) ≤ η * N

/-- The full stopping region of the bootstrap: absorption, sparsity, near-boundary, or
failure of the good-graph invariant. -/
def bootstrapStop (_q : ℝ) (ε η γ γt : ℝ) (N : ℕ) (s : State N) : Prop :=
  s.IsAbsorbed ∨ Sparse N ε s ∨ NearBoundary N η s ∨ ¬ GoodGraph N γ γt s

noncomputable instance (q ε η γ γt : ℝ) (N : ℕ) :
    DecidablePred (bootstrapStop q ε η γ γt N) :=
  fun s => by
    classical
    exact inferInstanceAs (Decidable (s.IsAbsorbed ∨ Sparse N ε s ∨
      NearBoundary N η s ∨ ¬ GoodGraph N γ γt s))

/-- The stopped one-step kernel: freeze on the bootstrap stopping region, otherwise
take the voter-model step. -/
noncomputable def stoppedStep {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N → Prop) [DecidablePred stop] (s : State N) : PMF (State N) :=
  if stop s then PMF.pure s else stepPMF q hq0 hq1 s

@[simp]
theorem stoppedStep_of_stop {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {stop : State N → Prop} [DecidablePred stop] {s : State N} (h : stop s) :
    stoppedStep q hq0 hq1 stop s = PMF.pure s := by
  simp [stoppedStep, h]

@[simp]
theorem stoppedStep_of_not_stop {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {stop : State N → Prop} [DecidablePred stop] {s : State N} (h : ¬ stop s) :
    stoppedStep q hq0 hq1 stop s = stepPMF q hq0 hq1 s := by
  simp [stoppedStep, h]

theorem GoodGraph.degree_bound {N : ℕ} {γ γt : ℝ} {s : State N}
    (h : GoodGraph N γ γt s) (v : Fin N) :
    |(s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1)| ≤
      γt * edgeDensity N s * N :=
  h.1 v

theorem GoodGraph.opNorm_bound {N : ℕ} {γ γt : ℝ} {s : State N}
    (h : GoodGraph N γ γt s) :
    ‖adjMatrix s - edgeDensity N s • (Matrix.of fun _ _ => (1 : ℝ))‖ ≤
      γ * edgeDensity N s * N :=
  h.2

theorem bootstrapStop_of_absorbed {N : ℕ} {q ε η γ γt : ℝ} {s : State N}
    (h : s.IsAbsorbed) : bootstrapStop q ε η γ γt N s :=
  Or.inl h

theorem bootstrapStop_of_sparse {N : ℕ} {q ε η γ γt : ℝ} {s : State N}
    (h : Sparse N ε s) : bootstrapStop q ε η γ γt N s :=
  Or.inr (Or.inl h)

theorem bootstrapStop_of_nearBoundary {N : ℕ} {q ε η γ γt : ℝ} {s : State N}
    (h : NearBoundary N η s) : bootstrapStop q ε η γ γt N s :=
  Or.inr (Or.inr (Or.inl h))

theorem bootstrapStop_of_not_good {N : ℕ} {q ε η γ γt : ℝ} {s : State N}
    (h : ¬ GoodGraph N γ γt s) : bootstrapStop q ε η γ γt N s :=
  Or.inr (Or.inr (Or.inr h))

/-- Terminal mass of dense disconnected states, starting from an arbitrary state. -/
noncomputable def probDenseDisconnectedFrom (N : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (ε : ℝ) (s : State N) : ℝ :=
  ∑ t ∈ absDenseDisconnected N ε, terminalStatePMF q hq0 hq1 s t

/-- **One-epoch bootstrap input.** Starting from a good, non-stopped state, the stopped
kernel exits the good-graph region before hitting the stopping region with mass at most
`err N`. This is the exact per-epoch estimate consumed by the multi-epoch induction. -/
noncomputable def OneEpochBootstrapProp (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε η γ γt : ℝ) (L : ℕ → ℕ) (err : ℕ → ℝ) : Prop := by
  classical
  exact ∀ (N : ℕ) (s : State N), GoodGraph N γ γt s →
    ¬ bootstrapStop q ε η γ γt N s →
    EJP.Lib.Probability.massOf
      (EJP.Lib.Probability.iterateKernel
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) (L N) s)
      (Finset.univ.filter (fun t : State N =>
        ¬ GoodGraph N γ γt t ∧ ¬ bootstrapStop q ε η γ γt N t)) ≤ err N

/-- **Near-boundary exit input.** From a good, dense, near-boundary state, the terminal
mass of dense disconnected states is at most `C sqrt(eta) + err N`. This is the
probabilistic Part C input; the deterministic bridge is in `NearBoundary.lean`. -/
def NearBoundaryExitProp (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε η γ γt C : ℝ) (err : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (s : State N), GoodGraph N γ γt s → ε ≤ edgeDensity N s →
    NearBoundary N η s →
    probDenseDisconnectedFrom N q hq0 hq1 ε s ≤ C * Real.sqrt η + err N

end EJP.P25_EJP1465
