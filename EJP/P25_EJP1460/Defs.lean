module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Biased Tree-Builder Random Walk (TBRW): Definitions

Formalizes the state space, tree-growth and transition kernel, and Ionescu–Tulcea
trajectory measure for the $(\rho, \nu)$-biased Tree-Builder Random Walk of:

> A. Blanc-Renaudie, C. Cazaux, G. Conchon-Kerjan, T. Lions, A. Singh,
> *A phase transition for the biased tree-builder random walk*,
> Electron. J. Probab. **31** (2026), article 23, 1–24, DOI `10.1214/25-EJP1460`.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

public section

namespace EJP.P25_EJP1460

/-- A rooted tree on `n` vertices labelled in creation order (`0` is the root). -/
structure RootedTree (n : ℕ) [NeZero n] where
  parent : Fin n → Fin n
  parent_zero : parent 0 = 0
  parent_lt : ∀ i : Fin n, 0 < i → parent i < i
  deriving DecidableEq

instance (n : ℕ) [NeZero n] : Finite (RootedTree n) :=
  Finite.of_injective (fun T => T.parent) fun T₁ T₂ h => by
    cases T₁; cases T₂; simp_all

/-- State of the TBRW: tree size `n + 1`, rooted tree, and walker vertex. -/
abbrev TBRWState : Type := Σ n : ℕ, RootedTree (n + 1) × Fin (n + 1)

instance : Countable TBRWState := by
  unfold TBRWState
  infer_instance

instance : MeasurableSpace TBRWState := ⊤

instance : MeasurableSingletonClass TBRWState := ⟨fun _ => trivial⟩

/-- Distance from vertex `i` to the root `0` in `T`. -/
@[expose] def depthAux {n : ℕ} [NeZero n] (T : RootedTree n) (i : Fin n) : ℕ :=
  if h : i = 0 then 0 else depthAux T (T.parent i) + 1
termination_by i.val
decreasing_by exact T.parent_lt i (Fin.pos_iff_ne_zero.mpr h)

/-- Distance of the walker from the root `0`. -/
@[expose] def walkerDepth (s : TBRWState) : ℕ :=
  depthAux s.2.1 s.2.2

/-- Maximum root-to-vertex distance (height) of the current tree. -/
@[expose] def treeHeight (s : TBRWState) : ℕ :=
  (Finset.univ : Finset (Fin (s.1 + 1))).sup (depthAux s.2.1)

/-- Expected number of new leaves added per step under `ν`. -/
@[expose] noncomputable def leafMean (ν : PMF ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, (k : ℝ≥0∞) * ν k

/-- Second moment of the number of new leaves added per step under `ν`. -/
@[expose] noncomputable def leafSecondMoment (ν : PMF ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * ν k

theorem leafMean_toReal_eq_tsum (ν : PMF ℕ) :
    (leafMean ν).toReal = ∑' k : ℕ, (k : ℝ) * (ν k).toReal := by
  unfold leafMean
  rw [ENNReal.tsum_toReal_eq (fun k => ?_)]
  · refine tsum_congr fun k => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  · exact ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)

theorem leafSecondMoment_toReal_eq_tsum (ν : PMF ℕ) :
    (leafSecondMoment ν).toReal = ∑' k : ℕ, (k : ℝ) ^ 2 * (ν k).toReal := by
  unfold leafSecondMoment
  rw [ENNReal.tsum_toReal_eq (fun k => ?_)]
  · refine tsum_congr fun k => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  · exact ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)

/-- The one-vertex rooted tree `{0}`. -/
@[expose] def initialTree : RootedTree 1 where
  parent _ := 0
  parent_zero := rfl
  parent_lt i hi := absurd hi (by omega)

/-- Initial TBRW state: one-vertex tree with the walker at the root. -/
@[expose] def initialState : TBRWState := ⟨0, initialTree, 0⟩

instance : Nonempty TBRWState := ⟨initialState⟩

/-- Attach `k` new leaves as children of the walker's current vertex `s.2.2`. -/
@[expose] def grow (s : TBRWState) (k : ℕ) : TBRWState :=
  let n := s.1
  let T := s.2.1
  let v := s.2.2
  let T' : RootedTree (n + k + 1) :=
    { parent := fun i =>
        if hi : i.val < n + 1 then
          (T.parent ⟨i.val, hi⟩).castLE (by omega)
        else
          v.castLE (by omega)
      parent_zero := by simp [T.parent_zero]
      parent_lt := fun i hi => by
        rw [Fin.lt_def]
        split_ifs with hi'
        · exact T.parent_lt ⟨i.val, hi'⟩ hi
        · exact Fin.lt_def.mpr (by rw [Fin.val_castLE]; exact Nat.lt_of_lt_of_le v.isLt (Nat.not_lt.mp hi')) }
  ⟨n + k, T', v.castLE (by omega)⟩

/-- Children of the walker's current vertex `s.2.2`. -/
@[expose] def walkerChildren (s : TBRWState) : Finset (Fin (s.1 + 1)) :=
  Finset.univ.filter fun u => u ≠ 0 ∧ s.2.1.parent u = s.2.2

private lemma parent_not_mem_walkerChildren (s : TBRWState) :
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

/-- One-step movement distribution on vertices after leaf attachment (falls back to
staying put if `ρ ≤ 0`). -/
@[expose] noncomputable def movePMF (ρ : ℝ) (s : TBRWState) : PMF TBRWState :=
  if hρ : 0 < ρ then
    let n := s.1
    let T := s.2.1
    let v := s.2.2
    let u₀ := T.parent v
    let ch := walkerChildren s
    let d : ℝ := ch.card
    let sup : Finset (Fin (n + 1)) := insert u₀ ch
    let w : Fin (n + 1) → ℝ≥0∞ := fun u =>
      if u = u₀ then ENNReal.ofReal (ρ / (d + ρ))
      else if u ∈ ch then ENNReal.ofReal (1 / (d + ρ))
      else 0
    have hw : ∑ u ∈ sup, w u = 1 := by
      have hdisj : u₀ ∉ ch := parent_not_mem_walkerChildren s
      rw [Finset.sum_insert hdisj]
      have hch : ∑ u ∈ ch, w u = (ch.card : ℝ≥0∞) * ENNReal.ofReal (1 / (d + ρ)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hne : u ≠ u₀ := fun h => hdisj (h ▸ hu)
        simp [w, hne, hu]
      have hd_pos : 0 < d + ρ := by positivity
      have hw0 : w u₀ = ENNReal.ofReal (ρ / (d + ρ)) := by simp [w]
      rw [hw0, hch]
      have hcast : (ch.card : ℝ≥0∞) = ENNReal.ofReal d := by
        simp [d, ENNReal.ofReal_natCast]
      rw [hcast, ← ENNReal.ofReal_mul (Nat.cast_nonneg ch.card),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hsum : ρ / (d + ρ) + d * (1 / (d + ρ)) = 1 := by
        field_simp [hd_pos.ne']
        ring
      rw [hsum, ENNReal.ofReal_one]
    (PMF.ofFinset w sup hw (fun u hu => by
      simp only [sup, Finset.mem_insert, not_or] at hu
      simp [w, hu.1, hu.2])).map (fun u => ⟨n, T, u⟩)
  else
    PMF.pure s

/-- One-step TBRW transition PMF: attach `k ~ ν` leaves, then move. -/
@[expose] noncomputable def stepPMF (ρ : ℝ) (ν : PMF ℕ) (s : TBRWState) : PMF TBRWState :=
  ν.bind fun k => movePMF ρ (grow s k)

/-- One-step TBRW Markov kernel on `TBRWState`. -/
@[expose] noncomputable def stepKernel (ρ : ℝ) (ν : PMF ℕ) : Kernel TBRWState TBRWState :=
  Kernel.ofFunOfCountable fun s => (stepPMF ρ ν s).toMeasure

instance (ρ : ℝ) (ν : PMF ℕ) : IsMarkovKernel (stepKernel ρ ν) :=
  ⟨fun s => PMF.toMeasure.isProbabilityMeasure (stepPMF ρ ν s)⟩

/-- Time-homogeneous step family for `Kernel.trajMeasure`. -/
@[expose] noncomputable def stepFamily (ρ : ℝ) (ν : PMF ℕ) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, TBRWState) TBRWState :=
  (stepKernel ρ ν).comap
    (fun f => f ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

instance (ρ : ℝ) (ν : PMF ℕ) (n : ℕ) : IsMarkovKernel (stepFamily ρ ν n) := by
  unfold stepFamily
  infer_instance

/-- Ionescu–Tulcea trajectory measure of the `(ρ, ν)`-biased TBRW started at `initialState`. -/
@[expose] noncomputable def tbrwTrajectory (ρ : ℝ) (ν : PMF ℕ) : Measure (Π _ : ℕ, TBRWState) :=
  Kernel.trajMeasure (Measure.dirac initialState) (stepFamily ρ ν)

instance (ρ : ℝ) (ν : PMF ℕ) : IsProbabilityMeasure (tbrwTrajectory ρ ν) := by
  unfold tbrwTrajectory
  infer_instance

/-! ### Sanity lemmas -/

@[simp] theorem depthAux_zero {n : ℕ} [NeZero n] (T : RootedTree n) :
    depthAux T 0 = 0 := by
  rw [depthAux.eq_def]
  simp

theorem walkerDepth_initialState : walkerDepth initialState = 0 := by
  simp only [walkerDepth, initialState]
  convert depthAux_zero initialTree

theorem treeHeight_initialState : treeHeight initialState = 0 := by
  simp only [treeHeight, initialState]
  refine Nat.le_zero.mp (Finset.sup_le fun i _ => ?_)
  rw [Fin.eq_zero i]
  exact le_of_eq (by convert depthAux_zero initialTree)

theorem leafMean_pure_one : leafMean (PMF.pure 1) = 1 := by
  simp [leafMean]

theorem isProbabilityMeasure_tbrwTrajectory (ρ : ℝ) (ν : PMF ℕ) :
    IsProbabilityMeasure (tbrwTrajectory ρ ν) :=
  inferInstance

end EJP.P25_EJP1460
