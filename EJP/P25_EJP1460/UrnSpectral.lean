module

public import EJP.P25_EJP1460.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Fin
public import EJP.P25_EJP1460.PartialResults

public section

namespace EJP.P25_EJP1460

open scoped BigOperators ENNReal

/-!
# Root loops, local times, and the urn spectrum

Definitions and first lemmas toward Proposition 2.7 and Corollary 3.5 of
Blanc-Renaudie–Cazaux–Conchon-Kerjan–Lions–Singh (EJP 31 (2026), article 23):

* `rootLoopAt x i`: the walk crosses the root loop at step `i`, i.e. the walker sits
  at the root at times `i` and `i + 1` (equation (2.10), p. 11).
* `rootLoopCount x n`: the number of root-loop crossings in the first `n` steps.
* `rootLoopTime x k`: the first time the count reaches `k` (equation (2.10)), valued in
  `WithTop ℕ` so that a transient trajectory gets `⊤`.
* `upCount`, `downCount`, `loopCount`: recursive step counts by depth change.

The deterministic identity of Proposition 2.7(c),
`τ_k = k + 2 * ∑_{v ≠ o} L(v, k)`, and the urn expectation matrix with left
eigenvector `ρ^{-i}` (Lemma 3.2, Corollary 3.5) are the next targets in this file.
-/

/-- The walk crosses the root loop at step `i` if the walker sits at the vertex
labelled `0` both at time `i` and at time `i + 1`. -/
@[expose] def rootLoopAt (x : ℕ → TBRWState) (i : ℕ) : Prop :=
  (x i).2.2.val = 0 ∧ (x (i + 1)).2.2.val = 0

instance (x : ℕ → TBRWState) (i : ℕ) : Decidable (rootLoopAt x i) := by
  unfold rootLoopAt
  infer_instance

/-- Number of root-loop crossings among the first `n` steps. -/
@[expose] noncomputable def rootLoopCount (x : ℕ → TBRWState) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun i => rootLoopAt x i).card

/-- The `k`-th root-loop crossing time: the first `n` with `rootLoopCount x n = k`,
and `⊤` if there is none. -/
@[expose] noncomputable def rootLoopTime (x : ℕ → TBRWState) (k : ℕ) : WithTop ℕ := by
  classical
  exact if h : ∃ n, rootLoopCount x n = k then (Nat.find h : WithTop ℕ) else ⊤

@[simp]
theorem rootLoopCount_zero (x : ℕ → TBRWState) : rootLoopCount x 0 = 0 := by
  simp [rootLoopCount]

theorem rootLoopCount_mono (x : ℕ → TBRWState) : Monotone (rootLoopCount x) := by
  classical
  intro n m hnm
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_mono hnm))

theorem rootLoopTime_zero (x : ℕ → TBRWState) : rootLoopTime x 0 = 0 := by
  classical
  unfold rootLoopTime
  split_ifs with h
  · have hle : Nat.find h ≤ 0 := Nat.find_min' h (rootLoopCount_zero x)
    have hzero : Nat.find h = 0 := le_antisymm hle (Nat.zero_le _)
    simp [hzero]
  · exact absurd ⟨0, rootLoopCount_zero x⟩ h

/-- Number of crossings of the edge `v → father v` before the `k`-th root-loop
crossing: steps `n < τ_k` that start at the vertex labelled `v` and decrease the
depth by one (equation (2.11), p. 11). -/
@[expose] noncomputable def edgeLocalTime (x : ℕ → TBRWState) (k v : ℕ) : ℕ := by
  classical
  exact ((Finset.range ((rootLoopTime x k).untopD 0)).filter fun n =>
    (x n).2.2.val = v ∧ walkerDepth (x (n + 1)) + 1 = walkerDepth (x n)).card

@[simp]
theorem edgeLocalTime_zero (x : ℕ → TBRWState) (v : ℕ) : edgeLocalTime x 0 v = 0 := by
  simp [edgeLocalTime, rootLoopTime_zero]

/-! ### Counting steps by depth change -/

/-- A path whose every step either increases the depth by one, is a root loop, or
decreases the depth by one. -/
@[expose] def StepTrichotomy (x : ℕ → TBRWState) : Prop :=
  ∀ n : ℕ,
    walkerDepth (x n) + 1 = walkerDepth (x (n + 1)) ∨
    rootLoopAt x n ∨
    walkerDepth (x (n + 1)) + 1 = walkerDepth (x n)

/-- Number of depth-increasing steps among the first `n` steps. -/
@[expose] def upCount (x : ℕ → TBRWState) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      upCount x n +
        if walkerDepth (x n) + 1 = walkerDepth (x (n + 1)) then 1 else 0

/-- Number of depth-decreasing steps among the first `n` steps. -/
@[expose] def downCount (x : ℕ → TBRWState) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      downCount x n +
        if walkerDepth (x (n + 1)) + 1 = walkerDepth (x n) then 1 else 0

/-- Number of root-loop crossings among the first `n` steps, counted recursively. -/
@[expose] def loopCount (x : ℕ → TBRWState) : ℕ → ℕ
  | 0 => 0
  | n + 1 => loopCount x n + if rootLoopAt x n then 1 else 0

@[simp] theorem upCount_succ (x : ℕ → TBRWState) (n : ℕ) :
    upCount x (n + 1) =
      upCount x n +
        if walkerDepth (x n) + 1 = walkerDepth (x (n + 1)) then 1 else 0 := rfl

@[simp] theorem downCount_succ (x : ℕ → TBRWState) (n : ℕ) :
    downCount x (n + 1) =
      downCount x n +
        if walkerDepth (x (n + 1)) + 1 = walkerDepth (x n) then 1 else 0 := rfl

@[simp] theorem loopCount_succ (x : ℕ → TBRWState) (n : ℕ) :
    loopCount x (n + 1) = loopCount x n + if rootLoopAt x n then 1 else 0 := rfl

/-- A root loop puts the walker at depth zero at both ends of the step. -/
theorem rootLoopAt_depth (x : ℕ → TBRWState) (n : ℕ) (h : rootLoopAt x n) :
    walkerDepth (x n) = 0 ∧ walkerDepth (x (n + 1)) = 0 := by
  rcases h with ⟨h1, h2⟩
  constructor
  · change depthAux (x n).2.1 (x n).2.2 = 0
    have hv : (x n).2.2 = 0 := Fin.ext (by simpa using h1)
    rw [hv]
    exact depthAux_zero _
  · change depthAux (x (n + 1)).2.1 (x (n + 1)).2.2 = 0
    have hv : (x (n + 1)).2.2 = 0 := Fin.ext (by simpa using h2)
    rw [hv]
    exact depthAux_zero _

/-- Under the trichotomy, the three step counts add up to the number of steps. -/
theorem counts_sum (x : ℕ → TBRWState) (h : StepTrichotomy x) (t : ℕ) :
    upCount x t + downCount x t + loopCount x t = t := by
  induction t with
  | zero => simp [upCount, downCount, loopCount]
  | succ n ih =>
    rw [upCount_succ, downCount_succ, loopCount_succ]
    rcases h n with hup | hloop | hdown
    · have hdn : ¬ walkerDepth (x (n + 1)) + 1 = walkerDepth (x n) := by omega
      have hlp : ¬ rootLoopAt x n := by
        intro hl
        have := (rootLoopAt_depth x n hl).2
        omega
      simp only [hup, hdn, hlp, ↓reduceIte]
      omega
    · have hup' : ¬ walkerDepth (x n) + 1 = walkerDepth (x (n + 1)) := by
        have := (rootLoopAt_depth x n hloop).2
        omega
      have hdn : ¬ walkerDepth (x (n + 1)) + 1 = walkerDepth (x n) := by
        have := (rootLoopAt_depth x n hloop).1
        omega
      simp only [hup', hdn, hloop, ↓reduceIte]
      omega
    · have hup' : ¬ walkerDepth (x n) + 1 = walkerDepth (x (n + 1)) := by omega
      have hlp : ¬ rootLoopAt x n := by
        intro hl
        have := (rootLoopAt_depth x n hl).1
        omega
      simp only [hup', hdown, hlp, ↓reduceIte]
      omega

/-- Under the trichotomy, the depth at time `t` is the initial depth plus the
difference of the up- and down-counts. -/
theorem depth_balance (x : ℕ → TBRWState) (h : StepTrichotomy x) (t : ℕ) :
    (upCount x t : ℤ) - downCount x t =
      (walkerDepth (x t) : ℤ) - (walkerDepth (x 0) : ℤ) := by
  induction t with
  | zero => simp [upCount, downCount]
  | succ n ih =>
    rw [upCount_succ, downCount_succ]
    rcases h n with hup | hloop | hdown
    · have hdn : ¬ walkerDepth (x (n + 1)) + 1 = walkerDepth (x n) := by omega
      simp only [hup, hdn, ↓reduceIte]
      push_cast
      omega
    · have hup' : ¬ walkerDepth (x n) + 1 = walkerDepth (x (n + 1)) := by
        have := (rootLoopAt_depth x n hloop).2
        omega
      have hdn : ¬ walkerDepth (x (n + 1)) + 1 = walkerDepth (x n) := by
        have := (rootLoopAt_depth x n hloop).1
        omega
      obtain ⟨hz1, hz2⟩ := rootLoopAt_depth x n hloop
      simp only [hup', hdn, ↓reduceIte]
      simp only [hz1, hz2] at ih ⊢
      push_cast
      omega
    · have hup' : ¬ walkerDepth (x n) + 1 = walkerDepth (x (n + 1)) := by omega
      simp only [hup', hdown, ↓reduceIte]
      push_cast
      omega

/-- The recursive loop count agrees with the finite-set root-loop count. -/
theorem loopCount_eq_rootLoopCount (x : ℕ → TBRWState) (t : ℕ) :
    loopCount x t = rootLoopCount x t := by
  induction t with
  | zero => simp [loopCount]
  | succ n ih =>
    rw [loopCount_succ, ih]
    classical
    unfold rootLoopCount
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hp : rootLoopAt x n
    · simp [hp, Nat.add_comm]
    · simp [hp]

/-- If every step is up, a root loop, or down, and the depth returns to its initial
value, then the number of steps is the number of root loops plus twice the number of
descents. This is the deterministic core of Proposition 2.7(c). -/
theorem step_count_eq_loops_add_two_mul_down
    (x : ℕ → TBRWState) (h : StepTrichotomy x) (k t : ℕ)
    (hcount : rootLoopCount x t = k)
    (h0 : walkerDepth (x 0) = 0) (ht : walkerDepth (x t) = 0) :
    t = k + 2 * downCount x t := by
  have hsum := counts_sum x h t
  have hbal := depth_balance x h t
  simp only [h0, ht, Nat.cast_zero, sub_zero] at hbal
  have hup_eq : upCount x t = downCount x t := by omega
  have hloop := loopCount_eq_rootLoopCount x t
  rw [hcount] at hloop
  omega


/-- The recursive down-count is the cardinality of the set of descending steps. -/
theorem downCount_eq_card (x : ℕ → TBRWState) (t : ℕ) :
    downCount x t =
      ((Finset.range t).filter fun n =>
        walkerDepth (x (n + 1)) + 1 = walkerDepth (x n)).card := by
  induction t with
  | zero => simp [downCount]
  | succ n ih =>
    rw [downCount_succ, ih]
    classical
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hp : walkerDepth (x (n + 1)) + 1 = walkerDepth (x n)
    · simp [hp, Nat.add_comm]
    · simp [hp]

/-- A descending step never starts at the root. -/
theorem downStep_label_ne_zero (x : ℕ → TBRWState) (n : ℕ)
    (h : walkerDepth (x (n + 1)) + 1 = walkerDepth (x n)) :
    (x n).2.2.val ≠ 0 := by
  intro h0
  have hz : walkerDepth (x n) = 0 := by
    change depthAux (x n).2.1 (x n).2.2 = 0
    have hv : (x n).2.2 = 0 := Fin.ext (by simpa using h0)
    rw [hv]
    exact depthAux_zero _
  omega

/-- The down-count is the sum of the edge local times over all labels present at
time `t`, provided labels persist from earlier times. -/
theorem downCount_eq_sum_edgeLocalTime_range
    (x : ℕ → TBRWState) (k t : ℕ)
    (ht : t = (rootLoopTime x k).untopD 0)
    (hpersist : ∀ n < t, (x n).2.2.val < (x t).1 + 1) :
    downCount x t =
      ∑ v ∈ Finset.range ((x t).1 + 1), edgeLocalTime x k v := by
  classical
  have hcard := downCount_eq_card x t
  have hlhs : downCount x t =
      ∑ n ∈ Finset.range t,
        if walkerDepth (x (n + 1)) + 1 = walkerDepth (x n) then 1 else 0 := by
    rw [hcard, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hlhs]
  have hedge : ∀ v : ℕ, edgeLocalTime x k v =
      ∑ n ∈ Finset.range t,
        if ((x n).2.2.val = v ∧ walkerDepth (x (n + 1)) + 1 = walkerDepth (x n))
        then 1 else 0 := by
    intro v
    rw [edgeLocalTime, ht, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun v _ => hedge v)]
  rw [Finset.sum_comm (s := Finset.range ((x t).1 + 1)) (t := Finset.range t)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  by_cases hd : walkerDepth (x (n + 1)) + 1 = walkerDepth (x n)
  · have hlt : (x n).2.2.val < (x t).1 + 1 := hpersist n hn
    have hne : (x n).2.2.val ≠ 0 := downStep_label_ne_zero x n hd
    have hif : (if walkerDepth (x (n + 1)) + 1 = walkerDepth (x n)
        then (1 : ℕ) else 0) = 1 := by
      simp only [hd, ↓reduceIte]
    rw [hif]
    have h0 : ∀ v ∈ Finset.range ((x t).1 + 1), v ≠ (x n).2.2.val →
        (if (x n).2.2.val = v ∧
          walkerDepth (x (n + 1)) + 1 = walkerDepth (x n) then 1 else 0) = 0 := by
      intro v _ hv
      have hne' : ¬ (x n).2.2.val = v := fun h => hv h.symm
      simp [hne']
    rw [Finset.sum_eq_single_of_mem (x n).2.2.val (Finset.mem_range.mpr hlt) h0]
    simp [hd]
  · simp [hd]

/-- The root vertex contributes no edge local time. -/
theorem edgeLocalTime_zero_vertex (x : ℕ → TBRWState) (k : ℕ) :
    edgeLocalTime x k 0 = 0 := by
  classical
  rw [edgeLocalTime, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n _ hn
  exact downStep_label_ne_zero x n hn.2 hn.1

/-- The down-count is the sum of the edge local times over non-root labels present
at time `t`. -/
theorem downCount_eq_sum_edgeLocalTime
    (x : ℕ → TBRWState) (k t : ℕ)
    (ht : t = (rootLoopTime x k).untopD 0)
    (hpersist : ∀ n < t, (x n).2.2.val < (x t).1 + 1) :
    downCount x t =
      ∑ v ∈ (Finset.range ((x t).1 + 1)).erase 0, edgeLocalTime x k v := by
  classical
  rw [downCount_eq_sum_edgeLocalTime_range x k t ht hpersist]
  exact (Finset.sum_erase (s := Finset.range ((x t).1 + 1))
    (f := fun v => edgeLocalTime x k v) (edgeLocalTime_zero_vertex x k)).symm


/-- Almost every TBRW trajectory satisfies the step trichotomy. -/
theorem tbrwTrajectory_ae_StepTrichotomy {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν), StepTrichotomy x := by
  filter_upwards [tbrwTrajectory_ae_step_trichotomy hρ ν] with x hx
  intro n
  rcases hx n with h | ⟨_, h2, h3⟩ | ⟨_, h⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ?_)
    constructor
    · rw [h3]; rfl
    · rw [h2, h3]; rfl
  · exact Or.inr (Or.inr h)

/-- Almost every TBRW trajectory has non-decreasing tree size, hence vertex labels
persist: a label present at time `n` is a valid label at any later time. -/
theorem tbrwTrajectory_ae_label_persist (ρ : ℝ) (ν : PMF ℕ) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν), ∀ n t : ℕ, n ≤ t → (x n).2.2.val < (x t).1 + 1 := by
  filter_upwards [tbrwTrajectory_ae_size_mono ρ ν] with x hx
  have hmono : Monotone fun n => (x n).1 := monotone_nat_of_le_succ hx
  intro n t hnt
  have hsize : (x n).1 ≤ (x t).1 := hmono hnt
  have := (x n).2.2.isLt
  omega


/-- If the `k`-th root-loop time is the finite time `t`, the count at `t` is `k`. -/
theorem rootLoopCount_rootLoopTime {x : ℕ → TBRWState} {k t : ℕ}
    (h : rootLoopTime x k = (t : WithTop ℕ)) :
    rootLoopCount x t = k := by
  classical
  unfold rootLoopTime at h
  split_ifs at h with hex
  · have hfind : Nat.find hex = t := WithTop.coe_inj.mp h
    rw [← hfind]
    exact Nat.find_spec hex
  · simp at h

/-- Almost-sure step-count identity with endpoint depths: at the `k`-th root-loop
time, the time plus the initial depth equals the number of root loops plus twice the
total edge local time plus the depth at that time. -/
theorem tbrwTrajectory_ae_step_count_depth {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν), ∀ k t : ℕ,
      rootLoopTime x k = (t : WithTop ℕ) →
      (t : ℤ) + (walkerDepth (x 0) : ℤ) =
        (k : ℤ) + 2 * ((∑ v ∈ (Finset.range ((x t).1 + 1)).erase 0,
          edgeLocalTime x k v : ℕ) : ℤ) + (walkerDepth (x t) : ℤ) := by
  filter_upwards [tbrwTrajectory_ae_StepTrichotomy hρ ν,
    tbrwTrajectory_ae_label_persist ρ ν] with x htri hpers
  intro k t hτ
  have hcount := rootLoopCount_rootLoopTime hτ
  have hsum := counts_sum x htri t
  have hbal := depth_balance x htri t
  have hloop : loopCount x t = k := by
    rw [loopCount_eq_rootLoopCount, hcount]
  have hht : t = (rootLoopTime x k).untopD 0 := by
    rw [hτ]
    exact (WithTop.untopD_coe 0 t).symm
  have hpers' : ∀ n < t, (x n).2.2.val < (x t).1 + 1 :=
    fun n hn => hpers n t (le_of_lt hn)
  have hdown := downCount_eq_sum_edgeLocalTime x k t hht hpers'
  rw [← hdown] at *
  omega


/-- One-step recurrence for the finite-set root-loop count. -/
theorem rootLoopCount_succ (x : ℕ → TBRWState) (n : ℕ) :
    rootLoopCount x (n + 1) =
      rootLoopCount x n + if rootLoopAt x n then 1 else 0 := by
  rw [← loopCount_eq_rootLoopCount x (n + 1), loopCount_succ,
    loopCount_eq_rootLoopCount x n]

/-- Minimality of the root-loop crossing time: no earlier time has count `k`. -/
theorem rootLoopTime_min {x : ℕ → TBRWState} {k t : ℕ}
    (h : rootLoopTime x k = (t : WithTop ℕ)) :
    ∀ m < t, rootLoopCount x m ≠ k := by
  classical
  unfold rootLoopTime at h
  split_ifs at h with hex
  · have hfind : Nat.find hex = t := WithTop.coe_inj.mp h
    have hiff := (Nat.find_eq_iff hex).mp hfind
    intro m hm
    exact hiff.2 m (by omega)
  · simp at h

/-- At a positive root-loop crossing time the walker sits at the root. -/
theorem walkerDepth_rootLoopTime_of_pos {x : ℕ → TBRWState} {k t : ℕ}
    (h : rootLoopTime x k = (t : WithTop ℕ)) (ht : 0 < t) :
    walkerDepth (x t) = 0 := by
  classical
  have hcount := rootLoopCount_rootLoopTime h
  have hm_lt : t - 1 < t := by omega
  have hne : rootLoopCount x (t - 1) ≠ k := rootLoopTime_min h (t - 1) hm_lt
  have hsucc : rootLoopCount x t =
      rootLoopCount x (t - 1) + (if rootLoopAt x (t - 1) then 1 else 0) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    exact rootLoopCount_succ x (t - 1)
  by_cases hloop : rootLoopAt x (t - 1)
  · have hzero := (rootLoopAt_depth x (t - 1) hloop).2
    simpa [show t - 1 + 1 = t by omega] using hzero
  · have hz : (if rootLoopAt x (t - 1) then 1 else 0) = 0 := by simp [hloop]
    rw [hz, add_zero] at hsucc
    omega

/-- Proposition 2.7(c) at the trajectory level: at the `k`-th root-loop time,
the time equals `k` plus twice the total edge local time. -/
theorem tbrwTrajectory_ae_localTime_identity {ρ : ℝ} (hρ : 0 < ρ) (ν : PMF ℕ) :
    ∀ᵐ x ∂(tbrwTrajectory ρ ν), ∀ k t : ℕ,
      rootLoopTime x k = (t : WithTop ℕ) →
      t = k + 2 * (∑ v ∈ (Finset.range ((x t).1 + 1)).erase 0, edgeLocalTime x k v) := by
  filter_upwards [tbrwTrajectory_ae_step_count_depth hρ ν, tbrwTrajectory_ae_zero ρ ν]
    with x hid hz
  intro k t hτ
  have hd0 : walkerDepth (x 0) = 0 := by
    rw [hz]
    exact walkerDepth_initialState
  have hdt : walkerDepth (x t) = 0 := by
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht; exact hd0
    · exact walkerDepth_rootLoopTime_of_pos hτ ht
  have h := hid k t hτ
  rw [hd0, hdt] at h
  omega


/-! ### The TBRW urn: colors and weights -/

/-- Number of colors in a TBRW urn, including color `0`. -/
structure UrnState where
  colors : ℕ
  one_le : 1 ≤ colors

instance : Countable UrnState :=
  Function.Injective.countable (f := fun u : UrnState => u.colors)
    (fun u v h => by cases u; cases v; simp_all)

/-- Weight of color index `i`: `ρ` for color `0` and `1` for every other color. -/
@[expose] noncomputable def urnWeightNat (ρ : ℝ) (i : ℕ) : ℝ≥0∞ :=
  if i = 0 then ENNReal.ofReal ρ else 1

/-- Weight of a color: `ρ` for color `0` and `1` for every other color. -/
@[expose] noncomputable def urnWeight (ρ : ℝ) (u : UrnState) (i : Fin u.colors) : ℝ≥0∞ :=
  urnWeightNat ρ i.val

/-- Total weight of the urn. -/
@[expose] noncomputable def urnTotal (ρ : ℝ) (u : UrnState) : ℝ≥0∞ :=
  ENNReal.ofReal ρ + (u.colors - 1 : ℕ)

/-- The weights of the colors sum to the total weight. -/
theorem sum_urnWeight (ρ : ℝ) (u : UrnState) :
    ∑ i : Fin u.colors, urnWeight ρ u i = urnTotal ρ u := by
  simp only [urnWeight]
  rw [Fin.sum_univ_eq_sum_range (urnWeightNat ρ) u.colors]
  obtain ⟨n, hn⟩ : ∃ n, u.colors = n + 1 := ⟨u.colors - 1, by have := u.one_le; omega⟩
  rw [hn, Finset.sum_range_succ']
  have h0 : urnWeightNat ρ 0 = ENNReal.ofReal ρ := by
    simp [urnWeightNat]
  have hstep : ∀ k : ℕ, urnWeightNat ρ (k + 1) = 1 := by
    intro k
    simp [urnWeightNat]
  rw [h0, Finset.sum_congr rfl (fun k _ => hstep k)]
  simp only [urnTotal]
  rw [hn]
  simp [add_comm]


/-- Draw a uniform random ball from the urn and record its color. -/
@[expose] noncomputable def urnDraw (ρ : ℝ) (hρ : 0 < ρ) (u : UrnState) : PMF (Fin u.colors) :=
  PMF.normalize (urnWeight ρ u)
    (by
      rw [tsum_fintype, sum_urnWeight, urnTotal]
      exact ne_of_gt (by positivity))
    (by
      rw [tsum_fintype, sum_urnWeight, urnTotal]
      exact (ENNReal.add_lt_top.mpr
        ⟨ENNReal.ofReal_lt_top, ENNReal.natCast_lt_top _⟩).ne)

/-- Probability of drawing the root color. -/
theorem urnDraw_zero (ρ : ℝ) (hρ : 0 < ρ) (u : UrnState) :
    urnDraw ρ hρ u ⟨0, by have := u.one_le; omega⟩ =
      ENNReal.ofReal ρ / urnTotal ρ u := by
  rw [urnDraw, PMF.normalize_apply]
  have hw : urnWeight ρ u ⟨0, by have := u.one_le; omega⟩ = ENNReal.ofReal ρ := by
    simp [urnWeight, urnWeightNat]
  have ht : (∑' x, urnWeight ρ u x) = urnTotal ρ u := by
    rw [tsum_fintype, sum_urnWeight]
  rw [hw, ht, div_eq_mul_inv]

/-- Probability of drawing a non-root color. -/
theorem urnDraw_nonroot (ρ : ℝ) (hρ : 0 < ρ) (u : UrnState)
    (i : Fin u.colors) (hi : i.val ≠ 0) :
    urnDraw ρ hρ u i = 1 / urnTotal ρ u := by
  rw [urnDraw, PMF.normalize_apply]
  have hw : urnWeight ρ u i = 1 := by
    simp [urnWeight, urnWeightNat, hi]
  have ht : (∑' x, urnWeight ρ u x) = urnTotal ρ u := by
    rw [tsum_fintype, sum_urnWeight]
  rw [hw, ht]
  simp

end EJP.P25_EJP1460
