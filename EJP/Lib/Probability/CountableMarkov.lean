module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Polymorphic Countable Discrete-State Markov Chains

Reusable `Kernel.trajMeasure` wrapper for any countable discrete-state Markov chain
`step : S → PMF S`, providing:
- `trajFrom step s₀ : Measure (ℕ → S)`
- `lintegral_trajFrom`: 1-step Markov disintegration
- `lintegral_trajFrom_shift_det`: deterministic `m`-step Markov shift
- `lintegral_trajFrom_shift_stopping`: discrete stopping-time strong Markov property
-/

public section

namespace EJP.Lib.Probability

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section MarkovChain

variable {S : Type*} [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- One-step Markov kernel `S → Measure S` induced by `step : S → PMF S`. -/
@[expose] noncomputable def mcKernel (step : S → PMF S) : Kernel S S where
  toFun s := (step s).toMeasure
  measurable' := Measure.measurable_of_measurable_coe _ fun _ _ => Measurable.of_discrete

instance (step : S → PMF S) : IsMarkovKernel (mcKernel step) where
  isProbabilityMeasure s := PMF.toMeasure.isProbabilityMeasure (step s)

/-- Time-homogeneous Ionescu–Tulcea kernel family for `step : S → PMF S`. -/
@[expose] noncomputable def mcFamily (step : S → PMF S) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, S) S :=
  (mcKernel step).comap
    (fun f : Π _ : Finset.Iic n, S => f (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n))
    (measurable_pi_apply (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n))

instance (step : S → PMF S) (n : ℕ) : IsMarkovKernel (mcFamily step n) := by
  unfold mcFamily
  infer_instance

/-- Trajectory law on `ℕ → S` of the Markov chain `step` starting at `s₀`. -/
@[expose] noncomputable def trajFrom (step : S → PMF S) (s₀ : S) : Measure (ℕ → S) :=
  Kernel.trajMeasure (Measure.dirac s₀) (mcFamily step)

instance (step : S → PMF S) (s₀ : S) : IsProbabilityMeasure (trajFrom step s₀) := by
  unfold trajFrom
  infer_instance

/-- Shift a trajectory by one step: `(mcShift x) n = x (n + 1)`. -/
@[expose] def mcShift (x : ℕ → S) : ℕ → S := fun n => x (n + 1)

/-- Shift a trajectory by `m` steps: `(mcDrop m x) n = x (n + m)`. -/
@[expose] def mcDrop (m : ℕ) (x : ℕ → S) : ℕ → S := fun n => x (n + m)

/-- Prepend an initial state `s₀` to a trajectory `y`. -/
@[expose] def mcCons (s₀ : S) (y : ℕ → S) : ℕ → S :=
  fun n => Nat.casesOn n s₀ y

omit [Countable S] [DiscreteMeasurableSpace S] in
lemma measurable_mcShift : Measurable (mcShift (S := S)) :=
  Measurable.of_eval fun n => measurable_pi_apply (n + 1)

omit [Countable S] [DiscreteMeasurableSpace S] in
lemma measurable_mcDrop (m : ℕ) : Measurable (mcDrop (S := S) m) :=
  Measurable.of_eval fun n => measurable_pi_apply (n + m)

omit [Countable S] [DiscreteMeasurableSpace S] in
lemma measurable_mcCons (s₀ : S) : Measurable (mcCons (S := S) s₀) :=
  Measurable.of_eval fun n => match n with
  | 0 => measurable_const
  | m + 1 => measurable_pi_apply m

private lemma trajFrom_eq_traj (step : S → PMF S) (s₀ : S) :
    trajFrom step s₀ =
      Kernel.traj (mcFamily step) 0 (fun _ : Finset.Iic 0 => s₀) := by
  have hpi : ((Measure.dirac s₀).map
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => S)).symm) =
      Measure.dirac (fun _ : Finset.Iic 0 => s₀) := by
    rw [Measure.map_dirac]
    rfl
  unfold trajFrom Kernel.trajMeasure
  rw [hpi, Measure.dirac_bind (Kernel.measurable _)]

/-- Along `trajFrom step s₀`, the initial state at time `0` is `s₀` a.s. -/
theorem trajFrom_ae_zero (step : S → PMF S) (s₀ : S) :
    ∀ᵐ x ∂(trajFrom step s₀), x 0 = s₀ := by
  have hmap : (trajFrom step s₀).map (Preorder.frestrictLe 0) =
      Measure.dirac (fun _ : Finset.Iic 0 => s₀) := by
    rw [trajFrom_eq_traj, ← Kernel.map_apply _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Kernel.id_apply]
  have hmeas_pt : MeasurableSet {y : Π _ : Finset.Iic 0, S |
      y ⟨0, Finset.mem_Iic.mpr le_rfl⟩ = s₀} := by
    change MeasurableSet ((fun y : Π _ : Finset.Iic 0, S =>
        y ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' {s₀})
    exact measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0)
      (measurableSet_singleton s₀)
  have hae : ∀ᵐ y ∂((trajFrom step s₀).map (Preorder.frestrictLe 0)),
      y ⟨0, Finset.mem_Iic.mpr le_rfl⟩ = s₀ := by
    rw [hmap, ae_dirac_iff hmeas_pt]
  exact ae_of_ae_map (Preorder.measurable_frestrictLe 0).aemeasurable hae

private def shiftIicS (b : ℕ) (f : Π _ : Finset.Iic (b + 1), S) :
    Π _ : Finset.Iic b, S :=
  fun i => f ⟨i.1 + 1, Finset.mem_Iic.mpr (Nat.succ_le_succ (Finset.mem_Iic.mp i.2))⟩

omit [Countable S] [DiscreteMeasurableSpace S] in
private lemma measurable_shiftIicS (b : ℕ) : Measurable (shiftIicS (S := S) b) :=
  Measurable.of_eval fun i =>
    measurable_pi_apply (⟨i.1 + 1, Finset.mem_Iic.mpr (Nat.succ_le_succ (Finset.mem_Iic.mp i.2))⟩ :
      Finset.Iic (b + 1))

private lemma map_shiftIicS_partialTraj (step : S → PMF S)
    (x₁ : Π _ : Finset.Iic 1, S) (b : ℕ) :
    (Kernel.partialTraj (X := fun _ => S) (mcFamily step) 1 (b + 1) x₁).map (shiftIicS b) =
      Kernel.partialTraj (X := fun _ => S) (mcFamily step) 0 b
        (fun _ : Finset.Iic 0 => x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩) := by
  induction b with
  | zero =>
    rw [Kernel.partialTraj_self, Kernel.partialTraj_self, Kernel.id_apply, Kernel.id_apply,
      Measure.map_dirac]
    congr 1
    funext ⟨i, hi⟩
    have hi0 : i = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hi)
    subst hi0
    rfl
  | succ b ih =>
    let κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, S) S := mcFamily step
    have hL : (Kernel.partialTraj (X := fun _ => S) κ 1 (b + 2) x₁).map (shiftIicS (b + 1)) =
        (Kernel.partialTraj (X := fun _ => S) κ 1 (b + 1) x₁).bind
          ((Kernel.id ×ₖ ((κ (b + 1)).map
            (MeasurableEquiv.piSingleton (X := fun _ => S) (b + 1)))).map
            (shiftIicS (b + 1) ∘ IicProdIoc (X := fun _ => S) (b + 1) (b + 2))) := by
      rw [Kernel.partialTraj_succ_of_le (by omega : 1 ≤ b + 1),
        Kernel.map_apply _ (measurable_IicProdIoc (X := fun _ => S)),
        Measure.map_map (measurable_shiftIicS (b + 1))
          (measurable_IicProdIoc (X := fun _ => S)),
        Kernel.comp_apply]
      rw [Measure.map_bind (Kernel.measurable _).aemeasurable
        ((measurable_shiftIicS (b + 1)).comp
          (measurable_IicProdIoc (X := fun _ => S))).aemeasurable]
      congr 1
      funext f
      rw [Kernel.map_apply _ ((measurable_shiftIicS (b + 1)).comp
        (measurable_IicProdIoc (X := fun _ => S)))]
    have hR : Kernel.partialTraj (X := fun _ => S) κ 0 (b + 1)
          (fun _ : Finset.Iic 0 => x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩) =
        (Kernel.partialTraj (X := fun _ => S) κ 0 b
          (fun _ : Finset.Iic 0 => x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩)).bind
          ((Kernel.id ×ₖ ((κ b).map
            (MeasurableEquiv.piSingleton (X := fun _ => S) b))).map
            (IicProdIoc (X := fun _ => S) b (b + 1))) := by
      rw [Kernel.partialTraj_succ_of_le (Nat.zero_le b),
        Kernel.map_apply _ (measurable_IicProdIoc (X := fun _ => S)),
        Kernel.comp_apply]
      rw [Measure.map_bind (Kernel.measurable _).aemeasurable
        (measurable_IicProdIoc (X := fun _ => S)).aemeasurable]
      congr 1
      funext g
      rw [Kernel.map_apply _ (measurable_IicProdIoc (X := fun _ => S))]
    rw [hL, hR, ← ih, Measure.bind_map (measurable_shiftIicS b).aemeasurable
      (Kernel.measurable _).aemeasurable]
    congr 1
    funext f
    rw [Kernel.map_apply _ ((measurable_shiftIicS (b + 1)).comp
          (measurable_IicProdIoc (X := fun _ => S))),
      Kernel.map_apply _ (measurable_IicProdIoc (X := fun _ => S)),
      Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.id_apply,
      Measure.dirac_prod, Measure.dirac_prod,
      Measure.map_map ((measurable_shiftIicS (b + 1)).comp
        (measurable_IicProdIoc (X := fun _ => S)))
        measurable_prodMk_left,
      Measure.map_map (measurable_IicProdIoc (X := fun _ => S))
        measurable_prodMk_left,
      Kernel.map_apply _ (MeasurableEquiv.piSingleton (X := fun _ => S) (b + 1)).measurable,
      Kernel.map_apply _ (MeasurableEquiv.piSingleton (X := fun _ => S) b).measurable,
      Measure.map_map (Measurable.comp ((measurable_shiftIicS (b + 1)).comp
        (measurable_IicProdIoc (X := fun _ => S)))
        measurable_prodMk_left)
        (MeasurableEquiv.piSingleton (X := fun _ => S) (b + 1)).measurable,
      Measure.map_map (Measurable.comp (measurable_IicProdIoc (X := fun _ => S))
        measurable_prodMk_left)
        (MeasurableEquiv.piSingleton (X := fun _ => S) b).measurable]
    have hκ : κ (b + 1) f = κ b (shiftIicS b f) := by
      simp [κ, mcFamily, shiftIicS]
    rw [hκ]
    refine Measure.map_congr (ae_of_all _ fun s => ?_)
    funext i
    rcases i with ⟨i, hi⟩
    rw [Finset.mem_Iic] at hi
    by_cases hib : i ≤ b
    · have hi1 : i + 1 ≤ b + 1 := Nat.succ_le_succ hib
      simp [shiftIicS, IicProdIoc, hib, hi1]
    · have hib' : i = b + 1 := by omega
      subst hib'
      simp [shiftIicS, IicProdIoc, MeasurableEquiv.piSingleton]

private lemma map_mcShift_traj (step : S → PMF S) (x₁ : Π _ : Finset.Iic 1, S) :
    (Kernel.traj (mcFamily step) 1 x₁).map mcShift =
      trajFrom step (x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩) := by
  rw [trajFrom_eq_traj, Kernel.traj_apply]
  have hlim := Kernel.isProjectiveLimit_trajFun (X := fun _ : ℕ => S)
    (mcFamily step) 0 (fun _ : Finset.Iic 0 => x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩)
  have hfam := Kernel.isProjectiveMeasureFamily_partialTraj (X := fun _ : ℕ => S)
    (mcFamily step) (fun _ : Finset.Iic 0 => x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩)
  have _ : ∀ i : Finset ℕ, IsFiniteMeasure (inducedFamily (X := fun _ : ℕ => S)
      (fun n => Kernel.partialTraj (X := fun _ : ℕ => S) (mcFamily step) 0 n
        (fun _ : Finset.Iic 0 => x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩)) i) := fun _ => by
    unfold inducedFamily
    infer_instance
  refine (hlim.unique ((isProjectiveLimit_nat_iff hfam _).2 fun b => ?_)).symm
  rw [inducedFamily_Iic,
    Measure.map_map (Preorder.measurable_frestrictLe b) measurable_mcShift]
  rw [show (Preorder.frestrictLe b ∘ mcShift : (ℕ → S) → _) =
        shiftIicS b ∘ Preorder.frestrictLe (b + 1) from rfl,
    ← Measure.map_map (measurable_shiftIicS b) (Preorder.measurable_frestrictLe (b + 1)),
    ← Kernel.traj_apply,
    Kernel.traj_map_frestrictLe_apply (X := fun _ => S) (κ := mcFamily step) 1 (b + 1) x₁,
    map_shiftIicS_partialTraj]

/-- 1-step Markov disintegration on `trajFrom`. -/
theorem lintegral_trajFrom (step : S → PMF S) (s₀ : S)
    {g : (ℕ → S) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(trajFrom step s₀) =
      ∑' s₁ : S, step s₀ s₁ * ∫⁻ y, g (mcCons s₀ y) ∂(trajFrom step s₁) := by
  have hae : ∀ᵐ x ∂(trajFrom step s₀), g x = g (mcCons s₀ (mcShift x)) := by
    filter_upwards [trajFrom_ae_zero step s₀] with x hx0
    congr 1
    funext n
    cases n with
    | zero => exact hx0
    | succ m => rfl
  rw [lintegral_congr_ae hae]
  have htraj : trajFrom step s₀ =
      (Kernel.traj (mcFamily step) 1) ∘ₘ
        (Kernel.partialTraj (mcFamily step) 0 1 (fun _ : Finset.Iic 0 => s₀)) := by
    rw [trajFrom_eq_traj, ← Kernel.traj_comp_partialTraj (Nat.zero_le 1), Kernel.comp_apply]
  have hg' : Measurable fun x => g (mcCons s₀ (mcShift x)) :=
    hg.comp ((measurable_mcCons s₀).comp measurable_mcShift)
  rw [htraj, Measure.lintegral_bind (Kernel.measurable _).aemeasurable hg'.aemeasurable]
  have hinner : ∀ x₁ : Π _ : Finset.Iic 1, S,
      ∫⁻ x, g (mcCons s₀ (mcShift x)) ∂(Kernel.traj (mcFamily step) 1 x₁) =
        ∫⁻ y, g (mcCons s₀ y) ∂(trajFrom step (x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩)) := by
    intro x₁
    rw [← map_mcShift_traj step x₁]
    exact (lintegral_map (hg.comp (measurable_mcCons s₀)) measurable_mcShift).symm
  simp_rw [hinner]
  have hm_comp : Measurable (fun s₁ : S =>
      IicProdIoc (X := fun _ => S) 0 (0 + 1)
        (fun _ : Finset.Iic 0 => s₀,
          MeasurableEquiv.piSingleton (X := fun _ => S) 0 s₁)) :=
    (measurable_IicProdIoc (X := fun _ => S)).comp
      (measurable_prodMk_left.comp
        (MeasurableEquiv.piSingleton (X := fun _ => S) 0).measurable)
  have hp01 : Kernel.partialTraj (X := fun _ => S) (mcFamily step) 0 1
        (fun _ : Finset.Iic 0 => s₀) =
      ((step s₀).toMeasure).map
        (fun s₁ => IicProdIoc (X := fun _ => S) 0 (0 + 1)
          (fun _ : Finset.Iic 0 => s₀,
            MeasurableEquiv.piSingleton (X := fun _ => S) 0 s₁)) := by
    rw [Kernel.partialTraj_succ_self 0,
      Kernel.map_apply _ (measurable_IicProdIoc (X := fun _ => S)),
      Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map (measurable_IicProdIoc (X := fun _ => S))
        measurable_prodMk_left,
      Kernel.map_apply _ (MeasurableEquiv.piSingleton (X := fun _ => S) 0).measurable,
      Measure.map_map ((measurable_IicProdIoc (X := fun _ => S)).comp
        measurable_prodMk_left)
        (MeasurableEquiv.piSingleton (X := fun _ => S) 0).measurable]
    rfl
  have hm_top : Measurable (fun s₁ : S =>
      ∫⁻ y, g (mcCons s₀ y) ∂trajFrom step s₁) :=
    fun _ _ => MeasurableSet.of_discrete
  have hm_eval : Measurable (fun x₁ : Π _ : Finset.Iic 1, S =>
      ∫⁻ y, g (mcCons s₀ y) ∂trajFrom step (x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩)) :=
    hm_top.comp (measurable_pi_apply (⟨1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 1))
  rw [hp01, lintegral_map hm_eval hm_comp]
  have heval : ∀ s₁ : S,
      (IicProdIoc (X := fun _ => S) 0 (0 + 1)
        (fun _ : Finset.Iic 0 => s₀,
          MeasurableEquiv.piSingleton (X := fun _ => S) 0 s₁))
        ⟨1, Finset.mem_Iic.mpr le_rfl⟩ = s₁ := by
    intro s₁
    simp [IicProdIoc, MeasurableEquiv.piSingleton]
  simp_rw [heval]
  rw [lintegral_countable']
  refine tsum_congr fun s₁ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s₁), mul_comm]

private def consIic (s₀ : S) (m : ℕ) (f : Π _ : Finset.Iic m, S) :
    Π _ : Finset.Iic (m + 1), S :=
  fun ⟨i, hi⟩ => match i with
  | 0 => s₀
  | k + 1 => f ⟨k, Finset.mem_Iic.mpr (Nat.le_of_lt_succ (Finset.mem_Iic.mp hi))⟩

omit [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma consIic_frestrictLe (s₀ : S) (m : ℕ) (y : ℕ → S) :
    Preorder.frestrictLe (m + 1) (mcCons s₀ y) =
      consIic s₀ m (Preorder.frestrictLe m y) := by
  funext ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ k => rfl

/-- Deterministic `m`-step Markov property on `trajFrom`. -/
theorem lintegral_trajFrom_shift_det (step : S → PMF S) (m : ℕ) (s₀ : S)
    {h : (Π _ : Finset.Iic m, S) → ℝ≥0∞} (hh : Measurable h)
    {g : (ℕ → S) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, h (Preorder.frestrictLe m x) * g (mcDrop m x) ∂(trajFrom step s₀) =
      ∫⁻ x, h (Preorder.frestrictLe m x) *
        (∫⁻ y, g y ∂(trajFrom step (x m))) ∂(trajFrom step s₀) := by
  induction m generalizing s₀ with
  | zero =>
    have hae : ∀ᵐ x ∂(trajFrom step s₀),
        Preorder.frestrictLe 0 x = (fun _ : Finset.Iic 0 => s₀) ∧ x 0 = s₀ := by
      filter_upwards [trajFrom_ae_zero step s₀] with x hx0
      refine ⟨?_, hx0⟩
      funext ⟨i, hi⟩
      have hi0 : i = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hi)
      subst hi0
      exact hx0
    have hL : ∫⁻ x, h (Preorder.frestrictLe 0 x) * g (mcDrop 0 x) ∂(trajFrom step s₀) =
        h (fun _ : Finset.Iic 0 => s₀) * ∫⁻ x, g x ∂(trajFrom step s₀) := by
      have hc : ∫⁻ x, h (Preorder.frestrictLe 0 x) * g (mcDrop 0 x) ∂(trajFrom step s₀) =
          ∫⁻ x, h (fun _ : Finset.Iic 0 => s₀) * g x ∂(trajFrom step s₀) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with x ⟨hx, _⟩
        rw [hx]
        rfl
      rw [hc, lintegral_const_mul _ hg]
    have hR : ∫⁻ x, h (Preorder.frestrictLe 0 x) *
          (∫⁻ y, g y ∂(trajFrom step (x 0))) ∂(trajFrom step s₀) =
        h (fun _ : Finset.Iic 0 => s₀) * ∫⁻ y, g y ∂(trajFrom step s₀) := by
      have hc : ∫⁻ x, h (Preorder.frestrictLe 0 x) *
            (∫⁻ y, g y ∂(trajFrom step (x 0))) ∂(trajFrom step s₀) =
          ∫⁻ _, h (fun _ : Finset.Iic 0 => s₀) *
            (∫⁻ y, g y ∂(trajFrom step s₀)) ∂(trajFrom step s₀) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with x ⟨hx, hx0⟩
        rw [hx, hx0]
      rw [hc, lintegral_const, measure_univ, mul_one]
    rw [hL, hR]
  | succ m ih =>
    have hm1 : Measurable fun x : ℕ → S =>
        h (Preorder.frestrictLe (m + 1) x) * g (mcDrop (m + 1) x) :=
      (hh.comp (Preorder.measurable_frestrictLe (m + 1))).mul (hg.comp (measurable_mcDrop (m + 1)))
    have hm2 : Measurable fun x : ℕ → S =>
        h (Preorder.frestrictLe (m + 1) x) * ∫⁻ y, g y ∂(trajFrom step (x (m + 1))) := by
      refine (hh.comp (Preorder.measurable_frestrictLe (m + 1))).mul ?_
      exact (Measurable.of_discrete :
        Measurable fun s : S => ∫⁻ y, g y ∂(trajFrom step s)).comp
        (measurable_pi_apply (m + 1))
    rw [lintegral_trajFrom step s₀ hm1, lintegral_trajFrom step s₀ hm2]
    refine tsum_congr fun s₁ => ?_
    congr 1
    let h' : (Π _ : Finset.Iic m, S) → ℝ≥0∞ := fun f => h (consIic s₀ m f)
    have hh' : Measurable h' := fun _ _ => (Set.to_countable _).measurableSet
    have hL : (∫⁻ y, h (Preorder.frestrictLe (m + 1) (mcCons s₀ y)) *
          g (mcDrop (m + 1) (mcCons s₀ y)) ∂(trajFrom step s₁)) =
        ∫⁻ y, h' (Preorder.frestrictLe m y) * g (mcDrop m y) ∂(trajFrom step s₁) := by
      refine lintegral_congr (fun y => ?_)
      rw [consIic_frestrictLe]
      rfl
    have hR : (∫⁻ y, h (Preorder.frestrictLe (m + 1) (mcCons s₀ y)) *
          (∫⁻ z, g z ∂(trajFrom step ((mcCons s₀ y) (m + 1)))) ∂(trajFrom step s₁)) =
        ∫⁻ y, h' (Preorder.frestrictLe m y) *
          (∫⁻ z, g z ∂(trajFrom step (y m))) ∂(trajFrom step s₁) := by
      refine lintegral_congr (fun y => ?_)
      rw [consIic_frestrictLe]
      rfl
    rw [hL, hR, ih s₁ hh']

/-- Coupled one-step Markov identity on `trajFrom`: the joint law of the prefix up to
time `m` and of the next state `x (m+1)` is the prefix law times `step (x m)`. This is
the form needed when the test function couples the last state of the prefix with the
next state. -/
theorem lintegral_trajFrom_pair (step : S → PMF S) (m : ℕ) (s₀ : S)
    {h : (Π _ : Finset.Iic m, S) → ℝ≥0∞} (hh : Measurable h)
    {K : S → S → ℝ≥0∞} (hK : Measurable fun p : S × S => K p.1 p.2) :
    ∫⁻ x, h (Preorder.frestrictLe m x) * K (x m) (x (m + 1)) ∂(trajFrom step s₀) =
      ∫⁻ x, h (Preorder.frestrictLe m x) *
        (∑' y, step (x m) y * K (x m) y) ∂(trajFrom step s₀) := by
  have hg : Measurable fun y : ℕ → S => K (y 0) (y 1) := by
    have hm : Measurable fun y : ℕ → S => (y 0, y 1) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    simpa [Function.comp_def] using hK.comp hm
  have hinner : ∀ s : S, ∫⁻ y, K (y 0) (y 1) ∂(trajFrom step s) =
      ∑' z, step s z * K s z := by
    intro s
    rw [lintegral_trajFrom step s hg]
    refine tsum_congr fun z => ?_
    have hsingle : ∫⁻ w, K ((mcCons s w) 0) ((mcCons s w) 1) ∂(trajFrom step z) = K s z := by
      have hae : ∀ᵐ w ∂(trajFrom step z),
          K ((mcCons s w) 0) ((mcCons s w) 1) = K s z := by
        filter_upwards [trajFrom_ae_zero step z] with w hw
        rw [show (mcCons s w) 0 = s from rfl, show (mcCons s w) 1 = w 0 from rfl, hw]
      rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
    rw [hsingle]
  calc ∫⁻ x, h (Preorder.frestrictLe m x) * K (x m) (x (m + 1)) ∂(trajFrom step s₀)
      = ∫⁻ x, h (Preorder.frestrictLe m x) *
          (∫⁻ y, K (y 0) (y 1) ∂(trajFrom step (x m))) ∂(trajFrom step s₀) := by
        simpa [mcDrop, Nat.add_comm] using lintegral_trajFrom_shift_det step m s₀ hh hg
    _ = ∫⁻ x, h (Preorder.frestrictLe m x) *
          (∑' y, step (x m) y * K (x m) y) ∂(trajFrom step s₀) := by
        refine lintegral_congr fun x => ?_
        rw [hinner]

/-- Discrete stopping-time strong Markov property on `trajFrom`.
Here `τ : (ℕ → S) → WithTop ℕ` is a stopping time if for each `t : ℕ`, the event
`τ x = t` is determined by `Preorder.frestrictLe t x`. -/
theorem lintegral_trajFrom_shift_stopping (step : S → PMF S) (s₀ : S)
    {τ : (ℕ → S) → WithTop ℕ}
    (hτ : ∀ t : ℕ, ∃ p : (Π _ : Finset.Iic t, S) → Prop,
      ∀ x : ℕ → S, τ x = (t : WithTop ℕ) ↔ p (Preorder.frestrictLe t x))
    {g : (ℕ → S) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, (if τ x ≠ ⊤ then g (mcDrop ((τ x).untopD 0) x) else 0) ∂(trajFrom step s₀) =
      ∫⁻ x, (if τ x ≠ ⊤ then ∫⁻ y, g y ∂(trajFrom step (x ((τ x).untopD 0))) else 0)
        ∂(trajFrom step s₀) := by
  have hmeas_eq : ∀ t : ℕ, Measurable (fun x : ℕ → S =>
      if τ x = (t : WithTop ℕ) then g (mcDrop t x) else 0) := by
    intro t
    rcases hτ t with ⟨p, hp⟩
    have hset : MeasurableSet {x : ℕ → S | τ x = (t : WithTop ℕ)} := by
      have heq : {x : ℕ → S | τ x = (t : WithTop ℕ)} =
          (Preorder.frestrictLe t) ⁻¹' {f | p f} := by
        ext x; exact hp x
      rw [heq]
      exact (Preorder.measurable_frestrictLe t) (Set.to_countable _).measurableSet
    exact Measurable.ite hset (hg.comp (measurable_mcDrop t)) measurable_const
  have hmeas_eqR : ∀ t : ℕ, Measurable (fun x : ℕ → S =>
      if τ x = (t : WithTop ℕ) then ∫⁻ y, g y ∂(trajFrom step (x t)) else 0) := by
    intro t
    rcases hτ t with ⟨p, hp⟩
    have hset : MeasurableSet {x : ℕ → S | τ x = (t : WithTop ℕ)} := by
      have heq : {x : ℕ → S | τ x = (t : WithTop ℕ)} =
          (Preorder.frestrictLe t) ⁻¹' {f | p f} := by
        ext x; exact hp x
      rw [heq]
      exact (Preorder.measurable_frestrictLe t) (Set.to_countable _).measurableSet
    exact Measurable.ite hset
      ((Measurable.of_discrete :
        Measurable fun s : S => ∫⁻ y, g y ∂(trajFrom step s)).comp
        (measurable_pi_apply t))
      measurable_const
  have hL : (∫⁻ x, (if τ x ≠ ⊤ then g (mcDrop ((τ x).untopD 0) x) else 0) ∂(trajFrom step s₀)) =
      ∫⁻ x, (∑' t : ℕ, if τ x = (t : WithTop ℕ) then g (mcDrop t x) else 0)
        ∂(trajFrom step s₀) := by
    refine lintegral_congr (fun x => ?_)
    by_cases hfin : τ x = ⊤
    · simp [hfin]
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
      have htx : τ x = (t : WithTop ℕ) := ht.symm
      rw [ite_eq_left_iff.mpr fun h => absurd hfin h]
      rw [tsum_eq_single t]
      · rw [ite_eq_left_iff.mpr fun h => absurd htx h, ← ht]
        rfl
      · intro m hm
        have hne : τ x ≠ (m : WithTop ℕ) := by
          rw [htx]; intro heq; exact hm (WithTop.coe_inj.mp heq).symm
        exact ite_eq_right_iff.mpr fun h => absurd h hne
  have hR : (∫⁻ x, (if τ x ≠ ⊤ then ∫⁻ y, g y ∂(trajFrom step (x ((τ x).untopD 0))) else 0)
        ∂(trajFrom step s₀)) =
      ∫⁻ x, (∑' t : ℕ, if τ x = (t : WithTop ℕ) then ∫⁻ y, g y ∂(trajFrom step (x t)) else 0)
        ∂(trajFrom step s₀) := by
    refine lintegral_congr (fun x => ?_)
    by_cases hfin : τ x = ⊤
    · simp [hfin]
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
      have htx : τ x = (t : WithTop ℕ) := ht.symm
      rw [ite_eq_left_iff.mpr fun h => absurd hfin h]
      rw [tsum_eq_single t]
      · rw [ite_eq_left_iff.mpr fun h => absurd htx h, ← ht]
        rfl
      · intro m hm
        have hne : τ x ≠ (m : WithTop ℕ) := by
          rw [htx]; intro heq; exact hm (WithTop.coe_inj.mp heq).symm
        exact ite_eq_right_iff.mpr fun h => absurd h hne
  rw [hL, hR, lintegral_tsum fun t => (hmeas_eq t).aemeasurable,
    lintegral_tsum fun t => (hmeas_eqR t).aemeasurable]
  refine tsum_congr fun t => ?_
  rcases hτ t with ⟨p, hp⟩
  classical
  let h : (Π _ : Finset.Iic t, S) → ℝ≥0∞ := fun f => if p f then 1 else 0
  have hh : Measurable h := fun _ _ => (Set.to_countable _).measurableSet
  have hL_t : (∫⁻ x, (if τ x = (t : WithTop ℕ) then g (mcDrop t x) else 0) ∂(trajFrom step s₀)) =
      ∫⁻ x, h (Preorder.frestrictLe t x) * g (mcDrop t x) ∂(trajFrom step s₀) := by
    refine lintegral_congr (fun x => ?_)
    dsimp only [h]
    by_cases htx : τ x = (t : WithTop ℕ)
    · have hpx : p (Preorder.frestrictLe t x) := (hp x).mp htx
      simp [htx, hpx]
    · have hpx : ¬ p (Preorder.frestrictLe t x) := fun h' => htx ((hp x).mpr h')
      simp [htx, hpx]
  have hR_t : (∫⁻ x, (if τ x = (t : WithTop ℕ) then ∫⁻ y, g y ∂(trajFrom step (x t)) else 0)
        ∂(trajFrom step s₀)) =
      ∫⁻ x, h (Preorder.frestrictLe t x) * ∫⁻ y, g y ∂(trajFrom step (x t))
        ∂(trajFrom step s₀) := by
    refine lintegral_congr (fun x => ?_)
    dsimp only [h]
    by_cases htx : τ x = (t : WithTop ℕ)
    · have hpx : p (Preorder.frestrictLe t x) := (hp x).mp htx
      simp [htx, hpx]
    · have hpx : ¬ p (Preorder.frestrictLe t x) := fun h' => htx ((hp x).mpr h')
      simp [htx, hpx]
  rw [hL_t, hR_t, lintegral_trajFrom_shift_det step t s₀ hh hg]

end MarkovChain

/-- Conditional-expectation identity one step ahead on `trajFrom`, with the integrand
allowed to depend on the whole finite prefix up to time `r` and on the state at time `r+1`. -/
theorem lintegral_trajFrom_next {S : Type*} [Countable S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S]
    (step : S → PMF S) (s₀ : S) (r : ℕ)
    {F : (Π _ : Finset.Iic r, S) → S → ℝ≥0∞}
    (hF : Measurable fun p : (Π _ : Finset.Iic r, S) × S => F p.1 p.2) :
    ∫⁻ x, F (Preorder.frestrictLe r x) (x (r + 1)) ∂(trajFrom step s₀) =
      ∫⁻ x, (∑' s', step (x r) s' *
        F (Preorder.frestrictLe r x) s') ∂(trajFrom step s₀) := by
  classical
  have hpre : ∀ s' : S, Measurable fun x : ℕ → S =>
      F (Preorder.frestrictLe r x) s' := by
    intro s'
    have h1 : Measurable fun x : ℕ → S =>
        (Preorder.frestrictLe r x, s') :=
      (Preorder.measurable_frestrictLe r).prodMk measurable_const
    exact hF.comp h1
  have hnextEq : ∀ x : ℕ → S,
      F (Preorder.frestrictLe r x) (x (r + 1)) =
        ∑' s', F (Preorder.frestrictLe r x) s' *
          (if x (r + 1) = s' then (1 : ℝ≥0∞) else 0) := by
    intro x
    rw [tsum_eq_single (x (r + 1)) (fun s' hs' => by
      have hne : x (r + 1) ≠ s' := Ne.symm hs'
      simp [hne])]
    simp
  have hRHS : (fun x : ℕ → S => ∑' s', step (x r) s' *
      F (Preorder.frestrictLe r x) s') =
      fun x => ∑' s', F (Preorder.frestrictLe r x) s' * step (x r) s' := by
    funext x
    refine tsum_congr fun s' => mul_comm _ _
  rw [lintegral_congr fun x => hnextEq x]
  simp_rw [hRHS]
  have hmeasTerm : ∀ s' : S, Measurable fun x : ℕ → S =>
      F (Preorder.frestrictLe r x) s' * (if x (r + 1) = s' then (1 : ℝ≥0∞) else 0) := by
    intro s'
    refine (hpre s').mul ?_
    exact (Measurable.of_discrete
      (f := fun y : S => if y = s' then (1 : ℝ≥0∞) else 0)).comp (measurable_pi_apply (r + 1))
  have hmeasTerm2 : ∀ s' : S, Measurable fun x : ℕ → S =>
      F (Preorder.frestrictLe r x) s' * step (x r) s' := by
    intro s'
    refine (hpre s').mul ?_
    exact (Measurable.of_discrete (f := fun y : S => step y s')).comp (measurable_pi_apply r)
  rw [lintegral_tsum (fun s' => (hmeasTerm s').aemeasurable),
    lintegral_tsum (fun s' => (hmeasTerm2 s').aemeasurable)]
  refine tsum_congr fun s' => ?_
  let h : (Π _ : Finset.Iic r, S) → ℝ≥0∞ := fun p => F p s'
  let K : S → S → ℝ≥0∞ := fun _ y => if y = s' then 1 else 0
  have hh : Measurable h := by
    have : h = fun p => F p s' := rfl
    rw [this]
    exact hF.comp (measurable_id.prodMk measurable_const)
  have hK : Measurable fun p : S × S => K p.1 p.2 := by
    exact Measurable.of_discrete
  have hpair := lintegral_trajFrom_pair step r s₀ hh hK
  -- rewrite both sides of hpair to our terms
  have hleft : ∫⁻ x, h (Preorder.frestrictLe r x) * K (x r) (x (r + 1))
        ∂(trajFrom step s₀) =
      ∫⁻ x, F (Preorder.frestrictLe r x) s' *
        (if x (r + 1) = s' then (1 : ℝ≥0∞) else 0) ∂(trajFrom step s₀) := by
    refine lintegral_congr fun x => ?_
    simp [h, K]
  have hinner : ∀ x : ℕ → S,
      (∑' y : S, step (x r) y * K (x r) y) = step (x r) s' := by
    intro x
    rw [tsum_eq_single s' (fun y hy => by simp [K, hy])]
    simp [K]
  have hright : ∫⁻ x, h (Preorder.frestrictLe r x) *
        (∑' y : S, step (x r) y * K (x r) y) ∂(trajFrom step s₀) =
      ∫⁻ x, F (Preorder.frestrictLe r x) s' * step (x r) s'
        ∂(trajFrom step s₀) := by
    refine lintegral_congr fun x => ?_
    simp [h, hinner x]
  rw [hleft, hright] at hpair
  exact hpair

/-- Measurability of a finite-coordinate cylinder in a discrete trajectory space. -/
lemma trajectoryCylinder_measurable {S : Type*} [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (m : ℕ) (s : ℕ → S) :
    MeasurableSet {x : ℕ → S | ∀ k ∈ Finset.Icc 1 m, x k = s k} := by
  have hEq : {x : ℕ → S | ∀ k ∈ Finset.Icc 1 m, x k = s k} =
      ⋂ k ∈ Finset.Icc 1 m, {x : ℕ → S | x k = s k} := by
    ext x
    simp
  rw [hEq]
  exact Finset.measurableSet_biInter _ fun k _ =>
    (measurable_pi_apply (X := fun _ : ℕ => S) k) (measurableSet_singleton (s k))

/-- Every finite-coordinate cylinder with positive one-step transition
probabilities has positive `trajFrom` measure. -/
lemma trajFrom_cylinder_pos {S : Type*} [Countable S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (step : S → PMF S) :
    ∀ (m : ℕ) (s : ℕ → S),
      (∀ k < m, 0 < step (s k) (s (k + 1))) →
      0 < (trajFrom step (s 0)) {x : ℕ → S | ∀ k ∈ Finset.Icc 1 m, x k = s k} := by
  intro m
  induction m with
  | zero =>
    intro s _
    have hset : {x : ℕ → S | ∀ k ∈ Finset.Icc 1 0, x k = s k} = Set.univ := by
      ext x
      simp
    rw [hset, measure_univ]
    norm_num
  | succ m ih =>
    intro s hstep
    let C : Set (ℕ → S) := {x | ∀ k ∈ Finset.Icc 1 (m + 1), x k = s k}
    have hCm : MeasurableSet C := trajectoryCylinder_measurable (m + 1) s
    have hμC : (trajFrom step (s 0)) C =
        ∫⁻ x, C.indicator (fun _ => (1 : ℝ≥0∞)) x ∂(trajFrom step (s 0)) :=
      (lintegral_indicator_one hCm).symm
    rw [hμC, lintegral_trajFrom step (s 0) (measurable_const.indicator hCm)]
    let t : ℕ → S := fun k => s (k + 1)
    have hstep_t : ∀ k < m, 0 < step (t k) (t (k + 1)) := by
      intro k hk
      exact hstep (k + 1) (by omega)
    have hinner_pos : 0 <
        ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (mcCons (s 0) y) ∂(trajFrom step (s 1)) := by
      let Cm : Set (ℕ → S) := {y | ∀ k ∈ Finset.Icc 1 m, y k = t k}
      have hCmm : MeasurableSet Cm := trajectoryCylinder_measurable m t
      have hcongr : ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (mcCons (s 0) y)
            ∂(trajFrom step (s 1)) =
          ∫⁻ y, Cm.indicator (fun _ => (1 : ℝ≥0∞)) y ∂(trajFrom step (s 1)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [trajFrom_ae_zero step (s 1)] with y hy0
        have hmem_iff : mcCons (s 0) y ∈ C ↔ y ∈ Cm := by
          constructor
          · intro hC k hk
            rw [Finset.mem_Icc] at hk
            have hk1 : k + 1 ∈ Finset.Icc 1 (m + 1) :=
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hval := hC (k + 1) hk1
            change y k = s (k + 1)
            simpa [mcCons] using hval
          · intro hCm k hk
            rw [Finset.mem_Icc] at hk
            rcases k with _ | k'
            · omega
            · rcases k' with _ | k''
              · have hy : y 0 = s 1 := hy0
                simpa [mcCons] using hy
              · have hk'' : k'' + 1 ∈ Finset.Icc 1 m := by
                  rw [Finset.mem_Icc]
                  omega
                have hval := hCm (k'' + 1) hk''
                change y (k'' + 1) = s (k'' + 2) at hval
                simpa [mcCons] using hval
        by_cases h : y ∈ Cm
        · have hc : mcCons (s 0) y ∈ C := hmem_iff.mpr h
          rw [Set.indicator_of_mem hc, Set.indicator_of_mem h]
        · have hc : mcCons (s 0) y ∉ C := fun hc => h (hmem_iff.mp hc)
          rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem h]
      rw [hcongr]
      change 0 < ∫⁻ y, Cm.indicator (1 : (ℕ → S) → ℝ≥0∞) y ∂(trajFrom step (s 1))
      rw [lintegral_indicator_one hCmm]
      simpa [Cm] using ih t hstep_t
    have hterm_pos : 0 < step (s 0) (s 1) *
        ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (mcCons (s 0) y)
          ∂(trajFrom step (s 1)) :=
      ENNReal.mul_pos (hstep 0 (Nat.succ_pos m)).ne' hinner_pos.ne'
    have hle : step (s 0) (s 1) *
          ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (mcCons (s 0) y)
            ∂(trajFrom step (s 1)) ≤
        ∑' s₁ : S, step (s 0) s₁ *
          ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (mcCons (s 0) y)
            ∂(trajFrom step s₁) :=
      le_tsum (fun s₁ => step (s 0) s₁ *
        ∫⁻ y, C.indicator (fun _ => (1 : ℝ≥0∞)) (mcCons (s 0) y)
          ∂(trajFrom step s₁)) (s 1)
    exact lt_of_lt_of_le hterm_pos hle

end EJP.Lib.Probability
