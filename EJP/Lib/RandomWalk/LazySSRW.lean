module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public section

namespace EJP.Lib.RandomWalk

/-!
# Killed lazy simple symmetric random walk (generic library layer)

Reusable finite-dimensional facts about the walk on $\{1,\dots,N-1\}$ with absorbing
boundaries $0$ and $N$. The laziness parameter $\alpha \in [0,1]$ is the probability of
staying put; $(1-\alpha)/2$ is the probability of moving to each neighbour.

This layer mentions nothing about the offended voter model and defines no paper-specific
constants. No Brownian motion or Donsker invariance principle is used: the discrete sine
modes below are the elementary substitute.
-/

/-- Indicator of the interior $\{1,\dots,N-1\}$: the survival state at time zero. -/
@[expose] def interiorIndicator (N x : ℕ) : ℝ :=
  if 0 < x ∧ x < N then 1 else 0

/-- One step of the walk killed at $0$ and $N$. Outside the interior the value is $0$,
which implements absorption. -/
@[expose] noncomputable def step (N : ℕ) (α : ℝ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  if 0 < x ∧ x < N then
    α * f x + ((1 - α) / 2) * (f (x - 1) + f (x + 1))
  else 0

/-- Probability that the walk started at $x$ is still in the interior after $n$ steps. -/
@[expose] noncomputable def survProb (N : ℕ) (α : ℝ) (n : ℕ) (x : ℕ) : ℝ :=
  (step N α)^[n] (interiorIndicator N) x

/-- Dirichlet sine mode $\sin(k\pi x/N)$ on the interior, zero at the boundaries. -/
@[expose] noncomputable def sinMode (N k x : ℕ) : ℝ :=
  if 0 < x ∧ x < N then Real.sin ((k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)) else 0

/-- Eigenvalue of `step` on `sinMode N k`: $\alpha + (1-\alpha)\cos(k\pi/N)$. -/
@[expose] noncomputable def eigval (N k : ℕ) (α : ℝ) : ℝ :=
  α + (1 - α) * Real.cos ((k : ℝ) * Real.pi / (N : ℝ))

theorem interiorIndicator_nonneg (N x : ℕ) : 0 ≤ interiorIndicator N x := by
  unfold interiorIndicator
  split <;> norm_num

theorem interiorIndicator_le_one (N x : ℕ) : interiorIndicator N x ≤ 1 := by
  unfold interiorIndicator
  split <;> norm_num

theorem step_nonneg {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℕ) : 0 ≤ step N α f x := by
  unfold step
  by_cases h : 0 < x ∧ x < N
  · simp [h]
    have hstay : 0 ≤ α * f x := mul_nonneg h0 (hf x)
    have hmove : 0 ≤ ((1 - α) / 2) * (f (x - 1) + f (x + 1)) := by
      have hβ : 0 ≤ (1 - α) / 2 := by nlinarith
      exact mul_nonneg hβ (add_nonneg (hf (x - 1)) (hf (x + 1)))
    linarith
  · simp [h]

theorem step_mono {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {f g : ℕ → ℝ} (hfg : ∀ x, f x ≤ g x) (x : ℕ) : step N α f x ≤ step N α g x := by
  unfold step
  by_cases h : 0 < x ∧ x < N
  · simp [h]
    have hβ : 0 ≤ (1 - α) / 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (hfg x) h0,
      mul_le_mul_of_nonneg_left (add_le_add (hfg (x - 1)) (hfg (x + 1))) hβ]
  · simp [h]

theorem step_le_one {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {f : ℕ → ℝ} (hf : ∀ x, f x ≤ 1) (x : ℕ) : step N α f x ≤ 1 := by
  unfold step
  by_cases h : 0 < x ∧ x < N
  · simp [h]
    have hβ : 0 ≤ (1 - α) / 2 := by nlinarith
    have hsum : f (x - 1) + f (x + 1) ≤ 2 := by nlinarith [hf (x - 1), hf (x + 1)]
    nlinarith [mul_le_mul_of_nonneg_left (hf x) h0, mul_le_mul_of_nonneg_left hsum hβ]
  · simp [h]

theorem survProb_nonneg {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (n x : ℕ) :
    0 ≤ survProb N α n x := by
  unfold survProb
  induction n generalizing x with
  | zero => exact interiorIndicator_nonneg N x
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_nonneg h0 h1 ih x

theorem survProb_le_one {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (n x : ℕ) :
    survProb N α n x ≤ 1 := by
  unfold survProb
  induction n generalizing x with
  | zero => exact interiorIndicator_le_one N x
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_le_one h0 h1 ih x

private theorem step_iterate_succ_le {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∀ n x : ℕ, step N α ((step N α)^[n] (interiorIndicator N)) x ≤
      (step N α)^[n] (interiorIndicator N) x
  | 0, x => by
      unfold interiorIndicator
      by_cases hx : 0 < x ∧ x < N
      · simp [hx]
        exact step_le_one h0 h1 (interiorIndicator_le_one N) x
      · simp [step, hx]
  | n + 1, x => by
      rw [Function.iterate_succ_apply']
      exact step_mono h0 h1 (step_iterate_succ_le h0 h1 n) x

theorem survProb_antitone {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (x : ℕ) :
    Antitone (fun n => survProb N α n x) := by
  refine antitone_nat_of_succ_le ?_
  intro n
  unfold survProb
  rw [Function.iterate_succ_apply']
  exact step_iterate_succ_le h0 h1 n x

private lemma sinMode_pred {N k x : ℕ} (hx0 : 0 < x) (hxN : x < N) :
    sinMode N k (x - 1) = Real.sin ((k : ℝ) * Real.pi * ((x : ℝ) - 1) / (N : ℝ)) := by
  unfold sinMode
  by_cases h : 0 < x - 1
  · have hlt : x - 1 < N := by omega
    simp [h, hlt, Nat.cast_sub (by omega : 1 ≤ x)]
  · have hx1 : x = 1 := by omega
    subst x
    simp

private lemma sinMode_succ {N k x : ℕ} (hx0 : 0 < x) (hxN : x < N) :
    sinMode N k (x + 1) = Real.sin ((k : ℝ) * Real.pi * ((x : ℝ) + 1) / (N : ℝ)) := by
  unfold sinMode
  by_cases h : x + 1 < N
  · simp [h, show 0 < x + 1 by omega]
  · have hxN' : x + 1 = N := by omega
    have hN0 : N ≠ 0 := by omega
    subst N
    have hdiv : (k : ℝ) * Real.pi * ((x : ℝ) + 1) / ((x + 1 : ℕ) : ℝ) =
        (k : ℝ) * Real.pi := by
      push_cast
      field_simp
    rw [hdiv, Real.sin_nat_mul_pi]
    simp

private lemma sin_add_pred_succ {N k x : ℕ} (hx0 : 0 < x) (hxN : x < N) :
    Real.sin ((k : ℝ) * Real.pi * ((x : ℝ) - 1) / (N : ℝ)) +
      Real.sin ((k : ℝ) * Real.pi * ((x : ℝ) + 1) / (N : ℝ)) =
    2 * Real.cos ((k : ℝ) * Real.pi / (N : ℝ)) *
      Real.sin ((k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    exact_mod_cast (ne_of_gt this)
  have hpred : (k : ℝ) * Real.pi * ((x : ℝ) - 1) / (N : ℝ) =
      (k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ) - (k : ℝ) * Real.pi / (N : ℝ) := by
    field_simp
  have hsucc : (k : ℝ) * Real.pi * ((x : ℝ) + 1) / (N : ℝ) =
      (k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ) + (k : ℝ) * Real.pi / (N : ℝ) := by
    field_simp
  rw [hpred, hsucc, Real.sin_sub, Real.sin_add]
  ring

theorem step_sinMode (N k : ℕ) (α : ℝ) (x : ℕ) :
    step N α (sinMode N k) x = eigval N k α * sinMode N k x := by
  by_cases hx : 0 < x ∧ x < N
  · unfold step eigval
    rw [sinMode_pred hx.1 hx.2, sinMode_succ hx.1 hx.2]
    simp [hx, sinMode]
    rw [sin_add_pred_succ hx.1 hx.2]
    ring
  · simp [step, sinMode, hx]

theorem step_smul_apply (N : ℕ) (α c : ℝ) (f : ℕ → ℝ) (x : ℕ) :
    step N α (fun y => c * f y) x = c * step N α f x := by
  unfold step
  by_cases h : 0 < x ∧ x < N
  · simp [h]
    ring
  · simp [h]

theorem step_iterate_sinMode (N k n : ℕ) (α : ℝ) (x : ℕ) :
    (step N α)^[n] (sinMode N k) x = (eigval N k α) ^ n * sinMode N k x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hfun : (step N α)^[n] (sinMode N k) =
          fun y => (eigval N k α) ^ n * sinMode N k y := by
        funext y
        exact ih y
      rw [hfun, step_smul_apply, step_sinMode]
      ring

/-- Increasing the interval cannot decrease one step of a nonnegative function. -/
theorem step_le_step_succ_N {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℕ) :
    step N α f x ≤ step (N + 1) α f x := by
  unfold step
  split_ifs with h₁ h₂
  · rfl
  · exfalso
    omega
  · have hxN : x = N := by omega
    subst x
    have hβ : 0 ≤ (1 - α) / 2 := by nlinarith
    have hstay : 0 ≤ α * f N := mul_nonneg h0 (hf N)
    have hmove : 0 ≤ ((1 - α) / 2) * (f (N - 1) + f (N + 1)) :=
      mul_nonneg hβ (add_nonneg (hf (N - 1)) (hf (N + 1)))
    linarith
  · rfl

/-- The chain mass stays zero outside the interior. -/
private theorem iterate_interior_eq_zero_of_ge {N n y : ℕ} {α : ℝ} (hy : N ≤ y) :
    (step N α)^[n] (interiorIndicator N) y = 0 := by
  induction n with
  | zero =>
      have hnot : ¬ y < N := by omega
      simp [interiorIndicator, hnot]
  | succ n ih =>
      have hnot : ¬ y < N := by omega
      rw [Function.iterate_succ_apply']
      simp [step, hnot]

/-- The survival probability is monotone in the interval size. -/
theorem survProb_mono_N {N n x : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hx : x ≤ N) :
    survProb N α n x ≤ survProb (N + 1) α n x := by
  induction n generalizing x with
  | zero =>
      simp only [survProb, Function.iterate_zero_apply]
      unfold interiorIndicator
      split_ifs with h₁ h₂
      · rfl
      · exfalso
        omega
      · simp
      · rfl
  | succ n ih =>
      rw [survProb, Function.iterate_succ_apply', survProb, Function.iterate_succ_apply']
      let fN := (step N α)^[n] (interiorIndicator N)
      let fN' := (step (N + 1) α)^[n] (interiorIndicator (N + 1))
      calc
        step N α fN x ≤ step N α fN' x := by
          apply step_mono h0 h1
          intro y
          by_cases hybig : y ≤ N + 1
          · by_cases hy : y ≤ N
            · exact ih hy
            · have hyN : y = N + 1 := by omega
              subst y
              have hzero : fN (N + 1) = 0 := by
                dsimp [fN]
                exact iterate_interior_eq_zero_of_ge (α := α) (by omega)
              rw [hzero]
              dsimp [fN']
              exact survProb_nonneg h0 h1 n (N + 1)
          · have hzeroN : fN y = 0 := by
              dsimp [fN]
              exact iterate_interior_eq_zero_of_ge (α := α) (by omega)
            have hzeroN' : fN' y = 0 := by
              dsimp [fN']
              exact iterate_interior_eq_zero_of_ge (α := α) (by omega)
            rw [hzeroN, hzeroN']
        _ ≤ step (N + 1) α fN' x := by
          apply step_le_step_succ_N h0 h1
          intro y
          exact survProb_nonneg h0 h1 n y

/-- Reflection of a function about the midpoint of $\{1,\dots,N-1\}$. -/
private theorem step_reflect {N : ℕ} {α : ℝ} (f : ℕ → ℝ) (x : ℕ) :
    step N α (fun y => f (N - y)) x = step N α f (N - x) := by
  unfold step
  split_ifs with h₁ h₂
  · have hNx : 0 < N - x ∧ N - x < N := by omega
    simp
    have h1 : N - (x - 1) = N - x + 1 := by omega
    have h2 : N - (x + 1) = N - x - 1 := by omega
    rw [h1, h2]
    left
    ring_nf
  · exfalso
    omega
  · exfalso
    omega
  · rfl

/-- The walk is symmetric under reflection of the interior. -/
theorem survProb_reflect {N n x : ℕ} {α : ℝ} (hx : x < N) :
    survProb N α n x = survProb N α n (N - x) := by
  induction n generalizing x with
  | zero =>
      simp only [survProb, Function.iterate_zero_apply]
      unfold interiorIndicator
      split_ifs with h₁ h₂
      · rfl
      · exfalso
        omega
      · exfalso
        omega
      · rfl
  | succ n ih =>
      rw [survProb, Function.iterate_succ_apply', survProb, Function.iterate_succ_apply']
      have hfun : (step N α)^[n] (interiorIndicator N) =
          fun y => ((step N α)^[n] (interiorIndicator N)) (N - y) := by
        funext y
        by_cases hy : y < N
        · exact ih hy
        · have hy0 : N - y = 0 := by omega
          rw [hy0]
          have hzero : ((step N α)^[n] (interiorIndicator N)) 0 = 0 := by
            induction n with
            | zero => simp [interiorIndicator]
            | succ n ih0 =>
                rw [Function.iterate_succ_apply']
                simp [step]
          rw [hzero]
          have hyzero : ((step N α)^[n] (interiorIndicator N)) y = 0 := by
            induction n with
            | zero => simp [interiorIndicator, hy]
            | succ n ih0 =>
                rw [Function.iterate_succ_apply']
                simp [step, hy]
          rw [hyzero]
      rw [hfun]
      trans step N α ((step N α)^[n] (interiorIndicator N)) (N - x)
      · exact step_reflect ((step N α)^[n] (interiorIndicator N)) x
      · rw [← hfun]

end EJP.Lib.RandomWalk
