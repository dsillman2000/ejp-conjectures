> **Suggested title:** Formalize invariant-measure uniqueness for the forced 2D stochastic Navier–Stokes equations on $\mathbb{R}^2$

### What is the conjecture

Let $\mathcal{V}=\{v\in C_0^\infty(\mathbb{R}^2;\mathbb{R}^2):\nabla\cdot v=0\}$, and let $H$ and $V$ be its completions in $L^2(\mathbb{R}^2;\mathbb{R}^2)$ and $H^1(\mathbb{R}^2;\mathbb{R}^2)$. Consider the autonomous 2D stochastic Navier–Stokes equation on the whole plane

$$
dv = -[\nu A v + B(v) - Pf]\,dt + \sigma v\,dW,\qquad \nu>0,\ \sigma>0,
$$

where $W$ is a one-dimensional two-sided Wiener process, $P$ is the Helmholtz–Hodge projection, and $f$ is time-independent deterministic forcing. The solution flow induces a Feller Markov semigroup $T_t g(x)=\mathbb{E}[g(\Phi(t,\cdot,x))]$ on $H$. A Borel probability measure $\mu$ on $H$ is invariant if $T_t^*\mu=\mu$ for every $t\ge 0$.

**Conjecture.** For every $f\in H\setminus\{0\}$ (equivalently, nonzero effective forcing $Pf\neq 0$), the semigroup $\{T_t\}_{t\ge0}$ has exactly one invariant Borel probability measure on $H$.

The case $f=0$ is settled: the unique invariant measure is the Dirac mass $\delta_0$. The forced case is open as of the literature cutoff, 4 December 2026. The review found no proof, counterexample, or even a verified large-viscosity / small-forcing uniqueness theorem for this exact equation; database coverage was restricted, so the status is a qualified open verdict.

**Sources.**

- Primary: K. Kinra and M. T. Mohan, *Bi-spatial random attractors, a stochastic Liouville type theorem and ergodicity for stochastic Navier-Stokes equations on the whole space*, *Electron. J. Probab.* **31** (2026), article 3, 1–35, [doi:10.1214/25-EJP1463](https://doi.org/10.1214/25-EJP1463); preprint [arXiv:2209.08915](https://arxiv.org/abs/2209.08915). Open problem: §1.2, p. 6. Existence: Theorem 5.4 and Remark 5.5, p. 29. Zero-forcing uniqueness: Theorem 5.7, p. 31; Remark 5.9, p. 32.
- Status check: Academia Co-Scientist review, 4 December 2026, chat `eb72fdab-46be-4c12-93f5-4b59d9ee86e0` (verdict `open`, qualified by restricted MathSciNet/Google Scholar/Semantic Scholar access).
- Nearby but not applicable: B. Ferrario and M. Zanella, *Discrete Contin. Dyn. Syst.* **44** (2024), 228–262, [arXiv:2307.03483](https://arxiv.org/abs/2307.03483) (bounded domain, nondegenerate determining modes); V. Nersesyan and M. Zhao, [arXiv:2410.15727](https://arxiv.org/abs/2410.15727) (additive noise plus damping).

**Notation note.** The paper states the forcing space as $L^2(\mathbb{R}^2)$, but equation (2.5) depends on $f$ only through $Pf\in H$. A nonzero gradient field has $Pf=0$ and reduces to the solved unforced case. The formalization therefore takes $f\in H\setminus\{0\}$, excluding that degenerate subclass.

### Formalization requirements

Model $\mathbb{R}^2$ with [`EuclideanSpace ℝ (Fin 2)`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/InnerProductSpace/PiL2.html#EuclideanSpace) and $L^2$ functions with [`MeasureTheory.Lp`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Function/LpSpace/Basic.html#MeasureTheory.Lp) and [`MemLp`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Function/LpSeminorm/Defs.html#MemLp). Keep the divergence-free constraint as an unbundled predicate with explicit integrability side conditions; prefer `ℝ≥0∞`-valued [`lintegral`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.html#MeasureTheory.lintegral) when only nonnegative quantities are needed.

The problem file should define:

- `IsDivergenceFree v`: weak divergence zero against compactly supported test fields.
- `SNSEMarkovData ν σ f`: a total structure packaging the solution cocycle $\Phi$, the transition kernels `T : ℝ≥0 → Kernel H H`, the Markov/Feller property, and the condition that $\Phi$ solves the abstract equation with forcing $f$.
- `IsInvariantMeasure (T : ℝ≥0 → Kernel H H) (μ : ProbabilityMeasure H) := ∀ t, Kernel.Invariant (T t) μ`.

The main open statement should be:

```lean
@[category research open, AMS 35 60]
theorem snse_unique_invariant_measure (ν σ : ℝ) (hν : 0 < ν) (hσ : 0 < σ)
    (f : H) (hf : f ≠ 0) (D : SNSEMarkovData ν σ f)
    (μ₁ μ₂ : ProbabilityMeasure H)
    (hμ₁ : IsInvariantMeasure D.T μ₁) (hμ₂ : IsInvariantMeasure D.T μ₂) :
    μ₁ = μ₂ := by
  sorry
```

This isolates the unresolved uniqueness claim; existence is already known and belongs in solved companions. Tag those `@[category research solved, AMS 35 60]`:

- Theorem 5.4 / Remark 5.5: for every $f\in L^2(\mathbb{R}^2)$ there exists an invariant measure in $H$, and similarly in $V$.
- Theorem 5.7 / Remark 5.9: for $f=0$, the unique invariant measure is $\delta_0$, and it is ergodic and strongly mixing.

Supporting lemmas tagged `API` or `test`: invariance under semigroup composition; $\delta_0$ is invariant for $f=0$; a gradient field with $Pf=0$ reduces to the solved case. Scope limit: this issue targets deterministic invariant probabilities of the Markov semigroup, not invariant sample-measure families (Theorem 4.10) or uniqueness of random attractors. Strong/exponential mixing is derived separately in the source and is not part of the open statement.

### Prerequisites needed

Mathlib supplies [`ProbabilityTheory.Kernel`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Kernel/Defs.html#ProbabilityTheory.Kernel), [`Kernel.Invariant`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Kernel/Invariance.html#ProbabilityTheory.Kernel.Invariant), [`MeasureTheory.ProbabilityMeasure`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/ProbabilityMeasure.html#MeasureTheory.ProbabilityMeasure), [`Filter.Tendsto`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/Filter/Defs.html#Filter.Tendsto), and the $L^p$ API above. Mathlib has no divergence-free $L^2$ subspace on $\mathbb{R}^2$, no SNSE solution cocycle, and no Feller semigroup for this equation; these definitions are problem-specific and belong in the problem file, not in `FormalConjecturesForMathlib`.

### Scope and checks

- Proposed file: `FormalConjectures/Arxiv/2209.08915/SNSEInvariantMeasure.lean`. A repository-wide search found no existing Kinra–Mohan file and no invariant-measure uniqueness theorem for SNSE (the Millennium Navier–Stokes file concerns 3D existence/smoothness).
- Boundary cases: $f=0$ (solved, $\delta_0$); $f\neq 0$ with $Pf=0$ (gradient forcing, reduces to the solved case); attraction in $H$ versus $V$; $\nu>0$ and $\sigma>0$ arbitrary; measure uniqueness is distinct from pathwise solution uniqueness.

### AMS categories

- ams-35 Partial differential equations
- ams-60 Probability theory and stochastic processes

### Choose either option

- [ ] I plan on adding this conjecture to the repository
- [x] This issue is up for grabs: I would like to see this conjecture added by somebody else

### Open questions for the reviewer

Should the hypothesis be $f\in H\setminus\{0\}$, or $f\in L^2$ with $Pf\neq 0$? Should strong mixing be a separate solved companion (it is not implied by uniqueness alone), and should invariant sample measures get their own issue?

---

_Written by OpenCode._