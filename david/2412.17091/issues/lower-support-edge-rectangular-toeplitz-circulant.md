> **Suggested title:** Formalize the lower support edge question for rectangular Toeplitz and circulant random matrices

### What is the question

Let $\{x_i\}_{i\in\mathbb{Z}}$ be i.i.d. standard normal random variables. For $p,n\ge 1$, let $X\in\mathbb{R}^{p\times n}$ be either the rectangular Toeplitz matrix $X_{i,j}=x_{j-i}$ or the rectangular circulant matrix $X_{i,j}=x_{(j-i)\bmod n}$, $1\le i\le p$, $1\le j\le n$, and let $S=\frac{1}{n}XX^\top$. Let $p,n\to\infty$ with $p/n\to c\in(0,1)$.

Bose, Gangopadhyay, and Sen asked, based on Monte Carlo evidence in the Toeplitz case $c=1/3$, whether the infimum of the support of the limiting spectral distribution of $S$ is positive, and if so, what its precise value is. Onatski and Kargin prove that the smallest eigenvalue $\lambda_{\min}(S)$ converges to zero in probability for every fixed $c\in(0,1]$ in both models, but note that $o(p)$ eigenvalues could still lie below a positive lower edge of the limiting spectral support; they leave proving or rejecting separation of that support from zero for future study.

As of November 29, 2026, Co-Scientist found no published or preprint resolution in the accessible literature (qualified assessment; MathSciNet, Google Scholar, and Semantic Scholar direct access were blocked/rate-limited).

**Sources.**

- A. Onatski and V. Kargin, *The smallest singular value of large random rectangular Toeplitz and circulant matrices*, [arXiv:2412.17091](https://arxiv.org/abs/2412.17091), §1, p. 3. Published in *Electron. J. Probab.* **31** (2026), paper 2, 1–30, [doi:10.1214/25-EJP1462](https://doi.org/10.1214/25-EJP1462).
- Original question: A. Bose, S. Gangopadhyay, and A. Sen, *Limiting spectral distribution of $XX'$ matrices*, *Ann. Inst. H. Poincaré Probab. Statist.* **46** (2010), no. 3, 677–707, [doi:10.1214/09-AIHP329](https://doi.org/10.1214/09-AIHP329).

### Formalization requirements

Work over `EuclideanSpace ℝ (Fin p)` / `Matrix (Fin p) (Fin n) ℝ` with Gaussian entries from `ProbabilityTheory`. The statement concerns a limit along sequences $p(n),n$ with $p(n)/n\to c$; the Lean statement should quantify over such sequences and over the limiting probability measure on $\mathbb{R}$ when it exists.

The problem file should define:

- `rectToeplitzMatrix` and `rectCirculantMatrix`: the $p\times n$ matrices from a bi-infinite sequence $x:\mathbb{Z}\to\mathbb{R}$.
- `sampleCovarianceMatrix`: `S = (1/n) • X * Xᵀ`.
- `empiricalSpectralMeasure`: the normalized counting measure of eigenvalues of a symmetric real matrix.
- `HasLimitingSpectralDistribution`: weak convergence in probability (or almost surely, as appropriate) of the empirical spectral measure along the sequence.

The main open statement should be:

```lean
@[category research open, question, AMS 15 60]
theorem onatski_kargin_lower_support_edge_toeplitz (c : ℝ) (hc : c ∈ Set.Ioo 0 1) :
    ∀ (p : ℕ → ℕ),
      Filter.Tendsto (fun n => (p n : ℝ) / n) Filter.atTop (nhds c) →
        ∃ μ : MeasureTheory.ProbabilityMeasure ℝ,
          HasLimitingSpectralDistribution (rectToeplitzModel p) μ ∧
          0 < sInf (MeasureTheory.Measure.support μ.toMeasure) := by
  sorry
```

The precise-value part of the source question is not captured by this yes/no statement and should be recorded as a follow-up `@[question value]` once the support-infimum object is formalized. A separate theorem should cover the rectangular circulant model. The source leaves both proving and rejecting separation from zero open; a negative answer should negate the proposition.

### Prerequisites needed

- [`Matrix`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Matrix/Basic.html#Matrix), [`Matrix.transpose`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Matrix/Basic.html#Matrix.transpose), and [`Matrix.mul`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Matrix/Mul.html#Matrix.mul) for the matrix model.
- [`ProbabilityTheory.IsProbabilityMeasure`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/ProbabilityMassFunction/Basic.html#ProbabilityTheory.IsProbabilityMeasure) / [`MeasureTheory.ProbabilityMeasure`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/ProbabilityMeasure.html#MeasureTheory.ProbabilityMeasure) for limiting laws.
- [`MeasureTheory.Measure.support`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/Support.html) or the appropriate closed-support notion for the lower edge.
- [`Filter.Tendsto`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/Filter/Basic.html#Filter.Tendsto) for the $p/n\to c$ limit.

Mathlib does not currently provide random Toeplitz/circulant matrix constructors, empirical spectral measures for random matrices, or weak convergence in probability of random measures. These definitions are problem-specific and should be introduced locally, with care to keep them total.

### Scope and checks

- Proposed file: `FormalConjectures/Arxiv/2412.17091/LowerSupportEdge.lean`; no existing Onatski–Kargin/Toeplitz-singular-value file in the repository.
- Boundary cases: $c\in(0,1)$, $c=1$ is excluded from this question but appears in the source theorem; distinguish Toeplitz and circulant models; the smallest-eigenvalue convergence to zero does not imply the support touches zero.

### [AMS categories](https://github.com/google-deepmind/formal-conjectures/labels?q=ams-)

- ams-15 Linear and multilinear algebra; matrix theory
- ams-60 Probability theory and stochastic processes

### Choose either option

- [ ] I plan on adding this conjecture to the repository
- [x] This issue is up for grabs: I would like to see this conjecture added by somebody else

---

_Written by OpenCode._