> **Suggested title:** Formalize the open local $L^2$ characterization for nearly unstable Hawkes resolvents

### What is the question

Let $\varphi^n : [0,\infty) \to [0,\infty)$ satisfy $\|\varphi^n\|_{L^1} < 1$ for $n \ge 1$, and let $\psi^n = \sum_{k \ge 1} (\varphi^n)^{*k}$ be the resolvent of the second kind. Let $\beta_n > 0$ with $\beta_n \to 0$, and assume that $\beta_n\psi^n(t)\,dt$ converges vaguely to a $\sigma$-finite measure $F$. For which arrays $\{\varphi^n\}$ does

$$
\sup_{n \ge 1} \beta_n \|\psi^n\|_{L^2([0,T])} < \infty \qquad \text{for every } T \ge 0 ?
$$

The source says that "a necessary and sufficient condition on $\{\varphi^n\}$ for this bound is still unknown" (§2.2, p. 8). The status is open as of the literature cutoff, 28 November 2026. No general characterization was found in the reviewed literature.

The source also equates this bound with $\sup_n \|\mathcal F F^n\|_{L^2(\mathbb R)} < \infty$ by the Fourier isometry (p. 8). That global bound implies the local one but is not equivalent to it (see the test below). A tilted Fourier condition is sufficient (see the companions). This issue uses the local bound only.

**Sources.**

- Grégoire Szymanski and Wei Xu, *Mean-field limits for nearly unstable Hawkes processes*, *Electronic Journal of Probability* **31** (2026), article no. 107, 1–31, [doi:10.1214/26-EJP1551](https://doi.org/10.1214/26-EJP1551). Condition 2.1 (p. 6); equation (2.4) (p. 7); the unknown and the Young bound after Lemma 2.6 (§2.2, p. 8).
- Preprint: [arXiv:2501.11648](https://arxiv.org/abs/2501.11648) (v1 only). Locators refer to the published version.
- Jaisson–Rosenbaum scaling (p. 9): T. Jaisson and M. Rosenbaum, *Limit theorems for nearly unstable Hawkes processes*, *Annals of Applied Probability* **25**(2) (2015), 600–631; and *Rough fractional diffusions as scaling limits of nearly unstable heavy tailed Hawkes processes*, *Annals of Applied Probability* **26**(5) (2016), 2860–2882.
- Status check: Wei Xu, *Diffusion approximations for self-excited systems with applications to general branching processes*, *Annals of Applied Probability* **34**(3) (2024), 2733–2798, [arXiv:2101.01288v2](https://arxiv.org/abs/2101.01288v2). It uses uniform resolvent bounds as hypotheses (H2, p. 12; (32), p. 36) and gives no characterization.
- Status check and atom formula: R. L. Schilling, R. Song, and Z. Vondraček, *Bernstein Functions: Theory and Applications*, De Gruyter (2012), Chapters 5 and 11 (Remark 11.6, p. 162). They do not characterize these arrays.

### Formalization requirements

The ambient space is $\mathbb{R}$ ($d = 1$). Kernels are `ℝ≥0∞`-valued, and only values on $[0,\infty)$ matter. Integrals are [`lintegral`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.html#MeasureTheory.lintegral) over `Set.Icc 0 T`, which avoids Bochner integrability side conditions. Sequences are indexed by `ℕ+`.

The problem file should define:

- `volterraConv g h t`: $\int_0^t g(t-s)h(s)\,ds$, as a `lintegral` over `Set.Icc 0 t`.
- `resolvent φ t`: $\sum_{k \ge 1}\varphi^{*k}(t)$, as an `ENNReal` [`tsum`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Algebra/InfiniteSum/Defs.html#tsum). It is total, with no junk values.
- `IsAdmissible β φ`: $\int_0^\infty \varphi^n < 1$ for all $n$, and some $\sigma$-finite $F$ satisfies $\int g\,\beta_n\psi^n\,dt \to \int g\,dF$ for every continuous, compactly supported $g \ge 0$.
- `LocalL2Bound β φ`: for every $T \ge 0$, $\sup_n \int_0^T (\beta_n\psi^n)^2\,dt < \infty$.

Mathlib has no vague convergence and no one-sided Volterra convolution. [`MeasureTheory.convolution`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convolution.html#MeasureTheory.convolution) integrates over the whole group. The unknown `nearly_unstable_hawkes_L2.answer` has type `Set (ℕ+ → ℝ → ℝ≥0∞)` for each `β`, and is declared with `sorry` before the theorem. The main open statement should be:

```lean
/-- For which admissible kernel arrays does the uniform local $L^2$ bound hold? -/
@[category research open, question value, AMS 44 45 60]
theorem nearly_unstable_hawkes_L2 (β : ℕ+ → ℝ) (hβ : ∀ n, 0 < β n)
    (hβ0 : Tendsto β atTop (𝓝 0)) :
    {φ | IsAdmissible β φ ∧ LocalL2Bound β φ} = nearly_unstable_hawkes_L2.answer β := by
  sorry
```

No equality case: the question is one set equality. The statement does not formalize "useful" or "structural", so the trivial answer `{φ | IsAdmissible β φ ∧ LocalL2Bound β φ}` satisfies it. The repository accepts this limit for value questions.

Solved companions (`research solved`, `AMS 44 45 60`):

- Necessity: $\sup_n \beta_n\|\varphi^n\|_{L^2([0,T])} < \infty$ for every $T \ge 0$.
- Young sufficiency (source, p. 8): if $\sup_n \|\varphi^n\|_{L^2([0,T])} < \infty$ and $\sup_n \beta_n/(1-\|\varphi^n\|_{L^1}) < \infty$, then the local bound holds. The source's proviso about (2.4) does not control the second quantity alone, so the hypothesis is stated explicitly.
- Tilted Fourier sufficiency: if $\sup_n \int_{\mathbb R} \left|\frac{\beta_n\mathcal L_{\varphi^n}(\beta+i\lambda)}{1-\mathcal L_{\varphi^n}(\beta+i\lambda)}\right|^2 d\lambda < \infty$ for some $\beta > 0$, then the local bound holds. Here $\mathcal L_\varphi(z)=\int_0^\infty e^{-zt}\varphi(t)\,dt$ (tilting as in Xu (2024), p. 15).
- No atom: under the local bound, the vague limit $F$ has no atom at $0$, equivalently $\lim_{z\to\infty}\Phi(z)=\infty$ for the limit $\Phi$ in (2.4) (source, Lemma 2.6(1); atom formula in Schilling et al., Remark 11.6, p. 162).

The open problem is to find the exact condition between the necessity and Young bounds.

Test (`test`): let $m = n+1$, $a_n = 1-m^{-4}$, $\beta_n = m^{-1}$, and $\varphi^n(t) = a_n m e^{-mt}$. Then $\beta_n\psi^n(t) = a_n e^{-m^{-3}t}$. The array is admissible with $F$ Lebesgue measure on $[0,\infty)$, and $\int_0^T(\beta_n\psi^n)^2 \le T$. But $\int_0^\infty(\beta_n\psi^n)^2 = a_n^2m^3/2 \to \infty$. The Young hypothesis also fails, since $\beta_n/(1-a_n) = m^3 \to \infty$. It also satisfies the tilted Fourier condition.

API (`API`): the resolvent equation $\psi = \varphi + \varphi * \psi$ (Appendix A, p. 27); the Laplace identity $\mathcal L_\psi = \mathcal L_\varphi/(1-\mathcal L_\varphi)$ (p. 7); and $\int_0^\infty \psi = a/(1-a)$ when $a = \int_0^\infty \varphi < 1$.

### Prerequisites needed

Mathlib API: [`MeasureTheory.lintegral`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.html#MeasureTheory.lintegral), [`MeasureTheory.Measure.restrict`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/Restrict.html#MeasureTheory.Measure.restrict), `ENNReal.ofReal`, [`tsum`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Algebra/InfiniteSum/Defs.html#tsum), [`MeasureTheory.SigmaFinite`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.html#MeasureTheory.SigmaFinite), [`HasCompactSupport`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Algebra/Support.html#HasCompactSupport), and [`Filter.Tendsto`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/Filter/Defs.html#Filter.Tendsto). New definitions are needed for `volterraConv`, `resolvent`, `IsAdmissible`, and `LocalL2Bound`.

### Scope and checks

- Proposed file: `FormalConjectures/Arxiv/2501.11648/NearlyUnstableHawkes.lean`. No existing Hawkes or resolvent file was found in the repository.
- Boundary cases: $T = 0$; $\varphi^n = 0$; zero limit $F = 0$, which Condition 2.1 allows (it corresponds to $\Phi = \infty$ in (2.4)); the exponential test family; and the Jaisson–Rosenbaum scaling $\varphi^n = a_nb_n\phi(b_n\cdot)$ with $\beta_n = 1-a_n$ (p. 9). In that last family $\|\varphi^n\|_{L^2([0,T])} \to \infty$, so the Young route does not apply.

### [AMS categories](https://github.com/google-deepmind/formal-conjectures/labels?q=ams-)

- ams-44 Integral transforms, operational calculus
- ams-45 Integral equations
- ams-60 Probability theory and stochastic processes

### Choose either option

- [x] I plan on adding this conjecture to the repository
- [ ] This issue is up for grabs: I would like to see this conjecture added by somebody else

### Open questions for the reviewer

- Is `question value` the right form for a characterization of a set of kernel arrays?
- The Fourier-isometry equivalence on p. 8 is invalid for the local bound. This issue keeps only the one-way implication and adds the tilted condition. Confirm both.
- MathSciNet and Google Scholar were not fully searched. Confirm that no later characterization exists.

---

_Written by OpenCode._
