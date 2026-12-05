> **Suggested title:** Root condensation in the high-regime conditioned Brownian CRT

### What is the question

Let $\beta > 0$, $\theta \in \mathbb{R}$, and let $\mathcal{T}$ be the Brownian continuum random tree (CRT) under the canonical $\sigma$-finite excursion measure $\mathbb{N}^\theta$. Its size process $Z$ is the continuous-state branching process with branching mechanism $\psi_\theta(\lambda)=\beta\lambda^2+2\beta\theta\lambda$; $Z_s=\Lambda_s(\mathcal{T})$ is the total local time at height $s$.

For a positive deterministic function $a=(a_t)$, assume

$$
(\theta=0 \implies t^{-2}a_t\to+\infty)
\quad\text{and}\quad
(\theta\ne0 \implies e^{-2\beta|\theta|t}a_t\to+\infty).
$$

Does the population at every positive height $s$ escape to infinity when $Z$ is conditioned on $Z_t=a_t$ and $t\to\infty$? Equivalently, is

$$
\mathbb{N}^\theta(Z_s\le M\mid Z_t=a_t)\longrightarrow0
\quad\text{for every }M\ge0\text{ and }s>0?
$$

This is the population-level analogue of the source's root-condensation question. In the discrete geometric Galton–Watson model, the limiting root has infinitely many children. The source also asks for a tree-level local limit in a topology extended beyond complete locally compact rooted real trees.

Status: open as of the review's cutoff, 28 November 2026. The source explicitly leaves the high-regime description open (§1.4, p. 6); the review found no superseding resolution and calls its verdict provisional. Theorems 5.13 and 5.14 concern the moderate and low regimes, not the high regime.

**Sources.**

- Romain Abraham, Jean-François Delmas, and Hui He, *Brownian continuum random trees conditioned to be large*, *Electronic Journal of Probability* **31** (2026), article no. 96, 1–70, [doi:10.1214/26-EJP1555](https://doi.org/10.1214/26-EJP1555), §1.4, “Local limit of conditioned Brownian CRT (High regime),” p. 6; branching mechanism in §2.2, p. 7; excursion normalization in (2.10), p. 8; $B_0$ and densities in (2.13)–(2.15), p. 9; Martin-kernel limit in Lemma 2.5(iii) and identity (2.22), p. 11. Preprint: [arXiv:2202.10258](https://arxiv.org/abs/2202.10258), last revised 3 November 2025. Page locators refer to the published version.
- Discrete motivation: Romain Abraham, Aymen Bouaziz, and Jean-François Delmas, *Very fat geometric Galton-Watson trees*, *ESAIM: Probability and Statistics* **24** (2020), 294–314, [arXiv:1709.09403](https://arxiv.org/abs/1709.09403). The abstract states that in the rapidly growing regime the limiting root has infinitely many offspring.

**Notation note.** The paper uses $\Lambda_s$ for the local-time measure supported at height $s$ and $Z_s=\Lambda_s(\mathcal{T})$. Conditioning on $\{Z_t=a_t\}$ means the excursion-measure density law, not conditioning on a positive-probability event. The review's “Definitions: §5.2, pp. 22–23” locator is not used; the relevant definitions are in §2.2, p. 7, and Lemma 2.3, p. 9.

### Formalization requirements

The formal core is the population-level question above. The full tree-level local limit is not stated: it requires the extended local-tree space and topology that the source says must be constructed.

Write $B_0(z)=\sum_{k\ge0}z^k/(k!(k+1)!)$, so $B_0(0)=1$. For $\beta=1$, $\theta=0$, the entrance density and the continuous part of the transition density are

$$
q_s(x)=s^{-2}e^{-x/s},\qquad
p_u(x,y)=xu^{-2}e^{-(x+y)/u}B_0(xy/u^2).
$$

For general $\theta$, use the source's constants $c_t,\widetilde c_t$ from (2.3):

$$
q_{\theta,t}(x)=c_t\widetilde c_t e^{-\widetilde c_t x},
$$

$$
p_{\theta,u}(x,y)=xc_u\widetilde c_u e^{-(x+y)c_u-2\theta y}
 B_0(xy c_u\widetilde c_u).
$$

Here $c_t=\widetilde c_t=1/(\beta t)$ for $\theta=0$, while $c_t=2\theta/(e^{2\beta\theta t}-1)$ and $\widetilde c_t=2\theta/(1-e^{-2\beta\theta t})$ for $\theta\ne0$.

The problem file should define:

- `B0 (z : ℝ≥0)`: the above nonnegative infinite sum.
- `csbpEntrance β θ t y` and `csbpTransition β θ u x y`: the two densities, zero at nonpositive height and otherwise using the displayed formulas, including the separate $\theta=0$ branch. The factors $c_t\widetilde c_t$ implement the excursion normalization.
- `condensedMass β θ a s t M`: for $t>s$, the `lintegral` of `q_{\theta,s}(x) p_{\theta,t-s}(x,a_t) / q_{\theta,t}(a_t)` over `Set.Ioc 0 M`; at $t=s$, the indicator of $a_t\le M$; and $0$ for $t<s$.
- `HighRegime β θ a`: the two displayed asymptotic conditions, together with $0<\beta$ and positivity of $a$.

The main open statement should be:

```lean
@[category research open, question, AMS 60]
theorem conditioned_brownian_crt_condensation (β : ℝ) (θ : ℝ)
    (a : ℝ → ℝ) (s M : ℝ) (hs : 0 < s) (hM : 0 ≤ M)
    (hA : HighRegime β θ a) :
    Tendsto (fun t => condensedMass β θ a s t M) atTop (𝓝 0) := by
  sorry
```

The statement says that condensation occurs; a negative answer would negate it. API checks (`category API`) should prove normalization, positivity, the Markov density identity, and $B_0(0)=1$. A boundary test (`category test`) should record $Z_0=1$.

### Prerequisites needed

Mathlib provides [`Filter.Tendsto`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/Filter/Defs.html#Filter.Tendsto), [`tsum`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Algebra/InfiniteSum/Defs.html#tsum), [`MeasureTheory.lintegral`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.html#MeasureTheory.lintegral), and [`Real.exp`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Complex/Exponential.html#Real.exp). The CSBP densities and specific series `B0` should be local definitions. Using `lintegral` avoids Bochner-integrability assumptions for nonnegative densities.

### Scope and checks

- Proposed file: `FormalConjectures/Arxiv/2202.10258/ConditionedCRTCondensation.lean`; no matching file or theorem was found.
- Boundary cases: $\theta=0$ uses the non-singular closed form; $\theta\ne0$ requires $\beta>0$; $s=0$ is excluded; $t=s$ gives point-mass conditioning; $M=0$ gives an empty integral for $t>s$; and $\beta=0$ is outside the source.
- The source's extended local-tree topology and the tree-level value question remain outside this formal statement.

### [AMS categories](https://github.com/google-deepmind/formal-conjectures/labels?q=ams-)

- ams-60 Probability theory and stochastic processes

### Choose either option

- [x] I plan on adding this conjecture to the repository
- [ ] This issue is up for grabs: I would like to see this conjecture added by somebody else

### Open questions for the reviewer

- Does Lemma 2.5(iii) together with the Martin-kernel identity (2.22) already imply the displayed population-level limit? If so, this part should be a `research solved` companion, not the open statement.
- Is population escape at each positive height the intended continuum analogue of root condensation, or should the issue be deferred until an extended local-tree space is specified?
- The review could not fully search MathSciNet or Google Scholar. Recheck in February–May 2027, as the review recommends.

---

_Written by OpenCode._
