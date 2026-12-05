Here is a digestion of **Wei Xu (2024), *Diffusion approximations for self-excited systems with applications to general branching processes*** (`arXiv:2101.01288v2`, published in *Ann. Appl. Probab.* 34(3):2733–2798), focusing on the resolvent estimates relevant to Candidate #1.

---

### 1. Mapping Xu (2024) to Candidate #1

In the univariate, unmarked specialization of Xu's short-memory setting (§3.1, pp. 11–16), the time-rescaled kernel in Szymanski & Xu's notation is $\phi_{\mathrm{SX}}^n(t) = n\,\phi_{ii}^{(n)}(nt)$ with $\beta_n = 1/n$, so the normalized resolvent is


$$f_n(t) = \beta_n \psi_{\mathrm{SX}}^n(t) = R_{ii}^{(n)}(nt), \qquad R_{ii}^{(n)} := \sum_{k=1}^\infty (\phi_{ii}^{(n)})^{*k}.$$


Xu works under a **short-memory, finite-first-moment regime** ($\int_0^\infty t\,\phi_{ii}^{(n)}(t)\,dt \to \sigma_i \in (0,\infty)$) and $n(\Vert{}\phi_{ii}^{(n)}\Vert{}_{L^1} - 1) \to b_{ii} \in \mathbb{R}$, where the limiting resolvent density is exponential, $\sigma_i^{-1} e^{(b_{ii}/\sigma_i)t}$.

---

### 2. Two Sufficient Mechanisms for Uniform $L^2$ Control

Xu does **not** give a necessary-and-sufficient criterion for uniform $L^2_{\mathrm{loc}}$ resolvent bounds, but he uses two distinct sufficient mechanisms that are directly useful as benchmarks or partial results.

#### A. Uniform $L^\infty$ Resolvent Class $\mathcal{R}_K$ (Hypothesis H2, p. 12; eq. 32, p. 36)

Xu defines $\mathcal{R}_K$ as the class of non-negative functions $g$ on $\mathbb{R}_+$ whose resolvent satisfies $R_g(t) := \sum_{k=1}^\infty g^{*k}(t) \le K$ for all $t \ge 0$, and assumes $\phi_{\beta,ii}^{(n)} \in \mathcal{R}_K$ uniformly in $n$. This immediately gives $\sup_{n \ge 1} \Vert{}R_{ii}^{(n)}\Vert{}_{L^\infty} < \infty$, which trivially implies uniform $L^2([0,T])$ boundedness on every compact $[0,T]$. Concrete subclasses of $\mathcal{R}_K$ noted on p. 12 include:

* **Exponentials:** $\lambda_0 e^{-\lambda_1 t}$ with $0 < \lambda_0 \le \lambda_1 \wedge K$.
* **Exponential convolutions:** $f_\lambda * v$ where $v \in \mathcal{M}(\mathbb{R}_+)$ has $v(\mathbb{R}_+) \le 1$ and $f_\lambda$ is an $\mathrm{Exp}(\lambda)$ density with $\lambda \le K$ (citing Kalashnikov [50, Lemma 4.1]).
* **Log-convex / completely monotone resolvents:** $\sum_{k=1}^\infty (-1)^{k+1} h^{*k}$ where $h \in L^1(\mathbb{R}_+)$ is positive, continuous, non-increasing, and log-convex (citing Gripenberg [26, Theorem 1]).



#### B. Uniform Fourier Domination via Total Variation & First-Moment Tightness (Proposition 5.1 & Lemma 5.2, p. 37; Appendix, pp. 60–62)

Under uniform total-variation and first-moment bounds—namely $\sup_n (\int_0^\infty t\,\phi_{ii}^{(n)}(t)\,dt + \Vert{}\phi_{ii}^{(n)}\Vert{}_{TV}) < \infty$ (from H1, eq. 12) and domination $\phi_{ii}^{(n)} \le \overline{\phi}$ with $\int_0^\infty t\,\overline{\phi}(t)\,dt < \infty$ (from H2)—**Proposition 5.1** establishes uniform frequency bounds for $n \ge n_0$ and all $\lambda \in \mathbb{R}$:


$$\vert{}\hat{\phi}_{ii}^{(n)}(\lambda)\vert{} \le C_1 (\vert{}\lambda\vert{}^{-1} \wedge 1) \qquad \text{and} \qquad \vert{}1 - \hat{\phi}_{ii}^{(n)}(\lambda)\vert{} \ge C_2 (\vert{}\lambda\vert{} \wedge 1).$$


Combining this with the $L^1$ bound $\sup_n \int_0^\infty R_{ii}^{(n)}(nt)\,dt < \infty$ (when $b_{ii} < 0$), **Lemma 5.2** (eq. 34) obtains the uniform Fourier envelope


$$\sup_{n \ge n_0} \left\vert{}\int_0^\infty e^{i\lambda t} R_{ii}^{(n)}(nt)\,dt\right\vert{} \le C(\vert{}\lambda\vert{}^{-1} \wedge 1),$$


which yields **global $L^2(\mathbb{R}_+)$ convergence** $\Vert{}R_{ii}^{(n)}(n\cdot) - \sigma_i^{-1} e^{(b_{ii}/\sigma_i)\cdot}\Vert{}_{L^2} \to 0$ via Plancherel and dominated convergence. The proof of Proposition 5.1 (pp. 60–62) is elementary and self-contained:

* **High frequencies ($\vert{}\lambda\vert{} \ge \lambda_0$):** $\vert{}\hat{\phi}_{ii}^{(n)}(\lambda)\vert{} \le \Vert{}\phi_{ii}^{(n)}\Vert{}_{TV} / \vert{}\lambda\vert{}$ via smooth approximation and integration by parts, giving $\vert{}1 - \hat{\phi}_{ii}^{(n)}(\lambda)\vert{} \ge 1/2$.
* **Low frequencies ($\vert{}\lambda\vert{} \le 1/T_0$):** Lower-bounds $\vert{}\operatorname{Im}(1 - \hat{\phi}_{ii}^{(n)}(\lambda))\vert{}$ via the mean value theorem using uniform tightness of $\int_{T_0}^\infty t\,\phi_{ii}^{(n)}(t)\,dt$.
* **Intermediate frequencies ($\vert{}\lambda\vert{} \in [1/T_0, \lambda_0]$):** Lower-bounds $\operatorname{Re}(1 - \hat{\phi}_{ii}^{(n)}(\lambda))$ by splitting $[0,T]$ into periods of $\cos(\lambda t)$ and using $\Vert{}\phi_{ii}^{(n)}\Vert{}_{TV}$ to rule out mass concentration at the peaks $2k\pi/\lambda$.



---

### 3. Exponential Tilting Trick (§3.1.2, pp. 14–15)

To handle supercritical or zero-killing-rate kernels ($b_{ii} \ge 0$) where $R_{ii}^{(n)} \notin L^1(\mathbb{R}_+)$, Xu tilts the kernel by an exponential factor:


$$\phi_{\beta,ii}^{(n)}(t) := e^{-\beta t/n} \phi_{ii}^{(n)}(t) \implies R_{\beta,ii}^{(n)}(t) = e^{-\beta t/n} R_{ii}^{(n)}(t).$$


This preserves the convolution-resolvent structure while shifting the killing rate upward by $\sigma_i \beta$ (eq. 17).

**Why this matters for Candidate #1 (local vs. global Plancherel):**
For any fixed $\beta > 0$ and $T > 0$, $e^{-\beta T} \le e^{-\beta t} \le 1$ on $[0,T]$, so the local $L^2$ norm of $f_n = \beta_n \psi^n$ on $[0,T]$ is equivalent to that of $e^{-\beta t} f_n(t)$. By Plancherel on the tilted resolvent,


$$\sup_{n \ge 1} \int_{\mathbb{R}} \left\vert{}\frac{\beta_n \mathcal{L}_{\phi^n}(\beta + i\lambda)}{1 - \mathcal{L}_{\phi^n}(\beta + i\lambda)}\right\vert{}^2 d\lambda < \infty \quad \text{for some } \beta > 0$$


is a **sufficient** spectral condition for $\sup_n \beta_n \Vert{}\psi^n\Vert{}_{L^2_T} < \infty$ for all $T > 0$ that avoids the zero-killing-rate counterexample from Co-Scientist's review (where $f_n(t) = a_n e^{-m^{-3}t}$ blows up in global $L^2(\mathbb{R}_+)$ but is uniformly bounded in $L^2(e^{-2\beta t}\,dt)$ for every $\beta > 0$).

---

### 4. Takeaways for Formalization & Solutioning

* **Status unchanged:** Xu (2024) does **not** resolve Candidate #1; it operates in the short-memory, bounded-TV regime and imposes $L^\infty$ resolvent boundedness directly via (H2).
* **Useful for solutioning / Lean 4 milestones:**
* **Exponential tilting** (`e^{-\beta t} \psi^n`) is the cleanest way to pass from the local $L^2([0,T])$ target in Candidate #1 to a global Plancherel / Laplace-strip condition $\mathcal{L}_{F^n}(\beta + i\cdot) \in L^2(\mathbb{R})$.
* **Proposition 5.1's proof** (pp. 60–62) is a concrete, self-contained template for proving uniform lower bounds on $\vert{}1 - \hat{\phi}^n(\lambda)\vert{}$ without assuming a fixed kernel shape, if one wants to formalize a sufficient condition alongside the open problem.
