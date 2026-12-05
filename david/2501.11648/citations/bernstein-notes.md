Here is a digestion of Chapters 5 and 11 of Schilling, Song, and Vondraček (2012) focused on what is directly usable for formalizing or analyzing Candidate #1.

---

### 1. Exact Dictionary: Hawkes Resolvents $\leftrightarrow$ Subordinator Potentials

Chapters 5 and 11 provide an exact identity linking each finite-$n$ Hawkes resolvent $\psi^n$ to the potential measure $U^n$ of a killed compound Poisson subordinator:

* **Potential measure definition (Ch. 5, eqs. 5.19–5.20, pp. 63–64):** For any Bernstein function $f \in \mathcal{BF}^*$ with convolution semigroup $(\mu_t)_{t \ge 0}$, the potential measure $U := \int_0^\infty \mu_t\,dt$ is finite on bounded sets and uniquely characterized by $\mathcal{L}(U; \lambda) = 1/f(\lambda)$.
* **Finite-mass compound Poisson case (Lemma 11.15, pp. 166–167):** When $b = 0$ and the Lévy measure has finite total mass $c := \mu(0,\infty) < \infty$ with density $\mu(dx) = m(x)\,dx$, the potential measure is explicitly

$$U(dt) = \frac{1}{a+c}\delta_0(dt) + \frac{1}{a+c}\sum_{k=1}^\infty \left(\frac{m}{a+c}\right)^{*k}(t)\,dt.$$


* **Specialization to Szymanski & Xu's $\Phi^n$:** In §2.2 of Szymanski & Xu, $\Phi^n(z) = \beta_n^{-1}(1 - \Vert{}\phi^n\Vert{}_{L^1}) + \int_0^\infty (1 - e^{-zt})\beta_n^{-1}\phi^n(t)\,dt$ has $b = 0$, $a_n = \beta_n^{-1}(1 - \Vert{}\phi^n\Vert{}_{L^1})$, and $c_n = \beta_n^{-1}\Vert{}\phi^n\Vert{}_{L^1}$, so $a_n + c_n = \beta_n^{-1}$ and $m_n/(a_n + c_n) = \phi^n$. Thus the potential measure of $\Phi^n$ is literally

$$U^n(dt) = \beta_n \delta_0(dt) + \beta_n \psi^n(t)\,dt = \beta_n \delta_0(dt) + F^n(dt).$$



Because $\beta_n \to 0$, vague convergence $F^n \to F$ is equivalent to vague convergence $U^n \to U = F$.



---

### 2. Necessary Conditions on the Limit $F$ (Eliminating Atoms & Controlling Blow-up at $0$)

In Candidate #1, Condition 2.1 implies that the vague limit $F(dt)$ is absolutely continuous with a density $f \in L^2_{\mathrm{loc}}(\mathbb{R}_+)$. Chapter 11 gives sharp structural constraints on the limiting Bernstein function $\Phi(z) = a + bz + \int_{(0,\infty)}(1 - e^{-zt})\mu(dt)$:

* **No atom at $0$ (eq. 11.9, p. 162; Lemma 11.15, p. 166):** The potential measure $U$ has a point mass $b^*\delta_0$ at $0$ with

$$b^* = \lim_{\lambda \to \infty} \frac{1}{\Phi(\lambda)} = \begin{cases} 0 & \text{if } b > 0 \text{ or } \mu(0,\infty) = \infty, \\ \frac{1}{a + \mu(0,\infty)} > 0 & \text{if } b = 0 \text{ and } \mu(0,\infty) < \infty. \end{cases}$$



Hence, a **necessary condition** for $\sup_n \beta_n \Vert{}\psi^n\Vert{}_{L^2_T} < \infty$ is that the limit $\Phi$ satisfies either $b > 0$ or $\mu(0,\infty) = \infty$ (equivalently, $\lim_{\lambda \to \infty} \Phi(\lambda) = \infty$).
* **Factorization identity for special subordinators (Theorem 11.9, p. 163):** If $\Phi \in \mathcal{SBF}$ (i.e. $\Phi^*(\lambda) := \lambda/\Phi(\lambda) \in \mathcal{BF}$) with $b > 0$ or $\mu(0,\infty) = \infty$, then $U(dt) = u(t)\,dt$ has a non-increasing density $u$ satisfying

$$b\,u(t) + \int_0^t u(s)\,v(t-s)\,ds = 1, \qquad t > 0,$$



where $v(t) = a + \mu(t,\infty)$ is the tail of the Lévy measure (plus killing). Since $u$ is non-increasing, local square-integrability $u \in L^2_{\mathrm{loc}}(\mathbb{R}_+)$ reduces entirely to its blow-up rate as $t \downarrow 0$ (which is governed by $b$ and $v(t)$ near $0$).



---

### 3. Hierarchy of Structured Subclasses (Candidate Regimes for Partial Results)

Chapter 11 organizes potential measures $U(dt) = c\delta_0(dt) + u(t)\,dt$ (with $\int_0^1 u(t)\,dt < \infty$) into a strict chain of classes, which can guide intermediate sufficient conditions or Lean formalization milestones:

| Class of $\mathcal{L}U = 1/\Phi$ | Equivalent condition on density $u$ | Reference |
| --- | --- | --- |
| Stieltjes functions $\mathcal{S}$ ($\Phi \in \mathcal{CBF}$) | $u$ is completely monotone | Remark 11.6 (p. 162) |
| Hirsch's class $\mathcal{H}$ | $u$ is non-increasing and log-convex | Theorem 11.24 (p. 173) |
| $1/\mathcal{SBF}$ ($\Phi \in \mathcal{SBF}$) | $u$ is non-increasing (and a potential density) | Theorem 11.3 (p. 160) |
| Potentials $\mathcal{P} = 1/\mathcal{BF}^*$ | General potential measure (need not have a density) | Def. 5.24 (p. 64), p. 177

 |

Key sufficient criteria from §11.1–11.2:

* **Log-convex tail $\implies$ $\mathcal{SBF}$ (Theorem 11.11, p. 164):** If $x \mapsto \overline{\mu}(x) := a + \mu(x,\infty)$ is log-convex on $(0,\infty)$, then $\Phi \in \mathcal{SBF}$ and $U\vert{}_{(0,\infty)}$ has a non-increasing density $u$.
* **Closure under pointwise limits (Proposition 11.20(i), p. 171; Proposition 11.23, p. 173):** Both $\mathcal{SBF}$ and $\mathcal{H}$ are cones closed under pointwise convergence. Thus, if each $\Phi^n$ belongs to $\mathcal{SBF}$ (e.g. if each kernel tail $\int_x^\infty \phi^n(t)\,dt$ is log-convex), then the limit $\Phi$ automatically lies in $\mathcal{SBF}$ and every $F^n$ has a non-increasing density $f_n(t) = \beta_n \psi^n(t)$.
* **Counterexamples to naive regularity (Propositions 11.16–11.17, p. 169; Remark 11.19, p. 170–171):** A Bernstein function with compactly supported $\mu$ and $a = 0$, or with $\mu(0, t_0] = 0$ and $b = 0$, is never in $\mathcal{SBF}$. Even inside $\mathcal{SBF}$, the potential density $u$ can be discontinuous (Remark 11.19).



---

### 4. Takeaways for Formalizing Candidate #1

* **No resolution in Chapters 5 or 11:** Neither chapter characterizes $u \in L^2_{\mathrm{loc}}(\mathbb{R}_+)$ for a general Bernstein function $\Phi \in \mathcal{BF}$, nor do they address uniform $L^2_{\mathrm{loc}}$ bounds for a triangular array $\{\Phi^n\}$. Candidate #1 remains genuinely open.
* **Lean 4 formalization note:** If you formalize Candidate #1 in `formal-conjectures`, you do **not** need to formalize Bernstein functions or subordinators to state the problem—the statement is purely analytical in terms of $\phi^n \in L^1(\mathbb{R}_+; \mathbb{R}_+)$, $\psi^n = \sum_{k=1}^\infty (\phi^n)^{*k}$, vague convergence of $\beta_n \psi^n(t)\,dt$, and $\sup_n \beta_n \Vert{}\psi^n\Vert{}_{L^2([0,T])} < \infty$. However, the identity $U^n = \beta_n\delta_0 + F^n$ and the no-atom condition $\lim_{\lambda\to\infty}\Phi(\lambda) = \infty$ are useful sanity checks for any proposed necessary-and-sufficient criterion.


* **Bonus open problem spotted in Ch. 11:** Remark 11.21 (p. 172) explicitly notes that it is unknown whether $\mathcal{SBF}$ is a convex cone, or even whether $f \in \mathcal{SBF} \implies a + f \in \mathcal{SBF}$ for all $a > 0$ (though it holds when $f(\lambda)/\lambda \in \mathcal{H}$, Remark 11.29(ii)).
