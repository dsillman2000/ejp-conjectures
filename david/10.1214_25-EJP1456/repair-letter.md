# Draft Letter to Dr. Nordine Anis Moumeni

**Subject:** Question 2.4 in EJP 31 (2026), paper 6 — Formalization in Lean 4 and two points on the specification

**Date:** 12 December 2026

**To:** Dr. Nordine Anis Moumeni\
Aix-Marseille Université, CNRS, Centrale Marseille, I2M, UMR 7373, Marseille, France\
`nordine.moumeni@univ-amu.fr`

Dear Dr. Moumeni,

I am writing regarding your recent paper, *"Quantitative merging for time inhomogeneous Markov chains in non-decreasing environments via functional inequalities"* (Electron. J. Probab. **31** (2026), paper 6, DOI `10.1214/25-EJP1456`). Working with AI assistance, I have been formalizing Question 2.4 (p. 12) in the Lean 4 proof assistant and proving the sharpness of the $N^{2/(1-\alpha)}$ merging-time exponent for the lazy walk on the cycle $\mathbb{Z}/N\mathbb{Z}$.

In the course of turning Question 2.4 into a machine-checked statement and proof, we encountered two points where the literal printed display required a formal repair or a scope restriction. Before treating our Lean theorem as a faithful resolution of the intended question, I wanted to share these two adjustments with you and ask whether they match what you had in mind.

---

### 1. Edge-conductance baseline at $t = 1$ ($c_t \ge 1/2$ vs. $c_t \ge 1$)

In Examples 2.1 and 2.3 (pp. 10 and 12), the edge conductances start at $c_0(x,y) = 1$ on nearest-neighbor edges, while Question 2.4 asks for $\varphi(t) = \sup_x \pi_t(x) = t^\alpha$ for $t \ge 1$. On the cycle $\mathbb{Z}/N\mathbb{Z}$ ($N \ge 3$), every vertex has degree $2$, so $c_t \ge c_0 = 1$ forces $\pi_1(x) \ge 2 > 1^\alpha = 1$, making the two conditions incompatible at $t = 1$.

**Our repair:** We kept $\varphi(t) = t^\alpha$ ($t \ge 1$) and rescaled the uniform nearest-neighbor edge floor to $c_t(x,y) \ge 1/2$, which gives $\pi_1(x) \ge 1 = 1^\alpha$. Equivalently, under the scaling $c_t \mapsto 2c_t$, the baseline $c_t \ge 1$ is restored with $\varphi(t) = 2t^\alpha$; both the lazy transition kernels $K_t = \tfrac{1}{2}(I + P_t)$ and the merging time $T_{\mathrm{mer}}(\eta)$ are invariant under this rescaling. (The floor cannot simply be dropped: zero-conductance edges disconnect the cycle, $T_{\mathrm{mer}}$ becomes infinite, and the claimed lower bound on $T_{\mathrm{mer}}$ would then hold vacuously.)

### 2. Fixed merging threshold $\eta = 1/4$ vs. the $(1 + \log(1/\eta))$ factor

In Question 2.4, the displayed bound includes a factor $(1 + \log(1/\eta))$ outside the $1/(1-\alpha)$ power (whereas in Theorem 1.8 (p. 4), $\log(1/\eta)$ appears inside the $[\cdots]^{1/(1-\alpha)}$ bracket).

**Our scope choice:** To isolate the spatial exponent $N^{2/(1-\alpha)}$, our Lean theorem fixes $\eta = 1/4$ and proves that for every $\alpha \in (0, 1)$, there exists an $N$-independent constant $b(\alpha) > 0$ such that for every $N \ge 2$, there is a non-decreasing, symmetric, nearest-neighbor conductance family on $\mathbb{Z}/N\mathbb{Z}$ with edge floor $1/2$, $\sup_x \pi_t(x) = t^\alpha$ for all $t \ge 1$, and $T_{\mathrm{mer}}(1/4) \ge b(\alpha)\,N^{2/(1-\alpha)}$ (under the chain $K_1 \cdots K_t$). We did not formalize the $\eta \to 0$ dependence, and our explicit constant $b(\alpha)$ is small rather than sharp.

In this repaired reading — floor rescaled, threshold fixed — the answer to Question 2.4 is affirmative: the exponent $N^{2/(1-\alpha)}$ is attained, so the spatial exponent in the upper bound of Theorem 1.8 is sharp.

---

### Brief summary of the construction

For large $N$, the lower bound is realized by a "double-barbell" family on $\mathbb{Z}/N\mathbb{Z}$: two antipodal heavy arcs of length $\approx N/4$ with edge conductances $\frac{1}{2}\max(1, t^\alpha)$, joined by two light bridges of edge conductance $1/2$. Using a piecewise-linear cut potential across the bridges together with a quadratic arc potential and Abel summation to control the boundary occupation time, we obtain $d_{\mathrm{TV}}(P_0^t, P_{N/2}^t) > 1/4$ for all $t < b(\alpha)\,N^{2/(1-\alpha)}$. The entire argument is formalized in Lean 4 without `sorry` or non-standard axioms. Independently, a deterministic dynamic program on the same family gives a log-log slope of $3.97$ against the predicted $4.00$ at $\alpha = 1/2$, corroborating the exponent.

![Double-barbell construction on the cycle](figures/double-barbell.png)

*The two antipodal heavy arcs $A$ and $A'$ at conductance $\frac{1}{2}\max(1,t^\alpha)$, joined by two light bridges $B_1$ and $B_2$ at conductance $1/2$; filled junctions are the starting vertices $0$ and $N/2$. Schematic at $N = 16$, where the heavy arcs have $\approx N/4$ vertices. Source: `figures/double-barbell.tex`.*

---

### Questions for your feedback

1. Does the factor-of-2 normalization ($c_t \ge 1/2$ with $\varphi(t) = t^\alpha$, or equivalently $c_t \ge 1$ with $\varphi(t) = 2t^\alpha$) accurately reflect the intended setting of Question 2.4?
2. Is sharpness of the $N^{2/(1-\alpha)}$ exponent at a fixed threshold such as $\eta = 1/4$ the main content of Question 2.4, or is the $\eta \to 0$ dependence (and whether $\log(1/\eta)$ belongs inside or outside the $1/(1-\alpha)$ exponent) essential to the question as you intended it?

The Lean development is a self-contained project built on Mathlib; I am glad to share the repository, the exact statement, and the machine-checked proof if that would be useful.

Thank you very much for your time and for an inspiring paper.

Best regards,

David Sillman\
Independent researcher
