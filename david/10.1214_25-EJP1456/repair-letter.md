# Technical Note on Question 2.4 in EJP 31 (2026), Paper 6

**Paper:** Nordine Anis Moumeni, *"Quantitative merging for time inhomogeneous Markov chains in non-decreasing environments via functional inequalities"*, Electron. J. Probab. **31** (2026), paper 6, DOI `10.1214/25-EJP1456`\
**Prepared by:** David Sillman (independent researcher, with AI assistance)\
**Date:** 12 December 2026

While formalizing Question 2.4 (p. 12) in the Lean 4 proof assistant and proving the sharpness of the $N^{2/(1-\alpha)}$ merging-time exponent for the lazy walk on the cycle $\mathbb{Z}/N\mathbb{Z}$, we encountered two points where the literal printed display required a formal repair or a scope restriction. Below are the two adjustments we made and the two questions on which we would appreciate your feedback.

---

### 1. Edge-conductance baseline at $t = 1$ ($c_t \ge 1/2$ vs. $c_t \ge 1$)

In Examples 2.1 and 2.3 (pp. 10 and 12), the edge conductances start at $c_0(x,y) = 1$ on nearest-neighbor edges, while Question 2.4 asks for $\varphi(t) = \sup_x \pi_t(x) = t^\alpha$ for $t \ge 1$. On the cycle $\mathbb{Z}/N\mathbb{Z}$ ($N \ge 3$), every vertex has degree $2$, so $c_t \ge c_0 = 1$ forces $\pi_1(x) \ge 2 > 1^\alpha = 1$, making the two conditions incompatible at $t = 1$.

**Our repair:** We kept $\varphi(t) = t^\alpha$ ($t \ge 1$) and rescaled the uniform nearest-neighbor edge floor to $c_t(x,y) \ge 1/2$, which gives $\pi_1(x) \ge 1 = 1^\alpha$. Equivalently, under the scaling $c_t \mapsto 2c_t$, the baseline $c_t \ge 1$ is restored with $\varphi(t) = 2t^\alpha$; both the lazy transition kernels $K_t = \tfrac{1}{2}(I + P_t)$ and the merging time $T_{\mathrm{mer}}(\eta)$ are invariant under this rescaling. (The floor cannot simply be dropped: zero-conductance edges disconnect the cycle, $T_{\mathrm{mer}}$ becomes infinite, and the claimed lower bound on $T_{\mathrm{mer}}$ would then hold vacuously.)

### 2. Fixed merging threshold $\eta = 1/4$ vs. the $(1 + \log(1/\eta))$ factor

In Question 2.4, the displayed bound includes a factor $(1 + \log(1/\eta))$ outside the $1/(1-\alpha)$ power (whereas in Theorem 1.8 (p. 4), $\log(1/\eta)$ appears inside the $[\cdots]^{1/(1-\alpha)}$ bracket).

**Our scope choice:** To isolate the spatial exponent $N^{2/(1-\alpha)}$, our Lean theorem fixes $\eta = 1/4$ and proves that for every $\alpha \in (0, 1)$, there exists an $N$-independent constant $b(\alpha) > 0$ such that for every $N \ge 2$, there is a non-decreasing, symmetric, nearest-neighbor conductance family on $\mathbb{Z}/N\mathbb{Z}$ with edge floor $1/2$, $\sup_x \pi_t(x) = t^\alpha$ for all $t \ge 1$, and $T_{\mathrm{mer}}(1/4) \ge b(\alpha)\,N^{2/(1-\alpha)}$ (under the chain $K_1 \cdots K_t$). We did not formalize the $\eta \to 0$ dependence, and our explicit constant $b(\alpha)$ is small rather than sharp.

In this repaired reading — floor rescaled, threshold fixed — we have a machine-checked proof that the exponent $N^{2/(1-\alpha)}$ is attained, so the spatial exponent in the upper bound of Theorem 1.8 is sharp for this normalization.

---

### Brief summary of the construction

For large $N$, the lower bound is realized by a "double-barbell" family on $\mathbb{Z}/N\mathbb{Z}$: two antipodal heavy arcs of length $\approx N/4$ with edge conductances $\frac{1}{2}\max(1, t^\alpha)$, joined by two light paths, each of length $\approx N/4$, with edge conductance $1/2$. Using a piecewise-linear cut potential across the bridges together with a quadratic arc potential and Abel summation to control the boundary occupation time, we obtain $d_{\mathrm{TV}}(P_0^t, P_{N/2}^t) > 1/4$ for all $t < b(\alpha)\,N^{2/(1-\alpha)}$. The entire argument is formalized in Lean 4 without `sorry` or non-standard axioms. Independently, a deterministic dynamic program on the same family gives a log-log slope of $3.97$ against the predicted $4.00$ at $\alpha = 1/2$, corroborating the exponent.

<img src="figures/double-barbell.png" alt="Double-barbell construction on the cycle" width="420">

### Where this is proved

- The theorem is `question_2_4_sharp` in `EJP/P25_EJP1456/LowerBound.lean`; build with `lake build EJP`.
- The load-bearing declarations are `doubleBarbell_boundary_occupation_le` (weighted occupation of the two arc endpoints, from the quadratic arc potential together with the Abel step), `sum_mul_sub_le` (that Abel step), and `hitRightProb_le_div` (the gambler's ruin barrier).
- The conclusion compares the two laws directly, for the explicit starts `0` and `N/2`: `d_TV > 1/4` at every integer time below $b(\alpha)\,N^{2/(1-\alpha)}$.

---

### Questions for your feedback

1. Does the factor-of-2 normalization ($c_t \ge 1/2$ with $\varphi(t) = t^\alpha$, or equivalently $c_t \ge 1$ with $\varphi(t) = 2t^\alpha$) accurately reflect the intended setting of Question 2.4?
2. Is sharpness of the $N^{2/(1-\alpha)}$ exponent at a fixed threshold such as $\eta = 1/4$ the main content of Question 2.4, or is the $\eta \to 0$ dependence (and whether $\log(1/\eta)$ belongs inside or outside the $1/(1-\alpha)$ exponent) essential to the question as you intended it?

The Lean development is a self-contained project built on Mathlib; the repository, exact statement, and machine-checked proof are available upon request.
