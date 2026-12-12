> **Suggested title:** Sharpness of the merging-time exponent for non-decreasing conductances on the cycle

> **Status update — resolved in this repository.** The formal reading below is now a
> theorem: `EJP/P25_EJP1456/LowerBound.lean`, `question_2_4_sharp`. The double-barbell
> construction attains the exponent `N^{2/(1-alpha)}`, so this is no longer an open
> conjecture and **must not be submitted to `formal-conjectures` as an open problem**.
> The issue text is kept for the record of how the statement was read; see the
> repository commit `c0d93b1`.

### What is the question

Let $N \ge 2$, $V_N = \mathbb{Z}/N\mathbb{Z}$, and let $E_N$ be the edge set of the cycle, i.e. the unordered pairs at distance one. Fix conductances $c_t(x,y) \ge 0$ on $E_N$ for $t \ge 1$, extended symmetrically to all pairs, and assume the sequence $(c_t(x,y))_{t \ge 1}$ is non-decreasing in $t$ for every edge. Let

$$\pi_t(x) = \sum_{y} c_t(x,y), \qquad P_t(x,y) = \frac{c_t(x,y)}{\pi_t(x)}, \qquad K_t = \tfrac12(I + P_t),$$

write $\mu_t^x$ for the law at time $t$ of the chain started at $x$ and driven by $(K_s)_{s \le t}$, let $\varphi(t) = \sup_x \pi_t(x)$, and let $d_{\mathrm{TV}}$ be total variation distance.

The paper proves (Theorem 1.8 with Example 2.3) that for $\alpha \in (0,1)$ and $\varphi(t) = t^\alpha$ one has, for a constant $A(\alpha)$ independent of $N$ and $\eta$,

$$T_{\mathrm{mer}}(\eta) \le A(\alpha)\left[N^2\big((\alpha+1)\log N + \log(1/\eta)\big)\right]^{1/(1-\alpha)}.$$

Question 2.4 asks whether this is sharp: for $\alpha \in (0,1)$, can one build conductances as above with $\varphi(t) = t^\alpha$ for which the exponent $N^{2/(1-\alpha)}$ is attained, i.e. below which the chain has not yet merged?

**Status.** Open. A literature review with cutoff 12 December 2026 found no construction or matching lower bound for this exponent. The four works citing the paper (Li–Park 2026, arXiv:2609.28848; Moumeni 2026, arXiv:2611.15999; Adah–Peter 2026; Erb 2024, ALEA 21) treat recurrence, hitting times or evolving-set upper bounds, not merging sharpness. Coverage of MathSciNet and Google Scholar was incomplete; the review recommends a recheck in March–June 2027.

**Sources.**

- N. A. Moumeni, "Quantitative merging for time inhomogeneous Markov chains in non-decreasing environments via functional inequalities", *Electron. J. Probab.* **31** (2026), paper 6, DOI 10.1214/25-EJP1456. Question 2.4, §2, p. 12/37; Theorem 1.8, §1; Example 2.3, §2; Example 2.5, §2.

**Notation note.** The source writes $\varphi(t) = t^\alpha$ for all $t \ge 1$ while also assuming $c_t \ge c_0 = 1$ on $E_N$; two incident edges then force $\pi_t(x) \ge 2$, so the literal equality fails at $t=1$. The formalization rescales the floor to $c_t \ge 1/2$, which gives $\pi_1(x) \ge 1$ and leaves the growth condition intact. The floor cannot simply be dropped: zero-conductance edges split the cycle, and a family that separates $\{0,1\}$ from the rest admits no merging, so the lower bound would hold for every constant $b$. The display in Question 2.4 also keeps $(1+\log(1/\eta))$ outside the exponent $1/(1-\alpha)$, unlike Theorem 1.8; the statement below asks only for the exponent, at $\eta = 1/4$.

### Formalization requirements

Ambient setting: $V_N = \mathbb{Z}/N\mathbb{Z}$ with $N \ge 2$, real conductances indexed by time, and the lazified chain. Only finite Markov chains and finite sums are needed; total variation is half the $\ell^1$ distance between the laws, so no measurability enters.

The problem file should define:

- `CycleCond N := ℕ → ZMod N → ZMod N → ℝ`, the conductance family.
- `cyclePi c t x := ∑ y, c t x y`, and `lazyKernel c t x y := (if x = y then 1/2 else 0) + c t x y / (2 * cyclePi c t x)`.
- `lawAt c`, the law of the chain started at `x` after `t` steps; `tvDist μ ν := (1/2) * ∑ y, |μ y - ν y|`.

The main open statement should be:

```lean
@[category research open, AMS 60]
theorem cycle_merging_exponent_sharp :
    ∀ α : ℝ, 0 < α → α < 1 →
      ∃ b : ℝ, 0 < b ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N →
        ∃ c : CycleCond N,
          (∀ t x y, 0 ≤ c t x y) ∧
          (∀ t x y, y - x = 1 ∨ x - y = 1 → (1 / 2 : ℝ) ≤ c t x y) ∧
          (∀ t x y, c t x y = c t y x) ∧
          (∀ t x y, c t x y ≠ 0 → y - x = 1 ∨ x - y = 1) ∧
          (∀ t x y, c t x y ≤ c (t + 1) x y) ∧
          (∀ t : ℕ, 1 ≤ t → (∀ x, cyclePi c t x ≤ (t : ℝ) ^ α) ∧
            ∃ x, cyclePi c t x = (t : ℝ) ^ α) ∧
          ∃ x y : ZMod N, ∀ t : ℕ,
            (t : ℝ) < b * (N : ℝ) ^ (2 / (1 - α)) →
              1 / 4 < tvDist (lawAt c t x) (lawAt c t y)
```

This skeleton typechecks against Lean 4.36 + Mathlib in this project, with `sorry` the only warning. `lazyKernel`, `lawAt` and `tvDist` must be `noncomputable`; `cyclePi`, `lazyKernel`, `lawAt` and `tvDist` each carry `[NeZero N]` so that `Fintype (ZMod N)` is available for the `∑ y` sums. `N` carries its instance binder because `2 ≤ N` does not put `NeZero N` in scope, and `b` is quantified outside `N` so that the constant is uniform in the graph size.

The bound is stated at $\eta = 1/4$ only: any fixed $\eta \in (0,1)$ carries the same content, and the $\eta$-dependence is the ambiguous part of the source display. The constant $b$ depends on $\alpha$ but not on $N$.

No solved companion is proposed: the upper bound of Theorem 1.8 is the source's own result, and no matching lower bound is known.

### Prerequisites needed

- `ZMod` and `Fintype (ZMod N)`: `Mathlib/Data/ZMod/Defs.html`.
- `Finset.sum` over `Finset.univ`: `Mathlib/Algebra/BigOperators/Group/Finset.html#Finset.sum`.
- Real powers with real exponent: `Mathlib/Analysis/SpecialFunctions/Pow/Real.html#Real.rpow`.
- Finite Markov chain laws and `Finset`-based recursion need no new Mathlib API; the definitions above are local and total.
- `[NeZero N]` is the instance that yields `Fintype (ZMod N)` for the sums, and real division forces `noncomputable` on the kernel, the laws and the distance.

### Scope and checks

- Proposed file: `FormalConjectures/Paper/CycleMergingSharpness.lean`. `Paper/` keeps files at its top level (`ClaudesCycles.lean`, `ReedOmegaDeltaChi.lean`), not in author-year subdirectories. No duplicate-statement search over the repository was possible here; a GitHub code search for "Moumeni" and "merging" returned nothing, which is weak evidence at best.
- Boundary cases: `N = 2` is the two-vertex cycle with a doubled edge, the setting of Example 2.5 rather than Example 2.3; the statement does not exclude it. The hypotheses exclude `α → 0` and `α → 1`. The strict/non-strict split matters: sharpness of an upper bound is a lower bound at the same exponent.
- Equality cases: `∃ x, cyclePi c t x = t^α` pins the sup exactly, so no slack hides in the growth condition.

### Open questions for the reviewer

1. Is the rescaling $c_t \ge 1/2$ the right normalization, or should the floor stay at $c_0 = 1$ with the growth condition weakened to $\varphi(t) \asymp t^\alpha$? Both are faithful; the choice decides whether the paper's stated upper bound applies verbatim.
2. Should the $\log(1/\eta)$ factor be included, and if so inside or outside the exponent $1/(1-\alpha)$, given that the printed question and Theorem 1.8 disagree?

### [AMS categories](https://github.com/google-deepmind/formal-conjectures/labels?q=ams-)

- ams-60 Probability theory and stochastic processes

### Choose either option

- [ ] I plan on adding this conjecture to the repository
- [x] This issue is up for grabs: I would like to see this conjecture added by somebody else

---

_Written by OpenCode._
