> **Suggested title:** Formalize the higher-dimensional Sylvester simplex conjecture

### What is the conjecture

Let $K \subset \mathbb{R}^d$ be a compact convex body with nonempty interior. For $N \ge d+1$ and $p \ge 1$, let

$$
M_{N,p}(K) = \frac{1}{\mathrm{Vol}_d(K)^{N+p}}
  \int_{K^N} \mathrm{Vol}_d(\mathrm{conv}(x_1,\dots,x_N))^p
  \,dx_1\cdots dx_N
$$

be the normalized $p$-th moment of the volume of the convex hull of $N$ independent uniform points of $K$. Equivalently, if $P_{K}^{(d)}(n)$ is the probability that $n$ independent uniform points of $K$ are in convex position, then

$$
P_{K}^{(d)}(d+2) = 1 - (d+2)\,M_{d+1,1}(K).
$$

**Sylvester's simplex conjecture.** For every $d \ge 2$ and every nondegenerate $d$-simplex $T \subset \mathbb{R}^d$,

$$
M_{d+1,1}(K) \le M_{d+1,1}(T),
$$

with equality if and only if $K$ is a simplex.

The case $d = 2$ is Blaschke's theorem. The conjecture is open for $d \ge 3$, including $d = 3$.

**Sources.**

- Primary statement: G. Ambrus and K. J. Böröczky, *Stability results for the volume of random simplices*, [arXiv:1005.5024v2](https://arxiv.org/abs/1005.5024v2), §1.3, Conjecture 1, p. 5; probability identity in §1.1, p. 2. Published in *Amer. J. Math.* **136** (2014), 833–857.
- Historical attribution: W. Blaschke (1917); R. E. Pfiefer, *The historical development of J. J. Sylvester's four point problem*, Math. Mag. **62** (1989), 309–317, §4, p. 315. Pfiefer attributes the higher-dimensional assertion to Blaschke, not to Klee.
- Ellipsoid counterpart: H. Groemer, *On some mean values associated with a randomly selected simplex in a convex set*, Pacific J. Math. **45** (1973), 525–533.
- Current open status: J.-F. Marckert and L. Morin, [arXiv:2411.08456v2](https://arxiv.org/abs/2411.08456v2), abstract and §1 around (1.1).

**Notation note.** Pfiefer and Campi–Colesanti–Gronchi use the complementary probability that one point lies in the convex hull of the others. This issue uses the convex-position probability.

### Formalization requirements

Use [`EuclideanSpace ℝ (Fin d)`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/InnerProductSpace/PiL2.html#EuclideanSpace) and an unbundled `K : Set (EuclideanSpace ℝ (Fin d))` with [`Convex ℝ K`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convex/Basic.html#Convex), [`IsCompact K`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Defs/Filter.html#IsCompact), and [`(interior K).Nonempty`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Defs/Basic.html#interior). The last hypothesis is part of the statement: lower-dimensional bodies make the normalized functional degenerate.

The problem file should define:

- `InConvexPosition x`: for `x : Fin n → EuclideanSpace ℝ (Fin d)`, every point is a vertex of the convex hull of the configuration.
- `IsNondegenerateSimplex K`: `K` is the [`convexHull`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convex/Hull.html#convexHull) of `d + 1` [`AffineIndependent`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/AffineSpace/Independent.html#AffineIndependent) points.
- `IsEllipsoid K`: `K` is an [`AffineEquiv`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/AffineSpace/AffineEquiv.html#AffineEquiv) image of [`Metric.closedBall`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/MetricSpace/Pseudo/Defs.html#Metric.closedBall). This is used only for equality cases of the planar and ellipsoid bounds.
- `meanSimplexVolume K N p`: the normalized moment above, valued in [`ℝ≥0∞`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Basic/ENNReal/Basic.html#ENNReal) and defined with [`MeasureTheory.lintegral`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.html#MeasureTheory.lintegral) over [`MeasureTheory.Measure.pi`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Constructions/Pi.html#MeasureTheory.Measure.pi) of [`MeasureTheory.Measure.restrict`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/Restrict.html#MeasureTheory.Measure.restrict). This avoids Bochner-integral integrability side conditions.
- `convexPositionProbability K N`: the probability $P_{K}^{(d)}(N)$, using `Measure.pi` of the normalized restricted measure.

The main open statement should be:

```lean
@[category research open, AMS 52 60]
theorem sylvester_simplex_conjecture (d : ℕ) (hd : 3 ≤ d)
    (K T : Set (EuclideanSpace ℝ (Fin d)))
    (hK : Convex ℝ K) (hKc : IsCompact K) (hKi : (interior K).Nonempty)
    (hT : IsNondegenerateSimplex T) :
    meanSimplexVolume K (d + 1) 1 ≤ meanSimplexVolume T (d + 1) 1 := by
  sorry
```

Keep the equality/rigidity statement separate: state that equality holds if and only if `IsNondegenerateSimplex K`. The converse direction is affine invariance, not part of the open conjecture. The probability form is equivalent by the $(d+2)$-point identity and can be stated as a variant.

Solved companions should be tagged `@[category research solved, AMS 52 60]`:

- Blaschke's planar bounds:
  $$
  \frac{2}{3} \le P_{K}^{(2)}(4) \le 1 - \frac{35}{12\pi^2},
  \qquad\text{equivalently}\qquad
  \frac{35}{48\pi^2} \le M_{3,1}(K) \le \frac{1}{12},
  $$
  with equality for ellipses and triangles respectively.
- Groemer's all-dimensional ellipsoid bound, $M_{d+1,p}(B^d) \le M_{d+1,p}(K)$, equality exactly for ellipsoids.
- Exact $d = 3$ values: $M_{4,1}(T^3) = 13/720 - \pi^2/15015$ and $M_{4,1}(B^3) = 9/715$. These are computations, not proofs of extremality.

Supporting lemmas should be tagged `@[category API]` or `@[category test]`: the identity $P_{K}^{(d)}(d+2) = 1 - (d+2)M_{d+1,1}(K)$, affine invariance, equality of the normalized moment across nondegenerate simplices, and $P_{K}^{(d)}(n) = 1$ for $n \le d+1$.

This issue targets the free-vertex first moment at $p = 1$, $n = d+1$. The source's Conjecture 1 also covers all real $p \ge 1$ and all $n \ge d+1$; extending to real $p$ would use [`ENNReal.rpow`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Pow/NNReal.html#ENNReal.rpow). Convexity is essential: the expected-volume statement fails for arbitrary finite-volume measurable sets.

### Prerequisites needed

All required API is in Mathlib: [`MeasureTheory.Measure.pi`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Constructions/Pi.html#MeasureTheory.Measure.pi), [`MeasureTheory.Measure.restrict`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/Restrict.html#MeasureTheory.Measure.restrict), [`MeasureTheory.lintegral`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.html#MeasureTheory.lintegral), [`ENNReal.ofReal`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Basic/ENNReal/Basic.html#ENNReal.ofReal), [`Convex`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convex/Basic.html#Convex), [`IsCompact`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Defs/Filter.html#IsCompact), [`interior`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Defs/Basic.html#interior), [`convexHull`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convex/Hull.html#convexHull), [`AffineIndependent`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/AffineSpace/Independent.html#AffineIndependent), [`AffineEquiv`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/AffineSpace/AffineEquiv.html#AffineEquiv), and [`Metric.closedBall`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/MetricSpace/Pseudo/Defs.html#Metric.closedBall).

No new Mathlib definitions are required. Mathlib has [`ConvexBody`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convex/Body.html#ConvexBody), but it does not require nonempty interior, so the unbundled formulation is used. The remaining definitions are specific to this problem and can stay in the problem file.

### Scope and checks

- Proposed file: `FormalConjectures/Arxiv/1005.5024/SylvesterSimplex.lean`; no existing Sylvester file in the repository.
- Boundary cases: $d = 2$ (solved), $d = 3$ (open), $N = d+1$, $p = 1$, lower-dimensional $K$ excluded, and $K$ a simplex.

### [AMS categories](https://github.com/google-deepmind/formal-conjectures/labels?q=ams-)

- ams-52 Convex and discrete geometry
- ams-60 Probability theory and stochastic processes

### Choose either option

- [x] I plan on adding this conjecture to the repository
- [ ] This issue is up for grabs: I would like to see this conjecture added by somebody else

---

_Written by OpenCode._
