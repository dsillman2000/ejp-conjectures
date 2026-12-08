# Part B: the operator-norm epoch bound

Status: paper derivation, revised 2026-12-07 after an independent `agy` (Gemini 4 Neon
Low) audit. This note works out the analytic core of the dense-phase bootstrap: how the
operator-norm invariant `||A_n - p_n J||_op <= gamma p_n N` is propagated across epochs.
It is not yet formalized in Lean. The main unproved ingredient is the fast spatial
mixing lemma (`Lemma B.1`); everything else is a matrix concentration or Gronwall
argument.

The audit corrected three important points from the first draft:

* the edge-voter chain relaxes in `tau = Theta(N)` steps, not `O(1/p)`;
* `Var(phi_n(u) | Z_n) = 1 - mu_n^2 = Theta(1)`, not `O(1/N)`;
* a pointwise edge-bias bound for every edge is false (an edge deleted mid-epoch has a
  large entrywise deviation), so the bias lemma must be stated in **operator norm**.

The exponent `L = N^{5/3}` and the final tolerance `O(N^{-1/3} sqrt(log N)/eps)` survive
all three corrections.

## 0. Notation

Let `N` be large, `M = C(N,2)`, and let `A_n` be the symmetric zero-diagonal adjacency
matrix of the surviving graph at time `n`. Write

```text
m_n = |E_n|,       p_n = m_n / M,
D_n = { e in E_n : s_u != s_v },       d_n = |D_n|,
s_n in {+1,-1}^N,  mu_n = (1/N) sum_v s_n(v) = 2 Z_n/N - 1.
```

Here `D_n` is also used for the adjacency matrix of discordant surviving edges:

```text
(D_n)_{uv} = A_{n,uv} (1 - s_n(u) s_n(v)) / 2.
```

The process picks a uniformly random edge of `D_n`; with probability `q/2` it flips
one endpoint, with probability `q/2` the other, and with probability `1-q` it deletes
the edge. Conditional on the state, the probability of a deletion is exactly `1-q`,
independent of the state.

## 1. One-step conditional expectation

Conditional on `F_n`:

```text
E[A_{n+1} | F_n] = A_n - (1-q) D_n / d_n,       (1.1)
E[m_{n+1} | F_n] = m_n - (1-q).                  (1.2)
```

Indeed, each edge `e in D_n` is deleted with probability `(1-q)/d_n`, and no other
edge changes. Equivalently, for a fixed edge `e = {u,v}`,

```text
P(e deleted at step n | F_n) = (1-q) 1{e in D_n} / d_n.   (1.3)
```

Because `1{e in D_n} = (1 - s_n(u)s_n(v))/2`, the deletion hazard of an edge is a
two-point opinion correlation.

## 2. Epoch decomposition

Fix an epoch start `t`, a length `L`, and write `t' = t + L`. Define the time-averaged
deletion matrix

```text
R = (1/L) sum_{n=t}^{t'-1} D_n / d_n.            (2.1)
```

Note that `R` is `F_{t'-1}`-measurable, not `F_t`-measurable. Telescoping (1.1) gives
the exact identity

```text
A_{t'} = A_t - (1-q) L R + M_t,                  (2.2)
M_t := sum_{n=t}^{t'-1} (A_{n+1} - E[A_{n+1} | F_n]).   (2.3)
```

This is the correct definition of the martingale: it is a sum of single-step
differences, not `A_{t'} - E[A_{t'} | F_t]`.

Let `r` be the scalar that matches the density contraction:

```text
p_{t'} = p_t (1 - (1-q) L r).                    (2.4)
```

Since `E[m_{t'} | F_t] = m_t - (1-q)L`, we have, up to binomial fluctuations,

```text
r = (p_t - p_{t'}) / ((1-q) L p_t)
  ~ 1 / (M p_t) = 2 / (N^2 p_t).                 (2.5)
```

Write `R = r A_t + E_bias`. Then (2.2) becomes

```text
A_{t'} = (p_{t'}/p_t) A_t - (1-q)L E_bias + M_t.   (2.6)
```

The first term is the desired scalar contraction. The second is the operator-norm bias.
Since `||A_t||_op <= (1+gamma) p_t N`, the target bound is

```text
||E_bias||_op <= C (gamma + delta_N) r p_t N.   (2.7)
```

Then

```text
||(1-q)L E_bias||_op
  <= C (gamma + delta_N) (1-q)L r p_t N
   = C (gamma + delta_N) (Delta p / p_t) p_t N
   = C (gamma + delta_N) Delta p N.              (2.8)
```

Dividing (2.6) by `p_{t'} N` gives the recursion

```text
gamma_{t'}
  <= gamma_t
       + C (gamma_t + delta_N) Delta p / p_t
       + ||M_t||_op / (p_{t'} N).                (2.9)
```

There is no factor-of-2 loss: the scalar contraction is `(p_{t'}/p_t) gamma_t p_t N =
gamma_t p_{t'} N`, and the bias is already `O((gamma+delta_N) Delta p N)`.

## 3. The uniform operator-norm edge-bias lemma

This is the core. For an edge `e = {u,v}`, (1.3) and (2.1) give

```text
R_e = (1/L) sum_n (1 - s_n(u)s_n(v)) / (2 d_n).   (3.1)
```

The weight `1/d_n` is common to all edges at time `n`; it is not replaced by a
constant. It is a bounded positive weight of size `Theta(1/(pN^2))`, and the common
factor `1 - mu_n^2` is absorbed into `r`. Only the edge-dependent part matters.

### 3.1 Fast-slow decomposition

Write

```text
s_n = mu_n 1 + phi_n,       sum_v phi_n(v) = 0.   (3.2)
```

Then

```text
s_n(u)s_n(v) = mu_n^2 + mu_n(phi_n(u)+phi_n(v)) + phi_n(u)phi_n(v).  (3.3)
```

The first term is common to every edge and is absorbed into `r`. The edge-dependent
bias comes from the last two terms.

Two facts about `phi_n`:

1. Conditional on `Z_n`, the invariant distribution of opinions is uniform over
   subsets of size `Z_n`. Hence `E[phi_n(u) | Z_n] = 0` and
   `Var(phi_n(u) | Z_n) = 1 - mu_n^2 = Theta(1)`. The variance is **not** `O(1/N)`;
   this was the main correction from the first draft.
2. The spatial chain relaxes in `tau = Theta(N)` steps on a quasi-random graph. This
   is Lemma B.1. It is not `O(1/p)`; each step flips at most one vertex, and a fixed
   vertex is updated with probability `Theta(1/N)`.

Over an epoch of length `L >> tau`, the time average of `mu_n(phi_n(u)+phi_n(v))` and
the time average of `phi_n(u)phi_n(v)` both have standard deviation

```text
O( sqrt( tau / L ) ) = O( sqrt( N / L ) ).       (3.4)
```

The crude amplitude bound `|phi| <= 2` is enough; we do not need the sharper
`O(1/N)` amplitude for the final exponent.

There is also the survival-selection effect: edges that are discordant more often are
deleted earlier. A pointwise bound for every edge is false: an edge deleted at the
first step has `R_e = Theta(1/d_n)`, not `r`. But the **operator norm** of the
deleted-edge contribution is small. The total deleted-edge adjacency matrix over the
epoch has operator norm `O(Delta p N)` (the scalar expectation plus the Matrix
Freedman fluctuation). An edge deleted at step `n_e` is missing from `L R` for
`L - (n_e-t)` steps, so its deficit in `L R` is `O(L/(pN^2))`, not `O(1/(pN^2))`.
Multiplying the deleted-edge matrix norm by this deficit and dividing by `L` gives

```text
O( (Delta p N) * L/(p N^2) / L ) = O( Delta p / (p N) ),   (3.5)
```

which is smaller than the surviving-edge bias below after dividing by
`||r A_t||_op ~ 1/N`: the relative survival bias is `O(Delta p / p)`, not the
pointwise `O(Delta p)`. This is the deleted-edge term in `delta_N`.

### 3.2 Uniform concentration

There are `M = O(N^2)` edges. A union bound over edges turns (3.4) into

```text
max_{e surviving} | (1/L) sum_n (s_n(u)s_n(v) - mu_n^2) |
  <= C sqrt( N log N / L ).                      (3.6)
```

The quadratic term is not smaller than the linear term at this level; both contribute
at the same `sqrt(N/L)` scale, and (3.6) is the correct uniform bound.

The matrix of surviving-edge deviations has `O(N^2)` entries of size
`sqrt(N log N / L) / (p N^2)`, so its operator norm is at most

```text
C sqrt( N log N / L ) / (p N).                   (3.7)
```

Since `||r A_t||_op ~ r p N = 2/N`, the relative operator bias is

```text
C sqrt( N log N / L ) / p.                       (3.8)
```

This gives the **operator-norm edge-bias lemma**:

> **Lemma B.2.** With probability `1 - N^{-c}`,
> ```text
> ||R - r A_t||_op <= C ( gamma + delta_N ) r p_t N,
> delta_N := sqrt( N log N / L ) / p + Delta p / p.
> ```
> The `gamma` term is the loss in the mixing lemma on a merely quasi-random graph.
> The `Delta p / p` term is the relative survival-selection bias; the pointwise
> deleted-edge deviations are not bounded, but their operator norm is `O(Delta p/p)`
> by (3.5).

The bootstrap is self-consistent: a graph that is `gamma`-quasi-random has mixing time
`Theta(N)` up to a `(1+O(gamma))` factor, and the resulting edge bias is `O(gamma)`.

## 4. The operator-norm martingale

With `M_t` defined by (2.3), it is a sum of `L` centered single-edge increments. Each
increment has operator norm at most `2`. The conditional variance of a single entry
over the epoch is `O(Delta p)`, and the total variance matrix has operator norm
`O(Delta p N)`. The matrix Freedman inequality (Tropp) gives, with probability
`1 - N^{-c}`,

```text
||M_t||_op <= C sqrt( Delta p N log N ).          (4.1)
```

Relative to `p N`, this is

```text
||M_t||_op / (p N) <= C sqrt( Delta p log N / (p^2 N) ).  (4.2)
```

This is the martingale term in the Gronwall recursion.

## 5. Gronwall and the optimal epoch length

Let `gamma_k` be the operator-norm tolerance at the start of epoch `k`, and let
`p_k` be the density. From (2.9), Lemma B.2, and (4.2),

```text
gamma_{k+1}
  <= gamma_k + C (gamma_k + delta_N) Delta p / p_k
       + C sqrt( Delta p log N / (p_k^2 N) ).     (5.1)
```

The min-degree part is propagated by the same calculation: the degree of a vertex
changes by at most the number of deletions incident to it, the edge-bias lemma controls
the expected change, and a scalar Azuma inequality controls the fluctuation. We do not
repeat the details.

Summing (5.1) over `K = (p_0 - eps)/Delta p` epochs,

```text
gamma_K <= C exp( C sum_k Delta p / p_k )
              ( gamma_0 + delta_N
                + sum_k sqrt( Delta p log N / (p_k^2 N) ) ).  (5.2)
```

The sum, not the supremum, is required. Since `sum_k Delta p / p_k <=
log(p_0/eps)`, the exponential is `(p_0/eps)^C`, a constant depending only on `eps`.
It remains to choose `L`.

With `L = N^alpha`,

```text
Delta p ~ N^{alpha-2},       K ~ N^{2-alpha},
delta_N ~ N^{alpha-2}/p + N^{(1-alpha)/2} sqrt(log N) / p,
sum_k martingale ~ N^{2-alpha} * N^{(alpha-3)/2} sqrt(log N) / p
                 = N^{(1-alpha)/2} sqrt(log N) / p.
```

Balancing the survival bias `N^{alpha-2}/p` against the edge/martingale term
`N^{(1-alpha)/2} sqrt(log N) / p` gives

```text
alpha = 5/3,       L = N^{5/3},       Delta p = N^{-1/3}.   (5.3)
```

Then

```text
delta_N ~ N^{-1/3} (1 + sqrt(log N)) / p,
gamma_K <= C(eps) ( gamma_0 + N^{-1/3} sqrt(log N) / p ).    (5.4)
```

Choosing `gamma_0 = N^{-1/3} sqrt(log N)/eps`, the invariant is preserved with

```text
gamma_K = C(eps) O( N^{-1/3} sqrt(log N) / eps ).       (5.5)
```

(Here `C(eps) = (p_0/eps)^C` is the Gronwall prefactor; since `p >= eps`, the `1/p`
in `delta_N` is bounded by `1/eps`.)

In particular `gamma_K -> 0`. This is enough for the deterministic cut bridge, which
only needs `gamma_K < (1/4) sqrt(eps)` and a positive cut margin.

The exponent `1/3` is the trade-off: longer epochs reduce the martingale and
edge-bias sums, but increase the survival-selection bias; `N^{5/3}` is the balance
point.

## 6. What is proved and what remains

Derived above, modulo standard concentration:

1. The exact one-step deletion law and the density evolution (binomial,
   state-independent).
2. The exact telescoping decomposition into scalar contraction, operator-norm edge
   bias, and single-step martingale.
3. The operator-norm edge-bias lemma (Lemma B.2), with the deleted-edge contribution
   handled in operator norm rather than pointwise.
4. The operator-norm martingale bound (Matrix Freedman).
5. The Gronwall recursion and the `N^{5/3}` epoch length, giving `gamma_N -> 0`.

The main unproved ingredient is:

> **Lemma B.1 (fast spatial mixing).** On a graph satisfying
> `min_v d(v) >= (1-gamma)pN` and `||A - pJ||_op <= gamma pN`, with `p >= eps` and
> `gamma` small, the edge-voter chain on opinions relaxes in `tau = Theta(N)` steps:
> for every starting configuration and every pair `u != v`,
> ```text
> |E[s_t(u)s_t(v)] - mu_t^2| <= C (1 - c/N)^t + C gamma.
> ```

The natural proof route is coalescing random walk duality, not the Bernoulli--Laplace
Dirichlet form. In the dual, two lineages perform random walks on the current graph;
the graph's operator-norm invariant and min-degree bound control the meeting rate, and
the edge-selection measure differs from the uniform edge measure by an `O(gamma)`
factor. The `C gamma` term is the loss from that comparison. The time change from
uniform edges to discordant edges (the factor `m_n/d_n`) must be handled by a change
of clocks; this is part of the lemma.

Even granting Lemma B.1, (3.6) is a high-probability statement about the time average
of a dynamic chain, not just its expectation. The remaining concentration step is to
block the epoch into `O(L/tau)` blocks of length `tau`, apply Azuma to the block
averages, and union bound over the `O(N^2)` edges. This expectation-to-concentration
bridge is the weakest remaining link in the derivation.

Two technical points still need care:

* **Dynamic graph.** The graph changes during the epoch. Use a stopping time: let
  `tau` be the first time the invariant fails. Before `tau`, the graph at every time in
  the epoch is within `O(Delta p)` of the epoch-start graph, so Lemma B.1 applies with
  `gamma + O(Delta p)`. The bootstrap then shows `P(tau <= t_K) = o(1)`.
* **Near-boundary handoff.** Part B only runs while `p_n >= eps` and `Z_n^min >= eta N`.
  When `tau_bdry` is reached, stop and apply the deterministic Part C bridge
  (`EJP/P25_EJP1465/NearBoundary.lean`) together with the vertex-edge-loss estimate.
  The operator-norm invariant is not needed in the boundary regime.

## 7. Numerical sanity check

For `eps = 0.05`, `p = 0.1`, `q = 0.05`, `L = N^{5/3}`:

| N | L = N^{5/3} | Delta p = (1-q)L/M | K = (p-eps)/Delta p | N^{-1/3} |
|---:|---:|---:|---:|---:|
| 1600 | 2.19e5 | 0.163 | 0.31 | 0.085 |
| 3200 | 6.95e5 | 0.129 | 0.39 | 0.068 |
| 1e6 | 1.0e10 | 0.019 | 2.6 | 0.010 |

The asymptotic exponent is slow; at `N = 1600` the tolerance `N^{-1/3}` is not yet
small. This is consistent with the simulations, where the dense-phase codegree
diagnostics are still visibly finite-`N` at `N = 1600` and improve sharply by
`N = 3200`. The proof is asymptotic; it does not claim a useful numerical bound at
current simulation sizes.

## 8. Next steps

1. Prove Lemma B.1 via coalescing random walk duality on a quasi-random graph. This is
   the mathematical heart of Part B.
2. Make the stopping-time/bootstrap argument in Section 6 rigorous, including the
   min-degree propagation and the `m_n/d_n` time change.
3. Combine Part B with the deterministic Part C bridge and the vertex-edge-loss
   estimate to obtain `NoDenseDisconnection`.
4. Only then consider a Lean specification of the operator-norm invariant; the current
   Lean artifact covers the deterministic Part C core.
