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

## 6. Direct `P_n = s_n s_n^T` telescoping (candidate route)

The coalescing-walk/blocking route of Lemma B.1 can be bypassed in principle: the
spin-product matrix satisfies an exact linear equation, so one can try to telescope it
directly. This section works out that telescoping. It is **not yet a full replacement**
for Lemma B.1: the Hadamard product by `A_t` does not commute with the inverse of the
leading Laplacian operator, and closing that commutator is the remaining estimate
(Section 6.6). The exact algebra and the term-by-term scaling are below.

### 6.1 Exact one-step equation

Let `s_n` be the column vector of spins and `P_n = s_n s_n^T`. For `a != b`, flipping
`a` changes `P_n(a,b)` by `-2 P_n(a,b)`, and flipping `b` changes it by the same amount.
The probability of flipping `a` in one step is

```text
q * (1/2) * d_D(a)/d_n = q d_D(a)/(2 d_n),
```

where `d_D(a)` is the number of discordant neighbours of `a`. Hence

```text
E[P_{n+1}(a,b) - P_n(a,b) | F_n]
  = - q P_n(a,b) (d_D(a)+d_D(b))/d_n.            (6.1)
```

Let `L_n = D_{A_n} - A_n` be the unnormalized graph Laplacian. For `a != b`,

```text
(L_n P_n + P_n L_n)(a,b) = 2 P_n(a,b) (d_D(a)+d_D(b)),   (6.2)
```

because `(L_n s)_a = 2 s_a d_D(a)`. Therefore, off the diagonal,

```text
E[P_{n+1} - P_n | F_n] = - q/(2 d_n) (L_n P_n + P_n L_n).   (6.3)
```

On the diagonal the left side is zero while the right side is not; the full matrix
equation is

```text
E[P_{n+1} - P_n | F_n]
  = - q/(2 d_n)(L_n P_n + P_n L_n) + (2q/d_n) diag(d_D).   (6.4)
```

Multiplying by `A_t` kills the diagonal, and `A_t` is fixed:

```text
E[A_t o (P_{n+1} - P_n) | F_n]
  = - q/(2 d_n) A_t o (L_n P_n + P_n L_n).        (6.5)
```

### 6.2 The `Q_n` variable and the telescoping identity

Set

```text
Q_n = P_n - mu_n^2 J,       J = 1 1^T.            (6.6)
```

Since `L_n 1 = 0` and `1^T L_n = 0`, we have `L_n Q_n + Q_n L_n = L_n P_n + P_n L_n`.
Also `mu_n` is a martingale and

```text
E[Q_{n+1} | F_n] = E[P_{n+1}|F_n] - (mu_n^2 + Var(Delta mu_n|F_n)) J,
```

so the `mu`-variance term is a scalar multiple of `J`; multiplying by `A_t` makes it a
common scalar multiple of `A_t`, absorbed into `r`. For the edge-dependent part:

```text
E[A_t o (Q_{n+1} - Q_n) | F_n]
  = - q/(2 d_n) A_t o (L_n Q_n + Q_n L_n) + common.   (6.7)
```

Summing over the epoch and dividing by `L`:

```text
sum_n (1/d_n) A_t o (L_n Q_n + Q_n L_n)
  = -(2/q) A_t o (Q_{t'}-Q_t) + (2/q) M^{A_tQ} + common,   (6.8)
M^{A_tQ} := sum_n (A_t o Q_{n+1} - E[A_t o Q_{n+1}|F_n]).   (6.9)
```

This is the correct martingale object: the Hadamard product by `A_t` must be kept from
the start. It is not the same as `A_t o M^Q`.

### 6.3 Decomposition of the Laplacian

Write

```text
L_n = T_0 + Delta L_n,       T_0 = p_t N (I - J/N).   (6.10)
```

There are two sources of `Delta L_n`:

1. **Quasi-randomness and degree regularity of `A_t`.** Since
   `A_t = p_t J + Delta A_t` with `||Delta A_t||_op <= gamma p_t N`, and the degree
   tolerance is `tilde gamma = max_v |d_t(v)-p_t(N-1)|/(p_t N)`,
   `||L_t - T_0||_op <= C (gamma + tilde gamma) p_t N`.
   The `tilde gamma` term is necessary: the operator norm alone does not control the
   diagonal degree matrix.
2. **Deleted edges.** If `H_n = A_t - A_n`, then `L_n - L_t = -L_{H_n}`. On the good
   event `max_v deg_{H_n}(v) = O(Delta p N/eta)`, so
   `||L_{H_n}||_op <= 2 max_v deg_{H_n}(v) <= C Delta p N/eta`.

Thus

```text
||Delta L_n||_op <= C ( gamma + tilde gamma + Delta p/(eta p_t) ) p_t N.   (6.11)
```

### 6.4 The `T_0` identity and the inverse

Because `T_0 = p_t N (I-J/N)` and `J Q + Q J = N mu (1 phi^T + phi 1^T)`, we have

```text
A_t o (T_0 Q + Q T_0)
  = 2 p_t N (A_t o Q)
      - p_t N mu [ A_t diag(phi) + diag(phi) A_t ].   (6.12)
```

The second term is the **1-point term**. It is not negligible and must be handled by
the `s_n` telescoping, not dropped.

On the subspace orthogonal to `J`, the operator `Q |-> T_0 Q + Q T_0` has inverse

```text
T_0^{-1}(X)
  = (1/(2 p_t N)) Pi_perp X Pi_perp
    + (1/(p_t N)) (Pi_par X Pi_perp + Pi_perp X Pi_par),   (6.13)
```

with operator norm at most `3/(2 p_t N)`. Its kernel is the common mode `J`, absorbed
into `r`. (The first draft used `1/(2 p_t N)` on all of `J^perp`, which is wrong: the
cross terms have eigenvalue `p_t N`.)

Let

```text
B_A = (1/L) sum_n A_t o Q_n / d_n.               (6.14)
```

Dividing (6.8) by `L` and using (6.12) gives

```text
2 p_t N B_A
  = boundary + martingale - commutator + p_t N T_1 + common,   (6.15)
T_1 = (1/L) sum_n (mu_n/d_n) [A_t diag(phi_n) + diag(phi_n) A_t].   (6.16)
```

The target scale is `||r A_t||_op ~ 2/N`, so `B_A` is expected to be `O(1/N)`, and
`2 p_t N B_A` is `O(p_t)`. The terms in (6.15) are handled as follows.

**Boundary term.** `A_t = p_t J + Delta A_t`, so
`A_t o (s_n s_n^T) = diag(s_n) A_t diag(s_n)` has operator norm at most
`(1+gamma) p_t N`; hence `||A_t o Q_n||_op <= 2(1+gamma) p_t N`. After the factor
`2/(qL)` and dividing by `2 p_t N`, this contributes at most `C/(qL)` to `B_A`.
Relative to `1/N`, this is `O(N/(qL))`, negligible at `L = N^{5/3}`.

**Martingale term.** For `M^{A_tQ}` (with the Hadamard product), each increment is
rank-two, with norm `O(sqrt(p_t N))`. Since `1/d_n <= C/(eta p_t N^2)`, the
predictable quadratic variation is `O(q L p_t^2 N/eta)`. Matrix Freedman gives

```text
||M^{A_tQ}||_op <= C sqrt(q L p_t^2 N log N / eta).   (6.17)
```

After the factor `2/(qL)` and dividing by `2 p_t N`, the contribution to `B_A` is

```text
C sqrt( log N / (q eta L N) ).                    (6.18)
```

Relative to `1/N`, this is `O(sqrt(N log N/(q eta L)))`. At `L=N^{5/3}` this is
`N^{-1/3} sqrt(log N)` up to the explicit `(q eta)^{-1/2}`.

**Commutator term.** The `Delta L` term is exactly `C_H` in (6.23), not a separate
`B_DeltaL`. To contribute a relative error
`O((gamma + tilde gamma + Delta p/(eta p_t))/eta)`, it must satisfy

```text
||C_H||_op <= C (gamma + tilde gamma + Delta p/(eta p_t)) p_t / eta.   (6.19)
```

This is the main open estimate; the naive Schur bound is false.

**1-point term.** The `s_n` equation is

```text
E[s_{n+1}-s_n | F_n] = -q/(2d_n) L_n s_n,         (6.20)
E[phi_{n+1}-phi_n | F_n] = -q/(2d_n) L_n phi_n,   (6.21)
```

because `mu_n` is a martingale and `L_n 1 = 0`. Summing (6.21) and using
`T_0 phi = p_t N phi` gives, for `Phi = (1/L) sum_n phi_n/d_n`,

```text
(q/2) p_t N Phi
  = -(1/L)(phi_{t'}-phi_t) + (1/L) M^phi
      - (q/2)(1/L) sum_n Delta L_n phi_n/d_n.      (6.22)
```

The boundary term is `O(1/L)` and the martingale term is controlled by scalar
Freedman. However, the `Delta L` term in (6.22) is a time average, not `O(1/L)`:
`||Delta L_n||_op` does not control the `ell_infinity` norm of `Delta L_n phi_n`, and
`T_1` in (6.16) has a time-varying `mu_n`. The naive bound on `T_1` is
`O(1/(eta N))`, which is not negligible relative to `1/N`. Closing the 1-point term
therefore requires a separate telescoping of `mu_n phi_n` (or of `mu_n` times the
`phi`-average), not just (6.22). This is the second open estimate.

### 6.5 The remaining Hadamard commutator

The term that required a separate estimate was

```text
C_H = (1/L) sum_n A_t o (Delta L_n Q_n + Q_n Delta L_n) / d_n.   (6.23)
```

A naive bound `||A_t o X||_op <= ||A_t||_op ||X||_op` is false for the Schur product;
zeroing entries can increase the spectral norm. This is the real gap in the direct
route. The term must be bounded using the structure of `Delta L_n`:

* the `Delta A_t` part is the quasi-randomness defect of the initial graph;
* the deleted-edge part is supported on at most `L` edges with maximum degree
  `O(Delta p N/eta)`.

The required estimate is

```text
||C_H||_op <= C (gamma + tilde gamma + Delta p/(eta p_t)) p_t / eta,   (6.24)
```

which would contribute the relative error (6.19). Lemma 6.3 below gives this bound via
the rank-one factorization `Delta L_n Q_n = w_n s_n^T`, not a general Schur inequality.

### 6.6 Status of the direct route

What is worked out exactly:

1. The full one-step equation (6.4), the `Q_n` reduction (6.6), and the Hadamard
   telescoping (6.8)-(6.9).
2. The Laplacian decomposition (6.10)-(6.11), including the necessary degree tolerance
   `tilde gamma`.
3. The `T_0` identity (6.12), the correct inverse (6.13), and the four-term
   decomposition (6.15)-(6.16).
4. The boundary and martingale bounds (6.17)-(6.18), the reduction of the `Delta L`
   term to `C_H`, and the `phi`-equation (6.20)-(6.22).

The first pass left two open estimates: the Hadamard commutator (6.23) and the
1-point term `T_1` in (6.16). Section 6.7 records Neon's proposed closure of both via
the rank-one factorization `Delta L_n Q_n = w_n s_n^T` and the `mu_n phi_n`
telescoping. That closure still needs a line-by-line audit, and the parallel degree
closure is the remaining bookkeeping step. Until both are audited, the coalescing route
remains the safer mathematical fallback.

### 6.7 Proposed closure of `C_H` and `T_1` (Neon iteration)

The following two lemmas were proposed in a second Gemini/Neon iteration and are
recorded here for audit; they use the rank-one structure of `Delta L_n Q_n`, not a
general Schur-multiplier inequality.

**Lemma 6.3 (closing `C_H`).** Since `Delta L_n 1 = 0` and `T_0 1 = 0`, we have
`Delta L_n J = 0`, hence

```text
Delta L_n Q_n = Delta L_n (s_n s_n^T - mu_n^2 J) = w_n s_n^T,
w_n := Delta L_n s_n.
```

For any matrix `M`, `M o (w s^T) = diag(w) M diag(s)`. Splitting
`A_t = p_t J + Delta A_t`,

```text
A_t o (Delta L_n Q_n)
  = p_t w_n s_n^T + diag(w_n) Delta A_t diag(s_n).   (6.25)
```

The `p_t J` piece has norm at most

```text
p_t ||w_n||_2 ||s_n||_2
  <= p_t ||Delta L_n||_op * sqrt(N) * sqrt(N)
  <= C_L Gamma p_t^2 N^2.                          (6.26)
```

For the `Delta A_t` piece, use `L_n s_n = 2 s_n d_D` and
`T_0 s_n = p_t N phi_n`:

```text
||w_n||_infty
  = ||L_n s_n - p_t N phi_n||_infty
  <= 2 max_v d_n(v) + 2 p_t N
  <= 6 p_t N,                                      (6.27)
```

so

```text
||diag(w_n) Delta A_t diag(s_n)||_op
  <= 6 gamma p_t^2 N^2.                            (6.28)
```

Averaging over `n`, dividing by `d_n >= c_0 eta p_t N^2`, and adding the transpose
gives

```text
||C_H||_op <= 2 (C_L Gamma + 6 gamma) p_t/(c_0 eta).   (6.29)
```

This is exactly the required bound (6.24). The key point is that the `p_t J` piece is
controlled in `ell_2`, while the `Delta A_t` piece already carries a factor `gamma` and
only needs the deterministic `ell_infinity` bound (6.27).

**Lemma 6.4 (closing `T_1`).** Define

```text
Psi = (1/L) sum_n (mu_n/d_n) phi_n,       T_1 = A_t diag(Psi) + diag(Psi) A_t.
```

Split `A_t = p_t J + Delta A_t`. The defect part satisfies

```text
||Delta A_t diag(Psi)||_op
  <= gamma p_t N * ||Psi||_infty
  <= 2 gamma/(c_0 eta N),                          (6.30)
```

using the trivial bound `||Psi||_infty <= 2/(c_0 eta p_t N^2)`. The `p_t J` part is
`p_t 1 Psi^T`, whose norm is `p_t sqrt(N) ||Psi||_2`; it needs only an `ell_2` bound on
`Psi`.

Telescope `mu_n phi_n`. Expanding

```text
mu_{n+1}phi_{n+1} - mu_n phi_n
  = mu_n(phi_{n+1}-phi_n) + (mu_{n+1}-mu_n)phi_n
      + (mu_{n+1}-mu_n)(phi_{n+1}-phi_n)
```

and using `E[phi_{n+1}-phi_n|F_n] = -(q/(2d_n))L_n phi_n`, `E[mu_{n+1}-mu_n|F_n]=0`,
and the quadratic covariation

```text
c_n = (2q/(N d_n))(d_n^disc - (2d_n/N)1),
```

gives

```text
Psi = -(2/(q p_t N L))(mu_{t'}phi_{t'} - mu_t phi_t)
        + (2/(q p_t N L)) M^{(mu phi)}
        + (2/(q p_t N L)) sum_n c_n
        - (1/(p_t N L)) sum_n (mu_n/d_n) Delta L_n phi_n.   (6.31)
```

The four terms are bounded in `ell_2`:

* boundary: `||mu_{t'}phi_{t'}-mu_t phi_t||_2 <= 2 sqrt(N)`, giving
  `4/(q L)` after multiplying by `p_t sqrt(N)`;
* covariation: `||c_n||_2 <= 4q/(c_0 eta N^{3/2})`, giving `O(1/(eta N^2))`;
* `Delta L`: `||Delta L_n||_op ||phi_n||_2 <= C_L Gamma p_t N sqrt(N)`, giving
  `O(Gamma/(eta N))`;
* vector martingale: the Hermitian dilation of `M^{(mu phi)}` has jump `O(1)` and
  variance proxy `O(qL)`, so `||M^{(mu phi)}||_2 <= C sqrt(q L log N)`, giving
  `O(q^{-1/2} sqrt(log N/(N L)))`.

Consequently

```text
||T_1||_op
  <= (C/N) ( Gamma/eta + q^{-1/2} sqrt(N log N/L) + N/(qL) + 1/(eta N) ),   (6.32)
```

and `p_t N ||T_1||_op = O(p_t (Gamma/eta + delta_N))`, which matches the target scale.

**Degree closure (pointwise fix).** The operator-norm `C_H` bound does not control
`(C_H 1)_v`, because `w_n(v)` is only `O(p_t N)` in `ell_infinity`. Use the exact
row-sum factorization

```text
((A_t o Q_n)1)_v = mu_n d_t(v) phi_n(v) + z_n(v),
z_n(v) = s_n(v) <a_v, phi_n>,       a_v = Delta A_t e_v.   (6.33)
```

The first term is controlled by `Psi`. The second has drift

```text
E[z_{n+1}(v)-z_n(v)|F_n]
  = -(q/(2d_n)) (L_n phi_n)_v <a_v,phi_n>
      - (q/(2d_n)) s_n(v) <a_v, L_n phi_n> + c_n^z(v).   (6.34)
```

After substituting `L_n = T_0 + Delta L_n`, the `T_0` part produces the contraction
`-(q p_t N/d_n) z_n(v)` plus the 1-point term `(q p_t N/(2d_n)) mu_n <a_v,phi_n>`.
The `Delta L_n` part splits into

```text
(I)  = -(1/(2 p_t N L)) sum_n (Delta L_n phi_n)_v <a_v,phi_n>/d_n,
(II) = -(1/(2 p_t N L)) sum_n s_n(v) <a_v, Delta L_n phi_n>/d_n.   (6.35)
```

The earlier `B_Q` route bounded `(II)` by `<Delta L_t a_v, B_Q e_v>` and lost a
`sqrt(N)` factor. Instead, bound `(II)` **pointwise in `n`** by Cauchy-Schwarz:

```text
|s_n(v) <a_v, Delta L_n phi_n>|
  <= ||a_v||_2 ||Delta L_n||_op ||phi_n||_2
  <= sqrt(2 p_t N) * C_L Gamma p_t N * sqrt(N)
   = sqrt(2) C_L Gamma p_t^{3/2} N^2.               (6.36)
```

Dividing by `2 p_t N d_n >= 2 c_0 eta p_t^2 N^3` and averaging gives

```text
|(II)| <= C_L Gamma / (sqrt(2) c_0 eta sqrt(p_t) N).   (6.37)
```

For `(I)`, split `Delta L_n = R_n - Delta A_t` with
`R_n = (D_{A_n} - p_t N I) + H_n`. Entrywise,

```text
|(R_n phi_n)_v| <= 2(|d_n(v)-p_t N| + deg_{H_n}(v)) <= C Gamma p_t N,
|<a_v,phi_n>| <= ||a_v||_1 ||phi_n||_infty <= 5 p_t N,   (6.38)
```

so the `R_n` part contributes `O(Gamma/(eta N))`. The defect part uses
`(-Delta A_t phi_n)_v = -<a_v,phi_n>`, hence

```text
(I)_defect = (1/(2 p_t N)) a_v^T B_phi a_v,
B_phi = (1/L) sum_n phi_n phi_n^T / d_n.             (6.39)
```

**Lemma 6.5 (`B_phi` bound).** Let

```text
B_phi = (1/L) sum_n phi_n phi_n^T / d_n.
```

On the active epoch event, with `d_n >= c_0 eta p_t N^2` and
`||Delta L_n||_op <= C_L Gamma p_t N`, we have

```text
||B_phi||_op
  <= (C/(p_t N)) ( Gamma/eta
      + sqrt(N log N/(q L)) + N/(q L) + 1/(eta N) ).   (6.41)
```

**Proof.** Since `L_n 1 = 0`, `T_0 1 = 0`, and `phi_n = Pi_perp s_n`, the exact
`P_n` equation gives

```text
E[phi_{n+1}phi_{n+1}^T - phi_n phi_n^T | F_n]
  = -(q/(2d_n))(L_n phi_n phi_n^T + phi_n phi_n^T L_n)
      + (2q/d_n) Pi_perp diag(d_D) Pi_perp.             (6.42)
```

The `J` term drops because `Pi_perp J Pi_perp = 0`. Summing (6.42), dividing by
`q p_t N L`, and using `L_n = T_0 + Delta L_n` with `T_0 phi = p_t N phi` gives

```text
B_phi
  = -(phi_{t'}phi_{t'}^T - phi_t phi_t^T)/(q p_t N L)
      + M^{phi phi}/(q p_t N L)
      + (2/(p_t N L)) sum_n Pi_perp diag(d_D) Pi_perp / d_n
      - (1/(2 p_t N L)) sum_n (Delta L_n phi_n phi_n^T
          + phi_n phi_n^T Delta L_n)/d_n,                (6.43)
```

where `M^{phi phi}` is the matrix martingale of the `phi_n phi_n^T` increments.
The four terms are bounded as follows.

1. **Boundary.** `||phi_n||_2^2 = N(1-mu_n^2) <= N`, so
   `||phi_{t'}phi_{t'}^T - phi_t phi_t^T||_op <= N`, contributing
   `1/(q p_t L)`.

2. **Martingale.** A vertex flip changes `phi_n phi_n^T` by a rank-two matrix with
   operator norm `O(sqrt(N))`, and the predictable quadratic variation has operator
   norm `O(q L N)`. Matrix Freedman gives
   `||M^{phi phi}||_op <= C sqrt(q L N log N)`, contributing
   `C sqrt(N log N/(q L))/(p_t N)`.

3. **Diagonal term.** `||diag(d_D)||_op <= max_v d_D(v) <= 2 p_t N`, so
   `||Pi_perp diag(d_D) Pi_perp||_op <= 2 p_t N`. With `1/d_n <= 1/(c_0 eta p_t N^2)`,
   this contributes `O(1/(eta p_t N^2))`.

4. **`Delta L` term.** Since `||phi_n phi_n^T||_op <= N`,
   `||Delta L_n phi_n phi_n^T + phi_n phi_n^T Delta L_n||_op <= 2 C_L Gamma p_t N^2`.
   With `1/d_n <= 1/(c_0 eta p_t N^2)`, this contributes
   `C_L Gamma/(c_0 eta p_t N)`.

Combining the four bounds gives (6.41). At `L = N^{5/3}`, the bracket is
`Gamma/eta + N^{-1/3} sqrt(log N)/sqrt(q) + N^{-2/3}/q + 1/(eta N)`, so the
`sqrt(N log N/(qL))` term is the same `N^{-1/3}` order as `Gamma/eta`.

Since `||a_v||_2^2 <= 2 p_t N`, the defect contribution is at most
`||B_phi||_op`, which by (6.41) is
`O((Gamma/eta + sqrt(N log N/(qL)) + N/(qL) + 1/(eta N))/(p_t N))`; relative to the
degree scale `1/N` this is
`O(Gamma/eta + sqrt(N log N/(qL)) + N/(qL) + 1/(eta N))`, with no `sqrt(N)` loss. Thus the `z_n(v)` drift is controlled at
the target row-sum scale `O((Gamma/eta + delta_N)/N)`, with **no `sqrt(N)` loss**.
The scalar martingale is controlled by Freedman plus a union bound over `N` vertices,
and the degree recursion closes at the same `N^{-1/3} sqrt(log N)` rate.

**Audit status (agy).** Lemmas 6.3 and 6.4 were confirmed line by line, and the
pointwise Cauchy-Schwarz fix (6.36)-(6.41) was confirmed to remove the `sqrt(N)` loss.
The only missing piece is to record Lemma 6.5 as a standalone estimate; it is not yet
in Lemma 6.4. No circularity: `B_phi` uses only the epoch-`k` invariant.

The exact algebra of Lemma 6.3 is formalized in `EJP/P25_EJP1465/SpinProduct.lean`:
`deltaL_mul_Q`, `hadamard_rankOne`, and the row-sum bound `rowSum_deltaL_Q_le`.

## 7. What is proved and what remains

Derived above, modulo standard concentration:

1. The exact one-step deletion law and the density evolution (binomial,
   state-independent).
2. The exact telescoping decomposition into scalar contraction, operator-norm edge
   bias, and single-step martingale.
3. The operator-norm edge-bias lemma (Lemma B.2), with the deleted-edge contribution
   handled in operator norm rather than pointwise.
4. The operator-norm martingale bound (Matrix Freedman).
5. The Gronwall recursion and the `N^{5/3}` epoch length, giving `gamma_N -> 0`.

The direct route in Section 6 now closes the operator-norm and degree recursions,
subject to recording the auxiliary `B_phi` bound as a standalone lemma. Its inputs are:

> **Lemma C.1 (Laplacian comparison).** On the good event,
> `||L_{A_n} - p_t N (I-J/N)||_op
>   <= C (gamma + tilde gamma + Delta p/(eta p_t)) p_t N`
> uniformly for `n` in the epoch.

> **Lemma C.2 (inversion of `T_0`).** On `J^perp`, `Q |-> T_0 Q + Q T_0` has inverse
> (6.13), with norm at most `3/(2 p_t N)`; the kernel is the common mode `J`.

> **Lemma C.3 (spin-product martingale).** With `M^{A_tQ}` as in (6.9),
> `||M^{A_tQ}||_op <= C sqrt(q L p_t^2 N log N/eta)` with probability `1-N^{-c}`.

> **Lemma C.4 (parallel degree closure).** The row-sum telescoping (6.33)-(6.38)
> propagates `tilde gamma_k` with the same `N^{-1/3}` rate as `gamma_k`, using the
> pointwise Cauchy-Schwarz bound (6.36)-(6.37) and the `B_phi` bound (6.41).

> **Lemma C.5 (proposed: Hadamard commutator).** The bound (6.24) for `C_H` in (6.23),
> via Lemma 6.3. This is now a rank-one estimate, not a general Schur inequality.

> **Lemma C.6 (proposed: 1-point telescoping).** The bound (6.32) for `T_1` in (6.16),
> via Lemma 6.4.

Lemmas C.5 and C.6 were confirmed by the audit, and the pointwise degree fix removes
the `sqrt(N)` loss in C.4. The direct route therefore replaces Lemma B.1 and the
coalescing-walk machinery, modulo the explicit `eta` constants and the standalone
`B_phi` lemma (6.40)-(6.41).

Two technical points still need care:

* **Dynamic graph.** The graph changes during the epoch. Use a stopping time: let
  `tau` be the first time the invariant fails. Before `tau`, the graph at every time in
  the epoch is within `O(Delta p)` of the epoch-start graph, so the Laplacian
  comparison (6.11) applies with `gamma + tilde gamma + O(Delta p/(eta p_t))`. The
  bootstrap then shows `P(tau <= t_K) = o(1)`.
* **Near-boundary handoff.** Part B only runs while `p_n >= eps` and `Z_n^min >= eta N`.
  When `tau_bdry` is reached, stop and apply the deterministic Part C bridge
  (`EJP/P25_EJP1465/NearBoundary.lean`) together with the vertex-edge-loss estimate.
  The operator-norm invariant is not needed in the boundary regime.

## 8. Numerical sanity check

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

## 9. Next steps

1. Write Lemma 6.5 (`B_phi` bound) as a standalone estimate and recheck the explicit
   `eta`/`p_t` constants in the degree recursion.
2. Extend `EJP/P25_EJP1465/SpinProduct.lean` from the exact algebra and row-sum bound
   toward the `C_H`/`T_1` and `B_phi` estimates.
2. Close the parallel degree recursion (6.16)-(6.17) and the dynamic-graph stopping
   time at fixed `eta`.
3. Combine Part B with the deterministic Part C bridge and the vertex-edge-loss
   estimate to obtain `NoDenseDisconnection`.
4. Only then consider a Lean specification of the operator-norm invariant; the current
   Lean artifact covers the deterministic Part C core.

## 10. Lean formalization status (cut bound and epoch induction)

### 10.1 Nested good-graph schedule (Gemini audit, after the first cut/induction commit)

The first induction used a single fixed `GoodGraph N gamma gamma_t` in
`OneEpochBootstrapProp`. The Gemini audit flagged that this cannot be proved under an
expanding Gronwall recursion: starting at the fixed envelope, one epoch produces a
larger defect. The interface now uses a nested schedule:

* `GoodGraphSchedule N gamma_s gamma_ts`: `gamma_s k <= gamma_s (k+1)` and
  `gamma_ts k <= gamma_ts (k+1)`, giving `G_k subset G_{k+1}` via
  `GoodGraph.mono`.
* `GoodGraphEnvelope N gamma_max gamma_t_max gamma_s gamma_ts K`: the schedule stays
  below the outer envelope up to epoch `K`, giving `G_K subset G_max` and hence
  `not G_max subset not G_K`.
* `OneEpochBootstrapProp` is now indexed by `k`: from `G_k` and outside the fixed
  stopping region (defined by the outer envelope), one epoch lands outside `G_{k+1}`
  with mass at most `err N`.
* `massOf_bad_le_epochs` proves the nested union bound
  `mass(K^{K L N} s0) (not G_K) <= K * err N`.
* `chain_dense_le_epoch_bound` uses the envelope inclusion to replace `not G_K` by
  the fixed outer bad region `not G_max`.

The earlier fixed-envelope statement is not used anywhere now; it would have been a
dead end for the eventual proof of the epoch hypothesis.

### 10.2a Tail bridge formalized

Following the Gemini audit, the tail bridge is now proved:

* `iterateKernel_stopped_le_of_not_mem` (in `Lib/Probability/StoppedKernel.lean`):
  pointwise dominance of the stopped kernel by the original kernel off `stop`.
* `coupledChain_notAbsorbed_delLt_le`: truncated unabsorbed coupled mass is at most
  the binomial lower tail.
* `massOf_stopped_compl_le_binom_lower_tail`: the stopped-kernel mass outside `stop`
  is at most the binomial lower tail below `(1 - eps) C(N,2)`.

The proof uses the existing coupling invariants (`coupled_support_edges_add_deletions`)
and the exact deletion-count bound `notAbsAt_mass_le_binom`. The remaining analytic
input is the lower-tail decay `sum_{k < (1-eps)C(N,2)} binomProb T (1-q) k -> 0` when
`(1-q) T >= (1-eps/2) C(N,2)`, which follows from the existing
`EJP.Lib.Probability.binom_lower_tail_le`.

### 10.2 Gemini audit of the tail/limit step

Gemini flagged that the earlier plan `K L N >> N^2` to force `survProb -> 0` is wrong:
it blows up the Gronwall prefactor `exp(C K L N / (eta eps N^2))`. At the required
horizon `K L N = Theta(N^2)`, `survProb` converges to a positive constant. The
recommended fix is to choose `K(N)` with
`(1-q) K L N in [(1 - eps/2) C(N,2), C(N,2)]` (keeping the Gronwall constant
`O_{eps,eta}(1)`) and bound the tail by the binomial lower tail, not `survProb`.
The generic tail comparison `massOf_stopped_add_le` is now formalized.



The deterministic cut bound and the multi-epoch stopped-kernel induction are now
formalized, `sorry`-free and axiom-free, in:

* `EJP/P25_EJP1465/EpochCut.lean`:
  * `cut_card_ge_of_goodGraph`: a good graph at density `p >= eps` has at least
    `(eps/8) N |S|` cut edges across every `S` with `|S| <= N/2`. The proof uses the
    degree-regularity lower bound on the degree sum and the spectral upper bound on
    the internal-edge quadratic form `1_S^T (A - pJ) 1_S`; no expander mixing lemma
    is needed.
  * `connected_of_goodGraph_dense`: a good graph at density `p >= eps` is connected.
    The smaller side of a component cut has no cut edges, but the min-degree bound
    makes it large and the cut bound forces positive cut size.
* `EJP/Lib/Probability/StoppedKernel.lean`:
  * `massOf_iterate_le_stopped`: finite-horizon first-entry comparison for a kernel
    frozen on a stopping set. The bad region contributes mass `<= 1`, the near region
    contributes `<= C_b`, and the zero region contributes `0`. The proof is a direct
    induction on the horizon; no strong Markov property is used.
* `EJP/P25_EJP1465/EpochInduction.lean`:
  * `massOf_bad_le_epochs`: after `k` epochs of length `L N`, the stopped kernel has
    mass at most `k * err N` on `neg GoodGraph`.
  * `massOf_chain_dense_zero_of_sparse`,
    `massOf_chain_dense_zero_of_absorbed_notMem`,
    `massOf_chain_dense_zero_of_stop_notBad_notNear`: the deterministic zero-region
    facts (sparsity is forward-invariant; absorbed non-dense-disconnected states are
    fixed).
  * `chain_dense_le_epoch_bound`: the finite-horizon bound
    `P(D_N after K epochs) <= K * err N + C sqrt(eta) + err N`.

`OneEpochBootstrapProp` was corrected: its target set is now `neg GoodGraph`, not
`neg GoodGraph and not bootstrapStop` (the latter was empty because `neg GoodGraph`
is itself in the stopping region). Since the stopped kernel freezes on `neg GoodGraph`,
the endpoint mass is exactly the mass that ever leaves the good region during an epoch.

Remaining for the unconditional `NoDenseDisconnection`: the tail/absorption-time
estimate (the mass still outside the stopping region after `K(N)` epochs tends to zero
when `K(N) * L(N) >> N^2`) and the numerical choice `K(N) * err N -> 0`, `eta -> 0`.
These are analytic inputs, not new graph-theoretic or martingale content.

## 10.7 Lean roadmap for Part B (Gemini brainstorm, 2026-12-09)

**Do not bypass the spin-product route.** Bounding `||A_{n+1} - p_{n+1}J||` directly
from the deletion process fails because the expected deletion matrix
`D_n/d_n = A_n o (J - P_n)/(2d_n)` has `Theta(1)` spatial correlation with `s_n`; the
epoch time-average of `P_n` is essential. Coalescing random walks are strictly heavier
in Lean (dual process + blocking + `O(N^2)` union bound).

**Keep `MatrixFreedmanStatement` as the single external concentration interface.**
Matrix Azuma on the deletion martingale gives `O(sqrt L) = O(N^{5/6})`, too weak; Matrix
Freedman gives `O(sqrt(Delta p N log N)) = O(N^{1/3} sqrt(log N))`. Scalar Freedman is
the `1 x 1` specialization (or a short mgf proof), and vector Freedman for
`M^{(mu phi)}` is its `(N+1) x (N+1)` Hermitian dilation.

**Audit of (6.41) and (6.29).** The scalings are correct, with two fixes:

* Conjugate the `P_n` drift by `Pi_perp = I - J/N` to kill `mu_n` cleanly. The exact
  identity has the `1/(q p_t N L)` factor only on the boundary and martingale terms;
  the diagonal and `Delta L` terms carry `1/(p_t N L)`.
* The martingale jump is `O(sqrt N)`, the predictable quadratic variation is
  `O(q L N)`, and Matrix Freedman gives
  `O(sqrt(q L N log N) + sqrt N log N)`; the Bernstein linear term
  `sqrt N log N/(qL)` is absorbed by the boundary term `N/(qL)`.

**Dynamic stopping time: use Option B (one-step drift + Matrix Freedman on the
`L`-step path space + deterministic bootstrap).** Do not union-bound over the `L` steps
and do not add a separate supermartingale. Two Lean-critical points:

* `stoppedStep` already freezes on `bootstrapStop`, so every increment is zero after
  the stopping time. Work with the **unnormalized** sum
  `S_phi = sum_{n<L} 1_{n<sigma} phi_n phi_n^T/d_n`; the boundary term `2/(q p_t)` is
  then independent of `sigma`, and every summed drift/variance term is monotone in
  `sigma <= L`.
* Deleted degrees are monotone in time, so one endpoint bound on `deg_{H_L}(v)`
  controls `max_{n<=L, v} deg_{H_n}(v)` without a second stopping time.

**Recommended Lean dependency order.**

1. `EJP/Lib/Probability/PathPMF.lean`: path-space adapter
   `pathPMF K L s0 : PMF (Fin (L+1) -> alpha)` and the kernel-level wrapper
   `matrixFreedman_of_kernel`, so downstream files never touch
   `MeasureTheory.condExp`/`Filtration`.
2. `EJP/P25_EJP1465/SpinDrift.lean`: exact one-step conditional drifts for `stepPMF`
   (adjacency, `phi phi^T`, `mu phi`, row sums). Unconditional finite-sum algebra.
3. `EJP/P25_EJP1465/EpochMartingales.lean`: the path event `EpochConcGood` bundling
   the five concentration bounds (deletion matrix, deleted degrees, `phi phi^T`
   martingale, `mu phi` martingale, row-sum scalar martingales), and
   `massOf_not_epochConcGood_le <= err N`.
4. `EJP/P25_EJP1465/EpochDeterministic.lean`: deterministic path closure
   `endpoint_goodGraph_of_epochConcGood`, feeding the Gronwall inequality.
5. `EJP/P25_EJP1465/EpochStep.lean`: push the concentration bound along the endpoint
   projection to discharge `OneEpochBootstrapProp` conditionally on
   `MatrixFreedmanStatement`.

**Nested schedule formulas.** Use one shared schedule
`gamma_s(N,k) = gamma_ts(N,k) = g(N,k)` and symmetric outer envelope
`gamma_max = gamma_t_max = 1/8`. With
`L(N) = floor(N^{5/3})`,
`K(N) = ceil((1 - eps/2) C(N,2) / ((1-q) L(N)))`,
`Delta p_N = 2(1-q) L(N)/N^2`, and `delta_N = N^{-1/3} sqrt(log N)`, set

```text
g(N,k) = (1/N + (B/A) delta_N) (1 + A Delta p_N)^k - (B/A) delta_N,
```

where `A, B` are the explicit multiplicative/additive Gronwall constants. Then
`g(N,0) = 1/N` matches `balancedInit` (whose spectral defect is `||A-J|| = 1`),
`g(N,k) <= g(N,k+1)`, the Gronwall step holds with equality, and
`g(N,K(N)) <= e^A (1/N + (B/A) delta_N) -> 0`, so `g <= 1/8` eventually.
Choosing Freedman thresholds at `t = C sqrt(3 V log N)` gives `err(N) = C_0/N`
after the `N`-vertex union bound, hence `K(N) err(N) = O(N^{-2/3}) -> 0`.

**Highest-risk step.** The `PathPMF.lean` adapter between the discrete
`PMF`/`iterateKernel` chain and `MatrixFreedmanStatement`'s measure-theoretic
filtration signature. Build `matrixFreedman_of_kernel` first and verify it with
`#print axioms`; once it compiles, the rest is finite-sum linear algebra.
