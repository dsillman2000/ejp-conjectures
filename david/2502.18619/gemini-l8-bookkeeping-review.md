# Gemini review: L8 and the bookkeeping to closed conjectures

Provenance: Gemini chat (model picker "Deeper analysis" = Neon), 2026-12-10,
<https://gemini.google.com/app/d675791ff43a21e6>. Full response 21,416 characters,
captured from the chat's Copy button. This file is a structured digest, with the
answer's formulas kept verbatim; consult the chat for the full text.

## (A) L8: exact decomposition proposed by Gemini

With `p_n = d_n/C`, `C = C(N,2) = N(N-1)/2`, `A = p_n(J-I) + E_A`,
`S = diag(σ)`, `σ = μ 1 + φ`, `⟨φ,1⟩ = 0`:

```
A_D = (1/2) p_n (1-μ_n^2) J - (1/2) p_n μ_n (1 φ^T + φ 1^T)
      - (1/2) p_n φ φ^T + (1/2)(E_A - S E_A S)
```

The `φφ^T` term is **not needed** in L8, because `⟨δ_v, (φφ^T) 1⟩ = φ_v ⟨φ,1⟩ = 0`
directly. Writing `z_v = (A_D 1)_v`, the answer's identity is

```
z_v - (d_n/C)(N-1) = -(1/2) p_n N (μ_n φ_n)_v + Y_v
                     + (1/2N)(φ^T E_A φ + 2 μ 1^T E_A φ),
Y_v = (1/2)((E_A - S E_A S) 1)_v.
```

Multiplying by `(1-q)/d_n` and summing gated steps gives the four-part decomposition

```
sum_n 1{n<τ} (1-q)/d_n (z_v(n) - (d_n/C)(N-1))
  = -(1-q)/(N-1) sum_n 1{n<τ} (μ_n φ_n)_v                  (i) μφ coordinate v
    + sum_n 1{n<τ} (1-q)/d_n Y_v(n)                        (ii) Y_v / rowZ telescoping
    + sum_n 1{n<τ} (1-q)/(2 N d_n) (φ^T E_A φ + 2 μ 1^T E_A φ)  (iii) global E_A residual
```

### Normalization check

The answer contains a warning that `StoppedEpochDriftControl` should subtract
`(d_D(n)/C)(N-1)` rather than `(d_n/C)(N-1)`, where `d_D(n) = (1/2) 1^T A_D(n) 1`.
On the complete graph this is a slip: `d_D(n) = N^2(1-μ^2)/4 = d_n`, so the current
definition (subtracting `(d_n/C)(N-1)`) is already the correct centering, and the
answer's displayed identity above is consistent with it. The parenthetical must be
checked carefully before changing any Lean definition.

### Constants and scales (answer)

- (i) μφ coordinate term: no new Freedman tail is needed. Since `w = μ φ ⟂ 1`,
  `‖w‖_∞ ≤ ‖w‖_2 = ‖1 w^T + w 1^T‖_op / √N`, so the existing rank-two `eventMuPhi`
  bound gives an `O(N^{-1/2})` per-coordinate bound, smaller than `Δ_d`.
- Endpoint term: `|μ_n φ_v(n)| ≤ 2γ_t`, telescoping gives `≤ 8(1-q)/q`.
- Deterministic `E_A φ` term: use **row-wise ℓ1–ℓ∞ duality**,
  `|(E_A φ)_v| ≤ ‖(E_A)_{v,·}‖_1 ‖φ‖_∞ ≤ 4(1+γ)p_n(N-1)`, giving
  `≤ 4(1+γ)γ_t Δp N`. Do **not** use the ℓ2 operator norm: it loses `√N` and cannot
  close `Δ_d ~ Δp N`.
- `P_⊥ z` term: `|(P_⊥ z)_v| ≤ 2(1+γ)p_n(N-1)`, giving `≤ 4(1+γ)Δp`.
- (ii) `Y_v` term: exact drift with pure damping rate `-2q/N`, summation by parts,
  `|Y_v| ≤ γ p_n N`; endpoint/residual bounds `O(γ + 1/(q p_min N) + γ Δp/(q p_min))`.
- (iii) global `E_A` residual: `≤ (1/2)(γ + 2γγ_t) Δp N`.

### Pitfalls flagged

1. ℓ1–ℓ∞ row bound instead of Cauchy–Schwarz (else √N loss).
2. Post-stopping endpoint `X_{τ∧L}`: `GoodGraph` holds only for `n < τ∧L`; bound the
   endpoint from the previous state plus the last increment.
3. Zero-denominator guard: carry `d_n ≥ 1` from `¬ bootstrapStop`.

### Formalization order recommended

1. `discRowSum_decomp` (single-step row-sum identity).
2. `holder_row_EA_bound` (`|(E_A v) ⬝ x| ≤ ((2+γ)p(N-1))‖x‖_∞` on `GoodGraph`).
3. `gated_muPhi_coord_le` (contract the μφ identity with `e_v`, use the rank-two
   `eventMuPhi` bound).
4. `gated_rowZ_le` (rowZ drift identity + `sum_stoppedIncrement_eq` + summation by
   parts + `eventRowZ`).
5. `stoppedEpochDriftControl_sharp` (bundle L7's component (1) and L8.1–L8.4 on
   `PhiPhi ∩ MuPhi ∩ RowZ` good events).

## (B) Bookkeeping to closed conjectures

### Wiring

- **Do not add a sixth bad event.** Keep the five events and feed the **pathwise**
  `stoppedEpochDriftControl_sharp` into `epochConcGoodMassBound_of_five_freedman_support`.
  `mass_epochDrift_le_deltaP` is a diagnostic, not an input.
- Reconcile scaled/unscaled martingales by passing `tP := c_φ^{-1} t_φ`,
  `tM := c_μ^{-1} t_μ` (or redefine the events directly on the scaled differences).
- Suggestion: parameterize `epochConcGoodMassBound_of_five_freedman_support` directly
  by `(t_φ, t_μ)` and derive `StoppedEpochDriftControl` internally.

### Operator Gronwall

Inside an epoch, `p_n ≥ p_s - L/C` deterministically (at most one edge deleted per
step; note `L/C`, not `L(1-q)/C`). On `EpochConcGood`:

```
γ_{s+1} = (γ_s + β_s)/(1 - α_s),  α_s = L/(p_s C) ≤ L/(η C),
β_s = max(δ_A/(p_s N), δ_d/(p_s(N-1))).
```

Concrete schedule suggested:

- `γmax = γtmax = 1/8` initially, but see the coupling warning below.
- `η = min(ε/2, (δ/(4 C_bdry))^2)`.
- `L = ⌊N^{3/2}⌋`, `K = ⌈C/L⌉ = Θ(√N)`.
- `err = 12 N^{-14}` (five tails at `15 log N`), so `K err = O(N^{-13.5})`.
- `γ_0 = N^{-1/4}`.
- **Coupling warning:** the `γ_t` term accumulates as `Σ_s C_det γ_{t,s} L/(p_s C)
  ≤ 2 C_det γ_{t,max}/η`. If `γtmax` is chosen independently of `η`, this violates
  `γ_K ≤ γmax`. The answer recommends
  `γtmax = Θ(η e^{-C/η})` (after fixing `η`), or more generally small enough that the
  accumulated `γ_t` term is at most `γmax/4`.
- With these choices `K err + binomial tail + C_bdry√η + err < δ` eventually.

### NearBoundaryExit

Sketch in the answer: split the first exit into (1) sparse exit `d_τ ≤ ηC`, where
`Δd_n ≤ 0` keeps the graph non-dense forever, and (2) opinion-imbalance exit
`|μ_τ| > γtmax` with `d_τ > ηC`; run a second stopping time at
`|μ| ≥ 1 - √η`, then bound the remaining deletions by `O(√η d_τ)`, below the cut
margin, and apply `nearBoundary_connected_of_deletions`.

### External input

Keep `External.DiscreteMatrixFreedmanStatement` as an explicit `Prop`. Mathlib lacks
Lieb concavity/`Matrix.exp` machinery for Tropp's theorem. No other external input is
needed: scalar Freedman is the `Fin 1` case, and the `t=0` Erdős–Rényi initialization
also follows from Matrix Freedman on the independent edge variables.

### Interface risks (verbatim table)

| Risk | Impact | Fix |
|---|---|---|
| `γtmax` coupling in Gronwall | accumulated `γtmax/η` violates `γmax` | choose `γtmax = Θ(η e^{-C/η})` after `η` |
| `d_n/C` vs `d_D/C` in `StoppedEpochDriftControl` | alleged `Θ(Δp N)` residual | check: complete graph gives `d_D = d_n`, so the current `d_n/C` centering is correct; the answer's parenthetical is a slip |
| ℓ2 vs ℓ1–ℓ∞ in L8 | √N loss in `Δ_d` | row-wise `ℓ1–ℓ∞` bounds |
| unscaled vs scaled thresholds | rescaling glue | parameterize by `(t_φ,t_μ)` and derive the drift control internally |

## Correction found while implementing step 1

The answer's displayed row-sum identity is exact and is now formalized as
`discRowSum_decomp` (numerically checked on random graphs). Its parenthetical
normalization warning about `d_D/C` is a slip: the complete graph gives
`d_D = d_n`, so the current `(d_n/C)(N−1)` centering in `StoppedEpochDriftControl`
is correct.

However, the answer's coefficient in the L8 term (i),
`-(1-q)/(N-1) sum (mu_n phi_n)_v`, is **not** the coefficient of the exact identity.
From `discRowSum_decomp` the term is
`-(1/2)(1-q)N sum (p_n/d_n)(mu_n phi_n)_v`, which is exactly
`-N` times the left-hand side of the muphi drift equation (6). Therefore

```
(i) = -N * c_mu * B_v = -((1-q)/q) * B_v,
```

where `B_v` is the full bracket of `sum_muPhi_drift_eq` (endpoint + martingale +
δL + Q). This is `O(1)` (endpoint and Q terms), which is `<= O(Δ_d)` for the
`L = N^{3/2}` schedule, so it is harmless, but step 3 must use this exact
coefficient rather than the answer's `(1-q)/(N-1)`.

## Further implementation notes (steps 3–5)

- **The `(i)` term feeds the sharp `S` bound, not a `N`-loose one.** The exact identity
  gives `(i) = -N * S` with `S = sum gated ((1-q)p/(2d))(mu phi)`. The drift equation
  gives `S = c_mu B`, so the natural bound on `|(i)| = N|S|` is `N c_mu (4 + ...)`. Step 3
  must therefore be stated with the **natural** `1/N` factors on E/M/R/Q; the first
  version of `abs_sum_gated_muPhi_le` was `N` times too loose. The sharpened
  `abs_sum_gated_muPhi_le_sharp` fixes this.
- **The `R_i` term needs the row-l1 bound of `Delta L`, not the operator norm.**
  `Delta L = E_D - E_A`; its row l1 mass is `O((1+gamma_t)pN)`, so
  `|(Delta L phi)_i| = O((1+gamma_t)pN)`, and after `1/d = O(1/(pN^2))` the per-step
  contribution is `O((1+gamma_t)/(N eta))`. The operator/`l2` route
  `||Delta L|| * ||phi||_2` loses a factor `sqrt(N)` (or `N` if `||phi||_2 <= 2N`), which
  makes `Delta_d` too large for the Gronwall.
- **The six-event infrastructure is the intended B.2 wiring.** `EpochSixEvent.lean`
  already provides `epochConcGoodMassBound_of_six` with a sixth `bZ` gated edge-bias
  event, and `EpochGatedBound.lean` defines `GatedDriftEvent`/`GatedEpochDriftMassBound`.
  So contrary to the advice in the answer, the repo's design **does** add a sixth event
  for the B.2 replacement; `mass_epochDrift_le_deltaP` supplies its mass bound. The
  five-event teleology's `M` event is coordinatewise, while the L7 assembly needs the
  rank-two matrix event; the six-event `bZ` route avoids changing `evMuPhi`.
- **Schedule caveat for `Delta_d`:** with `Delta_d = O(L/N)` (the crude deterministic
  `Y_v`/`E_A` sums plus the sharp `mu phi` term), the degree Gronwall accumulation is
  `K Delta_d/(pN)`. At `L = N^{3/2}`, `K = N^{1/2}`, this is `O(1/p)` per unit `N`, so the
  degree error may need the sharper rowZ telescoping from the answer, or a different
  `L`, before the final numerical smallness can be closed. This is the remaining
  bookkeeping risk.

## Independent check notes

- The complete-graph computation confirms the current `StoppedEpochDriftControl`
  centering: `z_v - (d_n/C)(N-1) = -(1/2)pN(μφ)_v`.
- The `L = N^{3/2}` schedule is compatible with the L7 hypothesis `L ≥ 64 log N`.
- The binomial-tail term in `hMain` tends to zero only when the dense threshold
  `ε` exceeds the deletion probability `1-q` (i.e. `ε > q`); this should be checked
  when instantiating the schedule, since `NoDenseDisconnection` is quantified over all
  `ε > 0`.
