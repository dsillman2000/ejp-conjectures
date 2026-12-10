# Gemini review: next step to close the conjectures

Provenance: Gemini chat (Neon High), 2026-12-10,
<https://gemini.google.com/app/d675791ff43a21e6>. Full response 21,881 characters,
captured via the chat's Copy button. This file is a structured digest of the technical
content; consult the chat for the full text.

## Verdict: `Δd` is the single true blocker

Two separate terms in the current `Δd` prevent the Gronwall from closing for **any**
epoch length `L`:

1. **The two inhomogeneous `O((1−q)L/N)` terms** (the `8(1−q)(1+γ_t)L/(εNη)` and
   `20(1−q)(2+γ_t)L/(Nη)` terms). Across the dense phase, the total number of deleted
   edges is `K L(1−q) = Θ(N²)` independent of `L`, so
   `K·((1−q)L/N)/(pN) = Θ(1/(εη))` is **invariant under changing `L`**. Option (b)
   (changing the schedule) is a dead end.
2. **`t_μ√N`**: with `t_μ = Θ(√((1−q)²L log N/(qN)))`, `t_μ√N = Θ(√(L(1−q)logN))` and
   `K t_μ√N/(pN) = Θ(√(K log N)/p) → ∞` for every `K ≥ 1`.

Every term in `ΔA` already closes the Gronwall: the `O(L/N)` terms carry a homogeneous
factor `γ` or `γ_t`, and the inhomogeneous terms are `O(1)` or `O(L/N²)`.

## Priority order

1. **Bottleneck #1: sharpen `Δd`** (remove `t_μ√N` and the two inhomogeneous `O(L/N)`
   terms). Everything in the Gronwall/schedule is blocked until this lands (~350–500
   lines Lean).
2. **Bottleneck #2: `NearBoundaryExitProp`** (genuine probabilistic argument, ~400–600
   lines).
3. **Mechanical #3: six-event (or three-event) wiring + `hGronwall` bridge** (~150–250
   lines).
4. **Mechanical #4: schedule/asymptotic instantiation** (~250–400 lines).

## Fixing `Δd`

### (i) Replace `t_μ√N` by the coordinatewise `μ φ` tail

Use the scalar (`d = 1`) Freedman tail for `evMuPhi` and a `Fin N` union bound. The
one-step conditional variance is `O(q/(ηN))`, and the scaled variance over `L` steps is
`O((1−q)²L/(qηN))` (the existing `norm_sum_scaled_incMuPhi_sq_le_cubic`, rescaled).
The resulting coordinate tail is

```
t_{μ,coord} = O( √((1−q)² L log N/(qηN)) + ((1−q)/q) log N ),
```

and `K t_{μ,coord}/(pN) = O(N^{-1/4}√logN) → 0` at `L = ⌊N^{3/2}⌋`. The rank-two matrix
event is what introduced the `√N` loss; the coordinatewise `evMuPhi` is the right object
for L8.

### (ii) Constant-rate Duhamel on `W_v(n) := (E_A(n) φ_n)_v`

Both inhomogeneous `O(L/N)` terms come from the crude bound `|W_v| ≤ (2+γ_t)pN` (in
`abs_sum_gated_Y_le` and in the `R_i` term of `abs_sum_gated_muPhi_le_sharp`). `W_v`
satisfies the exact linear recursion

```
W_v(k+1) = (1 − λ_k) W_v(k) + R_v(k) + ξ_v(k+1),
λ_k = q p_k N/(2d_k) ≈ 2q/(N(1−μ_k²)),
```

with homogeneous residual
`|R_v(k)|/λ_k ≤ (2γ_t(2+γ_t) + γ√(2+γ_t)/√ε) p_k N + 4(1−q)(2+γ_t)/q`.
**Do not telescope `σ_v W_v` directly** (the rowZ route): its drift contains a quadratic
term `+q W_v²/(2d_n)` which is not small. `W_v` itself has zero quadratic term.

Freeze the predictable rate at the epoch start,
`λ_0 = 2q/(N(1−μ_0²))`, `r = 1−λ_0`, and use the Duhamel expansion
`W_v(n) = r^n W_v(0) + ∑ r^{n-1-k}((λ_0−λ_k)W_v(k) + R_v(k)) + M_v^{(n)}`.
Control the three errors with:

- a `μ`-stability event `|μ_k−μ_0| ≤ δ_μ = 10√(L log N/N²)` (scalar Freedman + `Fin L`
  union bound, mass `≤ 2LN^{-16}`);
- the Duhamel martingale `M_v^{(n)}` with `V_W = O(p_0 N/(qη))` and threshold
  `t_W = C√(p_0 N log N/(qη)) + C log N` (`Fin N × Fin L` union bound, mass
  `≤ 2LN^{-16}`);
- the geometric sum `∑_{n<L} r^n ≤ 1/λ_0 ≤ N/(2q)`, so the initial transient contributes
  `O((1−q)/(qη))`, **independent of `L`**.

Result:

```
Δd_sharp = O((1−q)/(qη)) + t_{μ,coord}
  + C_d(ε,η) (γ + γ_t + δ_μ + t_W/(p_0 N)) (1−q)L/N
  + O((1−q)L/(εηN²)).
```

This has the same Gronwall-closing structure as `ΔA`. No change to `GoodGraph` or
`notStopped` is needed.

## Wiring

- Define `bZ := ¬ StoppedEpochDriftControl q L ΔA Δd_sharp` (the **whole** control, both
  components).
- `hTele` is a short wrapper around `epochConcGood_of_stopped_incA_incDegH`:
  `¬ evA → ¬ evDegH → ¬ bZ → EpochConcGood`.
- `hMass`: `mass(badDrift) ≤` the sum of the (sharp) `phiMat`, `muPhiMat`/`muPhiCoord`,
  `E_μ^c`, `E_W^c` tails; total `≤ 10N^{-14}` at `L = N^{3/2}`.
- A `epochConcGoodMassBound_of_three` using only `(evA, evDegH, bZ)` is cleaner than
  fitting the drift into the six-event slots.

## Gronwall bridge and schedule

On `EpochConcGood`, `‖E_A(n)‖ ≤ γ_s p_{t_s}N + δ_A`,
`‖E_D(n)‖∞ ≤ γ_{t,s}p_{t_s}N + δ_d`, with `δ_A = t_A + ΔA`, `δ_d = t_D + Δd_sharp`,
and `p_n ≥ p_{t_s}(1−α)`, `α = L/(εC) = 2L/(εN(N−1))`. Dividing by `p_nN` gives

```
‖E_A‖/(p_nN) ≤ (γ_s + δ_A/(εN))/(1−α),
‖E_D‖/(p_nN) ≤ (γ_{t,s} + δ_d/(εN))/(1−α).
```

Couple `g_s := γ_s = γ_{t,s}`; then `g_{s+1} = (1+A_step)g_s + B_step` with
`A_step = (c_lin + 1/ε)(L/C)/(1−α)`, `B_step = β_noise/(1−α)`,
`β_noise = C_noise(1/N + √(LlogN/N³) + (L/N²)√(LlogN/N²) + L/N³)`.

Suggested schedule: `η = min(δ²/16, ε²/16, q²ε²/1024)`,
`γmax = γtmax = min(1/8, η(1−η))`, `L = ⌊N^{3/2}⌋`,
`K = ⌈2C/((1−q)L)⌉`, `g_0 = N^{-1/4}`, `err = 10N^{-14}`. Then
`K A_step = O(1)`, `K B_step = O(N^{-1/4}√logN) → 0`, `g_K → 0`, and the final budget
`K err + binomial tail + 2√η + err < δ` holds eventually. The `2C/((1−q)L)` choice makes
the expected deletions `≥ 2C`, so the binomial tail is exponentially small.

## `NearBoundaryExitProp`: per-vertex deletion cap

**Critical:** the existing `nearBoundary_connected_of_deletions` with a **total**
deletion cap `T ~ εN` cannot close the estimate: from `M_0 = ηN`, the total deletions
before consensus are `Ω((1−q)η²N²) ≫ εN`. It must be upgraded to a **per-vertex** cap:
if every vertex loses `< εN/4` incident edges, every cut `(U,U^c)` retains
`≥ ε|U|N/8 > 0`.

Probabilistic route (`M_n` = minority count): `H = ⌈√ηN⌉`, `T_max = ⌊ηN²/q⌋`,
`τ_{0,H} = inf{n : M_n ∈ {0,H}}`. Gambler's ruin gives
`P(M_{τ_{0,H}} = H) ≤ M_0/H ≤ √η` and `P(τ_{0,H} > T_max) ≤ √η`. Three scalar Freedmans
per vertex (majority touches, minority-to-majority flips, minority deletions) on the
compensator-stopped intervals give `D_v < εN/4` for all `v` with failure
`≤ 2√η + 6Ne^{-cqεN}`; then the graph stays connected until consensus. This is the
genuine ~400–600 line piece.

## Red flags

| interface | issue | fix |
|---|---|---|
| `discRowSum − (d_n/C)(N−1)` | no bug: `d_n` is the discordant count and `(d_n/C)(N−1) = 2d_n/N = (1/N)1ᵀA_D1` | keep |
| `Δd` | `t_μ√N` and the two `O(L/N)` inhomogeneous terms fail for every `L` | Step 2 |
| `mass_eventA_le'`, `mass_eventDegH_le'` | if they use `L R²` instead of the sharp `V = O((1−q)L/(ηN))`, the tails are `O(√(LlogN))` and `K t/(pN) → ∞` | verify the sharp `V` is passed |
| `nearBoundary_connected_of_deletions` | a total-deletion cap is insufficient | use the per-vertex cap |
| `γmax` vs `η` | `γmax = 1/8` independent of `η` breaks `d_n ≥ cη(1−η)p_nN²` when `η ≪ 1/8` | `γmax = γtmax = min(1/8, η(1−η))` |
| six-event vs three-event | the matrix `M` event caused the `√N` loss; the coordinatewise `evMuPhi` is what L8 needs | put all drift tails into `bZ`; use `(evA, evDegH, bZ)` |

**Execution order:** Step 2 (`Δd` Duhamel + coordinatewise `μ φ`) → Step 5
(`NearBoundaryExitProp`) → Steps 3–4 (wiring, `hGronwall`, schedule). Once Step 2
compiles, every remaining inequality closes asymptotically with only
`External.DiscreteMatrixFreedmanStatement` as an external input.
