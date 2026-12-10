# Gemini strategy note: attacking Lemma B.2 without Lemma B.1

Provenance: Gemini chat (model picker "Neon", deeper analysis), 2026-12-09, asked for the
best formalizable route to Part B's fast-mixing (B.1) and edge-bias (B.2) lemmas.
Chat: https://gemini.google.com/app/171cbf86c802edad
Status: proposal, **not verified** except for identity (1), which is now proved in Lean
(`EJP.P25_EJP1465.discAdjMatrix_eq_half_sub_conj`, commit pending); the asymptotic
statements should be audited before use.

## Verdict on the crude drift

The pointwise drift bound is irremediably insufficient: even on the complete graph
(γ = 0) the drift contains a rank-one term `−(p/2)φφᵀ` of operator norm `≈ 2/N`, whose
time sum is `(1−q)∑ Δp_k/p_k = (1−q) log(p0/ε)`, entering additively and exceeding
`γmax ≤ 1/4` for any `ε < e^{−1/4} p0`. Time-averaging cancellation of `φ_n φ_nᵀ` and
`μ_n φ_n` is mandatory.

## Key algebraic identity (bypasses B.1)

With `S_n = diag(σ_n)` and `A_D` the discordant adjacency (diagonal included),

```
A_D = ½ (A − S A S).                                            (1)
```

Writing `A = pJ + Δ` with `‖Δ‖ ≤ γpN`, and `σ = μ1 + φ` with `φ ⊥ 1`:

```
A_D − (d/C)J = −(p/2)(φφᵀ + μ(1φᵀ + φ1ᵀ)) + E_good,
‖E_good‖_op ≤ C₀ (γ + 1/N) p N.                                 (2)
```

## Quasi-random Laplacian contraction (no spectral-gap theorem)

With `L = Deg − A` the graph Laplacian and `R = (Deg − p(N−1)I) − pI − (A − pJ)`,

```
L φ = p N φ + R φ,     ‖R‖_op ≤ (γ + γ_t + 1/N) p N.            (3)
```

So `φ` contracts at the explicit rate `q p N/(2d)` per step, with no lazy-walk mixing
input.

## Martingale telescoping

With `M_n^{φφ} = (φ_{n+1}φ_{n+1}ᵀ − φ_nφ_nᵀ) − E[·|F_n]` and
`Q_n^{φφ} = E[(Δφ_n)(Δφ_n)ᵀ|F_n]`, (3) gives

```
E[φ_{n+1}φ_{n+1}ᵀ − φ_nφ_nᵀ|F_n]
  = −(q p_n N/d_n) φ_nφ_nᵀ − (q/(2d_n))(R_nφ_nφ_nᵀ + φ_nφ_nᵀR_n) + Q_n^{φφ},   (4)

∑_{n<L} ((1−q)p_n/(2d_n)) φ_nφ_nᵀ
  = ((1−q)/(2qN)) [ −(φφᵀ_end − φφᵀ_start) + ∑ M_n^{φφ}
      − ∑ (q/(2d_n))(R_nφ_nφ_nᵀ + φ_nφ_nᵀR_n) + ∑ Q_n^{φφ} ].                 (5)
```

Identically, for `M_n^{μφ} = (μ_{n+1}φ_{n+1} − μ_nφ_n) − E[·|F_n]` and
`Q_n^{μφ} = E[Δμ_n Δφ_n|F_n]`,

```
∑_{n<L} ((1−q)p_n/(2d_n)) μ_n(1φ_nᵀ + φ_n1ᵀ)
  = ((1−q)/(qN)) [ −(μφ_end − μφ_start) + ∑ M_n^{μφ}
      − ∑ (q/(2d_n)) μ_n R_nφ_n + ∑ Q_n^{μφ} ].                              (6)
```

All four terms of (5)–(6) are bounded by: the boundary (O(1), divided by p_kN gives
O(1/(p_kN))), Matrix Freedman on the martingales, the `R_n` error
`O((γ+γ_t+1/N)Δp/p_k)`, and the quadratic-variation drift
`O(Δp/(p_kN))` and `O(Δp/(p_k²N²))`. The martingale term reproduces exactly the
`√(Δp log N/(p_k²N))` noise in Gronwall (5.1).

Quadratic variation and jumps (with `d_n ≥ ¼ p_nN²η(1−η)`):

```
V_φφ = O((1−q)² L/(qN)),      R_φφ = O((1−q)/(q√N)),
V_μφ = O((1−q)² L/(qN³)),     R_μφ = O((1−q)/(qN)).
```

## Why the other routes are worse

- (b) SSRW spectral gap + voter duality: needs graph freezing, coalescing duality, and the
  state-dependent `C/d_n` clock; no gain over the exact generator.
- (c) direct second moment: still needs the Laplacian contraction (3) for the time
  correlations, and Chebyshev is too weak for the epoch union bound.

## Formalization status (2026-12-09)

The L1–L7 programme below is formalized in `EJP/P25_EJP1465/` with no `sorry` and no new
axioms:

- **L1** `discAdjMatrix_eq_half_sub_conj`, `discRowSum_eq_half` (`EpochDiscordantDecomp`).
- **L2** `graphLaplacian_mulVec_statePhiVec`, `norm_deltaL_le` (`EpochLaplacian`).
- **L3** `expect_stepPMF_phiMatrix_contraction`, `norm_piPerp_diagonal_discDeg_piPerp_le`,
  `expect_stepPMF_muPhi_contraction`, `abs_muPhi_drift_le` (`EpochGenerator`,
  `EpochMuPhiGenerator`).
- **L4** `sum_phiMatrix_drift_eq`, `sum_muPhi_drift_eq` (`EpochTelescoping`,
  `EpochMuPhiTelescoping`).
- **L5** `rankOne_add_sq_quadform_le_dotProduct`, `norm_phiMatrix_diff_le`,
  `norm_expectMatrix_phiMartingale_sq_le`, `norm_sum_scaled_phiMartingale_sq_le`,
  `norm_incMuPhi_le_uniform`, `norm_sum_scaled_incMuPhi_sq_le`, and the sharp joint jump
  `norm_incMuPhiVec_le` (`EpochLoewner`, `EpochMartingaleVariance`,
  `EpochMuPhiVariance`, `EpochScaledVariance`, `EpochMuPhiMatrix`).
- **L6** `mass_phiMartingale_tail_le`, `mass_muPhiMatrix_tail_le` (`EpochFreedmanPhi`,
  `EpochMuPhiMatrix`).
- **L7** `epochDrift_eq_decomp`, `sum_epochDrift_eq_decomp`, `norm_sum_epochDrift_le`,
  `mass_sum_epochDrift_gt_le`, and the final explicit bound in
  `O((γ+γ_t)Δp/p + √(Δp log N/(p²N)))` form (`EpochDriftSharp`, `EpochDriftSum`,
  `EpochDriftAssembly`, `EpochDriftMass`, `EpochDriftFinal`).
- **L8** `discRowSum_decomp`, `abs_mulVec_adjPerturb_le`, `abs_sum_gated_muPhi_le`,
  `abs_sum_gated_Y_le`, `abs_sum_gated_globalEA_le`, and the assembled
  `stoppedEpochDriftControl_sharp` (`EpochDegreeDecomp`, `EpochDegreeMuPhi`,
  `EpochDegreeRowZ`, `EpochDegreeSharp`).
- **Step 2 of the Δd sharpening (complete)** `expect_Wcoord_step`, `abs_Rcoord_le`,
  `discCard_eq_four`, `lambdaRate_eq_four`, `Wcoord_duhamel`,
  `abs_Wcoord_sub_le`, `mass_duhamel_tail_le`, `abs_lambdaRate_sub_le`,
  `abs_Wcoord_le_duhamel`, `abs_sum_gated_muPhi_sharp2`, and
  `stoppedEpochDriftControl_sharp2`, `abs_sum_gated_globalEA_le_sharp`, and
  `stoppedEpochDriftControl_sharp3` (`EpochDegreeDuhamel`, `EpochDegreeDuhamelExp`,
  `EpochDegreeDuhamelTail`, `EpochDegreeDuhamelBound`, `EpochDegreeSharp2`,
  `EpochDegreeSharp3`). The final `Δd` is Gronwall-closing: the `O(L/N)` part is
  homogeneous in `γ, γ_t`, `t_μ√N` is replaced by `(1−q)/q·t_{μ,coord}`, and the
  inhomogeneous terms are `O(L/N²)`, `O(L/(pN²ηq))`, and `O(L t_W/(pN²η))`.
- **Step 3 of the Δd sharpening (event masses, complete)** `massOf_pathPMF_prefix`,
  `mass_muStability_tail_le`, `mass_muPhiCoord_tail_le`, `mass_duhamel_all_tail_le`,
  `mass_badDrift_le` (`EpochMuStability`, `EpochMuPhiCoordTail`, `EpochDuhamelUnion`,
  `EpochDriftMassSharp`). The remaining bookkeeping is the three-event wiring
  (`epochConcGoodMassBound_of_drift`, in progress), the operator Gronwall bridge, the
  schedule, and `NearBoundaryExitProp`.

Deviations from the constants stated below: the Loewner comparison is used in its correct
`ℓ²` form (the sup-norm form is false). The sharpened `V_φφ`
(`norm_sum_scaled_phiMartingale_sq_le_q`) is `O((1−q)²L/(qN))` up to
`(1+γ_t)²/(η(1−η))²`, and the coordinatewise `V_μφ`
(`norm_sum_scaled_incMuPhi_sq_le_cubic`) is `O((1−q)²L/(qN³))`; the L7 assembly uses
the cruder budgets, which only weaken constants. The `μ φ` martingale is also handled
as a rank-two `N×N` matrix, which removes the `√N` loss in the final drift bound.

## Ranked formalization plan

- **L1.** `A_D = ½(A − SAS)` and the `GoodGraph` decomposition (2). Pure linear algebra.
- **L2.** `Lφ = pNφ + Rφ` with `‖R‖ ≤ (γ+γ_t+1/N)pN`.
- **L3.** Exact one-step generator identities (4) for `φφᵀ` and `μφ`, with
  `‖Q^{φφ}‖ ≤ 2q(1+γ_t)p_nN/d_n`.
- **L4.** Stopped telescoping (5)–(6) by `Finset.sum_range_sub`.
- **L5.** Loewner bounds for the martingale quadratic variations and jumps, plus the
  elementary helper `(uφᵀ+φuᵀ)² ⪯ 2‖u‖²φφᵀ + 2‖φ‖²uuᵀ`.
- **L6.** Matrix Freedman on the two scaled martingales, reusing the existing explicit-V
  interface.
- **L7.** Direct epoch drift bound, replacing B.1 + B.2.
- **L8.** Degree drift via the row sums: the `φφᵀ` term vanishes against `1`, the `μφ`
  term is handled coordinatewise, and the residual `−½σ(v)(Δφ)_v` is the existing rowZ
  event.
