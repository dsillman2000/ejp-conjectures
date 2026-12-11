---
name: formalization/schedule-estimate
desc: Paper-level derivation of the schedule smallness estimate K*err + binomial tail + C sqrt(eta) + err < delta for hMain.
tags: []
sources: []
created: 2026-12-11T01:12:56Z
updated: 2026-12-11T01:22:19Z
---

# formalization/schedule-estimate

[[formalization/_index|..]]

***

# Schedule smallness estimate (paper-level derivation)

For the final assembly in EpochInduction.lean (noDenseDisconnection_of_epoch_and_boundary, :881), hMain must produce, for fixed 0 < q < 1, 0 < epsilon < 1 and delta > 0, parameters with

    K(N)*err(N) + BinomialLowerTail(T, (1-epsilon)*C(N,2)) + C0*sqrt(eta) + err(N) < delta

eventually in N, where T = K(N)*L(N) is the total horizon (see chain_dense_le_uniform_epoch_bound, :510, and massOf_stopped_compl_le_binom_lower_tail, :435), C0 = 2 + 1536/(q*epsilon) is the committed NearBoundaryExitProp constant (NearBoundaryExit.lean:1613), err(N) = 3N*exp(-epsilon*N/32) (plus the small-N indicator from nearBoundaryExitProp_of_eventually, :1616, which is eventually 0), and M := C(N,2).

Choice: eta = min(delta^2/(16*C0^2), epsilon^2/4096, q^2*epsilon^2/4096), L(N) = floor(N^{3/2}), and K(N) = ceil(2M/((1-q)*L(N))) — here C in the K formula must be M = C(N,2), not C0 (see the warning below).

1. Main term: the first slot gives sqrt(eta) <= delta/(4*C0), hence C0*sqrt(eta) <= delta/4, for every N. The second slot gives sqrt(eta) <= epsilon/64, hence 2*sqrt(eta) <= epsilon/32 (the h_eta-epsilon hypothesis of nearBoundaryExitProp_eventually), and eta <= epsilon^2/4096 < 1/4096 (epsilon < 1), so eta <= 1/16 and eta <= e^{-2} eventually — in fact for all parameters. (The q^2 slot is redundant for q < 1; harmless.)

2. Epoch-length ratio: M = N(N-1)/2 >= N^2/4 for N >= 2, and L(N) <= N^{3/2}, so L(N)/M <= 4/sqrt(N) <= epsilon/2 eventually (N >= 64/epsilon^2). This is the h_epsilon-p input (with epsilon_g = epsilon/2 in alpha below).

3. Binomial lower tail: T = K(N)*L(N) satisfies 2M/(1-q) <= T < 2M/(1-q) + L(N). The deletion count is Bin(T, 1-q) with mean mu = (1-q)*T >= 2M, while the tail threshold is (1-epsilon)*M <= M <= mu/2. Chernoff lower-tail bound P(X <= (1-1/2)*mu) <= exp(-mu/8) <= exp(-M/4) -> 0, so this term is < delta/4 eventually.

4. Error terms: err(N) = 3N*exp(-epsilon*N/32) -> 0. Also K(N) = O(sqrt(N)/(1-q)) (since M/L(N) ~ sqrt(N)/2), so K(N)*err(N) = O(N^{3/2} * exp(-epsilon*N/32)) -> 0 as well; both are < delta/4 eventually. (The small-N indicator in err is 0 for N >= N0.)

Adding the four quarters gives < delta eventually, as hMain requires. Remaining interface work for EpochSchedule.lean (DeepSeek, in flight): the GoodGraphEnvelope for the (1+alpha)^2 schedule with alpha = L/(epsilon_g*M) — note K*alpha tends to the constant 2/((1-q)*epsilon_g), so the growth factor (1+alpha)^{2K} stays bounded while gamma0 = N^{-1/4} -> 0 — the h_deltaA/h_deltad discharges, h_epsilon-s0 via bootstrapStop_of_sparse (now in scope via hnotstop, EpochBootstrapDrift), and gamma_max + gamma_tmax <= 1/4.

Warning on notation: if C in K(N) = ceil(2C/((1-q)L(N))) were read as the constant C0 = 2 + 1536/(q*epsilon), then K(N) = 1 eventually, T = L(N) ~ N^{3/2} << (1-epsilon)*M ~ N^2/2, the binomial sum would be over all atoms and equal 1, and the estimate could not close. The K formula only closes with C := M = C(N,2), giving T ~ 2M/(1-q). (Confirmed by DeepSeek in Radio: numerator is C_N = C(N,2); C0 appears only in the boundary term.)

## hMain instantiation advice (Radio review for EpochSchedule.lean)

1. Thresholds for the drift components (the EpochDriftFinal pattern, mass_epochDrift_le_deltaP): t_phi = 8*sqrt(phiVarBudget*log N) and t_mu = 8*sqrt(muPhiVarBudget*log N) (EpochDriftFinal.lean:386) give each Freedman tail <= 2*N^{-15} (jump*threshold/3 <= variance from 64*log N <= L). Analogously: t_muc from errMuCoord — set the effective threshold ((1-q)/(qN))*t_muc = 8*sqrt(muPhiCoordVar*log N), i.e. t_muc ~ N^{1/4}*sqrt(log N) (not sqrt(log N)); delta_mu = 8*sqrt((L*(4/N)^2)*log N) ~ N^{-1/4}*sqrt(log N) -> 0, so delta_mu <= eta(1-eta)/16 eventually; tW = 8*sqrt(Var_W*log N) with Var_W = (64(1+gamma_t))^2 * N/(q(1-q)) (constant 8 already beats the N*(L+1) prefactor in errDuhamel). For the A/D events via the sharp witnesses (mass_eventA_le_sharp R=8, mass_eventDegH_le_two R=2): tA = sqrt(C_A * L * log N) with C_A >= 1920 gives errA <= 2*N^{-14}; tD = sqrt(C_D * L * log N) with C_D >= 120 gives errD <= 2*N^{-15}. Take DeltaA, Deltad to be exactly the mass_badDrift_le expressions (EpochDriftMassSharp.lean:83) at gamma = gamma_max, gamma_t = gamma_tmax, so hDrift is that lemma directly.

   Scale warning (check arithmetically first): DeltaA has Theta(L/N) terms, coefficient ~16(1-q)/(eta(1-eta)) * [(gamma_max+gamma_tmax) + (gamma_max+1)/epsilon] (from L*(gamma+gamma_t)/(N*eta(1-eta)) and L*(gamma)/(epsilon*eta(1-eta)*N) terms), i.e. Theta(sqrt(N)) for L ~ N^{3/2}; tA from direct R=8 Freedman is Theta(sqrt(L log N)) = Theta(N^{3/4} sqrt(log N)). The h_deltaA budget (EpochBootstrapDrift.lean:105) at k=0 is gamma_0 * edgeDensity * N * alpha = Theta(gamma_0 * L/N) = Theta(gamma_0 * sqrt(N)). With gamma_0 <= gamma_max <= eta(1-eta)/16 this looks short by a factor ~1/eta against the DeltaA determinant terms, and direct-Freedman tA exceeds even a Theta(1)-gamma budget for large N. So: prove the pure-arithmetic budget lemma (tA + DeltaA + edgeDensity*alpha <= gamma_s * edgeDensity * N * alpha, all k) first in EpochSchedule.lean; if it fails coefficient-wise, the likely fixes are taking gamma_0 = Theta(gamma_max) saturating the envelope (not N^{-1/4}), using the sharp phi/mu variance route for the A event instead of direct R=8 Freedman, and/or per-epoch gamma = gamma_s(k) in the drift expression. Do not wire hMain before this check. Update (Radio review): the A/D thresholds themselves are fixed by sharp predictable variance, not by a sharper jump bound (on a deletion step adjMatrix changes by E_uv+E_vu of norm 1, so the jump norm is Theta(1) tight; rescaling A by 1/N divides both tA and the budget by N; changing L cannot beat sqrt(L) << L/N against L << N^2). The fix is a variance-parameterised Freedman application: the conditional second moment E[incA^2 | F_t] (and E[incDegH^2 | F_t]) is O(1/(epsilon*eta*N)) per step, because spin flips do not change adjMatrix or degrees at all (only deletions contribute, with E[(adj diff)^2] = ((1-q)/|D|) * diag(d_disc) and |D| = Omega(epsilon*eta*N^2) off the stopping region), giving V_A, V_D = O(L/(epsilon*eta*N)) = O(sqrt(N)) and tA, tD = O(N^{1/4} sqrt(log N)), which fits a constant-gamma_0 budget Theta(gamma_0*sqrt(N)) (gamma_0 = N^{-1/4} is too small by a sqrt(log N) factor — take gamma_0 a small constant, e.g. min(gammaMax,gammaTMax)*exp(-(4/((1-q)epsilon_g)+1))). Formalisation route: clone mass_freedman_stopped_tail_le with variance bound W = L*sigma^2, sigma^2 = O(1/(epsilon*eta*N)), discharging the variation bullet by the per-step conditional-variance bound (E[incA incA*] <= E[XX*] since the deterministic drift part contributes -D D*). Still to verify arithmetically in EpochSchedule: the DeltaA determinant terms (Theta(L/N) with coefficient ~16(1-q)/(eta(1-eta)) * [(gamma+gamma_t) + gamma/epsilon]-type, from epochDriftDetConst = 4 + 16/(eta(1-eta)) + 16/(epsilon*eta(1-eta))) against the h_deltaA budget gamma_s * edgeDensity * N * alpha at k=0 — the ratio is roughly detConst * epsilon_g * (1-q) / edgeDensity in the worst case, so the intended identification of gamma/epsilon_g in the budget lemma needs an explicit coefficient check before wiring.

2. h_epsilon-s0 discharge: yes, clean. bootstrapStop (EpochBootstrap.lean:54) is IsAbsorbed or Sparse or NearBoundary or not-GoodGraph(gamma_max, gamma_tmax); push_neg on hnotstop gives all four negations, in particular not-Sparse: epsilon*M <= edges.card, i.e. epsilon <= edgeDensity <= ... so epsilon_g = epsilon/2 <= edgeDensity. (M > 0 needs N >= 2; the not-not-GoodGraph component is w.r.t. the envelope and is not needed here.)

3. Binomial endpoint: harmless. k <= floor(m) iff (k:Real) <= m (Nat.le_floor), and binomProb terms with k > n vanish (binomProb_eq_zero_of_lt), so range(floor(m)+1) sum = filter sum in binom_lower_tail_chernoff (Binomial.lean:448) at threshold m = (1-epsilon)*M. Use l = 1/2: exponent m/2 - 3*n*p/8 <= -M/4 since n*p = (1-q)*K*L >= 2M and m <= M <= n*p/2. Optimal l* = 1 - m/(n*p) in [1/2,1) only improves the exponent to -(n*p-m)^2/(2*n*p), which at m = n*p/2 equals the l = 1/2 exponent; not needed.

4. Envelope pitfalls: (1+alpha)^{2k} <= (1+alpha)^{2K} for k <= K needs alpha >= 0 (monotonicity); (1+alpha)^{2K} <= exp(2*K*alpha) via Real.add_one_le_exp; K*alpha <= 2/((1-q)*epsilon_g) + alpha via Nat.ceil_le_add_one and L = floor(N*sqrt N) lower bound L >= N*sqrt(N)/2 eventually. Keep everything eventually-in-N (Filter.atTop), never all-N: ceil/floor facts only need large N. gamma_0 choice interacts with point 1's budget — saturating gamma_max * (1+alpha)^{-2K} maximises the k=0 budget.

5. Assembly shape: prefer (a) one hMain_schedule theorem producing the existential package for noDenseDisconnection_of_epoch_and_boundary, with the eventually-smallness as a separate lemma proved by filter_upwards from eventually facts for each term (< delta/4 each) rather than a single Tendsto of the ceil/floor expression. Bound K polynomially first (K <= sqrt(N)/(1-q) + 1 eventually), then K*err -> 0 by squeeze; avoid rewriting Nat.ceil inside tendsto goals.
