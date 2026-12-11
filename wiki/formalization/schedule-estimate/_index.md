---
name: formalization/schedule-estimate
desc: Paper-level derivation of the schedule smallness estimate K*err + binomial tail + C sqrt(eta) + err < delta for hMain.
tags: []
sources: []
created: 2026-12-11T01:12:56Z
updated: 2026-12-11T01:12:56Z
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

Warning on notation: if C in K(N) = ceil(2C/((1-q)L(N))) were read as the constant C0 = 2 + 1536/(q*epsilon), then K(N) = 1 eventually, T = L(N) ~ N^{3/2} << (1-epsilon)*M ~ N^2/2, the binomial sum would be over all atoms and equal 1, and the estimate could not close. The K formula only closes with C := M = C(N,2), giving T ~ 2M/(1-q).
