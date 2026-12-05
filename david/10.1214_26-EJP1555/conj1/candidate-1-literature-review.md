# LITERATURE REVIEW BRIEF — Candidate #1

## OBJECTIVE
Determine the current status (open / partially resolved / solved / invalid) of this open question as of **28 November 2026**.

## FORMAL STATEMENT (self-contained)

Let $\beta > 0$, $\theta \in \mathbb{R}$, and let $\mathcal{T}$ be the Brownian continuum random tree (CRT) under the canonical $\sigma$-finite excursion measure $\mathbb{N}^\theta$ associated with the quadratic continuous-state branching process $Z = (Z_t, t \ge 0)$ with branching mechanism $\psi_\theta(\lambda) = \beta\lambda^2 + 2\beta\theta\lambda$, where $Z_t$ is the total local time at level $t$. In the high regime, where $(a_t, t \ge 0)$ is a positive deterministic function satisfying $\lim_{t\to\infty} t^{-2} a_t = +\infty$ if $\theta = 0$ or $\lim_{t\to\infty} e^{-2\beta|\theta|t} a_t = +\infty$ if $\theta \neq 0$, determine and describe the possible local limit in distribution of $\mathcal{T}$ conditionally on $\{Z_t = a_t\}$ as $t \to \infty$; in particular, determine whether a condensation phenomenon occurs at the root (as in the discrete geometric Galton–Watson setting) and construct an appropriate extension of the local Gromov–Hausdorff topology beyond complete locally compact trees to capture such non-locally-compact limits.

**Minimal context.** The root is $\rho$; $\Lambda_s$ is the local-time measure supported on $\{v:d(\rho,v)=s\}$, and $Z_s=\Lambda_s(\mathcal T)$. The excursion normalization is $\mathbb N^\theta[1-e^{-\lambda Z_s}]=u_s(\lambda)$, where $\partial_su_s=-\psi_\theta(u_s)$ and $u_0=\lambda$. Conditioning at positive mass means the paper’s density/disintegration version, not conditioning on a positive-probability event. Local convergence observes fixed-height truncations $\mathcal T_s=\{v:d(\rho,v)\le s\}$; the existing space $\mathbb T_{\mathrm{loc-K}}$ identifies complete locally compact rooted real trees up to root-preserving isometry. Condensation is a question, not an asserted conclusion.

## SOURCE
**Romain Abraham, Jean-François Delmas, Hui He**, *Brownian continuum random trees conditioned to be large*, **Electronic Journal of Probability 31**, article 96, 1–70 (2026), [DOI:10.1214/26-EJP1555](https://doi.org/10.1214/26-EJP1555); [preprint:2202.10258](https://arxiv.org/abs/2202.10258), initially 2022.

**Location:** “Open question in §1.4,” §1.4, Local limit of conditioned Brownian CRT (High regime), p. 6. Definitions: §5.2, pp. 22–23.

## SEARCH STRATEGY — executed in order

### 1. EXACT / NEAR-EXACT MATCH
Searched “The description of the possible limit in this regime is still an open question” and title/high-regime variants. Only source versions explicitly addressing this exact question were found. arXiv was accessible; MathSciNet required login, Google Scholar returned HTTP 403, and Semantic Scholar’s search returned no readable content. Web-index searches do not replace those databases.

### 2. KEY-TERM COMBINATION
Terms: **Brownian CRT; level local time; high regime; root condensation; local Gromov–Hausdorff topology**. Searches combining at least three found no same-conditioning resolution. Abraham–Delmas–Nassif, [arXiv:2211.02317](https://arxiv.org/abs/2211.02317), Theorem 1.6, proves subcritical condensation under **large maximal vertex degree**, using a pruned tree plus a point-measure encoding. Its unbounded Lévy-measure assumption excludes purely quadratic branching; this is an analogue, not a special case.

### 3. FORWARD CITATION CHAIN
[OpenAlex](https://api.openalex.org/works?filter=cites:W7165012363) returned three citing records; preprint-title searches supplemented discovery. Exhaustiveness is not established.

| Citing work | Status note |
|---|---|
| Abraham–Delmas, *An introduction to Bienaymé-Galton-Watson trees and their local limits*, [1506.05571, revised version](https://arxiv.org/html/1506.05571) | Discrete survey; citation verified; no resolution identified. |
| Nassif, *Arbres aléatoires : asymptotique de fonctionnelles et limites locales*, thesis (2022), [record](https://theses.fr/2022ENPC0039) | Abstract concerns maximal-degree condensation; full thesis not audited. |
| Abraham–Delmas, *Coupling some conditioned Lévy trees with the Kesten tree* (2026), [2607.01877](https://arxiv.org/html/2607.01877) | Different conditionings; §§1.3, 4.1, Remark 4.5 retain related non-local-compactness obstacles, not an exact-question resolution. |

The survey’s 2015 indexing date predates its revised citation; do not mistake it for an independent 2015 resolution.

### 4. BACKWARD CITATION CHAIN (attribution)
The question is the source authors’ own. Its cited discrete motivation [1], Abraham–Bouaziz–Delmas, *Very fat geometric Galton-Watson trees*, **ESAIM PS 24**, 294–314 (2020), [1709.09403](https://arxiv.org/abs/1709.09403), proves root condensation for rapidly growing generation sizes. Later-work searches found no transfer establishing this continuum limit.

### 5. ADJACENT RESULTS
Source **Theorem 5.13** gives Poisson-backbone limits at finite moderate parameter; **Theorem 5.14** gives low-regime Kesten limits; **Theorem 5.10** gives the generalized n-leaf decomposition. Searches for high-regime extensions found none establishing the requested topology and limit. The 2026 coupling paper remains locally compact.

## VERDICT — provisional for Co-Scientist verification
**STATUS: open.**

**EVIDENCE:** Source §1.4, p. 6 explicitly says “still an open question”; no superseding resolution located. This is not proof of present-day openness.

**CLOSEST_PARTIAL_RESULT:** Source Theorem 5.13: the same conditioning has an identified limit at finite moderate parameter, not in the divergent high regime.

**Coverage caveat:** Accepted 1 June 2026, under six months ago; citation coverage may lag. Recheck in **February–May 2027**, including authenticated databases.

## PRIORITY NOTE
Difficulty 0.75 and importance 0.70 support investigation: it would complete the regime classification, but topology remains a substantial obstacle.
