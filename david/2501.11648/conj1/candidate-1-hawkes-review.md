# Candidate #1 — uniform local L² bounds for nearly unstable Hawkes resolvents

**Literature cutoff: 28 November 2026.**

## Verdict

**STATUS: open — no general resolution located; moderate confidence, subject to the access and indexing limitations below.**

**EVIDENCE:** Szymanski–Xu explicitly state in §2.2 of [arXiv:2501.11648v1](https://arxiv.org/html/2501.11648): “To the best of our knowledge, a necessary and sufficient condition on {φⁿ} for this bound is still unknown.” The same statement already occurs in Szymanski’s 2024 thesis, §7.2.2, printed p. 393 (PDF p. 418), immediately after Lemma 7.2.2. No inspected later work supplies a general sequence-level characterization.

**CLOSEST_PARTIAL_RESULT:** For an explicit heavy-tailed kernel family, Horst–Xu–Zhang, [arXiv:2312.08784](https://arxiv.org/html/2312.08784), Proposition 3.6, give a uniform renewal-resolvent envelope, `supₙ Rₙ(t) ≤ C(1+t)^(α−1)`. With their near-critical scaling, this controls the normalized kernels locally in L² when α > 1/2. **Gap:** it is a sufficient estimate for their structured family, not a necessary-and-sufficient criterion for arbitrary triangular arrays {φⁿ}. An especially direct Fourier-side partial result is El Karmi, [arXiv:2605.03703](https://arxiv.org/html/2605.03703), Lemma B.3: an integrable squared Fourier envelope under fixed-shape heavy-tail and regularity hypotheses (details below). These sufficient results are not ordered by a single notion of strength.

**Important qualification:** the parenthetical Fourier equivalence in the brief is false under its stated assumptions. The underlying local characterization problem should remain classified as open; the local/global equivalence should be marked **invalid** and repaired. Also, this is an open characterization problem, not a conjecture with a proposed conclusion to prove or disprove.

## 1. Scope and source verification

The object under review is

$$
f_n(t)=\beta_n\psi^n(t),\qquad
\psi^n=\sum_{k\ge1}(\phi^n)^{*k},\qquad
\|\phi^n\|_1<1,
$$

with prescribed positive βₙ → 0 and vague convergence `fₙ(t)dt → F(dt)`. The target is

$$
\tag{L}
\forall T<\infty:\quad \sup_n\int_0^T f_n(t)^2\,dt<\infty.
$$

### Version distinctions

- **Published record:** Grégoire Szymanski and Wei Xu, *Mean-field limits for nearly unstable Hawkes processes*, Electronic Journal of Probability 31 (2026), DOI [10.1214/26-EJP1551](https://doi.org/10.1214/26-EJP1551). Journal title, authors, volume, year and page span 1–31 were corroborated in bibliographic records. The article number 107 and final-version lemma/remark numbering are supplied by the brief; I did not independently verify them in the final PDF.
- **Full text actually inspected:** [arXiv:2501.11648v1](https://arxiv.org/abs/2501.11648), submitted 20 January 2025. The arXiv record exposed only v1. Its relevant result is **Lemma 2.4**, not Lemma 2.6. The unknown-characterization paragraph and the Young inequality are present in §2.2. The 2026 completely-monotone-kernel reference is naturally absent from this 2025 version.
- **Earlier formulation found:** Grégoire Szymanski, *Statistical modeling for financial applications: rough volatility, market impact, and Hawkes processes*, thesis defended 6 December 2024, deposited 9 April 2025, [tel-05026402](https://theses.hal.science/tel-05026402). Chapter 7 contains the joint work with Xu. The exact question appears in §7.2.2, printed p. 393 / PDF p. 418. This establishes an earlier formulation within the same research project, not independent attribution to an older author.
- Project Euclid returned an anti-bot/interstitial response rather than the final article. Therefore the claimed acceptance date of 1 June 2026 is corroborated by search-indexed journal metadata, not a directly inspected final title page. I did not treat Crossref’s coarse year-level publication date as an exact release date.

## 2. Mathematical correction: local versus global Plancherel

This section is an elementary check made for this review, **not a published resolution** of the open problem.

With `ĝ(ω) = ∫₀∞ exp(−iωt)g(t)dt`, the resolvent identity yields

$$
\widehat f_n(\omega)
=\frac{\beta_n\widehat{\phi^n}(\omega)}{1-\widehat{\phi^n}(\omega)}.
$$

Thus the exact kernel-only spectral condition

$$
\tag{G-Fourier}
\sup_n\int_{\mathbb R}
\frac{\beta_n^2|\widehat{\phi^n}(\omega)|^2}
{|1-\widehat{\phi^n}(\omega)|^2}\,d\omega<\infty
$$

is equivalent to the **global** bound `supₙ ‖fₙ‖²_{L²(0,∞)} < ∞`. This is a direct transform reformulation, not the sought structural characterization. The assertion in the brief that this is equivalent to (L) does not follow from Plancherel.

The exact local Fourier formulation is instead

$$
\forall T<\infty:\quad
\sup_n\|\mathcal F[\mathbf1_{[0,T]}f_n]\|_{L^2(\mathbb R)}<\infty.
$$

Truncation does not commute with taking the rational resolvent multiplier. Exponential damping similarly gives a weighted-global problem, not automatically the same unweighted statement.

### Explicit counterexample to the claimed equivalence

Set `m = n+1`, `aₙ = 1−m⁻⁴`, `βₙ = m⁻¹`, and

$$
\phi^n(t)=a_n m e^{-mt},\qquad t\ge0.
$$

Then `‖φⁿ‖₁ = aₙ < 1`, `aₙ → 1`, and summing the exponential convolution series gives

$$
\psi^n(t)=a_n m e^{-m^{-3}t},\qquad
f_n(t)=a_n e^{-m^{-3}t}.
$$

Consequently `fₙ → 1` uniformly on compact intervals, so `Fⁿ → dt` vaguely, with a nonzero σ-finite limit. Moreover,

$$
\|f_n\|_{L^2(0,T)}^2\le T
\quad\text{for every }n,T,
$$

whereas

$$
\|f_n\|_{L^2(0,\infty)}^2=\frac{a_n^2m^3}{2}\longrightarrow\infty.
$$

All assumptions in the formal brief hold, including near-criticality. Thus (L) does **not** imply (G-Fourier). This refutes only the claimed equivalence, not the existence of a useful local kernel criterion.

## 3. Searches 1–2: exact wording and term combinations

Searches began with distinctive combinations of “necessary and sufficient condition,” “resolvent,” “uniform L2,” “Hawkes,” and “Fourier isometry.” They then broadened to combinations involving “resolvent of the second kind,” “vague convergence,” “Bernstein,” “killed subordinator,” and renewal/Volterra Fourier bounds.

**Exact-question hits:** the Szymanski–Xu preprint and its reproduction in Szymanski’s thesis. No independent exact-question solution or explicit later restatement was verified. A secondary review that repeats the source was not counted as independent mathematical evidence.

**Database coverage:**

| Service | Access and outcome |
|---|---|
| arXiv | Search results plus directly inspected HTML full texts; strongest usable primary-source coverage. |
| MathSciNet | Attempted direct title search; redirected to institutional/individual login. No claim of an authenticated database search. |
| Google Scholar | Attempted direct exact-term query; HTTP 403. Public web discovery is not equivalent to a complete Scholar search. |
| Semantic Scholar | Graph API citation endpoint succeeded on retry; returned two citing works. Initial request was rate-limited. |
| OpenAlex | Source DOI resolved to W4406736264; citing-works query returned seven records. |
| Academia | Full-text term search and source-title search performed; no additional exact-question resolution found. |
| General web search | Supplemented exact wording, citation discovery, author/background searches and adjacent renewal literature. Some queries returned irrelevant results; these were not treated as evidence. |

There was no definitive resolution at steps 1 or 2, so the review proceeded through steps 3–5. Negative search results establish **no resolution found**, not a proof that none exists.

## 4. Search 3: forward citation chain

OpenAlex returned **seven** citing records for W4406736264. Semantic Scholar returned **two**, both already included below. This is the retrieved set, **not a guarantee of all citations worldwide or all version-specific citation links**. Records include theses and an earlier-version mismatch.

The requested categories (a) solution, (b) disproof, (c) special-case proof, (d) explicit still-open restatement are insufficient for background citations and unreadable records. Those are marked separately instead of forcing them into (d).

| Citing record | Verification / one-line status |
|---|---|
| Durin, Rosenbaum & Szymanski, *The two square root laws of market impact and the role of sophisticated market participants*, journal record 2026; [arXiv:2311.18283](https://arxiv.org/abs/2311.18283) | **Version mismatch / unresolved citation edge.** OpenAlex links the journal record as citing the source; the accessible 2023 arXiv HTML did not contain the Szymanski–Xu reference. Its market-impact results are not evidence of (a)–(d); the final citing version was not inspected. |
| Žitković, *A Superprocess-based Approach to Rough CIR Processes and Feller Random Measures*, 2026, [arXiv:2610.05675](https://arxiv.org/html/2610.05675) | **Adjacent theorem, not (a)–(d).** Source cited in §1.1, reference [55]. Proposition 4.6 characterizes square-integrable densities of the **limiting Feller random measure** through local square integrability of its deterministic memory density; it does not characterize uniform L² control of arbitrary approximating Hawkes resolvents. |
| *A Stochastic Volatility Approximation for a Tick-by-Tick Price Model with Mean-Field Interaction*, 2025, [arXiv:2504.03445](https://arxiv.org/html/2504.03445) | **Background citation.** Reference [50] is cited with other works to motivate near instability. Inspected text supplies no general kernel-array iff and does not explicitly restate this question as open. |
| Szymanski, *Statistical modeling for financial applications: rough volatility, market impact, and Hawkes processes*, thesis 2024 / deposit 2025, [tel-05026402](https://theses.hal.science/tel-05026402) | **(d), same-project reproduction.** Chapter 7, §7.2.2, printed p. 393 repeats “still unknown,” the Bernstein lemma and Young estimate. This is earlier than the preprint, not independent forward progress. |
| Lotz, *Hawkes processes and statistical inference for modelling intraday power prices*, thesis 2025, [tel-05413831](https://theses.hal.science/tel-05413831) | **Background/scope screen only.** Bibliography [131], printed p. 160 / PDF p. 163 confirms citation of arXiv:2501.11648. Abstract, contents and selected text concern inference and locally stationary LLN/CLT results, not this general criterion. Not exhaustively proof-screened; no (a)–(d) conclusion assigned. |
| Wang, Xu & Zhu, *A Hawkes Microfoundation for Multitype Inverse Gaussian Subordinators*, 2026, [arXiv:2610.10525](https://arxiv.org/html/2610.10525) | **Different scaling limit / adjacent extension.** Cites Szymanski–Xu for growing-dimensional mean-field regimes; develops pure-jump subordinator limits and measure-kernel/Riccati methods. No general uniform-L² characterization found in inspected text. |
| Massat, *Quantification of limit theorems of point processes: a focus on non linearity and criticality for Hawkes processes*, thesis 2026, [theses.fr/2026UTLSS080](https://theses.fr/2026UTLSS080) | **Unscreened full text.** OpenAlex metadata/abstract concern quantitative limit theorems and Wasserstein bounds; linked PDF returned HTTP 403. Citation edge and abstract alone cannot exclude a relevant result. |

**Forward-chain conclusion:** no verified (a) or (b); one same-project (d); adjacent results and background citations do not resolve the target. Two records have material full-text/version gaps, and Lotz was scope-screened rather than exhaustively reviewed.

## 5. Search 4: backward chain and attribution

### Jaisson & Rosenbaum (2015)

[arXiv:1310.2033](https://arxiv.org/html/1310.2033), *Limit theorems for nearly unstable Hawkes processes*, Ann. Appl. Probab. 25(2), 600–631, DOI [10.1214/14-AAP1005](https://doi.org/10.1214/14-AAP1005).

Assumption 1 uses a fixed shape `φᵀ = aᵀφ`, finite first moment and derivative regularity. Assumption 2 explicitly assumes a uniform bound on the normalized renewal density ρᵀ. The paper lists sufficient ways to obtain that bound, including additional renewal-density regularity/moment or exponential-component assumptions. Uniform L∞ control is stronger than local L² control, but this is not an iff for arbitrary kernel arrays. No earlier general formulation was found here.

### Jaisson & Rosenbaum (2016)

[arXiv:1504.03100](https://arxiv.org/html/1504.03100), *Rough fractional diffusions as scaling limits of nearly unstable heavy tailed Hawkes processes*, Ann. Appl. Probab. 26(5), 2860–2882.

Their fixed-shape heavy-tailed setting yields Mittag–Leffler limiting kernels. Near zero these behave like `t^(α−1)`, so their limiting densities belong to local L² exactly when α > 1/2. This explains the rough-versus-hyper-rough threshold. Identifying the limit density or its integrability does not, by itself, establish a uniform L² bound for every approximating sequence.

### Abi Jaber (2021)

[arXiv:1912.07445](https://arxiv.org/html/1912.07445), *Weak existence and uniqueness for affine stochastic Volterra equations with L¹-kernels*, Bernoulli 27(3), 1583–1615, DOI [10.3150/20-BEJ1284](https://doi.org/10.3150/20-BEJ1284).

Theorem 2.8 is a stability result using non-increasing kernels converging in local L¹; Example 2.4 and the existence results cover completely monotone kernels. This is important background for going beyond square-integrable kernels, but not a necessary-and-sufficient uniform L² criterion for {βₙψⁿ}.

### Muhle-Karbe, Ouazzani Chahdi, Rosenbaum & Szymanski (2026)

[arXiv:2601.23172](https://arxiv.org/html/2601.23172), *A unified theory of order flow, market impact, and volatility*.

Assumption A specifies completely monotone, heavy-tailed fixed-shape kernels. Theorem 3.1 establishes tightness and integrated limiting equations under Assumptions A–B, including the hyper-rough regime. Its Appendix B.1 uses decreasing normalized resolvents and integrated moduli instead of requiring the L² bound. **Dropping an assumption in a different convergence theorem does not characterize when that assumption holds.** This is consistent with the final-version Remark 2.5 described in the brief, but I did not directly verify that remark in the publisher PDF.

### Attribution finding

The earliest explicit formulation verified in this review is Szymanski’s thesis, defended December 2024 and publicly deposited April 2025. None of the inspected older background works attributes or solves the general question. This does not establish priority against all unpublished or unindexed sources.

## 6. Search 5: adjacent harmonic-analysis and renewal results

### A. Direct primitive sufficient condition: retain the normalization

Young’s inequality gives, for each finite T,

$$
\beta_n\|\psi^n\|_{L^2(0,T)}
\le
\frac{\beta_n\|\phi^n\|_{L^2(0,T)}}
{1-\|\phi^n\|_{L^1(0,T)}}.
$$

Therefore uniform boundedness of the right-hand side for every T is sufficient. One transparent specialization is

$$
\sup_n\|\phi^n\|_{L^2(0,T)}<\infty,
\qquad
\sup_n\frac{\beta_n}{1-\|\phi^n\|_{L^1(0,T)}}<\infty.
$$

The second requirement should not be silently omitted when exporting the source’s informal sufficient-condition discussion to the broader self-contained brief. For example, a positive finite limit of `(1−‖φⁿ‖₁)/βₙ` controls this ratio using global masses. A zero limiting killing rate does not provide that argument.

Positivity also gives the elementary **necessary** condition

$$
\sup_n\beta_n\|\phi^n\|_{L^2(0,T)}<\infty
$$

because `φⁿ ≤ ψⁿ`. The gap between this lower bound and the Young upper bound is precisely where repeated renewals can amplify energy.

### B. Uniform heavy-tail renewal envelopes

Horst–Xu–Zhang, *Convergence of Heavy-Tailed Hawkes Processes and the Microstructure of Rough Volatility*, [arXiv:2312.08784](https://arxiv.org/html/2312.08784), Proposition 3.6, prove

$$
\sup_n R_n(t)\le C(1+t)^{\alpha-1}
$$

for the kernel family treated there. For the usual rescaling `kₙ(t) = n^(1−α)Rₙ(nt)`, this implies

$$
k_n(t)\le C(t+1/n)^{\alpha-1}\le Ct^{\alpha-1},\quad t>0.
$$

The square of the envelope is integrable at zero when α > 1/2. This directly controls normalized resolvents even when a crude Young estimate loses the useful scale. The result is family-specific and supplies sufficiency, not necessity for arbitrary arrays.

### C. Direct Fourier domination under stronger hypotheses

El Karmi, *Scaling Limits of Bivariate Nearly-Unstable Hawkes Processes and Applications to Rough Volatility*, [arXiv:2605.03703](https://arxiv.org/html/2605.03703), Assumptions (A1)–(A2), Lemma B.3 and Proposition B.4.

For each self-kernel, the assumptions include a fixed density shape, a complex small-argument expansion `1−φ̂(z) ~ δz^α`, α ∈ (1/2,1), strong aperiodicity, absolute continuity and `φ′ ∈ L¹`. Lemma B.3 gives

$$
|\widehat g_T(i\xi)|\le\frac{C}{1+|\xi|^\alpha}.
$$

Its square is integrable, yielding uniform global L² control and strong L² convergence for the normalized self-resolvent family. The proof splits low frequencies (near-critical denominator) from high frequencies (regularity/aperiodicity). This is highly relevant to the proposed harmonic-analysis route, but its fixed-shape and regularity assumptions are much stronger than the brief’s, and it is not an iff.

### D. A result about the limit, not approximation energies

Žitković, [arXiv:2610.05675](https://arxiv.org/html/2610.05675), Proposition 4.6, states an iff for a Feller random measure to have a square-integrable density, in terms of `r ∈ L²_loc` for its PGID memory density. Remark 4.7 distinguishes this from the separate conjecture about all possible densities. Neither assertion controls the energy of every approximating sequence `{βₙψⁿ}`. This is a particularly easy result to misclassify as resolving Candidate #1 because it genuinely is a nearby necessary-and-sufficient theorem.

### E. Other useful distinctions from the screen

- Horst–Xu, [arXiv:2401.11495](https://arxiv.org/html/2401.11495), Proposition 5.6, obtain Fourier domination and local L² convergence of rescaled renewal resolvents under bounded-variation and the surrounding critical finite-mean hypotheses. Their critical scaling is not the full subcritical triangular-array problem here.
- Xu, [arXiv:2412.14459](https://arxiv.org/html/2412.14459), develops measure-kernel scaling limits under admissibility assumptions; this broadens limiting objects rather than solving the target uniform-L² characterization.
- Wang–Wu–Zhu, [arXiv:2608.07709](https://arxiv.org/html/2608.07709), Lemma A.5, proves an L¹ bound on a finite-horizon Volterra resolvent and hence an **L²→L² convolution-operator bound** under a power-law envelope. Proposition A.7 is a stochastic second-moment estimate. Neither should be confused with an arbitrary-array iff for the **L² norm of the resolvent density itself**.
- The additional search lead [arXiv:2609.38268](https://arxiv.org/html/2609.38268) concerns statistical information in a fixed nearly unstable heavy-tail regime, not a general characterization; it uses existing resolvent convergence inputs.
- General searches for sharpened renewal/Volterra Young inequalities produced no verified general criterion matching the brief. Schrödinger/operator resolvent estimates returned by broad searches concern different mathematical objects and were excluded.

## 7. Recommended corrected record and follow-up

Record the candidate as:

> **Open characterization problem:** for prescribed βₙ and nonnegative subcritical kernels φⁿ with vaguely convergent normalized resolvent measures, find useful necessary and sufficient structural conditions on the kernel array for uniform local L² bounds. Treat a global spectral criterion as a separate, stronger target, and do not count a restatement of the rational multiplier integrability as a substantive resolution.

**Follow-up window:** 28 February–28 May 2027 (3–6 months after this review). **No automated follow-up has been scheduled.** The available scheduler runs existing mini-apps on daily/weekly cadences; this review is a document, and no app, cadence, hour or timezone was supplied.

At follow-up, prioritize:

1. Re-query both DOI `10.1214/26-EJP1551` and preprint `2501.11648` in citation indexes, checking merged and unmerged version records.
2. Obtain the final EJP text and verify its exact §2.2 numbering, Remark 2.5 and local/global Fourier wording.
3. Retrieve Massat’s thesis full text and the final Durin–Rosenbaum–Szymanski citing version; complete the partial Lotz screen.
4. Check revisions and citations of arXiv:2610.05675, arXiv:2605.03703 and arXiv:2601.23172 specifically for sequence-level renewal energy criteria.

**Bottom line:** no published general solution was verified by the cutoff. The defensible status is **open with known sufficient special cases and incomplete citation coverage**, plus a definite correction to the brief’s Fourier equivalence. No claim is made that the search exhausts MathSciNet, Scholar, all theses, unpublished work or every final journal version.
