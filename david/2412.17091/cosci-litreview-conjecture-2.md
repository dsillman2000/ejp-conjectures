# Co-Scientist literature review — Conjecture 2

Source paper: Onatski–Kargin (2026), *The smallest singular value of large random rectangular Toeplitz and circulant matrices*, EJP 31, paper 2.  
Prompt: `david/prompts/gemini/cosci-litreview-conjecture.md` (with Candidate #2 JSON substituted)  
Co-Scientist chat: https://www.academia.edu/co-scientist/chats/6a726a4b-1372-403b-a61a-1f359ace4191

---

# Candidate \#2 — polynomial decay of the smallest Gram eigenvalue

**Literature cutoff: November 29, 2026**\
**Scope:** Dense Gaussian rectangular Toeplitz matrices and the first consecutive rows of Gaussian circulant matrices; proportional dimensions.

## Verdict

**STATUS: `partially_resolved`**

The **general rectangular polynomial-rate conjecture remains open in the accessible literature located by this review**. The classification is “partially resolved” because the exactly square **circulant** special case has a known exponent and limiting distribution, while the source proves convergence to zero for both models and one-sided polynomial bounds for rectangular circulants. No located later paper proves a positive polynomial decay exponent, much less its exact value, for a general fixed interior aspect ratio (0\<c\<1).

**EVIDENCE:** Onatski–Kargin (2026), Theorems 2.1 and 2.5–2.6 and §5, p. 22, explicitly leave polynomial decay and its precise rate for future research. The two verified citing papers recovered from OpenAlex do not resolve that problem. Barrera–Manrique-Mirón (2022), Theorem 1.2 and Corollary 1.3(iii), resolve the exactly square real-circulant case.

**CLOSEST_PARTIAL_RESULT:** For the actual rectangular question, Onatski–Kargin (2026) prove \[ \lambda_p=o_P!\left(e^{-\beta(c)(\log p)^{1/3}}\right) \] for both models and explicit polynomial **lower bounds on (\lambda_p)** for circulants. The missing direction is a polynomial **upper bound on (\lambda_p)** at fixed interior (c), followed by matching exponents. The strongest fully solved special case is exactly square circulant: (n\lambda_n\Rightarrow\operatorname{Exp}(\text{rate }1/2)), hence exponent 1.

**Qualification:** This is a documented search verdict, not an exhaustive nonexistence theorem. MathSciNet, Google Scholar and Semantic Scholar could not be directly searched successfully; details are in §8.

## 1. Source identification and corrections to the statement

The distinctive theorem numbers, §3 simulations and conclusion on p. 22 identify:

**Alexei Onatski and Vladislav Kargin (2026).** *The smallest singular value of large random rectangular Toeplitz and circulant matrices.* Electronic Journal of Probability **31**, article **2**, 1–30. [DOI: 10.1214/25-EJP1462](https://doi.org/10.1214/25-EJP1462). [arXiv:2412.17091](https://arxiv.org/abs/2412.17091). [Author-hosted published PDF](https://slavakargin.github.io/bu/assets/kargin_onatski26_toeplitz.pdf).

The journal PDF was read directly. None of the available uploaded PDFs matched this source; identification therefore rests on the supplied textual and theorem-number clues, not on an asserted match to an attachment. The published version, rather than the differently numbered preprint, supplies the theorem references below. The article number is **2**, not 1462; the latter occurs in the DOI and in an erroneous secondary citation.

The intended matrices are \[ X\_{ij}=x\_{j-i}\quad\text{or}\quad X\_{ij}=x\_{(j-i)\bmod n}, \qquad x\_\ell\overset{\mathrm{iid}}\sim N(0,1), \] with (1\le i\le p\le n), (1\le j\le n), and \[ S=\frac1nXX^\top,\qquad \lambda_p=\frac{s\_{\min}(X)^2}{n}. \]

Two corrections matter:

- **The generators are i.i.d.; the matrix entries are not mutually independent.** Entries are repeated along diagonals. The independent-entry rectangular Gaussian model is a different problem and has a positive limiting lower edge for (c\<1).
- **The reported simulation trend is slower decay at smaller (c)**, corresponding to a fitted exponent that increases, rather than decreases, as (c) increases across the reported aspect ratios. This is numerical evidence, not a theorem establishing monotonicity of an exact exponent.

These are repairs to the intended conjecture, not reasons to classify the structured-matrix problem as invalid. No located result establishes that the Toeplitz and circulant exponents must coincide.

## 2. Stage 1 — exact and near-exact matches

The exact-match searches identified Onatski–Kargin as the paper posing the question. In §5, p. 22, it states:

> “In future research, it would be valuable to prove that the rate of convergence is indeed polynomial and characterize it precisely.”

The preceding paragraph says the Monte Carlo exercises suggest polynomial decay and that the bounds in Theorems 2.5–2.6 could be suboptimal.

**Outcome:** The precise open question was verified in a primary source. No other located exact-match result proves or disproves the general conjecture. Consequently, there was no full resolution at which to stop the search.

## 3. Stage 2 — key-term combinations and strongest applicable bounds

### Both dense models

Onatski–Kargin, Theorem 2.1, proves that for every fixed (c\in(0,1\]), some (\beta(c)\>0) satisfies \[ \lambda_p=o_P!\left(\exp{-\beta(c)(\log p)^{1/3}}\right). \] Theorem 2.4 also proves convergence to zero of each fixed positive integer moment, and indeed states the result for every (\kappa\ge1). It does **not** identify an exact expectation decay rate.

**Crucial direction:** A subpolynomial *upper envelope* for (\lambda_p) does not prove that (\lambda_p) itself decays subpolynomially. A polynomially decaying random variable also satisfies this envelope. The source explicitly explains this after Theorem 2.4. Ambiguous abstract/search-result wording must not be read as disproving the conjecture.

### Rectangular circulants only

For every fixed integer (m\ge2) with \[ c\<\frac{1}{\pi(m-1)}, \] Theorem 2.5 gives, for every (\varepsilon\>0), \[ \Pr{\lambda_p\>p^{-1/m-\varepsilon}}\longrightarrow1. \]

Theorem 2.6 gives a second regime, described in the surrounding text and proof by (c\le(1-\delta)/m), for fixed (m\ge2) and fixed (\delta\>0), with \[ \Pr{\lambda_p\>p^{-1/2-1/(2m)-\varepsilon}}\longrightarrow1. \] It also states the bound (\lambda_p\>p^{-1-\varepsilon}) with probability tending to one for (c\in\[1/2,1\]). The explanation on p. 6 notes that the square-circulant embedding argument gives this last bound for **every** (c\in(0,1\]), albeit less sharply for small (c).

**Textual caution:** The published Theorem 2.6 begins “Under assumptions of Theorem 2.5,” although the subsequent prose explicitly says its new regime covers (\pi^{-1}\le c\<1/2), outside Theorem 2.5’s range. The second-regime formulation above follows that prose and proof. The verdict does not depend on resolving this cross-reference issue. Theorem 2.5 is reported with its actual integer parameter; no continuous optimization of (m) has been silently substituted.

All these inequalities are **lower bounds on the eigenvalue**, equivalently upper bounds on a possible decay exponent. They do not supply a fixed (\eta(c)\>0) with \[ \Pr{\lambda_p\le p^{-\eta(c)}}\to1. \] For a circulant, if (R_p=-\log\lambda_p/\log p), the universal lower bound gives (R_p\le1+\varepsilon) with high probability. Theorem 2.1 only supplies a vanishing lower scale of order ((\log p)^{-2/3}) for (R_p), not a positive limiting exponent.

### Why sensing results do not settle this

Sparse restricted-isometry guarantees, guarantees for randomly selected rows, and estimates in much wider regimes are not interchangeable with the smallest eigenvalue of the full row Gram matrix for **consecutive rows** at fixed positive (p/n). The combination searches located no applicable sharp two-sided polynomial result in compressed sensing or randomized numerical linear algebra.

## 4. Stage 3 — forward citation chain

The successful OpenAlex lookup for source work **W7118195366**, filtered to publication dates through the cutoff, returned **two citing works**. Both citations were verified in the papers’ full HTML. This is the complete returned list, not a claim to have retrieved every citation in existence.

| Verified citing paper | Citation location | Relevance to requested categories (a)–(d) |
|----|----|----|
| **Paulo Manrique (2026)**, *The condition number of a random banded Toeplitz matrix is typically large*. [arXiv:2602.12581](https://arxiv.org/abs/2602.12581), v1 February 13, 2026. | §1; reference \[21\]. | Studies **square, fixed-bandwidth** Toeplitz matrices and bandwidth asymmetry. Neither a solution nor a counterexample for the dense rectangular Gaussian model; no applicable (a), (b), or (c), and no located explicit restatement of this exact gap under (d). |
| **Arup Bose and Pradeep Vishwakarma (2026)**, *Revisiting Toeplitz and Hankel random matrices via (*)-convergence of circulant-type matrices\*. [arXiv:2605.16160](https://arxiv.org/abs/2605.16160), v1 May 15; v2 September 17, 2026. | §1 background citation; reference \[19\]. | Joint (\*)-convergence, moments and limiting empirical spectral distributions. Does not control the least eigenvalue at the requested scale; no applicable (a)–(c), and no located explicit restatement of this exact rate question under (d). |

A separate, highly relevant-looking candidate was checked directly: **Alexei Onatski (2025)**, *Precise asymptotics for the norm of large random rectangular Toeplitz matrices*, [arXiv:2509.04349](https://arxiv.org/abs/2509.04349), September 4, 2025. Its Theorems 1–2 concern the **largest** singular value. In particular, the rectangular circulant norm divided by (\sqrt{p\log n}) converges to 1. Its bibliography was checked and does **not** list Onatski–Kargin; it should not be added to the verified forward-citation table. It supplies no missing smallest-eigenvalue bound.

The source preprint dates from December 2024, and the journal paper from 2026; it is not a less-than-six-month-old source at the cutoff. Nonetheless, the specialized topic, small indexed citation set and database access gaps make coverage incomplete. **A follow-up check in February–May 2027 is advisable.**

## 5. Stage 4 — backward citation chain and attribution

The source’s introduction, pp. 3–4, distinguishes previous square results from its rectangular contribution. Its bibliography yields the following relevant branches.

| Prior work / branch | Applicable information | Gap relative to the conjecture |
|----|----|----|
| **Barrera–Manrique-Mirón (2022)**, *The asymptotic distribution of the condition number for random circulant matrices*, Extremes **25**, 567–594. [DOI](https://doi.org/10.1007/s10687-022-00442-w); [full text](https://arxiv.org/html/2109.02282). Source \[7\]. | Theorem 1.2 and Corollary 1.3(iii): exact limiting smallest-singular-value law for square real circulants; see §6 below. | Fully solves exactly square circulant, not general rectangular Toeplitz/circulant. |
| **Meckes (2009)**, *Some results on random circulant matrices*. [DOI](https://doi.org/10.1214/09-IMSCOLL514). Source \[37\]. | Source reports Corollary 5: square **complex** Gaussian circulant normalized Gram minimum is exponential with mean (1/n). | Different real/complex constant; square-only. |
| **Pan, Svadlenka and Zhao (2015)**, *Estimating the norms of random circulant and Toeplitz matrices and their inverses*, LAA **468**, 197–210. [DOI](https://doi.org/10.1016/j.laa.2014.06.027). Source \[40\]. | Probabilistic square structured-matrix norm/inverse bounds, cited by the source for Gaussian Toeplitz minima. | No located extension giving the exact proportional rectangular exponent. This is the relevant bibliography entry, not “Pan–Zhou.” The early preprint has different authorship. |
| **Manrique-Mirón (2022)**, *Random Toeplitz matrices: The condition number under high stochastic dependence*. [DOI](https://doi.org/10.1142/S2010326322500277); [arXiv:2005.09775](https://arxiv.org/abs/2005.09775). Source \[32\]. | Source p. 6 uses its Theorem 2.6 and embedding for a universal circulant polynomial lower bound, also beyond Gaussian generators. | One-sided bound, not a polynomial upper bound or exact rectangular exponent. |
| **Bose, Gangopadhyay and A. Sen (2010)**, *Limiting spectral distribution of XX′ matrices*, AIHP **46**, 677–707. Source \[13\]. | Bulk spectral laws and a support question motivating the source. | Bulk convergence does not control a vanishing proportion of extreme eigenvalues. |
| **Bose–A. Sen (2007)** and **Sen–Virág (2013)**; source \[16\], \[43\]. | Spectral norm / top eigenvalue results. Onatski (2025) extends this largest-singular-value direction to rectangular matrices. | Largest, not smallest, singular value. |
| **Rauhut (2009)**, *Circulant and Toeplitz Matrices in Compressed Sensing*, SPARS’09; source \[41\]. | Structured sensing and sparse-vector guarantees. | Not the full Gram minimum in the target contiguous-row proportional model. |
| **Tao–Vu (2010)**, source \[48\], and Rudelson–Vershynin-type least-singular-value theory. | Independent-entry anti-concentration and invertibility methods. | Their hypotheses cannot simply be transferred to diagonally repeated Toeplitz/circulant entries. |
| **Manrique-Mirón (2023)**, *Condition number of random tridiagonal Toeplitz matrix*, [arXiv:2305.11971](https://arxiv.org/abs/2305.11971); source \[33\]. | Tridiagonal structured case. | Fixed bandwidth, not dense proportional rectangular matrices. |

**Outcome:** No later extension located along these branches resolves or improves the target rectangular rate beyond the source’s bounds. Attribution in this table is primarily grounded in the source’s discussion and bibliography; it is not a claim that every older paper’s complete proof was independently audited.

## 6. Precisely what is solved: exactly square real circulant

For (p=n) exactly, Barrera–Manrique-Mirón prove \[ s\_{\min}(C_n)\Rightarrow R,\qquad \Pr{R\le x}=1-e^{-x^2/2},\quad x\ge0. \] Their hypotheses include i.i.d. real mean-zero, variance-one generators with a finite ((2+\delta))-moment, hence include standard Gaussians. Applying the continuous mapping theorem in the present normalization gives \[ \boxed{\\ n\lambda_n=s\_{\min}(C_n)^2 \Rightarrow R^2\sim\operatorname{Exp}(\text{rate }1/2)\\ }. \] Thus \[ -\frac{\log\lambda_n}{\log n}\xrightarrow{P}1, \qquad Q_k(\lambda_n)\sim\frac{-2\log(1-k)}{n},\quad 0\<k\<1. \] This supplies the exponent and each fixed quantile constant in this special case. It does **not** imply (n\lambda_n) converges to a deterministic constant.

**Boundary distinction:** “(p=n) exactly” is narrower than “(p/n\to1).” The latter includes sequences with (n-p\to\infty). The square theorem alone does not establish the same law or exponent along every such sequence. It also does not solve square Toeplitz matrices.

## 7. Stage 5 — adjacent results and the remaining gap

Targeted searches followed the source’s three anchors and proof ingredients:

- **Theorem 2.1:** periodogram variational bounds, localized Gaussian Fourier pairs, and small Gaussian ellipsoid probabilities. The source explicitly builds on localization ideas from **Alex H. Barnett (2022)**, *How exponentially ill-conditioned are contiguous submatrices of the Fourier matrix?*, SIAM Review **64**, 105–131, source \[6\]. This deterministic Fourier-submatrix result is not itself the stochastic eigenvalue exponent sought here.
- **Theorem 2.5:** an (L^1) Bernstein inequality controls the variation of a trigonometric polynomial.
- **Theorem 2.6:** a Stechkin/Bernstein-type persistence bound near a trigonometric-polynomial maximum.

No located follow-up replaces the subpolynomial eigenvalue upper envelope by (p^{-\eta(c)}) with fixed positive (\eta(c)) for general interior (c), or sharpens the circulant lower bounds to a matching exponent. The later rectangular norm result concerns the opposite spectral edge; the banded result changes the ensemble; bulk (\*)-convergence does not address the gap.

A precise formulation of a first major target would be \[ -\frac{\log\lambda_p}{\log p}\xrightarrow{P} \theta\_{\mathrm{model}}(c)\>0,\qquad 0\<c\<1. \] This logarithmic exponent statement is weaker than establishing (Q_k(\lambda_p)\sim\alpha\_{\mathrm{model},c,k}p^{-\theta\_{\mathrm{model}}(c)}), or a nondegenerate scaled limiting law. Those stronger conclusions should not be conflated with merely proving polynomial upper and lower bounds.

## 8. Search audit and access limitations

The five stages were performed in the requested order, with supplementary verification of candidate papers afterward. No stage produced a definitive full resolution.

### Representative queries

1.  **Exact / near-exact:** `"smallest eigenvalue" "rectangular Toeplitz" "circulant" "polynomial"`; `Toeplitz circulant exp 1/3 smallest eigenvalue`; variants of `exp(-beta log^{1/3}(p))`; `"rate of convergence" "lambda_p" "Toeplitz" "circulant"`.
2.  **Combinations:** random rectangular Toeplitz/circulant + least singular value + polynomial decay; condition number + proportional aspect ratio; structured sensing + smallest singular value + sharp exponent, including 2025–2026 qualifiers.
3.  **Forward:** source title, DOI and arXiv identifier; OpenAlex filter `cites:W7118195366,to_publication_date:2026-11-29`, page size 200. The successful response reported two results; both were screened in full HTML and their source references verified.
4.  **Backward:** source references \[7\], \[13\], \[16\], \[32\], \[33\], \[37\], \[40\], \[41\], \[43\], \[48\]; follow-up searches for rectangular extensions of square norm/inverse and least-singular-value results.
5.  **Adjacent:** `"rectangular" "Toeplitz" "smallest" "Bernstein"`; `"rectangular" "circulant" "polynomial rate"`; `"Onatski" "Kargin" "Gaussian Fourier"`; related localization and sharp-exponent combinations.

### What was and was not accessible

| Resource | Access achieved / limitation |
|----|----|
| **arXiv** | Abstracts and primary full texts retrieved for the source and relevant candidates. General-web discovery supplemented direct access; this was not a comprehensive download of all arXiv records. |
| **MathSciNet** | Direct access redirected to institutional authentication. No successful internal search; no claim of exhaustive MathSciNet coverage. |
| **Google Scholar** | Direct search returned HTTP 403. No successful internal search or complete “cited by” list. |
| **Semantic Scholar** | Direct Graph API request returned HTTP 429. No complete citation list retrieved there. |
| **OpenAlex** | One successful citation-list lookup returned two papers. A later refresh was rate-limited; the table reports the earlier successful retrieval. |
| **Academia** | A targeted full-text search was attempted; returned results did not identify an additional resolution. |
| **General web search** | Used across the five stages. Site-restricted query attempts did not reliably honor the requested site operators, so they are not represented as successful internal database searches. Synthesized summaries were not used in place of primary theorem statements. |
| **Published source** | Direct publisher access was blocked; the author-hosted journal PDF was successfully read, including the theorem statements, conclusion and bibliography. |

**Confidence:** High in the source identification, theorem directions, and exactly square-circulant special case. Moderate in the negative literature finding because the requested major citation databases were not all accessible. The defensible conclusion is **“no later resolution located as of the cutoff,”** not “no such paper exists.”
