# Co-Scientist literature review — Conjecture 1

Source paper: Onatski–Kargin (2026), *The smallest singular value of large random rectangular Toeplitz and circulant matrices*, EJP 31, paper 2.  
Prompt: `david/prompts/gemini/cosci-litreview-conjecture.md` (with Candidate #1 JSON substituted)  
Co-Scientist chat: https://www.academia.edu/co-scientist/chats/4471523c-23ae-43aa-b0db-5354166fea8c

---

# Candidate \#1 — Lower support edge of rectangular Toeplitz and circulant Gram laws

**Literature cutoff:** November 29, 2026\
**Verdict:** **OPEN — no published or preprint resolution located in the accessible literature.**\
**Scope:** Gaussian generators; fixed aspect ratio (p/n\to c\in(0,1)); the limiting empirical spectral measure of (XX^\top/n), not merely its smallest eigenvalue.

> **Coverage qualification.** This is a qualified literature-status assessment, not an exhaustive certification. The source and original question were verified in primary PDFs. Both forward citations returned by OpenAlex were checked in full text at the relevant results and citation passages. All 22 records returned for citations to the 2010 paper were screened bibliographically; the most directly relevant later papers were inspected in primary text. Direct MathSciNet, Google Scholar, and Semantic Scholar access was blocked or rate-limited. Consequently, “all citing papers” below means all records returned by the accessible index under the stated cutoff, not all citations in existence.

## 1. Verdict in the requested format

``` text
STATUS: open
EVIDENCE: Onatski and Kargin (2026), Electronic Journal of Probability
31, paper 2, p. 3: explicitly leave proving or rejecting separation of
the limiting spectral support from zero for future study. No subsequent
resolution was located through the November 29, 2026 cutoff.
CLOSEST_PARTIAL_RESULT: Onatski and Kargin (2026), Theorem 2.1:
for each fixed c in (0,1], for both Gaussian rectangular Toeplitz and
circulant models, lambda_min(XX^T/n) = o_P(exp[-beta(c)(log p)^(1/3)])
for some beta(c)>0. Gap: this controls the bottom eigenvalue, not a
positive limiting fraction of eigenvalues arbitrarily close to zero.
```

**Toeplitz:** open in the searched literature for fixed (0\<c\<1).\
**Circulant:** likewise open in the searched literature for fixed (0\<c\<1).\
**Precise value of the lower support endpoint:** no established formula located for either model in this regime.

“Partially resolved” would overstate what the identified extreme-eigenvalue theorem says about the formal bulk-support question. It is substantial adjacent progress, but does not establish or exclude a positive bulk gap, even at the motivating value (c=1/3). The candidate is not invalid merely because the minimum tends to zero.

## 2. Source identification and attachment discrepancy

The distinctive wording identifies:

**\[S\] Alexei Onatski and Vladislav Kargin.** *The smallest singular value of large random rectangular Toeplitz and circulant matrices.* **Electronic Journal of Probability 31 (2026), paper 2, 1–30.** DOI: [10.1214/25-EJP1462](https://doi.org/10.1214/25-EJP1462). Preprint: [arXiv:2412.17091](https://arxiv.org/abs/2412.17091), first submitted December 22, 2024; latest listed arXiv revision January 20, 2025. [Author-hosted journal PDF](https://slavakargin.github.io/bu/assets/kargin_onatski26_toeplitz.pdf).

The **journal PDF**, rather than the older arXiv numbering, matches the brief exactly: the question is discussed in **§1, p. 3**, the main decay result is **Theorem 2.1**, and reference **\[13\]** is Bose–Gangopadhyay–Sen (2010). The journal paper was accepted December 18, 2025. The arXiv version labels the corresponding main result Theorem 1.

The workspace PDFs inspected under the filenames `10.1214_26-EJP1555.pdf`, `2310.09592.pdf`, and `2310.09592(1).pdf` concern Brownian continuum random trees or random-walk cut points, not this question. The identification above therefore comes from matching and verifying the quoted passage, not from attributing unrelated attachments to this source.

### Explicit statement of what remains open

On p. 3, \[S\] says:

> “Our finding that λp converges to zero casts doubt on the hypothesis that the support of the limiting spectral distribution is separated from zero when c \< 1. However, it is not inconsistent with this hypothesis.”

It then explains the possibility of (o(p)) small eigenvalues below a positive support edge and concludes:

> “We leave proving or rejecting the hypothesis for future study.”

This is direct evidence that **\[S\] itself does not resolve the candidate**, not a retrospective inference from its abstract.

## 3. Search stage 1 — Exact and near-exact matching

The following distinctive combinations were searched first through web discovery, followed by primary-source retrieval:

- `"rectangular Toeplitz" "limiting spectral distribution" "bounded away from zero"`
- `"rectangular circulant" "limiting spectral distribution" "support"`
- `"infimum of the support" "Toeplitz" "circulant"`

**Exact-question matches located:**

| Work | Relationship to the question | Finding |
|----|----|----|
| Onatski–Kargin (2026), \[S\], §1 p. 3 | Explicitly references the question and discusses its status | Open; smallest-eigenvalue decay does not settle support separation |
| Bose–Gangopadhyay–Sen (2010), \[BGS\], §5.6(i), p. 705 | Original formulation motivated by a Toeplitz simulation at (c=1/3) | Asks whether the lower support edge is strictly positive and what its value is |

No exact-match paper proving or disproving the bulk-gap assertion was located.

### Database-access audit

| Requested resource | What was possible | Limitation |
|----|----|----|
| arXiv | Located source, read abstract/version history and full text; inspected relevant later arXiv papers | Discovery used web/OpenAlex as well as arXiv pages, not a complete native arXiv search export |
| MathSciNet | Attempted direct publication-search access; attempted web discovery of relevant records | Direct request returned HTTP 403; no authenticated MathSciNet search was completed |
| Google Scholar | Attempted a direct exact-phrase search and web discovery | Direct request returned HTTP 429; Scholar’s complete cited-by list was not retrieved |
| Semantic Scholar | Attempted the source-paper graph API with citations requested; web discovery | API returned HTTP 429; no complete Semantic Scholar result set obtained |
| OpenAlex, supplementary | Source DOI/arXiv lookup, forward-citation queries for \[S\] and \[BGS\], recent-work search | Index coverage and reference matching are not exhaustive |
| Academia, supplementary | Full-text search for rectangular Toeplitz/support terminology | Returned unrelated numerical-linear-algebra material; no useful resolution |

Requested site restrictions were not reliably honored by the web-search service, so site-directed web queries are **not** represented here as successful native searches of those databases.

## 4. Search stage 2 — Key-term combinations

Combinations of rectangular Toeplitz/circulant, limiting spectral distribution, support/lower edge, and sample autocovariance/patterned-matrix terminology were used. Searches included:

- `"random rectangular Toeplitz matrix" "limiting spectral distribution" "support"`
- `"rectangular circulant matrix" "lower edge" "spectral"`
- `"Toeplitz" "Bose" "Gangopadhyay" "Sen" "2010" support`

The most relevant primary works, beyond \[S\] and \[BGS\], were:

| Work | Applicable content | Why it does not determine the requested lower edge |
|----|----|----|
| **Bose–Sen (2023), \[BS\]**, Theorem 2.2 and §5 | Generalizes existence/moment results for rectangular patterned Gram matrices, including nonsymmetric Toeplitz and circulant matrices | The patterned theorem concerns convergence of the **expected ESD** in its general setting; it does not establish the positive/zero lower edge of the fixed-i.i.d. Gaussian law |
| **Kiran Kumar–Maurya–Saha (2023), \[KMS\]**, §5, Theorems 25–27 and Remark 28 | Limiting moments and fluctuations for nonsymmetric rectangular Toeplitz Gram matrices; polynomial linear statistics. Theorems 25–27 use a zero diagonal; Remark 28 discusses nonzero diagonals | No support-endpoint formula or positive-mass-near-zero theorem was located; polynomial fluctuation theorems alone do not settle a support gap |
| **Basak–Bose–Sen (2014), \[ACV\]**, Theorems 2.1–2.3 | Existence and unbounded support for sample autocovariance laws; banded/tapered variants | The sample autocovariance estimator is a different matrix construction; “unbounded support” is not a statement about reaching zero |

**Important model check.** In \[ACV\], the sample ACVM has entries based on the lag-dependent truncated sum \[ \widehat\gamma(k)=\frac1n\sum\_{i=1}^{n-\|k\|}X_iX\_{i+\|k\|}. \] This is not automatically the same ensemble as the fixed-length sliding-window rectangular Toeplitz Gram matrix in the brief. Its consistency results for tapering/banding also change the asymptotic model. They must not be substituted for the requested fixed-(c) statement.

## 5. Search stage 3 — Forward citations to the source

OpenAlex resolves both the source DOI and the arXiv DOI to **W7118195366**. The query

`works?filter=cites:W7118195366,to_publication_date:2026-11-29&per-page=100`

returned **two records**, with no additional page needed. Both source citations were confirmed in their full-text bibliographies and introduction passages.

| Citing work | Citation context and result checked | Classification relative to (a) prove, (b) disprove, (c) special case, (d) restate as open |
|----|----|----|
| **Paulo Manrique (2026).** *The condition number of a random banded Toeplitz matrix is typically large.* [arXiv:2602.12581](https://arxiv.org/abs/2602.12581), February 13, 2026 | Cites \[S\] as reference \[21\] in its introduction’s discussion of Toeplitz conditioning. Studies banded **square** Toeplitz matrices and the role of lower/upper bandwidth asymmetry | **None of (a)–(d): adjacent citation only.** Does not resolve a fixed-aspect-ratio dense rectangular Gram law or explicitly restate this exact question |
| **Arup Bose and Pradeep Vishwakarma (2026).** *Revisiting Toeplitz and Hankel random matrices via (*)-convergence of circulant-type matrices.\* [arXiv:2605.16160](https://arxiv.org/abs/2605.16160), v2 September 17, 2026 | Cites \[S\] as reference \[19\] in a general introduction paragraph. Theorems 4.1–4.5 give square Toeplitz/Hankel (\*)-limits and LSD representations; Remark 4.1 leaves a dependence structure unidentified | **None of (a)–(d): adjacent citation only.** No rectangular (0\<c\<1) lower-support conclusion |

**Why there is a fifth classification:** forcing either of these papers into “restates it as open” would misdescribe its text. Neither paper is a resolution, a special-case resolution of this candidate, or an explicit restatement of this exact open problem.

**Metadata caution:** the arXiv abstract page and OpenAlex list Bose and Vishwakarma as authors of the second paper; the rendered HTML title block displays only Vishwakarma. The table follows the arXiv bibliographic record. This discrepancy does not affect the theorem or citation-context assessment.

## 6. Search stage 4 — Original attribution and its citation chain

### 6.1 Original question

**\[BGS\] Arup Bose, Sreela Gangopadhyay, and Arnab Sen.** *Limiting spectral distribution of XX′ matrices.* **Annales de l’Institut Henri Poincaré, Probabilités et Statistiques 46(3) (2010), 677–707.** DOI: [10.1214/09-AIHP329](https://doi.org/10.1214/09-AIHP329). [Open primary PDF](https://www.numdam.org/article/AIHPB_2010__46_3_677_0.pdf).

Theorems **1(i)** and **4(i)** establish existence of the nonsymmetric Toeplitz and circulant Gram LSDs under the paper’s Regime I assumptions. Those assumptions cover i.i.d. mean-zero, variance-one generators, including Gaussian inputs.

The original lower-edge question is in **§5.6(i), printed p. 705 (PDF p. 29)**:

> “The more interesting evidence is that the support of the LSD excludes a neighbourhood of zero.”

After comparison with the Marchenko–Pastur lower endpoint, it says:

> “It will be interesting to prove that the infimum of the support in this case is also strictly positive and find its value.”

**Attribution precision:** this paragraph is specifically about the **nonsymmetric Toeplitz** simulation with (p=300), (p/n=1/3). Figure 1’s caption specifies uniform generators (U(-\sqrt3,\sqrt3)), not Gaussian generators. The LSD universality theorem makes that experiment relevant to Gaussian inputs. However, the paragraph is not a proof, and it does not itself separately formulate an all-(c) circulant conjecture. The brief’s two-model formulation is broader than the literal original simulation question; \[S\] treats both models and discusses the broader support hypothesis.

### 6.2 Relevant later work in the 2010 citation chain

OpenAlex record **W2032822093** identifies \[BGS\]. The cutoff-filtered citation query returned **22 records**; its displayed unfiltered cited-by count was 23. This review uses the returned records, not the headline count. The directly relevant results inspected are \[ACV\], \[BS\], \[KMS\], and \[S\]. None supplies a positive lower support bound or proves zero is in the support for the candidate’s fixed (0\<c\<1) regime.

| Relevant work | Strongest relevant content inspected | Status contribution |
|----|----|----|
| \[ACV\] Basak–Bose–Sen (2014) | Theorem 2.1 establishes a universal ACVM LSD and, under stated coefficient conditions, unbounded support; Theorem 2.3 treats banding/tapering. Remark 2.1(iv) distinguishes the nonsymmetric Toeplitz Gram problem | Adjacent LSD theory, not this lower edge |
| \[BS\] Bose–Sen (2023) | Theorem 2.2 gives a generalized expected-ESD existence theorem for eight rectangular patterned constructions; §5 treats their moments | Generalizes existence, not support separation |
| \[KMS\] Kiran Kumar–Maurya–Saha (2023) | §5 addresses nonsymmetric rectangular Toeplitz moments and fluctuations | No lower-edge resolution located |
| \[S\] Onatski–Kargin (2026) | Theorem 2.1 gives decay of the smallest eigenvalue; p. 3 expressly preserves the bulk-support question | Closest extreme-eigenvalue progress; exact question remains open there |

### 6.3 Complete returned-record screening inventory

**Reading depth:** “primary” means the relevant primary-text statements were inspected, not necessarily that every proof was rederived. “Metadata” means title/abstract/index screening only; it is not a claim that a potentially inaccessible full text has been conclusively excluded.

| \# | Returned citing record | Screening outcome | Depth |
|----|----|----|----|
| 1 | Bose–Hazra–Saha, *Patterned Random Matrices and Method of Moments* (2011), [DOI](https://doi.org/10.1142/9789814324359_0142) | General moment-method treatment; no resolution identified from available metadata | Metadata |
| 2 | Basak–Bose–Sen, *Limiting spectral distribution of sample autocovariance matrices* (2014), [DOI](https://doi.org/10.3150/13-BEJ520) | Different ACVM construction; see above | Primary |
| 3 | Langmore et al., *Hamiltonian Monte Carlo in Inverse Problems. Ill-conditioning and Multimodality* (2022), [DOI](https://doi.org/10.1615/int.j.uncertaintyquantification.2022038478) | HMC conditioning/preconditioning, not an identified lower-edge result for this ensemble | Metadata |
| 4 | Basak–Bose, *Limiting spectral distributions of some band matrices* (2011), [DOI](https://doi.org/10.1007/s10998-011-7113-5) | Band-matrix LSDs; no resolution identified from available metadata | Metadata |
| 5 | Basak–Bose, *Balanced random and Toeplitz matrices* (2010), [DOI](https://doi.org/10.1214/ecp.v15-1537) | Different entry-dependent balancing/normalization | Metadata |
| 6 | Basu–Bose–Ganguly–Hazra, *Spectral properties of random triangular matrices* (2012), [arXiv](https://arxiv.org/abs/1110.1062) | Triangular patterned models, not the dense rectangular candidate | Metadata |
| 7 | Bose–Sen, *XXᵀ matrices with independent entries* (2023), [DOI](https://doi.org/10.30757/ALEA.v20-05) | Generalized patterned Gram existence/moments; see above | Primary |
| 8 | Friesen–Löwe–Stolz, *Gaussian fluctuations for sample covariance matrices with dependent data* (2012), [DOI](https://doi.org/10.1016/j.jmva.2012.08.004) | Fluctuation theory; no candidate lower-edge result identified | Metadata |
| 9 | Adamczak, *On the Operator Norm of Random Rectangular Toeplitz Matrices* (2013), [DOI](https://doi.org/10.1007/978-3-0348-0490-5_16) | Upper extreme/operator norm rather than lower support edge | Metadata; also discussed in \[S\] and the later norm paper |
| 10 | Adamczak, *Random non-Abelian G-circulant matrices. Spectrum of random convolution operators on large finite groups* (indexed 2020), [arXiv](https://arxiv.org/abs/1712.04772) | Full group convolution operators, not this rectangular truncation | Metadata |
| 11 | Adhikari–Bose–Maurya, *Convergence of high dimensional Toeplitz and related matrices with correlated inputs* (2024), [DOI](https://doi.org/10.30757/ALEA.v21-71) | Joint convergence with correlated inputs; no lower-edge resolution identified in metadata | Metadata |
| 12 | Onatski–Kargin, *The smallest singular value of large random rectangular Toeplitz and circulant matrices* (2026), [DOI](https://doi.org/10.1214/25-EJP1462) | Explicitly leaves candidate open | Primary |
| 13 | Bose–Mitra–Sen, *Limiting Spectral Distribution of Random k-Circulants* (indexed 2010), [arXiv](https://arxiv.org/abs/0903.0128) | Different circulant model | Metadata |
| 14 | Bose–Sen, *Finite Diagonal Random Matrices* (indexed 2011), [DOI](https://doi.org/10.1007/s10959-011-0378-z) | Different finite-diagonal setting | Metadata |
| 15 | Kiran Kumar–Maurya–Saha, *Linear eigenvalue statistics of XX′ matrices* (2023), [DOI](https://doi.org/10.1063/5.0156637) | Rectangular Gram fluctuations/moments; see above | Primary |
| 16 | Bhattacharjee–Bose, *Spectrum of High-Dimensional Sample Covariance and Related Matrices: A Selective Review* (2024), [DOI](https://doi.org/10.1007/978-981-99-9994-1_2) | Review; full text not checked, so no conclusive exclusion claim | Metadata |
| 17 | Langmore et al., *A Condition Number for Hamiltonian Monte Carlo* (2019), [arXiv](https://arxiv.org/abs/1905.09813) | Preprint related to \#3; retained as a separate returned record, not counted as an independent lower-edge development | Metadata |
| 18 | Shang, *On the skew-spectral distribution of randomly oriented graphs* (2017), [arXiv](https://arxiv.org/abs/1702.02304) | Different random-graph model | Metadata |
| 19 | Bose–Vishwakarma, *Patterned matrices with random walk entries* (2025), [arXiv](https://arxiv.org/abs/2512.04612) | Time-dependent patterned-matrix convergence; no fixed-c lower-edge result identified in abstract | Metadata |
| 20 | Biswas, *Future cellular systems: fundamentals and the role of large antenna arrays* (2017), [repository](http://hdl.handle.net/1842/23470) | Application thesis; full text not checked | Metadata |
| 21 | Ramanan, *Generating Functions* (2011), [DOI](https://doi.org/10.1201/b11432-10) | Generic chapter record; reference-match relevance not verified | Metadata |
| 22 | Bose–Hazra, *Contribution of Indian Probabilists and Statisticians in Random Matrices: A Brief Survey* (indexed 2025), [DOI](https://doi.org/10.1007/978-981-95-6152-0_7) | Survey; full text not checked, so no conclusive exclusion claim | Metadata |

The inventory is intentionally conservative: bibliographic screening and full-text verification are not interchangeable.

## 7. Search stage 5 — Adjacent extreme-eigenvalue results and subsequent extensions

### 7.1 The exact source theorem and two related results

Write (\lambda_p=\lambda\_{\min}(XX^\top/n)).

**Theorem 2.1 of \[S\], pp. 4–5.** For both Gaussian Toeplitz and circulant models, for every fixed (c\in(0,1\]), some (\beta(c)\>0) satisfies \[ \lambda_p=o\_{\mathbb P}!\left(\exp{-\beta(c)(\log p)^{1/3}}\right). \] This is an upper bound on the eigenvalue scale. The comparison function is subpolynomial but faster-decaying than every inverse power of (\log p). **It does not prove that the actual eigenvalue decay is subpolynomial**, since a faster-decaying sequence also satisfies this bound.

**Theorem 2.4 of \[S\], p. 5.** Under the same assumptions, for every (\kappa\ge1), \[ \mathbb E\[\lambda_p^\kappa\]\longrightarrow0. \] Thus even convergence of all these positive moments of the minimum does not supply a bulk-mass statement.

**Theorem 2.5 of \[S\], p. 5, circulant only.** For a fixed integer (m\ge2), if \[ c\<\frac1{\pi(m-1)}, \] then, for every sufficiently small fixed (\varepsilon\>0), \[ \mathbb P{\lambda_p\>p^{-1/m-\varepsilon}}\longrightarrow1. \] This is a lower bound on the minimum, equivalently an upper bound on its possible decay exponent. It still tends to zero and therefore establishes neither a positive lower support edge nor positive limiting mass near zero. This particular theorem does not cover (c=1/3), since (1/3\>1/\pi); it should not be advertised as doing so. The source also gives other circulant rate bounds in Theorem 2.6.

### 7.2 The missing implication

Define \[ \mu\_{p,n}=\frac1p\sum\_{j=1}^p\delta\_{\lambda_j(S)}. \] A statement about (\lambda_p) is compatible with only one, or any (o(p)), eigenvalues lying below a positive bulk edge. Their empirical mass vanishes. Even proving that the **number** of low eigenvalues diverges would not suffice if that number remains (o(p)).

To establish (0\in\operatorname{supp}\mu_c), one needs a conclusion such as \[ \mu_c(\[0,\varepsilon))\>0\qquad\text{for every }\varepsilon\>0. \] If an atom at zero is separately ruled out, this can be written with ((0,\varepsilon)). No such conclusion for the candidate’s full fixed-(c) Gaussian models was located in the inspected papers. Conversely, establishing a positive gap requires proving (\mu_c(\[0,a))=0) for some (a\>0), not merely a finite-size minimum bound.

### 7.3 Later or closely adjacent work checked

- **Onatski (2025), *Precise asymptotics for the norm of large random rectangular Toeplitz matrices*, [arXiv:2509.04349](https://arxiv.org/abs/2509.04349).** Gives precise **largest** singular-value asymptotics, including rectangular circulants. Theorem 2 gives (\|C\_{p\times n}\|/\sqrt{p\log n}\to1) in probability under its assumptions. This does not determine lower bulk support. Its inspected reference list does not cite \[S\], so it is listed as adjacent work, not silently added to the forward-citation count. The author is **Alexei Onatski alone** in the inspected version.
- **Manrique (2026), arXiv:2602.12581.** Banded square conditioning, not the candidate’s dense rectangular bulk law.
- **Bose–Vishwakarma (2026), arXiv:2605.16160v2.** Square Toeplitz/Hankel (\*)-limit representations. The dependence between certain limit variables remains unidentified; the results inspected do not yield the candidate’s lower endpoint.

Additional discovery queries included `"rectangular circulant" "positive mass"`, `"Toeplitz" "Gangopadhyay" "infimum"`, and recent OpenAlex searches combining rectangular Toeplitz, limiting spectral support, and zero. These produced no verified extension from bottom-eigenvalue behavior to the required near-zero bulk-mass conclusion.

## 8. Confidence and recommended follow-up

**High confidence:** source identification; original attribution and its precise scope; exact source theorem; the logical distinction between minimum decay and LSD support; lack of a resolution in the two retrieved source-citing papers.

**Moderate confidence:** overall “still open as of November 29, 2026” verdict, because negative search evidence is incomplete and three requested databases were inaccessible. The strongest defensible wording is **“open in the accessible literature; no resolution located.”**

The source is not less than six months old at the cutoff: its journal version is from early 2026 and its preprint dates to December 2024. Nevertheless, the narrow topic and the citation-index limitations justify a **follow-up check in 3–6 months**, especially via authenticated MathSciNet/Scholar and a fresh Semantic Scholar cited-by export. No automatic follow-up has been scheduled.

## References for primary-text checks

- **\[S\]** Onatski, A., and Kargin, V. (2026). *The smallest singular value of large random rectangular Toeplitz and circulant matrices.* Electronic Journal of Probability **31**, paper 2, 1–30. [DOI](https://doi.org/10.1214/25-EJP1462); [journal PDF](https://slavakargin.github.io/bu/assets/kargin_onatski26_toeplitz.pdf); [preprint](https://arxiv.org/abs/2412.17091).
- **\[BGS\]** Bose, A., Gangopadhyay, S., and Sen, A. (2010). *Limiting spectral distribution of XX′ matrices.* Ann. Inst. H. Poincaré Probab. Statist. **46**(3), 677–707. [DOI](https://doi.org/10.1214/09-AIHP329); [PDF](https://www.numdam.org/article/AIHPB_2010__46_3_677_0.pdf).
- **\[BS\]** Bose, A., and Sen, P. (2023). *XXᵀ matrices with independent entries.* ALEA **20**, 75–125. [DOI](https://doi.org/10.30757/ALEA.v20-05); [preprint inspected](https://arxiv.org/abs/2205.10811), Theorem 2.2, pp. 6–7, and introduction.
- **\[KMS\]** Kiran Kumar, A. S., Maurya, S. N., and Saha, K. (2023). *Linear eigenvalue statistics of XX′ matrices.* Journal of Mathematical Physics **64**, no. 12. [DOI](https://doi.org/10.1063/5.0156637); [arXiv text inspected](https://arxiv.org/html/2305.02808), especially introduction and §5.
- **\[ACV\]** Basak, A., Bose, A., and Sen, S. (2014). *Limiting spectral distribution of sample autocovariance matrices.* Bernoulli **20**(3), 1234–1259. [DOI](https://doi.org/10.3150/13-BEJ520); [preprint inspected](https://arxiv.org/abs/1108.3147), definitions (1.4), (1.9), Theorems 2.1–2.3, and Remark 2.1(iv).
- **\[N\]** Onatski, A. (2025). *Precise asymptotics for the norm of large random rectangular Toeplitz matrices.* [arXiv:2509.04349](https://arxiv.org/abs/2509.04349).
- **\[M\]** Manrique, P. (2026). *The condition number of a random banded Toeplitz matrix is typically large.* [arXiv:2602.12581](https://arxiv.org/abs/2602.12581).
- **\[BV\]** Bose, A., and Vishwakarma, P. (2026). *Revisiting Toeplitz and Hankel random matrices via (*)-convergence of circulant-type matrices.\* [arXiv:2605.16160v2](https://arxiv.org/abs/2605.16160v2).
