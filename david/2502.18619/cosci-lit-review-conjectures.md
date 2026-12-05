# Candidate #1: Offended voter model — Conjectures 4.1 and 4.2

**Literature cutoff:** December 4, 2026. **Review performed:** December 5, 2026.
**Source checked:** Raphael Eichhorn, Felix Hermann, and Marco Seiler, *The offended voter model*, Electronic Journal of Probability **31** (2026), article 4, 1–28, DOI [10.1214/25-EJP1465](https://doi.org/10.1214/25-EJP1465); supplied journal PDF, especially pp. 5–10 and 15–18.
**Scope:** fixed voting probability \(q\in(0,1)\), complete initial graph, and balanced initial opinions.

## 1. Verdict

| Target | STATUS | EVIDENCE | CLOSEST_PARTIAL_RESULT and remaining gap |
|---|---|---|---|
| **Conjecture 4.1**: \(\mathbb P(B_N)\to0\) | **open — provisional literature verdict** | EHS, Conjecture 4.1, p. 8; repeated as Conjecture 4.4.1, p. 162, in Eichhorn’s dissertation, publicly released July 30, 2026. No later proof/disproof was verified. An inaccessible June 2026 master’s thesis prevents an unqualified assertion of current openness. | EHS Theorem 3.4, p. 6, proves connected consensus w.h.p. when \(1-q_N=O(N^{-\delta})\), \(\delta>0\), hence also \(\mathbb P(B_N)\to0\) in that **different parameter regime**. It does not cover any fixed \(q<1\). |
| **Conjecture 4.2, intended survival-law formulation** | **open — provisional literature verdict** | EHS, Conjecture 4.2, p. 9; repeated as Conjecture 4.4.2, p. 163, in the July-released dissertation. No verified matching upper bound or exact limiting segregation theorem was found. Same master’s-thesis caveat. | EHS Theorem 3.1, p. 5, gives \(\liminf_N\mathbb P(A_N)\ge S(q/[2(1-q)])\), with the corrected random-walk survival function \(S\) below. The missing result is the matching limsup, not a positive lower bound. |
| **Conjecture 4.2, literally with the explicit series in the brief/PDF** | **invalid as written** | The printed exponent \((j+1)^2\) is not the random-walk survival exponent. The direct calculation in Appendix A gives, at \(q=1/2\), a rigorous lower bound strictly exceeding the proposed literal limit. **This is a mathematical check made in this review, not a located published disproof.** | Replace \((j+1)^2\) by \((2j+1)^2\). That correction removes this objection, but does not prove the intended conjecture. |

**Bottom line:** retain the *corrected* pair as a potentially open research candidate, but mark it **verification pending**, chiefly because of the directly relevant TUM master’s-thesis listing. Do not mark either intended conjecture solved or disproved on the basis of the citing papers retrieved here. Nor should the original paper’s already-known lower bound alone be described as a subsequent partial resolution.

## 2. Statement audit: two corrections matter

### 2.1 The spectral series has a source-level error

Write the series explicitly printed in the brief and in equation (3.1), p. 5, of the supplied journal PDF as

\[
b(x)=\frac4\pi\sum_{j=0}^{\infty}\frac{(-1)^j}{2j+1}
\exp\!\left[-\frac{\pi^2}{2}(j+1)^2x\right].
\]

The actual survival function for a simple symmetric random walk started at \(\lfloor N/2\rfloor\) and killed at \(0,N\), on the \(N^2\) time scale, is

\[
S(x)=\frac4\pi\sum_{j=0}^{\infty}\frac{(-1)^j}{2j+1}
\exp\!\left[-\frac{\pi^2}{2}(2j+1)^2x\right],\qquad x>0.
\]

Only odd Dirichlet eigenmodes survive at the midpoint. Thus the intended definition is \(\beta=S\), not \(\beta=b\). The error was checked against the **page image**, not inferred merely from extracted text; the arXiv HTML and dissertation also reproduce it. No relevant published erratum was located. The report therefore uses \(S\) for corrected statements and does not silently replace the user’s explicit formula.

### 2.2 Equation (3.1) uses \(N^2\), not \(\binom N2\)

The supplied PDF states

\[
\mathbb P(T_N>N^2x)\longrightarrow S(x),
\]

after correcting the spectral index. Consequently

\[
\mathbb P\!\left(T_N>x\binom N2\right)\longrightarrow S(x/2),
\]

not \(S(x)\). The argument \(q/[2(1-q)]\) in the intended Conjecture 4.2 is consistent with \(N^2\) scaling: the available \(\binom N2\) deletions support about \(qN^2/[2(1-q)]\) opinion updates. There is no reason to alter that conjectural argument after correcting the series.

The assumptions, event definitions, and partition \(A_N\dot\cup B_N\dot\cup C_N\) in the brief otherwise match the source. Conjecture 4.2 specifies total global-consensus probability through its complement; Conjecture 4.1 is additionally needed to identify the complementary mass with **connected** consensus.

## 3. Ordered search findings

### Step 1 — Exact / near-exact searches

Searches combined the model name and author names with “Conjecture 4.1”, “Conjecture 4.2”, “disconnected consensus”, “4/pi”, and “beta”. The source paper was the only verified full-text exact-conjecture hit in these searches. Academia full-text search for the exact model phrase returned no works.

**Access limitations:** MathSciNet redirected to institutional/individual authentication. Google Scholar’s direct query returned HTTP 403; web-indexed Scholar searches were non-diagnostic. These were attempted, **not successfully searched exhaustively**. arXiv and Semantic Scholar were accessible. The arXiv abstract page records v1 on February 25, 2025 and v2 on December 21, 2025; misleading 2026 dates in search summaries or generated HTML headers were not treated as new versions.

No definitive literature resolution appeared, so the review proceeded.

### Step 2 — Key-term combinations

Searches using three or more relevant terms located the dense-graph graphon preprint discussed below, and older adaptive-voter / rewire-to-none literature. None supplied a verified proof of the fixed-\(q\) terminal probabilities. Importantly, this step also located a TUM master’s thesis **specifically about asymptotic segregation and consensus probabilities**; see §5.

### Step 3 — Forward citation chain

OpenAlex’s journal record [W7118160273](https://openalex.org/W7118160273) returned **two** citing works; its cites query returned both without truncation. Semantic Scholar’s record `6b650293734678392af3b7513bafaeeaf6ee5c8a`, resolved through both arXiv ID and journal DOI, returned **one** citing work, already among those two. Web searches additionally located Eichhorn’s dissertation, whose repository record was checked directly. These are **all citing papers retrieved from those index queries**, not a claim that all real-world citations have been indexed.

The requested categories (a) proves, (b) disproves, (c) proves a special case, (d) restates as open are not exhaustive: a paper can cite the model only as background. Such cases are explicitly marked **neither/background**, rather than incorrectly classified as (d).

| Citing work / related document | Verified location | Classification for 4.1 / 4.2 | Status note |
|---|---|---|---|
| **Siva Athreya, Frank den Hollander, Adrian Röllin**, *Co-evolving vertex and edge dynamics in dense graphs*, [arXiv:2504.06493v3](https://arxiv.org/abs/2504.06493v3), submitted 2025; revised October 30, 2026 | p. 4: EHS discussion; pp. 5–7: generator and Theorems 1.1–1.2; pp. 9–10: consensus/polarisation and terminal-limit caveat | **Neither/background** for both; significant adjacent theorem, but not a verified special-case terminal-probability proof | Rigorous finite-time graphon-process homogenisation. On p. 10 the authors explicitly say convergence of the finite-system terminal colour distribution to the limiting terminal distribution would require “substantial additional work”. |
| **Sooraj M, Moumanti Podder, Archi Roy**, *A model of opinion dynamics evolving via a preferential attachment mechanism involving multiple extractions*, [arXiv:2608.01419v1](https://arxiv.org/abs/2608.01419v1), August 2, 2026 | pp. 1–5, especially p. 3, related models, reference [42] | **Neither/background** for both | A growing directed preferential-attachment population with opinions fixed after arrival; it cites EHS as a permanent-edge-deletion example, not as a conjecture it resolves. Full-text author line confirms three authors despite merged author metadata in some indexes. |
| **Raphael Eichhorn**, *Emergence of heterogeneity in neutral stochastic population models*, doctoral dissertation, [DOI:10.21248/gups.99090](https://doi.org/10.21248/gups.99090), repository release July 30, 2026 | Chapter 4; pp. 162–163, Conjectures 4.4.1–4.4.2 | **(d) Restates as open**, both | Reproduces the two conjectures and says, “We were unable to show this in full generality”. This chapter is based on the source paper, not an independent new proof. |

**No retrieved forward-citing work was verified as (a), (b), or (c) for either intended conjecture.** The dissertation is additional repository evidence, not an extra paper returned by the two citation APIs.

### Step 4 — Backward chain and attribution

**Basu–Sly (2017).** Riddhipratim Basu and Allan Sly, *Evolving voter model on dense random graphs*, Annals of Applied Probability **27**(2), 1235–1288; [arXiv:1501.03134](https://arxiv.org/abs/1501.03134). Theorem 1 gives rapid fragmentation for sufficiently small relabelling parameter and longer survival / substantial opinion movement for sufficiently large parameter; Theorem 2 gives survival of a positive minority fraction for rewire-to-random. Their voting probability is \(\beta/N\), and their dynamics preserve edge count by **rewiring**. These theorems neither prove nor contradict fixed-\(q\) irreversible-deletion conjectures. Their cut, degree, spectral-gap, and approximate mixing estimates are relevant techniques, not transferable conclusions without new arguments.

**Gil–Zanette (2006).** Santiago Gil and Damián H. Zanette, *Coevolution of agents and networks: Opinion spreading and community disconnection*, Physics Letters A **356**, 89–94; [DOI:10.1016/j.physleta.2006.03.037](https://doi.org/10.1016/j.physleta.2006.03.037), [arXiv:cond-mat/0603295](https://arxiv.org/abs/cond-mat/0603295). The full text gives the effective update probability

\[
q=\frac{p_1}{p_1+(1-p_1)p_2}.
\]

After null steps are suppressed, its active interaction rule is the same agreement-versus-deletion mechanism. Its initial opinions are independently random rather than exactly balanced. Its simulations and approximate calculations for final connectivity are genuine model antecedents, **not** a proof of either asymptotic conjecture. The text explicitly introduces assumptions neglecting correlations.

**Zanette–Gil (2006).** Damián H. Zanette and Santiago Gil, *Opinion spreading and agent segregation on evolving networks*, Physica D **224**(1), 156–165; [DOI:10.1016/j.physd.2006.09.010](https://doi.org/10.1016/j.physd.2006.09.010). The source bibliography and accessible abstract describe numerical simulations and approximate analytical results. Its full text was not inspected in this review; no stronger theorem is attributed to it here.

**Subsequent edge-deletion branch.** Yacoub H. Kureh and Mason A. Porter, *Fitting in and breaking up: A nonlinear version of coevolving voter models*, Physical Review E **101**, 062303 (2020); [arXiv:1907.11608](https://arxiv.org/abs/1907.11608). Section IV studies nonlinear rewire-to-none dynamics; Appendix C.3 also treats the linear edge-deletion model. The full text distinguishes simulations and approximations and does not establish the balanced-complete-graph limiting probabilities sought here. Its nonlinear exponent parameter is not the constant voting probability \(q\) of EHS. The 2025–2026 graphon work is a more recent rigorous branch, discussed next.

**Attribution conclusion:** the interaction mechanism predates EHS, but no antecedent theorem identified here already establishes Conjectures 4.1–4.2. The exact numbered conjectures are presented as EHS’s simulation-motivated conjectures, not as borrowed statements.

### Step 5 — Adjacent results and exact gaps

1. **Theorem 3.1 is the strongest verified direct bound for 4.2.** With \(Z_0^{N,\min}\ge cN\), it gives
   \[
   \liminf_N\mathbb P(Z_\infty^{N,\min}>c'N)
   \ge S\!\left(\frac{q}{2(1-q)}\frac1{4(c-c')^2}\right).
   \]
   For balanced starts, take \(c<1/2\), then \(c\uparrow1/2\) (which also handles odd \(N\)); setting \(c'=0\) yields the desired lower bound. **Missing:** a matching upper bound excluding additional segregation caused by premature, spatially concentrated deletion.

2. **Proposition 3.3 gives only almost-consensus.** On the complete initial graph,
   \[
   \liminf_N\mathbb P(C_N^\varepsilon)
   \ge1-S\!\left(\frac{q}{1-q}\varepsilon(1-\varepsilon)\right).
   \]
   It does not imply positive probability of exact connected consensus at fixed \(q\): its lower bound tends to zero as \(\varepsilon\downarrow0\), and exchanging the \(N\)- and \(\varepsilon\)-limits is unjustified.

3. **Theorems 3.2 and 3.4 settle adjacent regimes, not fixed \(q\).** The former gives segregation w.h.p. for \(q_N\to0\) with a positive initial minority fraction; thus disconnected consensus also vanishes there. The latter gives connected consensus w.h.p. for polynomially small deletion probabilities. Neither is a special case of a claim whose hypothesis is a fixed interior \(q\).

4. **Lemma 6.4 controls the clock, not deletion locations.** For fixed \(q\), by \(\lceil r qN^2/[2(1-q)]\rceil\) opinion updates, \(r>1\), the auxiliary Bernoulli event tape contains at least \(N^2/2\) deletion events w.h.p. This uses a negative-binomial estimate. The counts continue beyond physical absorption in the paper’s construction (Remark 5.1); they are not actual deletions from an already absorbed graph. The lemma cannot by itself show that disconnection waits until near exhaustion of the edge budget.

5. **The October 2026 graphon extension is relevant but not a terminal theorem.** In Athreya–den Hollander–Röllin’s generator, choosing \(s_{c,0}=s_{c,1}=s_{d,0}=0\), \(s_{d,1}=1\), \(\eta=q/2\), and \(\rho=1-q\) embeds exactly the active OV dynamics in continuous time. Each discordant edge then has total opinion-change rate \(q\) and deletion rate \(1-q\). Their Theorems 1.1–1.2 give a rigorous homogenised dense-graph process. Nevertheless, p. 10 expressly leaves the terminal-distribution interchange for further work. Moreover, graphon convergence does not detect isolated vertices or other \(o(N)\)-size components, so it cannot directly distinguish \(B_N\) from \(C_N\). This is a promising route toward 4.2, **not** a verified solution of either target.

No retrieved extension provided the missing fixed-\(q\) cut/degree control through the terminal sparse regime, a matching segregation limsup, or a vanishing bound for disconnected consensus. The phrase “American/early-hitting probability” has no definition in the supplied source; it was interpreted as premature disconnection/absorption relative to the edge-budget clock, not as a separately named theorem.

## 4. Why the linked pair still needs two verdicts

With the corrected \(S\), 4.2 would imply
\[
\mathbb P(B_N\cup C_N)\longrightarrow1-S\!\left(\frac{q}{2(1-q)}\right).
\]

It does **not** alone imply \(\mathbb P(B_N)\to0\). Conversely, 4.1 rules out disconnected consensus but does not determine the segregation probability. Together they imply
\[
\mathbb P(C_N)\longrightarrow1-S\!\left(\frac{q}{2(1-q)}\right).
\]

Thus a macroscopic terminal-opinion theorem could settle 4.2 while leaving the microscopic connectivity issue in 4.1 unresolved.

## 5. Coverage gap that should be cleared before committing

Nina Gantert’s [official TUM supervision page](https://www.math.cit.tum.de/en/math/people/professors/gantert-nina/) lists, under **Master Theses**, **“On the offended voter model: Asymptotic limits for segregation and consensus probabilities”, June 2026**. Direct page inspection confirms the title and month but provides **no author, abstract, or full-text link**. Exact-title and mediaTUM searches did not retrieve the thesis.

The [Munich Mathematical Calendar](https://mathcal.ma.tum.de/mc/showtalks?filter=0&id=2746&style=0) separately lists **Olaf Zühlke, “The offended voter model”, July 13, 2026**, with abstract “TBA”. This does **not** establish that Zühlke wrote the listed thesis or resolved either conjecture. No such inference is used here.

**Recommended next verification:** request the thesis and a theorem-level status update from Nina Gantert / the TUM probability group, and ask Eichhorn, Hermann, or Seiler whether a resolution or correction has appeared. The directly relevant thesis is a more important uncertainty than the small citation counts. A title-only listing cannot justify “solved”, but it also makes “definitely still open” too strong.

Repeat citation and arXiv checks in **March–June 2027**, as requested. No recurring task or email has been scheduled.

## Appendix A. Why literal Conjecture 4.2 is invalid

This appendix is an independent mathematical consistency check, not a claim of a newly located literature result.

Pre-generate independent Bernoulli event types (opinion update with probability \(q\), deletion otherwise), and independent fair opinion-update signs. Put \(M_N=\binom N2\), and let \(K_N\) be the number of update events before the \(M_N\)-th deletion event on this infinite tape. Let \(T_N\) be the boundary-hitting time of the update-sign random walk, started at \(\lfloor N/2\rfloor\).

If \(T_N>K_N\), consensus cannot have happened before the graph’s entire edge budget would be exhausted. The physical process must therefore have absorbed with both opinions present. Hence
\[
\mathbb P(A_N)\ge\mathbb P(T_N>K_N).
\]

The negative-binomial law gives
\[
\mathbb E K_N=\frac{q}{1-q}M_N,
\qquad
\operatorname{Var}(K_N)=\frac{q}{(1-q)^2}M_N,
\]
so \(K_N/N^2\to q/[2(1-q)]\) in probability. Brownian scaling / the killed-walk spectral expansion gives
\[
\liminf_N\mathbb P(A_N)
\ge S\!\left(\frac{q}{2(1-q)}\right).
\]
This is the source paper’s edge-budget argument with the correct survival law; it does not assume either conjecture.

Now take \(q=1/2\), so the argument is \(x=1/2\), and set \(a=\pi^2/4\). Alternating-series bounds give
\[
S(1/2)\ge\frac4\pi\left(e^{-a}-\frac13e^{-9a}\right),
\]
\[
b(1/2)\le\frac4\pi\left(e^{-a}-\frac13e^{-4a}+\frac15e^{-9a}\right).
\]
Consequently
\[
S(1/2)-b(1/2)
\ge\frac4\pi\left(\frac13e^{-4a}-\frac8{15}e^{-9a}\right)>0.
\]

For orientation only, numerical summation gives

- \(S(1/2)\approx0.107977044444109\);
- \(b(1/2)\approx0.107955092596155\);
- the displayed rigorous lower bound on their difference is approximately \(2.19518479543\times10^{-5}\).

Thus \(\lim_N\mathbb P(A_N)=b(1/2)\) is impossible, whether or not the limit itself exists. This refutes the **literal formula**, not the intended sharp-survival-bound conjecture.

## Sources and audit trail

Primary links and pinpoint locations appear above. The companion `search-log.md` records the ordered queries, API queries, access failures, and screening decisions. `verdicts.json` separates the literal-formula verdict from the intended-conjecture verdict so that this distinction is preserved in subsequent candidate screening.
