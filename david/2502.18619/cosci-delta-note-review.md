# Co-Scientist referee report on the delta-note

Source: Academia Co-Scientist chat 2b9dda91-7810-4ff0-b62e-6c9911b519ed,
captured 2026-12-11 from the chat's generated `delta-note-referee-review.md`.
Provisional: findings must be checked against the Lean source and the EJP PDF before acting.


Draft reviewed: delta-note-for-authors.pdf, David Sillman, Closing Conjectures 4.1 and 4.2 of The Offended Voter Model: a delta-note, 9 pages.
Review date: December 11, 2026. Page numbers below are the PDF’s printed page numbers.
Comparison source: supplied EHS journal PDF, especially pp. 3–5 and 13. Table 1 and the displayed budgets were checked against page images. The user reports that the authors have confirmed the odd-mode typo; that confirmation is accepted as supplied context, not independently verified correspondence.

Overall assessment

The note makes the proposed proof architecture identifiable. It is not yet a reconstructible proof, even conditional on a correctly stated matrix Freedman theorem. The principal obstruction is not the growing schedule: its main asymptotic budgets are consistent. The obstruction is that the drift argument and the entire near-boundary argument are asserted rather than supplied, and the stopping-time interfaces needed for equation (1) are unspecified.

There is also a definite error: Theorem 3.1 is false as stated without a zero-initial-value hypothesis. This is easy to repair in ordinary mathematics, but important when auditing the exact external hypothesis of a formal proof. Its bibliographic reference also needs correction.

I have not found a contradiction to the intended conjectures or demonstrated that the underlying Lean development is wrong. No Lean source, theorem declarations, dependency report, or reproducible build was supplied. “Sorry-free” and the claimed assumption boundary therefore remain unverified assertions in this review.

Recommendation: major revision before presenting this as a checkable proof note. Until the missing arguments and formal interfaces are inspected, retain the user’s stated status: no unconditional resolution is claimed.

What an author would object to first

Mathematically, I expect the first objection to be:

“The near-boundary estimate is one of the new results needed to close the conjectures. Where is its statement with full hypotheses, and where is its proof? Referring us to an unavailable Lean development does not let us check it.”

The next question would be: “What are φ and μ, and what identity turns their martingales into the displayed drift allowances?”

An immediate attribution objection may precede both: p. 2 says “Two features of your Part B do the work.” EHS has no such Part B, and the note correctly says elsewhere that the labels are its own. Fix that sentence before sending the note.

Findings at a glance
Component	Assessment
Part A: absorption	Correct attribution in substance; cite EHS p. 4 for absorption and Definition 2.1 for terminal events.
NDD ⇒ the two conjectures	Valid via a short event-tape argument; currently omitted. A reconstruction is supplied below.
Theorem 3.1	False without M₀ = 0; correct reference is Tropp’s 2011 matrix-martingale paper.
Sharp adjacency / degree variances	Plausible and directly derivable under the intended definitions; constants 80 and 128 are more than sufficient for ordinary raw adjacency/degree martingales. Definitions and stopped versions are needed.
Drift martingales and Table 1	Not auditable: underlying processes, jump bounds, and drift decomposition are missing.
Growing schedule	The growth bound, epoch horizon, and √N lower budget check out for fixed parameters.
Proportional / absolute split	Leading orders are consistent; small extra bookkeeping is needed for p₀α and the meaning of “absolute.”
Part C	A substantive unproved black box in this PDF. Its uniformity and error rate are not stated.
Final equation (1)	Its three estimates are compatible, but the event decomposition and replacement of err∂ by err are not proved.
Lean claims	Cannot be verified from this PDF; absence of extra axioms is not the same as absence of extra hypotheses.
Major comments
1. Part C is a missing proof, not an external standard input

Location: p. 3, Section 2, Part C; p. 8, “Essential ideas.”
Quote: “The proof, carried out in the Lean development, combines an entropy potential with deterministic deletion bridges; the explicit value recorded there is” — followed by the displayed value of C_b. The essentials list later explicitly says “Part C as a black box.”

Issue: The only new boundary theorem has no checkable statement.

Feedback: The intended use is a uniform restart estimate at the random first boundary entrance. The PDF does not define the boundary set, the entropy potential, either deletion bridge, the allowed good-graph parameters, or the size and uniformity of err∂. Naming the method and giving a constant do not establish the bound, even assuming Freedman. This is a missing argument, not evidence that the proposed estimate is false.

A sufficient interface would be a lemma of the following form, with its actual hypotheses adjusted to the development:

[ \sup_{s\in\mathcal H_N(q,\varepsilon,\eta)} \mathbb P_s(D_N(\varepsilon)) \le \left(2+\frac{1536}{q\varepsilon}\right)\sqrt\eta +r_N(q,\varepsilon,\eta),\qquad r_N\longrightarrow0. ]

Here (\mathcal H_N) must explicitly specify density, minority count, degree and spectral bounds, including rounding at boundary entrance. The convergence must be uniform in the starting state for fixed q, ε, η; a bound only for the original balanced start does not justify the restart.

Confidence: high. Severity: major.
Fix: Add this fully quantified boundary lemma after Part C, followed by the entropy identity, the two deterministic bridge statements, and their probability estimates. If those arguments remain outside the PDF, make Part C an explicit additional hypothesis of the PDF’s theorem rather than saying the PDF proves everything other than Freedman.

2. The drift allowances have no defined mathematical source

Location: p. 4, Section 4.2; p. 5, Table 1; p. 9, Appendix A.
Quote: “The gated drift control has two explicit tolerances” and “obtained from five Freedman tails: the” — followed by the five components.

Issue: Formulas for tolerances do not identify the controlled drift.

Feedback: The note never defines φ or μ, the “gate,” the Duhamel evolution, or the matrix and coordinate μφ increments. Consequently, a reader cannot derive the conditional means, verify self-adjointness, check the five variance budgets, or connect these quantities to the evolution of A − pJ and the degrees. Appendix A supplies numerical expressions but no identity or lemma showing that they bound the actual OV drift. EHS does not supply these missing definitions.

Confidence: high. Severity: major.
Fix: Add, before Section 4.2, definitions of the auxiliary processes and their filtration, an exact drift decomposition for the centered graph quantities, and a deterministic lemma whose conclusion is precisely the pair of Δ-bounds in Appendix A. Give a derivation for each of its five inputs.

3. The external theorem is false without its initial condition

Location: p. 3, Theorem 3.1 and Section 3; p. 8, reference [Tro12].
Quote: “Then for every” — introducing the displayed running-maximum inequality. The preceding hypotheses do not include a zero initial value.

Issue: M₀ = 0 is missing from the Freedman hypothesis.

Feedback: Take d = 1 and the constant martingale M_n ≡ 10, with R = 1, V = 1 and t = 10. All increments and the quadratic variation are zero, so the stated left side is 1, while the right side is (2\exp[-100/(2(1+10/3))]<1). The correct statement assumes M₀ = 0 or replaces M_n by M_n − M₀. If the exact Lean input universally asserts the printed version, it is an inconsistent hypothesis; a sorry-free implication from it would not validate the conjectures. This possibility needs checking, not assuming.

The exact martingale reference is Joel A. Tropp, “Freedman’s inequality for matrix martingales,” Electronic Communications in Probability 16 (2011), 262–270, Theorem 1.2, DOI 10.1214/ECP.v16-1624. Its one-sided eigenvalue estimate applied to M and −M yields the displayed 2d norm version. The arXiv record of the currently cited 2012 User-friendly paper explicitly says that the Freedman material was moved to a separate note.

Confidence: high. Severity: major.
Fix: Add “M₀ = 0 almost surely,” specify V > 0 and deterministic R, V, t, replace [Tro12] with the 2011 theorem citation, and display the Lean external-hypothesis type to verify that it matches this corrected theorem.

4. Proposition 4.1 omits its operative budget hypotheses

Location: p. 5, Proposition 4.1 and its proof.
Quote: “The proof is deterministic: the A, D and drift events are excluded with the above probabilities.”

Issue: The proposition states more than the argument establishes.

Feedback: The proof invokes the two displayed inequalities involving t_A + Δ_A + p₀α and t_D + Δ_d. They are neither hypotheses of the proposition nor consequences of its general assumptions: Section 5 obtains them only under a specific schedule and sufficiently large N. The proposition also omits the relations between γ_t and γ, the admissible η-range, and the outer envelope needed for the discordant-edge lower bound. For example, the growth recurrence and γ_s(k+1) ≤ 1/4 alone do not ensure that a fixed positive noise threshold fits inside γ_s(k)p₀Nα when γ_s(k) is arbitrarily small.

Confidence: high. Severity: major.
Fix: Either add both budget inequalities and all stopping/parameter assumptions to the proposition, or state it only for Section 5’s schedule and N ≥ N₀(q, ε, η). Make the proof conclude a precise stopped-path event, with the first-exit transition included.

5. Stopping and conditioning need a stated restart lemma

Location: p. 3, final paragraph of Section 3 and opening of Section 4.
Quote: “we state the kernel form as a corollary and use it without further comment.” No such corollary is actually stated in the PDF.

Issue: The valid conditioning operation is not specified.

Feedback: A path-space construction gives a legitimate route to Freedman, but not every conditioning preserves a martingale. Restarting from a state known at the epoch start, or applying a predictable stopped increment, is valid; conditioning on the future event that an epoch remains good is not generally valid. The PDF does not show an improper conditioning calculation, so I cannot say that the hidden proof commits that error. It also does not specify the killed process sufficiently to exclude the error or verify the conditional union bound.

For an increment X_{n+1} centered given ℱ_n, the safe stopped increment is [ \widetilde X_{n+1}=\mathbf1_{{n<\tau}}X_{n+1}, ] not an increment selected using the post-transition event {n+1 < τ}. The predictable version includes the transition that first exits the safe region. For each epoch start r = kL, one needs a uniform bound [ \mathbb P(E_k\mid\mathcal F_r)\le\mathrm{err}_N \quad\text{on the admissible past-history event }G_k\in\mathcal F_r. ] Then (\sum_k\mathbb P(G_k\cap E_k)\le K\mathrm{err}_N); independence of epoch failures is unnecessary.

Confidence: high about what is missing; no verdict on unseen Lean conditioning. Severity: major.
Fix: State the promised kernel corollary, define τ and G_k as explicit measurable events, and prove the uniform restart estimate using stopped centered increments. State whether stopping freezes the graph; if an endpoint bound is used to detect first exit, explain why freezing and the relation between the target and outer envelopes make that implication valid.

6. Table 1 does not support the asserted drift tail rate

Location: p. 4, Section 4.2; p. 5, Table 1 and caption; p. 7, “The epoch term.”
Quote: “with their variance and jump budgets used in the epoch bootstrap” — Table 1 caption. The table actually gives columns for variance and threshold, not the jump bounds.

Issue: Missing jump scales can invalidate the polynomial calculation.

Feedback: A threshold (t=8\sqrt{V\log N}) gives a tail exponent [ \frac{32\log N}{1+Rt/(3V)}. ] Thus V and t alone do not yield the claimed drift bound O(N⁻¹³). This matters particularly for the coordinate μφ row, whose displayed V is Θ(N⁻³ᐟ²) at the chosen L: a fixed jump bound R = 1 would make the exponent tend to zero rather than grow like log N. A proved bound R = O(N⁻¹), for example, would make that row compatible with the claimed rate.

There are two additional interface mismatches. Section 4.2 calls μ-stability a deterministic perturbation estimate, while the table calls it scalar Freedman. The Duhamel row is labeled deterministic but is assigned a variance, threshold and probability error without identifying the random input being controlled. Also, if μφ is not self-adjoint, one must symmetrize it or give a rectangular/dilation argument and count the matrix dimension correctly.

Confidence: high. Severity: major.
Fix: Add each centered increment, its dimension, a proved R-bound, the variance bound, and the exact tail event to the table or adjoining lemmas. Separate deterministic implications from the probability estimates they consume, and derive err_drift = O(N⁻¹³) including coordinate and dimension union factors.

7. Equation (1) suppresses a boundary error and the event cover

Location: p. 6, Section 6, equation (1); p. 7, boundary paragraph.
Quote: “The stopping argument of Section 4 gives, for every” — introducing equation (1). The boundary paragraph later says “Part C gives” the bound with err rather than err∂.

Issue: The estimates do not establish their own event decomposition.

Feedback: Part C introduced err∂, whereas equation (1) contains the epoch error err. No displayed statement proves err∂ ≤ err or even err∂ → 0. More importantly, one must partition the target event according to first boundary entrance, first bad-graph exit, and continued activity to T. A binomial deletion count applies to the independent active-step tape; it is not the count of actual deletions in a chain frozen after absorption. These distinctions are exactly where terminal conclusions can fail despite correct tail bounds.

A sufficient event cover, with notation defined carefully, is [ D_N(\varepsilon) \subseteq F_{\rm epoch} \cup{Y_T\le(1-\varepsilon)M} \cup{\sigma\le T,\ S_\sigma\in\mathcal H_N,\ D_N(\varepsilon)}, \quad M=\binom N2, ] where Y_T is the independent Bernoulli deletion-tape count and σ the first boundary entrance. On the remaining safe interior paths, good graphs must exclude disconnected absorption; terminal density ≥ ε ensures the path never previously fell below ε. At σ, use the boundary estimate conditional on ℱ_σ, without conditioning on future successful epochs.

Confidence: high. Severity: major.
Fix: Prove this cover or its exact counterpart before equation (1), cite EHS Section 5 / Remark 5.1 for the continued tape convention, and retain r_N = err∂ in the final inequality unless a separate uniform bound r_N ≤ err is proved. Allocate its own δ/4 budget if necessary.

8. The formalization claim needs types as well as an axiom audit

Location: p. 2, after Definition 1.1; p. 8, “Note on formalization.”
Quote: “The argument above is formalized in Lean 4.” Also: “its only external hypothesis is the matrix Freedman inequality of Theorem 3.1.”

Issue: Neither model correspondence nor the hypothesis boundary is inspectable.

Feedback: A theorem can be sorry-free and have no extra axioms while still assuming the desired boundary estimate, an abstract bootstrap property, or even an inconsistent hypothesis. Conversely, taking a correct Freedman theorem as a parameter is not itself an additional axiom declaration and is a legitimate formalization strategy. The missing evidence is the complete theorem type and the chain connecting its objects to EHS’s Markov law, not merely an assertion about axioms.

Confidence: high. Severity: major.
Fix: Add a repository URL with pinned commit, Lean/mathlib versions, build command, exact exported theorem declarations, and their full hypotheses. Supply #print axioms output and an assumption/dependency map for Part B, Part C, NDD, and the conjecture corollaries. Include the theorem identifying the formal transition kernel, initial state, terminal events, and probability law with EHS’s active-step chain.

Additional corrections and transfer problems
9. Fix the residual attribution to “your Part B”

Location: p. 2, “Idea of the fix.”
Quote: “Two features of your Part B do the work.”

Issue: The note contradicts its own correct attribution disclaimer.

Feedback: Section 2 correctly says the A/B/C labels are the note’s, not EHS’s. The quoted sentence nevertheless attributes Part B to the recipients. There is no occurrence of “Lemma B.2” in this PDF, so that particular concern has already been removed; do not introduce it while revising. Part A’s absorption attribution is otherwise correct: EHS p. 4 states finite absorption, and Definition 2.1 supplies the event classification.

Confidence: high. Severity: minor, but fix before circulation.
Fix: Rewrite the sentence as: “Two features of the epoch bootstrap in this note do the work.” Add “EHS, p. 4” to the absorption citation.

10. Replace Lean-only proof transfer with a short probability lemma

Location: p. 2, immediately after Definition 1.1.
Quote: “The derivation of the two conjectures from NDD(𝑞) is carried out in the Lean development; the contribution of this note is the following.”

Issue: A short necessary implication is unnecessarily hidden from readers.

Feedback: The implication is mathematically sound using the model’s independent event tape and the corrected hitting-time law. It does not follow merely from the definitions of A_N, B_N, C_N and D_N. Supplying it avoids asking EHS to trust that a formal event named NDD has the required consequences, and makes the connection to their lower-bound proof explicit. A complete short reconstruction appears below.

Confidence: high. Severity: minor: the implication is correct and has a short repair, but should not remain Lean-only.
Fix: Add a lemma “NDD(q) implies Conjectures 4.1 and 4.2” after Definition 1.1, with the tape inclusions and continuity argument given below.

11. Allocate the residual adjacency-centering budget

Location: p. 6, Section 5.1.
Quote: “Combining the two halves gives the drift budgets” — introducing the two final inequalities.

Issue: The adjacency centering term needs its own allocation.

Feedback: The displayed estimates give t_A + Δ_A ≤ (1/4 + 2/5)B_k = 13B_k/20. To obtain the printed adjacency budget, add p₀α ≤ 7B_k/20; this holds uniformly once γ₀N ≥ 20/7 because p₀α/B_k = 1/(γ_s(k)N). Thus there is enough slack, but the step is missing. The degree budget uses 3/5 + 2/5 = 1 and has no analogous extra term.

Confidence: high. Severity: minor.
Fix: Add γ₀N ≥ 20/7 to the sufficiently-large-N requirements and state that the remaining 7/20 of the adjacency budget absorbs p₀α.

12. Clarify conditional status without treating a theorem as a conjecture

Location: p. 1, title and opening; p. 2, after Theorem 1.2; p. 8, formalization note.
Quote: “Everything else below is proved.”

Issue: The status statement exceeds what this PDF demonstrates.

Feedback: It is reasonable to report a Lean implication parameterized by matrix Freedman. However, if that parameter is exactly an established theorem and every remaining mathematical step is verified, ordinary mathematics permits the citation: lack of a Lean proof of the external theorem does not by itself make the mathematical conclusion conjectural. At present the reason to withhold an unconditional resolution is that this review has not verified the development, its assumption boundary, or its match to Tropp—not that Freedman is an unsettled mathematical input. The draft’s title and “everything” sentence blur this distinction while Part C and the drift proof remain outside the PDF.

Confidence: high. Severity: minor for status wording; the separate verification obstacles above are major. This is not an objection to conditional formalization.
Fix: Replace the quoted sentence with: “We claim a Lean derivation from the precise matrix-Freedman hypothesis stated below. Its identification with the cited theorem and the full proof development must be checked before an unconditional resolution is claimed.” Until the omitted proofs are available, use a title such as “A conditional route to Conjectures 4.1 and 4.2.”

13. Remove notation ambiguities that block reconstruction

Location: pp. 2–5 and Appendix A.
Quote: “Let 𝐴𝑛 be the centred adjacency increment and 𝐻𝑛 the centred degree increment of the process. Both are martingale increments.”

Issue: Several symbols have incompatible or unspecified roles.

Feedback: A(s), the increments A_n, the A-event and terminal A_N are distinct objects with similar names. D_N(ε), the D-event and the discordant set D are likewise distinct, while EHS uses D_n^{N,min} for minimum degree and E_n^{N,d} for discordant edges. Most directly, J is first the all-ones matrix and then a scalar jump constant in Table 1. The state s and the schedule subscript s are also liable to be read as the same object. These are not merely preferences when matrix dimensions and increment definitions are part of the missing proof.

Confidence: high. Severity: minor, with consequences for auditing.
Fix: Define p(s) = |E(s)|/binom(N,2), m(s) = min(Z(s), N−Z(s)), and the active-step time convention at the outset; reserve J for the all-ones matrix and use R_{μφ} for the scalar jump bound. Use X^A_{n+1}, X^d_{v,n+1} for the martingale differences and explicit names for their bad events; give the exact pre-transition conditioning convention.

Calculations that do check out

These checks concern the displayed arithmetic, not the missing drift or boundary derivations. Fix q, ε ∈ (0,1), then fix an admissible η ∈ (0,1/16]; let N tend to infinity afterward. Constants below may depend on those fixed parameters.

A. Growth schedule and horizon

Put M = binom(N,2). With the displayed definitions, [ \alpha K\le\frac{2}{(1-q)\varepsilon_g}, \qquad \log\frac{\gamma_s(K)}{\gamma_{\max}} \le-\frac4{(1-q)\varepsilon_g}-1+2K\alpha\le-1. ] Thus the claimed γ_s(K) ≤ γ_max/e is correct. Also, [ \frac{2M}{1-q}-L<T=KL\le\frac{2M}{1-q}, \qquad L=\Theta(N^{3/2}),\quad K=\Theta(\sqrt N). ] The eventual bound T ≥ 3M/[2(1−q)] follows. Write T/M → 2/(1−q), rather than saying T converges to an N-dependent quantity.

The minimum budget is Θ(γ₀√N/ε_g), so the weaker stated lower bound B_min = γ₀ε√N/(2ε_g) is safe for large N. γ₀ may be extremely small, and the required N₀ extremely large; this does not invalidate an asymptotic proof with the stated parameter order. The complete initial graph is good once γ₀N ≥ 1 because A − J = −I and its degree deviations are zero. Add that initialization check explicitly.

B. The relative-density Gronwall gate

At most L edges are deleted in an epoch. If p′ ≥ ε_g, [ p_0-p'\le L/M=\varepsilon_g\alpha\le p'\alpha, ] which proves p₀ ≤ p′(1+α). Thus, once δ_A ≤ γp₀Nα has actually been proved, [ \gamma p_0N+\delta_A\le\gamma p_0N(1+\alpha) \le\gamma(1+\alpha)^2p'N. ] The algebra is correct. Specify which side of the density-stop transition satisfies p′ ≥ ε_g, or give a one-step-overshoot adjustment. The post-K jump is unnecessary for the mathematical induction, as the note itself acknowledges. Its automatic-goodness claim is valid only on the density domain p ≥ ε_g: there γpN ≥ N, while the spectral norm of A − pJ and every degree deviation are at most N. State that domain when invoking automatic goodness.

C. The sharp variance order has a direct check

For the ordinary raw adjacency martingale, let B_e be the symmetric single-edge adjacency matrix, d_D(v) the discordant degree, and d = |D|. A raw increment is −B_e with probability (1−q)/d for each discordant edge and zero for an opinion update. For X equal to that increment minus its conditional mean, [ \mathbb E[X^2\mid\mathcal F] =\mathbb E[Y^2\mid\mathcal F]-(\mathbb E[Y\mid\mathcal F])^2 \preceq\frac{1-q}{d}\operatorname{diag}(d_D(v)) \preceq\frac{N}{d}I. ] A fixed-vertex raw degree increment has conditional variance at most N/d as well. These are stronger than the note’s per-step constants 20 and 32. If the intended martingales instead include the random centering by pJ and p(N−1), define them and bound the extra rank-one/scalar increments; the raw calculation alone is not that identification.

The needed discordant-set lower bound can also be proved from the two good-graph conditions. For a cut U with |U| = a, put z = 1_U − (a/N)1. The Laplacian satisfies [ e(U,U^c)=z^\top\mathcal L z \ge p\left(1-\gamma-\gamma_t-\frac1N\right)a(N-a). ] For γ, γ_t ≤ 1/4 and N ≥ 4 this is at least pa(N−a)/4. With the opinion split in [ηN,(1−η)N], this yields precisely |D| ≥ pN²η(1−η)/4. The same positive Laplacian bound excludes disconnected good graphs. These short deterministic facts should appear in the note, with the outer envelope chosen to satisfy their hypotheses.

D. The A/D thresholds and proportional budgets are compatible

The page-4 thresholds read [ t_A=t_D=64\sqrt{\frac{\sqrt N\log N}{\varepsilon\eta}}, ] not a threshold of order √(N log N). With L ≤ N³ᐟ² and fixed η, Rt/V → 0. The Freedman exponents have leading coefficients at least [ \frac{4096(1-\eta)}{160}\log N\quad\text{and}\quad \frac{4096(1-\eta)}{256}\log N, ] respectively. Thus the very conservative asserted A and D rates O(N⁻²), O(N⁻¹) are compatible with these budgets, including the 2N prefactors.

For the displayed Δ_d^prop, taking γ_t = γ ≤ 1/4 and p₀ ≥ ε gives the direct upper bound [ \frac{\Delta_d^{\rm prop}}{B_k} \le\frac{1-q}{2048} \left[24\varepsilon^{3/2} +32\sqrt\varepsilon(4+2\gamma+\sqrt2)+32\right]. ] This is less than 0.12(1−q), hence comfortably below the printed 432(1−q)/1024 ≤ 3/5. I do not find an arithmetic obstruction in that bound; calling 432 an “exact sum” is unnecessary. The leading adjacency-proportional terms similarly fit below 1/4 after substituting ε_g. This check does not establish that the Δ formulas bound the actual drift.

From Table 1, provided its jump constant is genuinely independent of N, [ t_\varphi,t_\mu=O(N^{1/4}\sqrt{\log N}),\quad t_{\mu c}=O(N^{-3/4}\sqrt{\log N}),\quad t_W=O(N^{1/2}\sqrt{\log N}). ] The last quantity occurs in Appendix A multiplied by L/N², so its contribution is only O(√log N). After extracting the full displayed proportional blocks, the remaining terms can indeed be bounded by O(N³ᐟ⁸). There is no contradiction from the large-looking t_W alone.

E. Chernoff and the final δ arithmetic

For Y ∼ Bin(T,1−q), μ ≥ 3M/2 and m = (1−ε)M, the displayed exponential-Markov calculation at l = 1/2 gives [ \mathbb P(Y\le m)\le\exp(m/2-3\mu/8) \le\exp[-(1/16+\varepsilon/2)M]\le e^{-M/16}. ] This part is correct. The text’s alternative half-mean route also has enough eventual slack; the direct route is simpler.

If the drift rates are established, err ≤ 3/N and K ≤ 2√N/(1−q) give the claimed vanishing epoch contribution. If C_b depends only on q, ε, choosing η first so that C_b√η ≤ δ/4 is legitimate despite the later η-dependence of γ₀ and N₀. The final allocation is valid provided the boundary remainder is known to vanish uniformly: use δ/4 each for the epoch term, binomial term, boundary main term, and boundary remainder. There is no need to identify the last remainder with err.

A short replacement for the Lean-only NDD implication

This argument uses EHS’s active-step event tape (Section 5, p. 13, including Remark 5.1), not merely finite absorption.

Let M = binom(N,2), let H_N be the first time the independent opinion-update sign walk, started at floor(N/2), hits {0,N}, and let U_j be the number of update marks strictly before the j-th deletion mark on the infinite Bernoulli tape. Then [ U_{\lfloor aM\rfloor}/N^2\xrightarrow{\mathbb P} \frac{aq}{2(1-q)},\qquad a>0, ] and the corrected walk survival limit is (\mathbb P(H_N>N^2x)\to S(x)). Its continuous limit permits replacement of deterministic times by these concentrated random thresholds, by an elementary sandwich.

Fix ε ∈ (0,1), and put j = floor((1−ε)M). For sufficiently large N, j ≥ 1. The following event inclusions hold on the common construction: [ {H_N>U_M}\subseteq A_N, ] [ A_N\subseteq D_N(\varepsilon)\cup{H_N>U_j}, ] [ B_N\subseteq D_N(\varepsilon)\cup{U_j<H_N\le U_M}. ]

For the first inclusion, if the opinion walk has not hit consensus by the full deletion budget, the physical process must have stopped with both opinions present. For the other two, a disconnected terminal graph outside D_N(ε) has fewer than εM edges, so more than (1−ε)M deletions occurred before absorption. On B_N the final consensus-causing update comes after those deletions but before the impossible M-th physical deletion. This explains the lower and upper bounds on H_N. The tape continues after absorption, but its later marks are not physical transitions.

Writing c = q/[2(1−q)], NDD yields [ S(c)\le\liminf_N\mathbb P(A_N) \le\limsup_N\mathbb P(A_N)\le S((1-\varepsilon)c), ] and [ \limsup_N\mathbb P(B_N) \le S((1-\varepsilon)c)-S(c). ] Let ε decrease to zero and use continuity of S. This proves both desired implications. It also shows exactly which definitions and couplings the Lean correspondence theorem must preserve.

Minimum revision package for the authors
Correct Theorem 3.1 and its reference; expose the exact formal hypothesis.
Define φ, μ, the drift decomposition and all stopped increments.
State and prove the uniform boundary lemma, including the entropy and deletion bridges.
Repair Proposition 4.1’s hypotheses and state the restart corollary actually used.
Prove the event cover for equation (1), keeping the boundary remainder distinct.
Insert the short NDD-transfer lemma and initial-good-graph check.
Supply the pinned Lean source, complete theorem types and model-law bridge.
Remove “your Part B,” disambiguate J, and qualify the title/status wording until these checks are complete.

Bottom line: the growing schedule and final numerical asymptotics survive this attack. The draft’s weakest point is the unexposed mathematical content between the martingale table and the boundary estimate—not a shortage of asymptotic slack. The next useful artifact is the exact Part C theorem and its proof, together with the Lean declarations that show it is proved rather than assumed.

External-reference verification

The Tropp correction was checked against the primary full text, Sections 1.1, 1.3–1.4 and Theorem 1.2: https://arxiv.org/html/1101.3039v1. The 2012 paper’s own abstract-page comments confirm the material was moved: https://arxiv.org/abs/1004.4389. CiteRight report 2060400 independently returned the 2011 theorem as the exact match; unrelated concentration references were not used to validate any OV-specific lemma.