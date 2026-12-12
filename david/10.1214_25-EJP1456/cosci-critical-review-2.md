# Co-Scientist critical review of `repair-letter.pdf`

Chat: https://www.academia.edu/co-scientist/chats/2873515d-3dce-4949-bb42-f455c50605be
(the existing Moumeni/merging-time chat, 2026-12-12).

Input: `repair-letter.pdf` (2 pp., rendered from `repair-letter.md`), plus a prompt
asking for an adversarial review of (1) the question as stated, (2) the construction
and argument, (3) literature precedent, with a verdict and pre-send blockers.

Captured verbatim from the chat; KaTeX is flattened to inline parentheses by the
page renderer.

---

Critical review of repair-letter.pdf

Verdict: (iv) not checkable from the note alone. The graph is a plausible mechanism for an exponent lower bound, and the normalization objection is real. But the attachment is a two-page letter, not the claimed theorem statement or proof, and it overstates how completely it answers Question 2.4. I would not send the present version as a claim of an affirmative, machine-checked solution without supplying the precise Lean statement, source and build instructions, and a readable proof of the boundary-occupation estimate.

1. What question is being answered?

Moumeni's Question 2.4 follows Example 2.3 and asks for conductances with (\varphi(t)=t^\alpha) and sharpness of a displayed (N^{2/(1-\alpha)}(1+\log(1/\eta))) bound. On a conventional degree-two cycle with the unit edge floor, (\varphi(1)\ge2), not 1. Multiplying all edge weights by two leaves every (P_t) and (K_t) unchanged; hence a family with floor (1/2), (\varphi(t)=t^\alpha) corresponds exactly to one with floor 1, (\varphi(t)=2t^\alpha). This is a legitimate normalization repair of the intended asymptotic problem, not a literal instance of the printed requirements. Ask the author to confirm that multiplicative normalization of (\varphi) is permitted; do not say the unmodified question has been solved.

Fixing (\eta=1/4) and obtaining a constant (b(\alpha)>0) independent of (N) would establish optimality of the spatial exponent (up to the logarithmic (N) factor in Example 2.3's upper bound), provided the construction and quantifiers are correct. It is weaker than the question's full (\eta)-dependent formula: neither a (\log(1/\eta)) lower bound nor a comparison of inside-versus-outside-the-(1/(1-\alpha))-power placement follows. Moreover, the published upper bound is (A(\alpha)[N^2((\alpha+1)\log N+\log(1/\eta))]^{1/(1-\alpha)}); the letter should not call the displayed linear-log expression an already established upper bound. State explicitly whether (N) ranges over all integers (N\ge2) or over (N\ge N_0(\alpha)), and how odd (N) and the two-vertex cycle are modeled.

2. Construction: the decisive missing checks

The schematic (p. 2) has two long light paths between heavy arcs, not two single bridge edges. This matters. At a heavy/light junction, with conductances (t^\alpha/2) and (1/2), the probability of entering the light path in one lazy step is (1/[2(t^\alpha+1)]), with no (N^{-2}) factor; within a light path the next-step probability is independent of (t). Thus (1/[N^2(t^\alpha+1)]) cannot be a uniform per-step crossing probability. It can be an effective long-time well-to-well rate only after establishing both a junction-occupation factor of order (1/N) and an across-path gambler's-ruin factor of order (1/N), or an equivalent weighted-potential estimate. The note supplies neither estimate nor its validity during the initial (O(N^2)) transient.

The advertised additive (O(N^{-\alpha})) boundary-occupation slack, after multiplication by the alleged (1/(2L)) drift factor ((L\asymp N)), is (O(N^{-1-\alpha})). If it occurs once as an endpoint/telescoping error, it vanishes. If it is an error in each time-step bound, accumulation up to (T\asymp N^{2/(1-\alpha)}) is (O(N^{2/(1-\alpha)-1-\alpha})), which grows for (0<\alpha<1). The full weighted sum and the signs in Abel summation are indispensable; quoting the slack without specifying where it enters cannot justify calling it harmless. Constants may deteriorate as (\alpha\uparrow1); this is allowed for (b(\alpha)), but positivity for every fixed (\alpha) and the switch to small-(N) cases need explicit proof.

The proof also needs a statement uniform over the chosen starting point(s), a direct comparison of (\mu_t^x) and (\mu_t^y) (not just separate mixing-to-instantaneous-stationarity bounds), and persistence of (d_{TV}>1/4) for every earlier integer time, since (T_{\rm mer}) is a first threshold time. The letter alternates between (P_{0t}) notation and the claimed lazy product (K_1\cdots K_t); clarify that these are the same laws. A numerical log-log slope of 3.97 is a useful sanity check, not evidence for uniform constants or a formal theorem.

Pre-send blockers: attach the exact Lean declaration and dependencies; give the definitions of the finite cycle (including even/odd and (N=2)), (\pi_t), TV and first-passage merging time; show (\sup_x\pi_t(x)=t^\alpha) for every (t); state the boundary-occupation/Abel lemma with all constants and endpoint errors; and link each analytical assertion in the letter to the corresponding compiled Lean theorem. Without these, “without sorry or non-standard axioms” is not independently auditable. An author could reasonably respond to the two specification questions, but should not be asked to assess the purported proof without seeing it.

3. Prior art and novelty limits
Monotone-environment merging. Moumeni (2026), Theorem 1.8 and Question 2.4 gives the upper bound and asks for sharpness. Huang (2019) gives a different, exponential slow-merging phenomenon without this monotone-cycle construction. Erb, ALEA 21 (2024) has lower bounds for a dynamic Erdős–Rényi mixing model, not polynomially growing monotone cycle weights.
Barbells/bottlenecks. Sauerwald–Zanetti (2019), introduction explicitly calls two cliques joined by a long path a barbell, with cubic-scale static worst-case mixing/hitting behavior. The attachment's cycle with two heavy paths and two light paths is not that clique-and-path graph. Its two long, parallel connections are a familiar two-chamber bottleneck geometry, but the same time-varying monotone construction and claimed exponent were not located in the searched literature. Do not imply either that the geometry is unprecedented or that the exact result is already known.
Occupation/potentials. Potential-function drift estimates and summation by parts are standard proof techniques. Levin–Peres–Wilmer, Markov Chains and Mixing Times (2nd ed.), Chapter 7 gives classical bottleneck mixing lower bounds; Sauerwald–Zanetti (2019), §6 discusses electrical/cutset estimates for static chains and why static commute-time arguments do not simply transfer to evolving graphs. A targeted search did not identify an earlier paper with this particular quadratic-arc-potential/Abel-boundary-occupation combination. That absence is not a novelty certificate.

Recommended wording to the author: “We have formalized a fixed-threshold spatial-exponent lower bound under a factor-of-two normalization, apparently addressing one aspect of Question 2.4; here are the exact statement and proof. Does this match the intended normalization and scope?” Avoid “the answer to Question 2.4 is affirmative” until those issues and the proof are independently checked.