LITERATURE REVIEW BRIEF — Candidate #1
───────────────────────────────────────────────
OBJECTIVE
Determine the current status (open / partially resolved / solved / invalid)
of the conjecture below as of today's date (December 2026).

FORMAL STATEMENT (self-contained)
Let N >= 1, V_N = Z/NZ, E_N = {(x, y) in V_N^2 : |x - y| = 1}, and
c_0(x, y) = 1 for (x, y) in E_N. Consider a sequence of conductances
(c_t)_{t >= 1} on E_N such that c_t >= c_0 for all t >= 1 and (c_t(x, y))_{t >= 1}
is non-decreasing in t for all (x, y) in E_N, with associated lazy Markov
transition operators K_t = (1/2)(I + P_t), where P_t(x, y) = c_t(x, y)/pi_t(x)
and pi_t(x) = sum_{y in V_N} c_t(x, y). Let phi(t) = sup_{x in V_N} pi_t(x) and
let

  T_mer(eta) = max_{x, y in V_N} inf{t >= 1 : d_TV(mu_t^x, mu_t^y) <= eta}

be the uniform eta-merging time, where mu_t^x is the law at time t of the chain
started at x and d_TV is total variation distance between probability measures
on V_N.

Question. For alpha in (0, 1), can one build an example on V_N with
non-decreasing sets of conductances where phi(t) = t^alpha and prove that the
bound

  T_mer(eta) = B(alpha) N^{2/(1 - alpha)} (1 + log(1/eta))

is sharp?

CONTEXT (minimal, from the paper)
Definition 1.1 defines the merging time of two starting points x, y as the first
time the total variation distance between the two time-t laws is at most eta,
and the uniform merging time as the worst case over x, y. Definition 1.11 sets
up electrical networks: a conductance c on the edges of a finite graph induces
the reversible measure pi(x) = sum_y c(x, y) and the transition matrix
P(x, y) = c(x, y)/pi(x). Example 2.1 is the constant-conductance cycle; Example
2.3 is the same cycle with unbounded, time-varying conductances. The question is
whether the Poincare-based merging bound of Theorem 1.8, which yields the
displayed rate under phi(t) = t^alpha, is attained rather than merely an upper
bound.

SOURCE
Paper: Nordine Anis Moumeni, "Quantitative merging for time inhomogeneous Markov
chains in non-decreasing environments via functional inequalities", Electronic
Journal of Probability 31 (2026), paper 6, DOI 10.1214/25-EJP1456.
Location: Question 2.4, §2, Example 2.3, page 12.

SEARCH STRATEGY
Execute the following searches IN ORDER. Stop and report if any step yields a
definitive resolution.

1. EXACT / NEAR-EXACT MATCH
   - Search MathSciNet, arXiv, Google Scholar and Semantic Scholar for
     "non-decreasing environments" "merging" "Markov chains" and for the
     distinctive phrase combination "quantitative merging" "non-decreasing
     conductances" "functional inequalities".
   - Report any paper that states, proves, disproves, or explicitly references
     this exact question, including any sharpness example for merging bounds in
     time-inhomogeneous chains on the cycle.

2. KEY-TERM COMBINATION
   - Most specific terms: "merging time", "time-inhomogeneous Markov chain",
     "non-decreasing conductances", "Poincare inequality", "unbounded
     conductances on the cycle", "sharp rate N^{2/(1-alpha)}".
   - Search for papers combining at least three of these.
   - Report any result covering the same object with comparable or stronger
     hypotheses, especially any lower bound of order N^{2/(1-alpha)} for
     merging under polynomially growing invariant measures.

3. FORWARD CITATION CHAIN
   - Find all papers citing Moumeni (2026), DOI 10.1214/25-EJP1456, and its
     arXiv version if one exists.
   - For each citing paper, check whether it (a) proves the conjecture,
     (b) disproves it, (c) proves a special case, or (d) restates it as open.
   - Report a table of citing papers with a one-line status note each.

4. BACKWARD CITATION CHAIN (attribution)
   - The question is posed by the author with no external attribution
     (status_note says so). Trace instead the lineage of sharp merging bounds
     for time-inhomogeneous chains: the works the paper cites for Theorem 1.8,
     for the N^2 mixing-time estimate on the cycle, and for non-decreasing
     environments.
   - Report any later work resolving the corresponding question in that lineage.

5. ADJACENT RESULTS
   - Closest results in the source paper: Theorem 1.8 (Poincare-based merging
     bound), Theorem 1.17 (Nash-inequality version), Theorem 1.21, and the
     lower-bound examples in §2 (Examples 2.1 and 2.3).
   - Search for papers proving matching lower bounds for these specific bounds,
     or extending the sharpness question to countable state spaces or to
     non-monotone environments.
   - Report any such extension that would imply or partially resolve the
     conjecture.

VERDICT (for the Co-Scientist to fill in after searching)

STATUS: open | partially_resolved | solved | invalid
EVIDENCE: <pointer to the specific paper/result that justifies the verdict>
CLOSEST_PARTIAL_RESULT: <the strongest known result in this direction, with
citation, and a one-sentence gap description>

PRIORITY NOTE
Difficulty 0.50 and importance 0.35: the statement is an explicit finite-graph
construction with an exact exponent, so a resolution is checkable, but it is a
sharpness example for the paper's own Theorem 1.8 rather than a standalone
problem of broad reach.
───────────────────────────────────────────────

CONSTRAINTS
- Do NOT attempt to prove or disprove anything yourself.
- The source paper is from 2026 (very recent, < 6 months), so citation-chain
  coverage may be incomplete; flag that and recommend a follow-up check in
  3-6 months.
- Keep the brief under 600 words (excluding the formal statement).
