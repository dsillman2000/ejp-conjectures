# Gemini 4 Neon conjecture scan — EJP1456

Source: [Quantitative merging for time inhomogeneous Markov chains in non-decreasing environments via functional inequalities](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-31/issue-none/Quantitative-merging-for-time-inhomogeneous-Markov-chains-in-non-decreasing/10.1214/25-EJP1456.full) (EJP 31, 2026, paper 6)

Prompt: `david/prompts/gemini/detect-conjectures.md` (verbatim)

Model: Gemini 4 Neon ("Deeper analysis"), 2026-12-12, fresh chat.

Paper: `25-EJP1456.pdf`, 38 pp., sha256 `04506dfb5b45b5ecd6ee07fda6935ca78f7b37ed8d95d577fe4ba0c902df807d`.

## Response (verbatim, as captured)

```json
[
  {
    "id": 1,
    "label": "Question 2.4",
    "section": "§2, Example 2.3 (Example 2.1 with unbounded conductances)",
    "page": 12,
    "statement": "Let N >= 1, V_N = Z/NZ, E_N = {(x, y) in V_N^2 : |x - y| = 1}, and c_0(x, y) = 1 for (x, y) in E_N. Consider a sequence of conductances (c_t)_{t >= 1} on E_N such that c_t >= c_0 for all t >= 1 and (c_t(x, y))_{t >= 1} is non-decreasing in t for all (x, y) in E_N, with associated lazy Markov transition operators K_t = (1/2)(I + P_t) (where P_t(x, y) = c_t(x, y) / pi_t(x) and pi_t(x) = sum_{y in V_N} c_t(x, y)), and let phi(t) = sup_{x in V_N} pi_t(x) and T_mer(eta) = max_{x, y in V_N} inf{t >= 1 : d_TV(mu_t^x, mu_t^y) <= eta} be the uniform eta-merging time. For alpha in (0, 1), can one build an example on V_N with non-decreasing sets of conductances where phi(t) = t^alpha and prove that the bound T_mer(eta) = B(alpha) N^{2/(1 - alpha)} (1 + log(1/eta)) is sharp?",
    "context_needed": "requires Definition 1.1 (merging time), Definition 1.11 (electrical networks), and the setup of Examples 2.1 and 2.3",
    "self_contained": false,
    "difficulty_estimate": 0.5,
    "difficulty_justification": "Constructing a matching lower bound requires designing non-decreasing nearest-neighbor conductances on Z/NZ (without self-loops) that induce a time-evolving bottleneck slowing merging to order N^{2/(1-alpha)} while keeping phi(t) = t^alpha.",
    "importance_estimate": 0.35,
    "importance_justification": "Resolving this would test the sharpness of the paper's Poincaré-based merging bound (Theorem 1.8) in the unbounded-mass regime, though it is specific to a one-dimensional electrical network example.",
    "likely_status": "open",
    "status_note": "Posed as an open question in this 2026 EJP article with no external attribution or known resolution."
  }
]
```

## Closing paragraph, readable form

Methodologically, every main bound in the paper (Theorems 1.8, 1.17, 1.21 and
1.23) incurs a total-mass growth factor pi_t(V)/pi_1(V) or pi_t(V) that degrades
rapidly when rescaling non-monotone invariant measures into a non-decreasing
environment, raising the question of whether the pointwise monotonicity
hypothesis pi_{t+1} >= pi_t can be relaxed (e.g. to bounded total variation or
controlled local fluctuations) without reverting to hard-to-verify c-stability.

The Nash-inequality proof of Theorem 3.11 (used for Theorem 1.17) relies on
finiteness of V solely to rule out M(T) = +inf in the self-improving argument,
suggesting a technical gap in extending the Nash bounds to countable state
spaces.

Unlike Theorem 1.21, the s_infinity-merging bound in Theorem 1.23 assumes finite
V and uniform positive lower bounds on alpha(K_t^* K_t), alpha(K_t K_t^*) and
min_x pi_tilde_t(x), leaving open whether relative pointwise merging can be
controlled under time-varying or degenerating logarithmic Sobolev constants.

## Triage

- Question 2.4 is the sharpest candidate produced so far across EJP1438 and
  EJP1456: it is an explicit construction on the cycle Z/NZ with an exact
  exponent 2/(1-alpha), so both the statement and its truth value are
  well-defined objects, not a belief about a hypothesis.
- It is a sharpness question for the paper's own Theorem 1.8, so importance is
  limited, but formalizing it is plausible: finite graph, conductance sequence,
  lazy chain, uniform merging time, and a matching lower bound.
- The three methodological gaps are weaker: each is "can hypothesis H be
  relaxed", which is conjectural in spirit but not stated as a yes/no with a
  known answer.
