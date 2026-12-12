# Co-Scientist literature review — EJP1456, Question 2.4

Source paper: Nordine Anis Moumeni (2026), *Quantitative merging for time inhomogeneous Markov chains in non-decreasing environments via functional inequalities*, EJP 31, paper 6, DOI 10.1214/25-EJP1456.

Brief: `cosci-litreview-brief.md` (metaprompt `david/prompts/gemini/cosci-litreview-conjecture.md` with Candidate #1 substituted).

Co-Scientist chat: https://www.academia.edu/co-scientist/chats/2873515d-3dce-4949-bb42-f455c50605be

Chat title: "Literature review: merging time sharpness".

## Verdict

**STATUS: open.** No construction or lower bound matching the proposed exponent under
non-decreasing conductances was located. The report is explicit that this is a
literature-status judgment, not a proof that no such construction exists.

**CLOSEST_PARTIAL_RESULT.** Moumeni, Theorem 1.8 with Example 2.3: for `phi(t) = t^alpha`,

    T_mer(eta) <= A(alpha) [ N^2 ( (alpha+1) log N + log(1/eta) ) ]^{1/(1-alpha)}.

The missing half is a matching lower bound for a monotone-conductance family.
Theorem 1.17 (Nash) and Theorem 1.21 (log-Sobolev) are alternative upper-bound
mechanisms, not sharpness constructions. Example 2.1 covers bounded conductances;
Example 2.5 gives non-merging for faster unbounded growth on a two-state graph with
loops, not on the cycle.

## Forward citations found

| Work | Relation to Question 2.4 |
| --- | --- |
| Li–Park (2026), arXiv:2609.28848 | Cites the journal paper; recurrence/transience for monotone environments, no merging sharpness. |
| Moumeni (2026), arXiv:2611.15999 | Cites the paper for merging estimates; hitting/recurrence and plateau results, no cycle lower bound. |
| Adah–Peter (2026) | Cites the 2024 preprint; adaptive-chain ergodicity, no cycle construction. |
| Erb (2024), ALEA 21 | Cites the 2024 preprint; evolving-set upper bounds and dynamic random graphs, no relevant lower bound. |

OpenAlex lists one citation to the journal record and Semantic Scholar two; the arXiv
preprint title search found two further citing works.

## Backward chain

The question is attributed to no earlier author. The cycle spectral-gap estimate cites
Levin–Peres; the merging framework builds on Saloff-Coste–Zúñiga I and II; the
increasing-environment case cites Dembo–Huang–Zheng and Huang (2019). None of the later
works in these lines supplies the requested exponent lower bound. Dembo–Huang–Zheng
(2019) give two-sided Gaussian heat-kernel estimates under extra geometric/ellipticity
assumptions, not the finite-cycle merging lower bound.

## Caveats

- Coverage limits: MathSciNet's web index did not expose a usable matching record;
  Google Scholar was rate-limited. Both are coverage limits, not negative proofs.
- The paper is very recent; recheck in March–June 2027.
- The report flags that the bound in Question 2.4 as printed, `B(alpha) N^{2/(1-alpha)}
  (1 + log(1/eta))`, does not have the `(1+log(1/eta))` factor raised to `1/(1-alpha)`
  as in the proved upper bound. I verified the printed question text against the PDF
  (p. 12/37): the paper's own wording is as transcribed, so this is an imprecision in
  the source question, not a scan error.
