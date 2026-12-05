You are a research-level mathematical reader. I am providing a paper from the
Electronic Journal of Probability. Your task is to extract every candidate
open problem, conjecture, or unresolved question stated in this paper.

EXTRACTION RULES

Count as a hit:

1. Statements explicitly labeled "Conjecture", "Question", "Open Problem",
   or "Open Question" (numbered or unnumbered).
2. Prose sentences containing markers such as "remains unknown whether",
   "it is an open problem to determine", "we conjecture that",
   "it would be interesting to determine", "it is not known whether",
   "we suspect … although we have been unable to establish".
3. A direct assertion that a specific mathematical property, existence
   claim, or classification problem "still remains an open issue".

Do NOT count:

- Generic future-work sentences that pose no specific mathematical question
  (e.g., "it would be interesting to extend this to higher dimensions").
- Statements that the paper itself proves, disproves, or resolves.
- Background conjectures cited only as motivation and not re-posed by
  the authors as open in this paper's context.
- Remarks about numerical experiments or simulation that lack a precise
  mathematical formulation.

OUTPUT FORMAT

For each candidate, produce a JSON object with these fields:

```
{
  "id": 1,
  "label": "Conjecture 3.2" | "Question in §5" | "Open problem in Remark 4.1",
  "section": "§3, Theorem 3.1 discussion",
  "page": 12,
  "statement": "<verbatim or near-verbatim statement, expanded with any
                 definitions/notation needed to make it self-contained>",
  "context_needed": "none" | "requires Definition 2.1" | "requires the
                      setup of §1 (state what)",
  "self_contained": true | false,
  "difficulty_estimate": 0.0–1.0,
  "difficulty_justification": "one sentence",
  "importance_estimate": 0.0–1.0,
  "importance_justification": "one sentence",
  "likely_status": "open" | "possibly_solved" | "invalid",
  "status_note": "one sentence: if possibly_solved, name the candidate
                  source; if invalid, explain why"
}
```

- difficulty: 0 = routine exercise, 1 = publishable in a top journal.
- importance: 0 = narrow technical gap, 1 = would advance the field.
- If the paper states the conjecture is "well known to be open" or
  attributes it to a named source, note that in status_note.

After the JSON array, add a short paragraph (≤ 3 sentences) identifying
any structural or methodological gaps in the paper that do NOT appear as
explicit conjectures but suggest a natural next question (e.g., a theorem
whose proof breaks at a specific step, a model assumption that is clearly
non-optimal, a regime not covered).

CONSTRAINTS

- Cite the page number for every entry.
- Do not invent statements not present in the paper.
- If the paper contains no open problems, return an empty array and say so.
- Do not attempt to prove or disprove any of the extracted statements.   
