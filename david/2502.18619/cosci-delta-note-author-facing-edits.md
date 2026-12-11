# Co-Scientist author-facing edits on the delta-note

Source: Academia Co-Scientist chat 2b9dda91-7810-4ff0-b62e-6c9911b519ed,
file `co-scientist-outputs/Offended voter model conjectures review/delta-note-rev1-author-facing-edits.md`,
captured 2026-12-11 after uploading `delta-note-rev1.pdf` (10 pages, commit `9859a25`).
The prompt asked for the opposite of the first, referee-style report: interpretability and
meaningfulness to the authors of the original EJP paper.
Provisional: every quotation and page reference was checked against `main.tex` and the EJP
PDF, and the numerical comparison of `b(1/2)` and `S(1/2)` was recomputed, before acting.

---

Rev1: prioritized edits for the original authors

Scope: interpretability and framing only; no renewed mathematical or Lean audit. Page references are to delta-note-rev1.pdf.

The revision now identifies the conditional theorem and credits the authors’ confirmation of the typo. “Your Part B” is gone, the A/B/C disclaimer is clear, and the tape argument gives the authors a recognizable link to their paper. Nothing explicitly portrays the conjectures as folklore or says their Lemma 6.1 was inadequate. The main remaining communication problem is that the letter never asks them to do anything specific.

1. State the request before the technical roadmap

P. 1, letter. Quote: “It is a pleasure to send you this short note on your paper The offended voter model [EHS26].”

They cannot tell whether this requests technical feedback, a journal correction, endorsement, or collaboration. If technical feedback is the immediate purpose, replace it with:

I am sending this note for your assessment of a proposed conditional proof of your Conjectures 4.1 and 4.2. In particular, I would welcome your assessment of the reduction to NDD and the additional quantitative estimates. Separately, I would welcome your advice on how best to record the typographical correction you have confirmed in equation (3.1).

Use a different explicit request if collaboration or a correction submission is actually intended; do not leave that decision to the recipients to infer.

2. Make the opening claim match Theorem 1.2

P. 1, letter. Quote: “The good news is that both conjectures are within reach: the model, the terminal events and the conjectures are yours, and what remains is a quantitative control of the good-graph epoch.”

“Within reach” and “what remains” suggest an unfinished proposal, whereas Theorem 1.2 asserts a conditional proof. Replace with:

Subject to Tropp’s matrix Freedman inequality in the form stated below, this note proves your Conjecture 4.1 and Conjecture 4.2 with the intended odd-mode series S. The additional contribution is quantitative good-graph control, including the near-boundary estimate; the model and terminal-event classification are those of [EHS26].

This states the manuscript’s claim, not this reader’s verification of it. Also rename “Idea of the fix” on p. 2 to “Idea of the additional estimate”: the argument extends their results rather than repairing a failed proof of theirs.

3. Present the typo as an agreed correction, not a refutation

P. 1, letter. Quote: “The printed series 𝑏 is not the limit (at 𝑞 = 1/2 it differs from 𝑆) and is neither used nor needed.”

Retain “As you have kindly confirmed” immediately before this discussion. Replace the quoted sentence with:

At q = 1/2, the survival-function argument is x = 1/2: b(1/2) ≈ 0.10795509, whereas S(1/2) ≈ 0.10797704. This is a correction to the printed formula, not a counterexample to your intended conjecture. The proof uses S throughout; b is introduced only to identify the typo and is neither used nor needed in the proof.

P. 8. Quote: “The printed (𝑗 + 1)2 version is not used and remains false.” Delete this sentence. The agreed correction and numerical comparison already convey the point; “remains false” unnecessarily ends the proof on an adversarial note.

4. Give an exact source-to-note dictionary

P. 1, Section 1. Quote: “be the series printed in [EHS26, Conjecture 4.2], and let”

Replace with:

be the series printed in [EHS26, equation (3.1)] and used there through β in Conjecture 4.2, and let

After defining S, add:

Our S is your β with the confirmed exponent correction. We retain your terminal events from Definition 2.1 and use the active-step construction of Section 5, with the driving sequences continued after absorption as in Remark 5.1. The hitting-time normalization is N², as in (3.1); Lemma 6.1 supplies the corresponding interval-rescaling statement with the corrected survival function.

This makes clear that neither the random-walk input nor the coupling is claimed as an additional result of this note. Keep the existing statement that Parts A/B/C are the note’s own labels.

5. Define the note’s conventions where the authors first need them

P. 3, Lemma 2.1. Quote: “such that for all 𝑁 ≥ 𝑁0 and every state 𝑠 that is good, has 𝑝(𝑠) ≥ 𝜀 and lies near the boundary,”

Replace the qualitative portion with explicit references to GoodGraph and the actual minority threshold. If the intended boundary is minority count at most ηN, write:

such that, for all N ≥ N₀ and every state s satisfying GoodGraph_N(γ, γ_t), p(s) ≥ ε, and min{Z(s), N − Z(s)} ≤ ηN,

Define p(s) = |E(s)|/binom(N,2) before this lemma, and replace “dense-disconnected” in its conclusion by D_N(ε). On p. 2, rename the update-count variable U_j to R_j, explicitly distinguishing it from EHS’s Bernoulli driving variables U_n^N. These small changes let the authors translate the note without reverse-engineering its terminology.

6. Mark exactly where the paper argument ends

P. 3, Part C. Quote: “The proof, carried out in the Lean development, combines an entropy potential with deterministic deletion bridges;”

Replace the opening clause with:

The proof of Lemma 2.1 is supplied in the Lean development rather than reproduced here. The present PDF states its interface and explains its use in the NDD argument.

Then give a precise source location and a short ordinary-mathematics outline identifying the entropy potential and the deletion bridges. Likewise, replace “Part C as a black box” on p. 8 with “the near-boundary estimate of Lemma 2.1.” This acknowledges what the authors can check from the PDF and what a referee would need separately, without reopening the mathematical audit.

7. Turn the formalization inventory into an assessment guide

P. 9. Quote: “only hypothesis: External.DiscreteMatrixFreedmanStatement; #print axioms reports [propext, Classical.choice, Quot.sound].”

Keep the inventory, but replace this bullet with:

The exported result is an implication from External.DiscreteMatrixFreedmanStatement. Assessing its application here requires checking that this hypothesis matches Theorem 3.1 and that the formal transition kernel and terminal events match [EHS26]. The reported axiom audit concerns the formal declarations; it does not by itself establish those identifications.

Immediately supply a repository or archive link, a pinned project commit, and the locations of the full hypothesis and theorem statements. Retain the helpful disclosure that Section 1’s tape proof is expository and the formal proof takes a different route. Add:

The correspondence confirming the typo is separate from the formal proof. Section 1’s expository tape argument should be assessed as written; it is not the route checked in Lean.

Priority: make edits 1–3 before sending the letter. They determine whether the recipients read this as a precise request about their intended conjectures, rather than an announcement that their published conjecture was wrong.
