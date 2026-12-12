# Meta AI alignment review (second pass)

- **Source:** https://www.meta.ai/prompt/75e505b6-04e3-4b5a-aae1-b617a0eb9531
- **Date:** 2026-12-12
- **Context supplied:** updated 12-page `paper/main.pdf` (OffendedVoterModelConjectures `6a63ed7`) and `25-EJP1465.pdf` already in the chat, plus GitHub links to `Conjectures.lean`, `NearBoundaryExit.lean`, `External/Matrix.lean`, `EpochDriftMassSharp.lean`, `EpochScheduleDrift.lean`, `Clock.lean`, `PartialResults.lean`.
- **Capture:** page DOM (`[data-testid=assistant-message]`); inline math restored from the rendered LaTeX image alt text. Clipboard copy was unavailable.
- **Status:** provisional external feedback; verify each concrete claim against the PDFs and Lean before acting.

## Prompt sent

Updated delta note attached: this is the current 12-page paper/main.pdf from the standalone mirror repo (OffendedVoterModelConjectures 6a63ed7). The earlier attachment in this chat is the prior 11-page version. We acted on three of your five earlier bullets: Lemma 2.1 now has a proof-route paragraph on p. 4, Section 1 now names the formalized route and says the tape argument is the conceptual/expository one, and the final limit step of that tape argument is now a Lean theorem.

Please give NEW feedback on alignment between this delta note and the original EHS paper (25-EJP1465, attached), not a repeat of the earlier list. Specifically:

1. Is Lemma 2.1 now checkable enough for a referee? If not, what single missing detail matters most: the exact entropy-potential drift, the exit-chain/deletion-chain coupling, or the interface to D_N(eps)?
2. Does the new Lean theorem plus the Section 1 sentence resolve your "two routes" concern, or do you still think the tape coupling itself must be formalized? The theorem is conj_4_1_and_4_2_of_sandwich: https://github.com/dsillman2000/OffendedVoterModelConjectures/blob/main/OffendedVoterModel/Proof/Conjectures.lean#L386 - it takes the three displayed sandwich inequalities as hypotheses and proves 4.1 and corrected 4.2 using only continuity of S. The formalized implication from NoDenseDisconnection is conj_4_1_and_4_2_of_noDenseDisconnection (.../Conjectures.lean#L290), via probDisconnected_le_dense_add_binom_tail (.../Clock.lean#L1298) and theorem_3_1_all_N (.../PartialResults.lean#L220).
3. Are there concrete definitional or notational mismatches between the note and EHS that would impede checking alignment? The near-boundary estimate is nearBoundaryExitProp_eventually (.../NearBoundaryExit.lean#L1565); the only external hypothesis is the kernel Freedman statement DiscreteMatrixFreedmanStatement (.../External/Matrix.lean#L60); the drift tolerances are mass_badDrift_le (.../EpochDriftMassSharp.lean#L69) with schedDeltaA/schedDeltaD (.../EpochScheduleDrift.lean#L44 and #L53).
4. Any remaining overclaim risk in the title, abstract or conjecture statements, given that the note is explicitly a delta and 4.1/4.2 are conditional on the Freedman input, and the printed (j+1)^2 is treated as an erratum rather than proved as printed?

Please cite specific sections/lines of both PDFs, and state which of your earlier five bullets are closed by these changes and which remain.

---

No. The new paragraph and the new sentence narrow the gaps, but they do not make Lemma 2.1 referee-checkable from the note alone, and they do not close the two-routes issue. The remaining problems are now more specific, and several are in the new wording itself.
1. Lemma 2.1: closer, not yet checkable
The new proof-route paragraph on p. 4 does real work. It names the four bad events, gives the entropy potential  \Phi(z)=z\log(H/z)  with  H=\lfloor\sqrt{\eta}N\rfloor , the horizon  T=\lceil N^2/8\rceil , the degree floor  \kappa=\varepsilon/32 , and the arithmetic that sums to  C_b\sqrt{\eta}+3Ne^{-\varepsilon N/32}  with  C_b=2+1536/(q\varepsilon) . The starting bound also checks: for  z_0\le \eta N ,  \Phi(z_0)\le \eta N\log(1/\sqrt{\eta})=\tfrac12\eta\log(1/\eta)N .
What is still missing is the containment that the paragraph asserts in one clause: “Dense disconnection at time  T  is then contained in four bad events.” That is the interface to  D_N(\varepsilon) , and it is the single missing detail that matters most.
The three candidates rank like this:

- Interface to  D_N(\varepsilon) : most important.  D_N(\varepsilon)  in Definition 1.1, p. 2, is a terminal event: the terminal graph is disconnected and has at least  \varepsilon\binom{N}{2}  edges. The four events are time-  T  events. The paragraph never states the case split that would connect them: if the chain is still live at  T , charge it to the entropy term; if it stopped by  T  by absorption, the terminal graph is the time-  T  graph, so the cut argument applies; if it stopped by the degree floor or by hitting  H , charge it to those terms. It also never addresses the trap that hitting  z_{\min}=0  does not kill  D_N(\varepsilon) . In EHS Definition 2.1, p. 4, disconnected consensus  B_N  is disconnected and  Z^{N,\min}_\infty=0 , so  D_N(\varepsilon)  includes  B_N  when the edge count is large. Consensus cannot be treated as success for Lemma 2.1; the cut argument has to be applied in that branch too.

- Exit-chain / deletion-chain coupling: second. The paragraph says “run the chain together with its surviving edge set, so that the second component evolves by deletions alone.” It never states the domination that makes the transfer work. In EHS Section 5, p. 14, the dynamical deletion graph is a subgraph of the delayed OV graph, and its deletions are a superset of the OV deletions, since it deletes a pair whenever  U=0  whether or not the pair is discordant. That direction is what lets a bound on “all cut edges deleted in the surviving set” bound “all cut edges deleted in the actual chain,” and what lets a degree floor for the surviving set imply one for the actual graph. The note states neither inclusion.

- Exact entropy drift: third. The claimed decrease  q\kappa/(6N)  per live step is asserted, not derived. If the constant is wrong,  C_b  changes; if the containment is wrong, the lemma does not follow at all. A referee can in principle check a drift calculation in Lean; they cannot check a containment that is never stated.
One explicit decomposition lemma would fix the top gap: for  s  as in Lemma 2.1,  \mathbb{P}_s(D_N(\varepsilon))  is at most the sum of the four terms, with the stopped-versus-live and absorbed-versus-not-absorbed cases spelled out, and with  z_{\min}=0  handled by the cut argument, not by consensus.
Two related points in the same paragraph need the same treatment. The cut constant  (\varepsilon/8)N|S|  is asserted from “the spectral estimate,” but Lemma 2.1 as stated allows any  \gamma,\gamma_t  with  \gamma+\gamma_t\le 1/4 . With  \gamma=1/4 , the GoodGraph error  \gamma pN|S|  can swamp the main term  (\varepsilon/2)N|S| . The paragraph’s constant only follows if  \gamma,\gamma_t  are at the schedule envelope  \eta/64 , as in Section 5, p. 7, not under the lemma’s stated hypothesis. Either the lemma needs the stronger hypothesis, or the cut constant must depend on  \gamma . And the binomial tails are stated for “the deletion-only marginal” without saying whether  T  is counted in original steps, delayed uniform-pair steps, or deletion-only steps. In EHS, those are different clocks: Section 5, pp. 12-14, gives both a non-delayed construction sampling a discordant edge and a delayed construction sampling a uniform pair. The binomial calculation only makes sense on the delayed clock.
2. Two routes: narrowed, not resolved
The new Lean theorem does exactly what you say, and it matches the note’s sandwich. In Lean, conj_4_1_and_4_2_of_sandwich takes  S(c)\le \liminf \mathbb{P}(A_N) ,  \limsup \mathbb{P}(A_N)\le S((1-\varepsilon)c) , and  \limsup \mathbb{P}(B_N)\le S((1-\varepsilon)c)-S(c)  for all  \varepsilon\in(0,1) , and proves 4.1 and corrected 4.2 by continuity of  S . The formalized implication from NDD is conj_4_1_and_4_2_of_noDenseDisconnection, proved via the limsup bound and the all-  N  Theorem 3.1.

But the same file says, in its own comment, “The tape coupling itself is not formalized” and “producing them from the tape is the part that remains on paper.” So the new theorem formalizes only the squeeze step, which was never the hard part. The hard part, the three inclusions on p. 2,

\{H_N>U_M\}\subseteq A_N,\quad A_N\subseteq D_N(\varepsilon)\cup\{H_N>U_j\},\quad B_N\subseteq D_N(\varepsilon)\cup\{U_jplus the convergences  U_{\lfloor aM\rfloor}/N^2\to aq/(2(1-q))  and  \mathbb{P}(H_N>N^2x)\to S(x) , remains on paper.
That means the tape coupling itself does not need to be formalized if, and only if, the note demotes it to heuristic and makes the formalized route the proof. The new Section 1 sentence does not do that. It says the tape is “the conceptual route we recommend to the authors,” then says Lean checks “the same implication by a more quantitative route,” then says “no statement in this note depends on which of the two is used.” Three phrases in that sentence are inaccurate:

- “Recommend” keeps the tape as the preferred proof, not as intuition.

- “Same implication” is true for the conclusion, NDD implies the conjectures, but not for the proof: the tape route’s premises are the tape inclusions plus survival plus  U_j  convergence, while the formalized route’s premises are NDD plus probDisconnected_le_dense_add_binom_tail plus the all-  N  Theorem 3.1.

- “No statement depends on which” is false for the text: if the tape inclusions are wrong, Section 1 as written is wrong, even if the Lean route is right.
There is also a tail-direction slip in the new sentence. It describes the formalized route as splitting  A_N\cup B_N  into dense disconnection “plus a binomial lower tail.” Section 6, p. 9, uses a lower tail,  \sum_{k\le (1-\varepsilon)\binom{N}{2}}\mathbb{P}(\mathrm{Bin}(KL,1-q)=k) . The Lean limsup proof, by contrast, kills an upper tail via tendsto_binom_upper_tail_zero and a sum from  \lceil(1-\varepsilon)\binom{N}{2}\rceil  upward. The note should name the tail the formalized route actually uses, not reuse Section 6’s “lower tail” language for a different tail.
3. Definitional and notational mismatches that block checking
These are the ones that would actually stop a referee from matching the note to EHS or to Lean:

- **  H_N  has no clock.** Section 1, p. 2, defines  H_N  as the first time “the opinion walk” hits  \{0,N\}  and asserts  \mathbb{P}(H_N>N^2x)\to S(x) . In EHS, the opinion count  Z^N_n  is indexed by original steps and is a delayed walk; the simple walk  Y  in Section 5, p. 13, is indexed by update steps.  \mathbb{P}(H_N>N^2x)\to S(x)  holds for the update-step hitting time, not for the original-step hitting time, which is larger by about  1/q . The note never says which clock  H_N ,  U_j , and  n_j  use. The same ambiguity affects  T  in Lemma 2.1 versus  T=KL  in Section 6, p. 9: the same letter is used for  \lceil N^2/8\rceil  and for  KL\approx 2\binom{N}{2}/(1-q) .

- State  s  and  \mathbb{P}_s  are undefined against EHS. Lemma 2.1, p. 3, quantifies over “every state  s ” with GoodGraph,  p(s)\ge\varepsilon ,  z_{\min}(s)\le\eta N . EHS Section 2, p. 3, defines a state as an element of  \mathcal{P}(\Lambda_N\cup\mathcal{E}_N) , encoding both opinions and edges. The note never says  s  is that object, nor that  \mathbb{P}_s  is the EHS chain started from it. The same holds for  \mathbb{P}_N  in Section 1: EHS does not define  \mathbb{P}_N ; it uses  \mathbb{P}  with the initial condition stated in each conjecture.

- **  S  versus  \beta  is not uniform.** The note corrects  \beta  to  S  at the conjecture point  q/(2(1-q)) . But EHS uses  \beta  in Theorem 3.1, Proposition 3.3, and Lemma 6.1 with other arguments, for example  \beta(q/(2(1-q))\cdot 1/(4(c-c_0)^2))  in equation (3.2). The Lean route needs the correction for all  x , not just the conjecture point. The note should state the uniform replacement  S(x)  for  \beta(x) , and for Lemma 6.1 it should state the scaling used: Lemma 6.1, with  \delta=1 , gives  S(x) , not  S(x/\delta^2)  for an unstated  \delta .

- **  D_N(\varepsilon)  collides with EHS notation, and  \varepsilon  is overloaded.** EHS, p. 4, uses  D^{N,\min}_n  for minimal degree. The note’s  D_N(\varepsilon)  is unrelated. EHS also uses  \varepsilon  for almost-consensus  C^\varepsilon_N . The note’s  \varepsilon  is a density threshold in Definition 1.1 and a  1-\varepsilon  factor in the sandwich. None of this is fatal, since the note defines its terms, but a referee searching EHS for  D_N  or  \varepsilon  will land on the wrong object.

- GoodGraph diagonal. GoodGraph, p. 3, controls  \|A(s)-pJ\|\le\gamma pN  with  J  the all-ones matrix including the diagonal, while Section 4.2, p. 6, uses  E_A=A-p(J-I) , which removes the diagonal. The cut estimate in Lemma 2.1 needs off-diagonal sums. The note never notes the  pI  correction or that it is absorbed in the  O((\gamma+N^{-1})pN)  remainder.

- “Active-step construction” is ambiguous. Section 1, p. 2, says the note uses “the active-step construction of EHS Section 5.” EHS Section 5 gives two constructions, non-delayed and delayed, and Remark 5.1, p. 13, extends  Z^N ,  S^{N,op} ,  S^{N,del}  past absorption by continuing  U^N  and  V^N . The note’s  U_j  and  n_j  are defined from “deletion marks,” but deletion marks differ between the two constructions: in the delayed construction a deletion in the OV chain requires the sampled pair to be discordant, not just  U^N_n=0 . The note never says which construction’s marks it uses.

- Lean pointers are not version-pinned. The Note on formalization, pp. 10-11, pins Lean 4.36.0, mathlib revision fc4f59e, and the DeepMind commit e40841e, but it gives no commit for its own repo. You cite 6a63ed7 in your message, but that hash does not appear in the PDF. Since line numbers move with main, the pointers to NearBoundaryExit.lean, External/Matrix.lean, EpochDriftMassSharp.lean, and EpochScheduleDrift.lean are not checkable from the PDF alone. I was able to open Conjectures.lean on main and confirm the sandwich theorem; I could not fetch the other four files from the cache, so for those the note still offers only names, not statements. A referee must open each line and compare term by term: Appendix A, p. 12, against schedDeltaA/schedDeltaD; Table 1, p. 6, against mass_badDrift_le; Lemma 2.1 against nearBoundaryExitProp_eventually; and Theorem 3.1, p. 5, against DiscreteMatrixFreedmanStatement. The note does not provide that mapping.
4. Overclaim risk: now concentrated in three sentences
The body is mostly careful, but the title and two summary sentences are stronger than the conditional structure:

- Title. “Closing Conjectures 4.1 and 4.2” without “conditional” or “corrected” implies the printed conjectures are closed. In fact the printed 4.2 is false as stated: the Lean header says “Only the literal printed Conjecture 4.2 … is refuted.” The note’s Theorem 1.2, p. 2, says “consequently Conjecture 4.1 and the corrected Conjecture 4.2 hold,” which is accurate, but the title drops the qualifier. A minimal fix is “A conditional proof of corrected Conjectures 4.1 and 4.2,” with the correction flagged in the title or first line.

- “Everything else is proved.” Section 1, p. 2, says “Everything else is proved, in this note or in the formalization it describes.” That is not true for the tape inclusions, which are in neither, or for the model identification, which the Note on formalization, p. 11, correctly says “does not by itself establish those identifications.” The sentence should read “proved in the formalization, modulo the identifications in the Note on formalization, except the tape inclusions, which remain on paper.”

- “Only external input” plus private confirmation. Theorem 1.2 is conditional on Tropp, but it is also conditional on the erratum. The note’s authority for the erratum is “As you have kindly confirmed,” p. 1, with no correspondence attached and no citation to Spitzer P5, p. 244, where EHS cites (3.1). The note should add one sentence giving the mathematical reason the printed form cannot be right, odd-mode coefficients require odd-mode eigenvalues, and cite Spitzer’s actual formula, so the correction does not rest solely on private correspondence. Until EHS publish an erratum, the note proves a different statement than the one printed in EHS, and the title should not hide that.
Status of the earlier five
Taking the five from the last round as erratum, Lemma 2.1, Freedman bridge, two routes, and 4.3/4.4:
|  | Earlier bullet

| Status now

| Erratum for (3.1)
| Not closed. “Corrected” is now used consistently in Section 1 and Theorem 1.2, but there is no public erratum, no Spitzer citation, and the title still says “Closing Conjectures 4.1 and 4.2.”
| Lemma 2.1 checkable
| Narrowed, not closed. The proof-route paragraph gives the shape and the arithmetic, but the interface to  D_N(\varepsilon) , the coupling domination, and the  \gamma  versus cut-constant mismatch remain.

| Freedman kernel bridge
| Remains. The Note on formalization, p. 11, still says “the passage to the finite-kernel statement remains on paper,” and Theorem 3.1 on p. 5 and Lean’s DiscreteMatrixFreedmanStatement are different statements.

| Two routes reconciled
| Narrowed, not closed. Section 1 now names the formalized route, and the sandwich squeeze is formalized, but the tape coupling is still on paper and the note’s “no statement depends on which” overstates the position.
| 4.3/4.4 stated
| Remains. The updated PDF still does not state the 4.3 part 1 corollary or disclaim 4.3 part 2 and 4.4.

Model identification and the drift-to-Lean mapping, which were also open last time, remain open for the reasons in Section 3 above.
