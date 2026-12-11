# Co-Scientist rev2 audit: transcription, conditional proof, status

Source: Academia Co-Scientist chat 2b9dda91-7810-4ff0-b62e-6c9911b519ed,
generated file `co-scientist-outputs/Offended voter model conjectures review/rev2-transcription-and-proof-audit.md`,
captured 2026-12-11. Input: `paper/main.pdf` (11 pages, commit 1e54df6) and nine Lean modules.

Provisional: the audit could not build Lean (no toolchain in its sandbox), so its claims
about the build and axiom printout are static readings. Its findings were checked against
the tree and acted on in the standalone repository (`599f54f`: false unused external
statements deleted, `EventCEps` renamed).

---

Rev2 audit: transcription, conditional proof, and status

Snapshot checked: delta-note-rev2.pdf (11 PDF pages), the nine attached Lean modules, and the public repository at commit 1e54df6d5974aea1cc1ce92e91ca5c79b52eaf8c, dated December 11, 2026. The attached modules compared byte-for-byte with the corresponding repository files. The public repository also contains imported modules not supplied as attachments, notably Proof/NearBoundaryExit.lean, Proof/EpochInduction.lean, Proof/Series.lean, Proof/Spectral.lean, and the Foundations files. The supplied EHS journal PDF was the comparison text. No independent Lean build was run: lean and lake were not installed in this sandbox; the repository’s build/axiom claims were checked statically, not reproduced.

Direct answer: the exported theorem has the right conditional conclusion for EHS’s active-step model and balanced complete-graph start. Its source visibly derives NDD and then both intended conjectures from the single parameter External.DiscreteMatrixFreedmanStatement; Part C’s probability result is proved in the public Lean repository, not merely posited as an extra hypothesis. I found no transcription mismatch in the two terminal events or the active-step transition. But I cannot certify an unconditional proof from this audit, chiefly because the exact formal bridge from the cited Tropp theorem to the finite-kernel Prop has not been constructed or independently checked. The PDF alone also does not contain Part C’s proof. A separate, unused group of declarations in the external-interface file contains false statements as written; these do not enter the exported theorem but should be repaired before describing the external-input inventory to others.

Transcription checklist: what actually matches EHS
State / initial law: State.lean:42–49,74–107,141–149 stores a loopless undirected graph and the opinion-1 set, and starts from the complete graph with exactly N/2 (integer floor) opinion-1 vertices. This is a fixed representative of the balanced experiment, not the paper’s most general possibly random independent initial state. The terminal-probability definitions use it at Dynamics.lean:396–412.
One active step: Dynamics.lean:32–85 defines three weights q/2, q/2, 1−q, chooses uniformly among present discordant edges, then sets both endpoints to 1, both to 0, or deletes only that edge, respectively; State.lean:160–185 implements the state changes. At zero discordant edges stepPMF is a point mass on the unchanged state. This matches EHS pp. 3 and 13. Hence the note’s binomial tape has deletion parameter 1−q. The independent tape construction and clock coupling appear in the repository’s additional Proof/Clock.lean; the bare kernel alone does not define post-absorption deletion marks.
Absorption / terminal classes: State.lean:94–97,362–375, Events.lean:31–77, and Dynamics.lean:748–862 implement absence of discordant edges, the exact Definition 2.1 event predicates, pairwise disjointness, terminal probabilities, and probA+probB+probC=1 for 0<q<1. terminalStatePMF at Dynamics.lean:381–384 is a supremum of finite-time mass at a state, not a path-valued terminal random variable; monotonicity on absorbed states and the terminal partition justify its use in the sum. The proof of almost-sure absorption for fixed N and 0<q<1 is Dynamics.lean:282–379.
Series / limits: Proof/Series.lean:33–58, Proof/Spectral.lean:25–74, PartialResults.lean:117–160, and Conjectures.lean:40–57 have the odd-mode S, the separately retained printed b, the N² midpoint limit, and the corrected asymptotic conjecture. No extra fixed-q parity or finite-N equality is inserted into the exported target. The differences from EHS outside that target are identified below.
I. Mathematical / transcription errors — ranked
1. Two unused “external input” interfaces are false as written; the exported assumption is different

Exact locations: External_Matrix.lean:48–63 (MatrixFreedmanStatement), :87–96 (LiebConcavityStatement), and :70–85 (DiscreteMatrixFreedmanStatement); identical public file OffendedVoterModel/Proof/External/Matrix.lean. PDF p. 10 says the “only hypothesis” is External.DiscreteMatrixFreedmanStatement.

The measure-theoretic MatrixFreedmanStatement quantifies over an arbitrary function quadVar at line 53; it does not require that function to be the predictable quadratic variation. A scalar ±1 centered increment and the choice quadVar ≡ 0 yield a violation for small positive v and t=R=1 (the event has probability 1, whereas the displayed exponential bound can be <1). The comment at lines 43–47 says it mirrors Tropp, but the missing equality is indispensable. LiebConcavityStatement says the function P ↦ trace(exp(H+P)) is concave over positive-definite P; for 1×1 matrices and H=0 it is e^P, which is strictly convex. The actual Lieb theorem concerns trace(exp(H + log P)), not trace(exp(H+P)).

Repository-wide identifier search found no use of either false proposition outside its own declaration/comments. The exported theorems take only the separate DiscreteMatrixFreedmanStatement, whose bound at lines 70–85 is a plausible finite-path corollary of Tropp: it assumes centered self-adjoint increments, bounds their jumps on the kernel support, and bounds their actual cumulative conditional-square expectation on supported paths. The issue is with the misleading inventory, not a demonstrated contradiction in the exported proof.

Action: delete or repair the unused declarations. For the measure-theoretic statement, set quadVar k = ∑_{j<k} E[D_j² | ℱ_j] with the correct indexing; for Lieb, insert log P and its domain/hypotheses. Explicitly say that neither is assumed by conj_4_1_and_4_2_of_freedman. Do not assert that the false interfaces are Tropp/Lieb theorems.

2. EventCEps does not transcribe EHS’s ε-consensus event — but is outside the target theorem

Exact locations: Dynamics.lean:436–464, especially EventCEps at :437–438; compare EHS Definition 2.1, supplied journal PDF p. 4. The paper requires both minority count ≤ εN and a largest connected component of size ≥ (1−ε)N. The Lean event has only the first inequality. A disconnected graph with tiny minority but two roughly equal components satisfies the Lean event and not the paper’s. Accordingly probEpsConsensus and prop_3_3 (PartialResults.lean:429–443) concern a weaker event than EHS’s Proposition 3.3, despite the docs claiming that proposition.

EventCEps is not used in the exported Conjectures 4.1/4.2 implication: those use probA, probB, probC. This does not invalidate the conditional conjecture claim, but it is a genuine mismatch in a module presented as transcribing the paper.

Action: add the largest-component clause to EventCEps and revisit the Proposition 3.3 claim, or rename the current predicate MinorityAtMostEps and cease identifying its probability with EHS’s C_N^ε.

3. The note calls a restricted near-boundary theorem its “exact interface”

Exact locations: PDF pp. 3–4, sentence “Its exact interface, as used below and as proved in the Lean development, is the following,” and Lemma 2.1; actual OffendedVoterModel/Proof/NearBoundaryExit.lean:1562–1572, :1609–1616, and EpochConjecturesFinal.lean:113–118.

The proved probability theorem nearBoundaryExitProp_eventually assumes 0<q<1, ε>0, η>0, η ≤ e⁻², η ≤ 1/16, 2√η ≤ ε/32, and γ+γ_t ≤ 1/4. These are not in the displayed PDF lemma. Its N₀ is not an arbitrary threshold that removes those restrictions. The schedule does choose admissible parameters before invoking the lemma, so this is a misstatement of the theorem’s interface, not a proved failure of the main result. The quantified probability bound is uniform over all admissible starting states and has explicit error 3N exp(−εN/32) after the threshold.

Action: state these restrictions in Lemma 2.1 and identify its error there; then the reader can see that the schedule supplies each assumption.

II. Genuine looseness of definition / proof identification — ranked
4. The bridge from Tropp’s theorem to the assumed Lean Prop is not itself proved

Exact locations: External_Matrix.lean:65–85; PDF p. 4, sentence “The kernel form used by the epoch bootstrap follows from Theorem 3.1 by the standard path-space construction …”; PDF pp. 9–10, “assessing its application here requires checking that it matches Theorem 3.1.”

This is a reasonable mathematical corollary: take the finite path probability space, use the natural filtration, let Y be the matrix martingale differences, and apply Tropp to the terminal partial sum; the on-support bound on the full predictable-square sum gives the variance cap (and earlier sums of positive semidefinite squares are bounded too). Yet the repository assumes the entire kernel-level proposition; it does not import Tropp or give a formal derivation from the corrected measure-theoretic theorem. #print axioms reporting standard foundational axioms is compatible with theorems having a hypothesis of this type. Its report does not establish that the hypothesis is inhabited or matches the publication.

Action: provide a short complete paper derivation of the finite-path form, or an independently compiled Lean bridge from a correct formal Matrix Freedman theorem. Until then, describe the result as conditional on the precise kernel-level proposition and say that its identification with Tropp has not been formalized. It is not accurate to say “not proved at all”: conditional on that proposition, the public repository contains a substantive proof chain, including the probabilistic near-boundary result.

5. Initial state is deterministic balanced, not a random balanced assignment; this is sufficient for the stated symmetric experiment

Exact locations: State.lean:141–149 (balancedInit uses vertex indices < N/2); Dynamics.lean:414–435 (probA/B/C always start there); EHS Model, journal PDF pp. 2–4.

The paper allows a possibly random initial state independent of the dynamics, and its balanced-complete-graph conjectures concern half/half opinions. The Lean result is for one fixed balanced labeling, with floor(N/2) vertices assigned opinion 1 for odd N. Since the transition kernel is invariant under vertex relabeling, every deterministic labeling of the same size has the same three terminal-event probabilities, and so does an independent mixture of them. This equivalence is straightforward but not an explicit bridge theorem in these exported declarations. For odd N, choosing ceil(N/2) opinion-1 vertices also has the same event probabilities by global 0↔1 symmetry; the theorem does not state that extra symmetry.

Action: add one relabeling/opinion-swap sentence to the note or a short Lean invariance theorem if claiming equivalence to all initial laws permitted by EHS. Do not enlarge the exported theorem’s scope silently. There is no hidden parity condition in the exported all-N statement.

6. NDD is stronger than the target pair; its quantifiers are correct, but the source’s auxiliary theorem labels are misleading

Exact locations: Conjectures.lean:40–57,143–146,288–295; EpochConjecturesFinal.lean:25–48,251–264; PDF p. 2, Definition 1.1 and Theorem 1.2.

NoDenseDisconnection(q) quantifies ∀ ε>0 and N→∞, for fixed q; the exported result quantifies each q∈(0,1) and proves this statement. The reduction at Conjectures.lean:288–295 assumes only q interior and NDD, then uses an already proved corrected lower bound from PartialResults.lean; it does not insert a further unproved hypothesis. The conjunct definitions retain 0≤q≤1 proof arguments, but for q∈(0,1) these are inhabited, so they do not weaken the claim. NDD also states something stronger than either original conjecture (it rules out all disconnected terminal configurations retaining a positive fraction of edges).

The comment at Conjectures.lean:15–33 says “both remain open” and “nothing here asserts them”: accurate if read as unconditional, but easily misread now that EpochConjecturesFinal.lean:258–264 exports a conditional proof. The stale comment at State.lean:30–37 says “Only this finite combinatorial layer is formalized; the stochastic dynamics and the paper's conjectures are not,” which is no longer true of the full repository.

Action: amend these source comments to say “not asserted unconditionally in this module; conditional theorem exported elsewhere,” and describe NDD as a new sufficient condition, not EHS terminology.

7. Time normalization and finite-N versus limit statements are handled correctly

Exact locations: State.lean:101–117 gives choose N 2 graph edges; EpochBootstrap.lean:27–30 defines density as edge count / choose N 2; OffendedVoterModel/Proof/Series.lean:32–58 defines the two series; OffendedVoterModel/Proof/Spectral.lean:48–74 proves midpoint survival at ⌊N²x⌋ tends to S(qx) for a q-lazy step walk, and at ⌊N²x/q⌋ to S(x). The corrected non-lazy EHS hitting-time formula is at N², not choose N 2; choose N 2 enters only as the edge-deletion budget. PartialResults.lean:120–160,220–248 proves an eventual/all-N corrected lower bound and its liminf form. Conjectures.lean:44–57 and EpochConjecturesFinal.lean:251–264 state limits as N→∞, not a finite-N exact equality.

The odd Dirichlet modes (2j+1)² are built into Series.lean:33–54 and identified with the proved midpoint spectral limit at Spectral.lean:25–63; the printed (j+1)² is kept separately as b at Series.lean:37–58. PartialResults.lean:233–248 proves the literal b(1/2) limit impossible (on the even-N subsequence); the approximate values quoted in the PDF are orientation, not Lean’s mechanism for the inequality. This accords with the user-reported author confirmation of the typo.

III. Presentation — ranked
8. Part C now exists in Lean, but the PDF still asks the authors to trust a file pointer

Exact locations: PDF p. 4, “The proof of Lemma 2.1 is supplied in the Lean development rather than reproduced here”; NearBoundary.lean:93–113; public OffendedVoterModel/Proof/NearBoundaryExit.lean:1335–1560,1565–1632.

The attached NearBoundary.lean proves only a deterministic cut/deletion bridge; the actual probability estimate is proved in the additional NearBoundaryExit.lean file. The PDF supplies a file pointer and a bound but not the entropy calculation or the deletion-graph comparison. That is not “unproved” in the supplied public package; it is “not reconstructible from the PDF alone.”

Action: link directly to the exact NearBoundaryExit.lean theorem at the pinned commit (not just NearBoundary.lean), and give a short ordinary-mathematics synopsis of its steps and required bounds. This is the first proof location an EHS author will want to inspect.

9. Replace a promised-but-unstated corollary and sharpen the final stopping narrative

Exact locations: PDF p. 4, “we state the kernel form as a corollary and use it without further comment”; PDF p. 8, “The third is the mass of paths that are near the boundary at time T”; External_Matrix.lean:70–85; OffendedVoterModel/Proof/EpochInduction.lean:688–707.

The kernel form is not stated as a PDF corollary: only its Lean type is available. The stopped chain freezes on first entry, so “near the boundary at T” means first entered there by T and remained frozen, not a fresh near-boundary event at time T. The repository does prove a uniform terminal bound for the stopped-chain decomposition; the prose could make the first-entry interpretation explicit.

Action: insert the finite-kernel proposition (or a compact equivalent) after Theorem 3.1, then say “paths whose first stopping event is near-boundary entry, represented at T by the frozen stopped chain.” This clarifies rather than repeats the earlier referee objection: the proof is now present in the public repository.

10. Status language needs one qualified sentence, not an adversarial correction

Exact locations: PDF p. 1, “Subject to Tropp’s matrix Freedman inequality … the note proves Conjecture 4.1 and Conjecture 4.2 with the intended odd-mode series S”; PDF pp. 9–10, formalization inventory. The opening credits EHS’s model and author-confirmed typo and explicitly asks for an assessment and advice on recording the correction; those changes work. The PDF’s quoted sentence is a claim of the author, not an independently certified conclusion from this audit.

Action: after the formalization inventory add: “The finite-kernel Freedman interface is the exact formal hypothesis; the passage from Tropp’s published result to that interface is explained mathematically but is not itself proved in Lean.” Avoid saying that the standard Lean axiom printout alone certifies the assumption-to-publication match.

Literature status as of December 11, 2026
Original journal paper: EHS, EJP 31 (2026), article 4, DOI 10.1214/25-EJP1465. The arXiv record still lists v2, December 21, 2025, with no newer revision. Searches for the DOI plus erratum/corrigendum, and for the odd-mode correction, found no published correction in the accessible sources. The reported author confirmation is user-supplied correspondence, not a published notice.
Forward-indexed work: OpenAlex citing query for W7118160273 returned the same two adjacent papers as on December 4: Athreya–den Hollander–Röllin’s dense-graph vertex/edge dynamics and Sooraj M–Podder–Roy’s growing preferential-attachment model. Neither indexed result is a verified proof/disproof of the target pair. Coverage can lag and omits repository-only material.
Dissertation: Eichhorn’s 2026 dissertation, Chapter 4, restates the conjectures; as recorded in the prior review, it does not supply the fixed-q proof. It predates this repository snapshot.
TUM thesis: Gantert’s official page still lists a June 2026 master’s thesis, On the offended voter model: Asymptotic limits for segregation and consensus probabilities, without author or full text. The separate July 13, 2026 Zühlke talk listing does not establish he authored that thesis. No theorem-level statement or PDF was verified; this remains a real knowledge gap.
This new public repository: OffendedVoterModelConjectures is itself a publicly available conditional proof claim as of this review, even if not yet an arXiv/EJP publication or indexed citation. It is no longer accurate to say “no proof claim exists.” I found no independent published resolution or disproof in the checked channels. Neither the arXiv abstract nor the accessible EJP listings reflected a corrigendum.

Boundary of this audit: source reading and theorem-type inspection, not a proof assistant run or a line-by-line verification of every imported Foundations lemma. Most importantly, the discrepancy in the unused external declarations is demonstrable and should be fixed, but it should not be confused with a refutation of the conditional exported theorem. To upgrade this to a verified unconditional resolution, reproduce the Lean build, examine complete theorem types/dependencies, and discharge the finite-kernel Freedman proposition from the correctly stated published theorem.
