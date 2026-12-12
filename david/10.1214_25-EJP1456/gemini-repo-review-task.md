# Gemini 4 Neon — repository review (Task mode, with repository access)

Chat: Gemini 4 Neon, **Task** mode, 2026-12-12. Unlike the earlier Chat-mode review
(`gemini-repo-review.md`), this run opened the repository and read the sources.

Repository state seen by the model: `main` at `4e073bf` (four commits ahead of the
`463b592` that the prompt named: deterministic DP script `scripts/double_barbell_dp.py`,
Lean/DP links in `paper/main.tex`, AI-assistance note, CI workflow).

Its audit trace lists, among others: README, `Conjectures.lean`, `LowerBound.lean`,
`DoubleBarbell.lean`, `DoubleBarbellOccupation.lean`, `DoubleBarbellPotential.lean`,
`DoubleBarbellQuad.lean`, `DoubleBarbellSmallN.lean`, `DoubleBarbellAntipode*.lean`,
`Cycle.lean`, `TimeInhomogeneous.lean`, `TotalVariation.lean`, `AbelSummation.lean`,
`PowerSum.lean`, `paper/main.tex`, plus Moumeni's arXiv paper (Sections 1-2,
Examples 2.1-2.5, Question 2.4, Theorem 1.8).

Captured verbatim; KaTeX flattened by the page renderer.

---

Audited the repository and confirmed formal verification of claims.
Scouting your GitHub repository to review theCycleMergingSharpnessQuestion codebase
Downloaded repository files and file tree for inspection
Google Search
Retrieving Moumeni's paper from arXiv for your review
Read repository README.md
Read Conjectures.lean formal statement
Read LowerBound.lean theorem and proof
Read DoubleBarbell.lean construction
Read DoubleBarbellOccupation.lean occupation bound
Extracted PDF text and checked repository file tree and Moumeni Question 2.4
Downloading Cycle and DoubleBarbell files for your Lean project
Downloaded remaining Lean modules and paper source and checked for sorry or axioms
Read Moumeni arXiv Section 2 including Examples 2.1 through 2.5 and Question 2.4
Scanning Moumeni's paper around Example 2.1 to review your Lean files
Read Moumeni Example 2.1 and Example 2.10
Read paper/main.tex technical note
Read Cycle.lean definitions
Read DoubleBarbellPotential.lean
Read DoubleBarbellQuad.lean
Inspecting Moumeni's definitions for your Lean files
Read TimeInhomogeneous.lean law evolution definition
Read TotalVariation.lean distance definition
Read AbelSummation.lean lemma
Read PowerSum.lean lemma
Read DoubleBarbellSmallN.lean small N handling
Read Moumeni Section 1 definitions of d_TV, T_mer, and Theorem 1.8
Google Search
Auditing your remaining Lean files for CycleMergingSharpness
Read DoubleBarbellAntipodeOccupation.lean
Read DoubleBarbellAntipode.lean
Check references in Moumeni paper for prior art context
Checked recent commits and CI verification status on GitHub
Reviewing repository Lean files to confirm commit status
Auditing Moumeni's paper and Lean files for Question 2.4 sharpness
Evaluating Moumeni's tvDist definitions and scaling constants in your Lean files
Refining Moumeni's lower bound constants for $N$ in your Lean files
Verifying quantifier orders and bounds for Question 2.4 in your Lean files
Calculating bridge gap lengths and vertex conductances for your double barbell graph
Deriving quadratic arc potential bounds for your double barbell graph analysis
Proving TV distance lower bounds for your double barbell graph analysis
Auditing paper/main.tex for missing mathematical proofs and formalization details
Pinpointing Moumeni's log $N$ gap in Example 2.3 for your Lean files
Formulating your final verdict on Moumeni's formalization validity in your repository
Complete
Gemini said

All six repository links were retrieved and audited (note that main is currently at 4e073bf, four commits ahead of 463b592, adding the DP verification script, PDF code links, AI-assistance note, and a passing GitHub Actions CI run; all supporting Lean modules in CycleMergingSharpness/Lib/ and paper/main.tex were also read, alongside Moumeni's paper
).
 No sorry, axiom, or admit appears anywhere in the Lean codebase.   
arXiv
+ 1

1. Is the formal statement the right counterpart of Moumeni's Question 2.4?

Moumeni's Question 2.4 asks: "Can one build an example on 
𝑉
𝑁
V
N
	​

 with non-decreasing sets of conductances where 
𝜑
(
𝑡
)
=
𝑡
𝛼
φ(t)=t
α
 and prove that the bound 
𝑇
m
e
r
(
𝜂
)
=
𝐵
(
𝛼
)
𝑁
2
/
(
1
−
𝛼
)
(
1
+
log
⁡
(
1
/
𝜂
)
)
T
mer
	​

(η)=B(α)N
2/(1−α)
(1+log(1/η)) is sharp?"
   
arXiv

The Lean statement Question_2_4_sharp in Conjectures.lean faithfully matches Moumeni's definitions of the cycle 
𝑉
𝑁
=
𝑍
/
𝑁
𝑍
V
N
	​

=Z/NZ, nearest-neighbor edge support (no self-loops), reversible mass 
𝜋
𝑡
(
𝑥
)
=
∑
𝑦
𝑐
𝑡
(
𝑥
,
𝑦
)
π
t
	​

(x)=∑
y
	​

c
t
	​

(x,y), lazy kernel 
𝐾
𝑡
=
1
2
(
𝐼
+
𝑃
𝑡
)
K
t
	​

=
2
1
	​

(I+P
t
	​

), time-inhomogeneous law 
𝜇
𝑡
𝑥
=
𝛿
𝑥
𝐾
1
⋯
𝐾
𝑡
μ
t
x
	​

=δ
x
	​

K
1
	​

⋯K
t
	​

 (Cycle.lean, TimeInhomogeneous.lean), total variation distance 
1
2
∥
𝜇
−
𝜈
∥
1
2
1
	​

∥μ−ν∥
1
	​

 (TotalVariation.lean), and the quantifier order (
∀
𝛼
∈
(
0
,
1
)
,
∃
𝑏
(
𝛼
)
>
0
,
∀
𝑁
≥
2
∀α∈(0,1),∃b(α)>0,∀N≥2).

Of the two documented deviations from the printed display, one is a genuine repair and the other is a substantive weakening:

Edge floor 
𝑐
𝑡
≥
1
/
2
c
t
	​

≥1/2 vs. 
𝑐
𝑡
≥
1
c
t
	​

≥1 (legitimate repair). In Moumeni's Examples 2.1 and 2.3, every vertex of 
𝑍
/
𝑁
𝑍
Z/NZ (
𝑁
≥
3
N≥3) has degree 2, so 
𝑐
𝑡
≥
𝑐
0
=
1
c
t
	​

≥c
0
	​

=1 forces 
𝜋
1
(
𝑥
)
≥
2
>
1
𝛼
=
1
π
1
	​

(x)≥2>1
α
=1, making the printed conditions literally inconsistent 
at 
𝑡
=
1
t=1. Rescaling 
𝑐
𝑡
≥
1
/
2
c
t
	​

≥1/2 with 
𝜑
(
𝑡
)
=
𝑡
𝛼
φ(t)=t
α
 is equivalent to 
𝑐
𝑡
≥
1
c
t
	​

≥1 with 
𝜑
(
𝑡
)
=
2
𝑡
𝛼
φ(t)=2t
α
 and leaves 
𝑃
𝑡
P
t
	​

, 
𝐾
𝑡
K
t
	​

, and 
𝑇
m
e
r
T
mer
	​

 invariant (as Moumeni notes in R
emark 1.12). This does not make the problem easier.   
arXiv

Fixing 
𝜂
=
1
/
4
η=1/4 vs. the 
(
1
+
log
⁡
(
1
/
𝜂
)
)
(1+log(1/η)) factor (substantive weakening). Fixing 
𝜂
=
1
/
4
η=1/4 makes the proof strictly easier than proving the 
𝜂
→
0
η→0 dependence. At 
𝜂
=
1
/
4
η=1/4, a first-moment bound 
𝐸
0
[
Φ
(
𝑋
𝑇
)
]
≤
𝛿
<
1
/
4
E
0
	​

[Φ(X
T
	​

)]≤δ<1/4 suffices immediately via total variation. Establishing a lower bound that grows with 
log
⁡
(
1
/
𝜂
)
log(1/η) as 
𝜂
→
0
η→0 cannot be done by a first-moment drift bound; it requires controlling the tail / survival probability of remaining in the starting arc across many excursion timescales.

Subtle mismatch in Question 2.4's own 
𝜂
η-dependence. On the double-barbell, the instantaneous escape rate from a heavy arc at time 
𝑡
t is 
≍
(
𝑁
2
𝑡
𝛼
)
−
1
≍(N
2
t
α
)
−1
, so the integrated hazard up to time 
𝑇
T is 
∫
1
𝑇
(
𝑁
2
𝑡
𝛼
)
−
1
𝑑
𝑡
≍
𝑇
1
−
𝛼
/
(
(
1
−
𝛼
)
𝑁
2
)
∫
1
T
	​

(N
2
t
α
)
−1
dt≍T
1−α
/((1−α)N
2
). Heuristically, 
𝑑
T
V
d
TV
	​

 should decay like 
exp
⁡
(
−
𝑐
𝑇
1
−
𝛼
/
𝑁
2
)
exp(−cT
1−α
/N
2
), giving

𝑇
m
e
r
(
𝜂
)
≍
(
𝑁
2
log
⁡
(
1
/
𝜂
)
)
1
/
(
1
−
𝛼
)
,
T
mer
	​

(η)≍(N
2
log(1/η))
1/(1−α)
,

which places 
log
⁡
(
1
/
𝜂
)
log(1/η) inside the 
1
/
(
1
−
𝛼
)
1/(1−α) power (matching Moumeni's Theorem 1.8 / E
xample 2.3), rather than outside as printed in Question 2.4. The repository flags this discrepancy in Conjectures.lean and paper/main.tex but does not resolve it.   
arXiv

Note on small 
𝑁
N and 
𝑏
(
𝛼
)
b(α). For 
𝑁
<
𝑁
0
(
𝛼
)
=
max
⁡
(
192
,
⌈
(
192
/
(
1
−
𝛼
)
)
1
/
𝛼
⌉
+
1
)
N<N
0
	​

(α)=max(192,⌈(192/(1−α))
1/α
⌉+1), LowerBound.lean forces 
𝑏
(
𝛼
)
≤
𝑁
0
(
𝛼
)
−
2
/
(
1
−
𝛼
)
b(α)≤N
0
	​

(α)
−2/(1−α)
 so that 
𝑏
𝑁
2
/
(
1
−
𝛼
)
≤
1
bN
2/(1−α)
≤1, leaving only 
𝑡
=
0
t=0 in the window 
𝑡
<
𝑏
𝑁
2
/
(
1
−
𝛼
)
t<bN
2/(1−α)
 (DoubleBarbellSmallN.lean). Because 
𝑇
m
e
r
(
1
/
4
)
≥
1
T
mer
	​

(1/4)≥1 automatically for any 
𝑁
≥
2
N≥2, absorbing finitely many small 
𝑁
N into 
𝑏
(
𝛼
)
b(α) is mathematically legitimate for asymptotic sharpness, though it makes 
𝑏
(
𝛼
)
b(α) decay super-exponentially as 
𝛼
→
0
+
α→0
+
.

2. Is the construction argument correct?

Yes. Checking every step independently against the Lean modules (DoubleBarbell.lean, DoubleBarbellPotential.lean, DoubleBarbellQuad.lean, DoubleBarbellOccupation.lean, DoubleBarbellAntipode.lean, DoubleBarbellAntipodeOccupation.lean, AbelSummation.lean, PowerSum.lean, LowerBound.lean), the argument is mathematically sound and complete for the scoped statement:

Geometry and growth (
𝑁
≥
24
N≥24). With 
𝑚
=
⌊
𝑁
/
4
⌋
m=⌊N/4⌋, 
𝐿
=
⌊
𝑚
/
2
⌋
L=⌊m/2⌋, 
𝐴
=
{
0
,
…
,
𝑚
−
1
}
A={0,…,m−1}, and 
𝐴
′
=
{
⌊
𝑁
/
2
⌋
,
…
,
3
𝑚
−
1
}
A
′
={⌊N/2⌋,…,3m−1}, both light bridges have length at least 
𝑚
+
1
≥
2
𝐿
+
1
m+1≥2L+1, so the 
𝐿
L-step linear ramps of 
Φ
Φ (barbellPot) and 
Φ
2
Φ
2
	​

 (barbellPot2) are disjoint and 
Φ
2
≤
Φ
Φ
2
	​

≤Φ everywhere. Setting 
𝑤
𝑡
=
max
⁡
(
1
,
𝑡
𝛼
)
w
t
	​

=max(1,t
α
) gives edge weight 
1
2
𝑤
𝑡
2
1
	​

w
t
	​

 inside 
𝐴
,
𝐴
′
A,A
′
 and 
1
2
2
1
	​

 elsewhere; for 
𝑡
≥
1
t≥1, interior arc vertices (e.g., 
𝑥
=
1
x=1) have mass 
𝑡
𝛼
t
α
, boundary arc vertices have mass 
1
2
(
𝑡
𝛼
+
1
)
≤
𝑡
𝛼
2
1
	​

(t
α
+1)≤t
α
, and bridge vertices have mass 
1
≤
𝑡
𝛼
1≤t
α
.

Cut-potential drift. Because 
Φ
Φ is 
0
0 on 
𝐴
A, harmonic on the interior of both light ramps (where 
𝐾
𝑡
(
𝑢
,
𝑢
±
1
)
=
1
/
4
K
t
	​

(u,u±1)=1/4), and 
≤
1
≤1 where 
Φ
=
1
Φ=1, its one-step drift 
(
𝐾
𝑡
+
1
Φ
−
Φ
)
(
𝑢
)
(K
t+1
	​

Φ−Φ)(u) is 
≤
0
≤0 off 
{
0
,
𝑚
−
1
}
{0,m−1} and equals 
1
2
𝐿
(
𝑤
𝑡
+
1
+
1
)
2L(w
t+1
	​

+1)
1
	​

 at 
𝑢
∈
{
0
,
𝑚
−
1
}
u∈{0,m−1}. Summing over 
𝑡
=
0
,
…
,
𝑇
−
1
t=0,…,T−1 gives

𝐸
0
[
Φ
(
𝑋
𝑇
)
]
≤
1
2
𝐿
∑
𝑡
=
0
𝑇
−
1
𝜇
𝑡
0
(
0
)
+
𝜇
𝑡
0
(
𝑚
−
1
)
𝑤
𝑡
+
1
+
1
.
E
0
	​

[Φ(X
T
	​

)]≤
2L
1
	​

t=0
∑
T−1
	​

w
t+1
	​

+1
μ
t
0
	​

(0)+μ
t
0
	​

(m−1)
	​

.

The indexing (
𝐾
𝑡
+
1
K
t+1
	​

 at step 
𝑡
→
𝑡
+
1
t→t+1, paired with 
𝜇
𝑡
0
μ
t
0
	​

) is consistent throughout.

Quadratic arc potential and uniformity. On 
𝐴
A, 
𝑔
(
𝑘
)
=
𝑘
(
𝑚
′
−
𝑘
)
/
(
𝑚
′
)
2
∈
[
0
,
1
/
4
]
g(k)=k(m
′
−k)/(m
′
)
2
∈[0,1/4] (with 
𝑚
′
=
𝑚
−
1
m
′
=m−1) and 
𝑔
=
0
g=0 off 
𝐴
A. On the interior of 
𝐴
A, 
𝐾
𝑡
(
𝑘
,
𝑘
±
1
)
=
1
/
4
K
t
	​

(k,k±1)=1/4 gives exact drift 
−
1
2
(
𝑚
′
)
2
−
2(m
′
)
2
1
	​

. At 
𝑘
∈
{
0
,
𝑚
′
}
k∈{0,m
′
}, the inward step probability is 
𝑤
𝑡
2
(
𝑤
𝑡
+
1
)
≥
1
4
2(w
t
	​

+1)
w
t
	​

	​

≥
4
1
	​

 (uniformly in 
𝑡
t since 
𝑤
𝑡
≥
1
w
t
	​

≥1), giving drift 
≥
𝑚
′
−
1
4
(
𝑚
′
)
2
≥
1
4
𝑚
′
−
1
2
(
𝑚
′
)
2
≥
4(m
′
)
2
m
′
−1
	​

≥
4m
′
1
	​

−
2(m
′
)
2
1
	​

. Off 
𝐴
A, drift is 
≥
0
≥0. Taking expectations under 
𝜇
𝑡
𝑥
μ
t
x
	​

 yields

𝜇
𝑡
𝑥
(
0
)
+
𝜇
𝑡
𝑥
(
𝑚
′
)
≤
4
𝑚
′
(
𝑢
𝑡
+
1
−
𝑢
𝑡
)
+
2
𝑚
′
,
𝑢
𝑡
=
𝐸
𝑥
[
𝑔
(
𝑋
𝑡
)
]
∈
[
0
,
1
/
4
]
,
μ
t
x
	​

(0)+μ
t
x
	​

(m
′
)≤4m
′
(u
t+1
	​

−u
t
	​

)+
m
′
2
	​

,u
t
	​

=E
x
	​

[g(X
t
	​

)]∈[0,1/4],

which is uniform in both 
𝑡
t and the starting point 
𝑥
x.

Time split and Abel summation. Splitting the occupation sum at 
𝑡
0
=
𝑚
t
0
	​

=m avoids the 
𝑂
(
1
)
O(1) boundary term that would occur if Abel summation started at 
𝑡
=
0
t=0:

On 
[
0
,
𝑚
)
[0,m), using 
𝜇
𝑡
𝑥
(
0
)
+
𝜇
𝑡
𝑥
(
𝑚
′
)
≤
1
μ
t
x
	​

(0)+μ
t
x
	​

(m
′
)≤1 gives 
≤
1
+
𝑚
1
−
𝛼
/
(
1
−
𝛼
)
≤1+m
1−α
/(1−α), which after dividing by 
2
𝐿
≍
𝑁
2L≍N is 
𝑂
(
𝑁
−
𝛼
/
(
1
−
𝛼
)
)
O(N
−α
/(1−α)).

On 
[
𝑚
,
𝑇
)
[m,T), applying sum_mul_sub_le to the nonnegative non-increasing weights 
𝑤
~
𝑘
=
(
𝑤
𝑚
+
𝑘
+
1
+
1
)
−
1
w
~
k
	​

=(w
m+k+1
	​

+1)
−1
 and 
𝑢
𝑚
+
𝑘
∈
[
0
,
1
/
4
]
u
m+k
	​

∈[0,1/4] gives 
4
𝑚
′
⋅
1
4
𝑤
~
0
≤
𝑚
1
−
𝛼
4m
′
⋅
4
1
	​

w
~
0
	​

≤m
1−α
 (again 
𝑂
(
𝑁
−
𝛼
)
O(N
−α
) after dividing by 
2
𝐿
2L), plus 
2
𝑚
′
(
1
+
𝑇
1
−
𝛼
/
(
1
−
𝛼
)
)
m
′
2
	​

(1+T
1−α
/(1−α)), which after dividing by 
2
𝐿
2L is 
𝑂
(
𝑇
1
−
𝛼
(
1
−
𝛼
)
𝑁
2
)
O(
(1−α)N
2
T
1−α
	​

).

Antipodal arc and TV bridge. DoubleBarbellAntipode.lean and DoubleBarbellAntipodeOccupation.lean handle the slight asymmetry when 
𝑁
≢
0
(
m
o
d
4
)
N

≡0(mod4) (
𝑚
2
=
3
⌊
𝑁
/
4
⌋
−
⌊
𝑁
/
2
⌋
m
2
	​

=3⌊N/4⌋−⌊N/2⌋ vs. 
𝑚
=
⌊
𝑁
/
4
⌋
m=⌊N/4⌋) cleanly without hand-waving symmetry. Note that abs_sum_mul_sub_le_two_tvDist uses the factor-of-2 looser bound 
∣
𝐸
𝜇
[
𝑓
]
−
𝐸
𝜈
[
𝑓
]
∣
≤
2
𝑑
T
V
(
𝜇
,
𝜈
)
∣E
μ
	​

[f]−E
ν
	​

[f]∣≤2d
TV
	​

(μ,ν) (for 
[
0
,
1
]
[0,1]-valued 
𝑓
f, 
𝑑
T
V
d
TV
	​

 without the 2 holds), which is valid and merely costs a constant factor in 
𝛿
δ.

3. What is missing before paper/main.pdf could be called a proof

As currently written, paper/main.pdf is a 2-page cover note / query to Moumeni, not a self-contained mathematical proof. Section 3 summarizes the entire construction in one 7-line paragraph and outsources the proof to Lean links. A referee would require the note itself to include:

Explicit definitions of the geometry and potentials: the exact definitions of 
𝐴
A, 
𝐴
′
A
′
 (noting 
𝑚
2
m
2
	​

 vs. 
𝑚
m for 
𝑁
≢
0
(
m
o
d
4
)
N

≡0(mod4)), 
𝐿
=
⌊
𝑚
/
2
⌋
L=⌊m/2⌋, the cut potentials 
Φ
Φ and 
Φ
2
Φ
2
	​

 (and why 
𝑁
≥
24
N≥24 guarantees disjoint ramps so 
Φ
2
≤
Φ
Φ
2
	​

≤Φ), and the quadratic potentials 
𝑔
,
𝑔
2
g,g
2
	​

.

Statements and proofs of the core lemmas:

The one-step drift bounds for 
Φ
Φ, 
1
−
Φ
2
1−Φ
2
	​

, 
𝑔
g, and 
𝑔
2
g
2
	​

.

The monotone-weight Abel summation lemma (sum_mul_sub_le) and the elementary power-sum bound 
∑
𝑡
=
0
𝑇
−
1
(
𝑡
𝛼
+
1
)
−
1
≤
1
+
𝑇
1
−
𝛼
/
(
1
−
𝛼
)
∑
t=0
T−1
	​

(t
α
+1)
−1
≤1+T
1−α
/(1−α).

Crucially, the time-splitting trick at 
𝑡
0
=
𝑚
t
0
	​

=m—without stating it, a reader attempting to reconstruct the Abel summation from 
𝑡
=
0
t=0 hits an 
𝑂
(
1
)
O(1) boundary term and cannot close the bound.

Explicit handling of 
𝑁
<
𝑁
0
(
𝛼
)
N<N
0
	​

(α): how small 
𝑁
N (including 
𝑁
=
2
N=2, where 
𝑥
+
1
=
𝑥
−
1
x+1=x−1) is covered by singleEdge/singleVertexHeavy and absorbed into 
𝑏
(
𝛼
)
≤
𝑁
0
(
𝛼
)
−
2
/
(
1
−
𝛼
)
b(α)≤N
0
	​

(α)
−2/(1−α)
.

Discussion of the remaining gaps to Moumeni's paper: explicitly noting both (i) the unaddressed 
𝜂
→
0
η→0 dependence (and why the double-barbell heuristic points to 
[
𝑁
2
log
⁡
(
1
/
𝜂
)
]
1
/
(
1
−
𝛼
)
[N
2
log(1/η)]
1/(1−α)
 rather than 
𝑁
2
/
(
1
−
𝛼
)
(
1
+
log
⁡
(
1
/
𝜂
)
)
N
2/(1−α)
(1+log(1/η))), and (ii) the 
(
log
⁡
𝑁
)
1
/
(
1
−
𝛼
)
(logN)
1/(1−α)
 gap between the proved Poincaré upper bound in Example 2.3 and the 
𝑁
2
/
(
1
−
𝛼
)
N
2/(1−α)
 lower bound.

Minor repo hygiene: Conjectures.lean line 49 still cites the stale path EJP/P25_EJP1456/LowerBound.lean instead of CycleMergingSharpness/P25_EJP1456/LowerBound.lean.

4. Prior art

Neither the double-barbell geometry nor the 
𝑁
2
/
(
1
−
𝛼
)
N
2/(1−α)
 exponent is surprising to a Markov-chain specialist:

Static bottleneck / electrical-network scaling. On the cycle 
𝑍
/
𝑁
𝑍
Z/NZ with static conductances 
1
≤
𝑐
≤
𝑀
/
2
1≤c≤M/2 (Moumeni's Remark 2.2), two heavy arcs of conductance 
Θ
(
𝑀
)
Θ(M) separated by light paths of length 
Θ
(
𝑁
)
Θ(N) and conductance 
1
1 are the standard weighted-barbell bottleneck (cf. Levin–Peres; Lyons–Peres; Saloff-Coste's Saint-Flour lectures). Each heavy arc has volume 
Θ
(
𝑀
𝑁
)
Θ(MN) and effective resistance 
Θ
(
𝑁
)
Θ(N) to the other arc, giving commute/mixing time 
Θ
(
𝑀
𝑁
2
)
Θ(MN
2
).   
arXiv

Integrating the static rate in time-inhomogeneous environments. Replacing 
𝑀
M by 
𝜑
(
𝑡
)
=
𝑡
𝛼
φ(t)=t
α
 gives instantaneous escape rate 
Θ
(
𝑁
−
2
𝑡
−
𝛼
)
Θ(N
−2
t
−α
); integrating 
∫
1
𝑇
𝑁
−
2
𝑡
−
𝛼
𝑑
𝑡
≍
1
∫
1
T
	​

N
−2
t
−α
dt≍1 immediately predicts 
𝑇
≍
𝑁
2
/
(
1
−
𝛼
)
T≍N
2/(1−α)
 for 
𝛼
∈
(
0
,
1
)
α∈(0,1), and non-merging for 
𝛼
>
1
α>1 (which is already the mechanism behind Moumeni's own 2-vertex Example 2.5 with 
𝑐
𝑡
(
0
,
0
)
=
𝑐
𝑡
(
1
,
1
)
=
𝑡
1
+
𝜀
c
t
	​

(0,0)=c
t
	​

(1,1)=t
1+ε
).   
arXiv

Related time-inhomogeneous literature. Quantitative merging via functional inequalities originates in Saloff-Coste & Zúñiga (2
007, 2009, 2010, 2011), and random walks in non-decreasing conductance environments have been studied by Amir–Benjamini–Gurel-Gurevich–Kozma (2015), Dembo–Huang–Morris–Peres (2017), Dembo–Huang–Zheng (2019), and Huang (2019).   
arXiv

What is genuinely nice here: turning the heuristic 
∫
1
𝑇
𝑁
−
2
𝑡
−
𝛼
𝑑
𝑡
∫
1
T
	​

N
−2
t
−α
dt into a rigorous, non-asymptotic lower bound without time-homogeneous commute-time identities or heat-kernel estimates on the heavy arc—purely via a quadratic Lyapunov potential plus Abel summation—is clean, elementary, and well suited to formal verification.

Verdict

(a) Plausible and correctly scoped — specifically, the Lean 4 formalization is machine-checked and mathematically correct for the explicitly scoped claim (fixed 
𝜂
=
1
/
4
η=1/4 and rescaled floor 
𝑐
𝑡
≥
1
/
2
c
t
	​

≥1/2), with both deviations transparently documented. (If paper/main.pdf alone were judged as a standalone human-readable proof rather than a cover note to the Lean repository, it would be (b) plausible but underspecified until the lemmas and calculations above are written out in prose.)

Complete