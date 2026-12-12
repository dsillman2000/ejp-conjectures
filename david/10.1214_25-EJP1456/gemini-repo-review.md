# Gemini 4 Neon — review of the CycleMergingSharpnessQuestion repository

Chat: Gemini 4 Neon, new chat, 2026-12-12.

Prompt: a referee-style review of
https://github.com/dsillman2000/CycleMergingSharpnessQuestion (main `463b592`)
and of Question 2.4 of Moumeni, EJP 31 (2026), paper 6, with file links, the
formal statement in prose, and the two documented deviations.

**Important caveat, recorded before the review itself:** the model states that the
repository links could not be opened, so its assessment is based on the prompt's
summary rather than on the Lean sources or the PDF. Several of its "missing"
items are in fact present in the repository; those are identified in the Radio
summary, not edited into the text below.

Captured verbatim; KaTeX is flattened by the page renderer.

---

Gemini said

Access and verification disclosure. None of the linked resources are reachable from this environment: I could not open README.md, Conjectures.lean, LowerBound.lean, DoubleBarbell.lean, DoubleBarbellOccupation.lean, paper/main.pdf, or Moumeni (2026), DOI 10.1214/25-EJP1456. Consequently, I cannot audit the Lean code for sorrys, custom axioms, or definition mismatches, nor verify the exact printed wording of Question 2.4. Everything below is reasoned strictly from the summary you provided and first-principles Markov chain analysis.

1. Is the Formal Statement the Right Counterpart of Question 2.4?

On the two documented deviations:

Floor rescaling (
𝑐
𝑡
≥
1
c
t
	​

≥1 to 
𝑐
𝑡
≥
1
/
2
c
t
	​

≥1/2): benign and justified. On a 2-regular cycle 
𝑍
/
𝑁
𝑍
Z/NZ, 
𝑐
𝑡
(
𝑒
)
≥
1
c
t
	​

(e)≥1 forces 
𝜋
𝑡
(
𝑥
)
=
∑
𝑦
∼
𝑥
𝑐
𝑡
(
𝑥
,
𝑦
)
≥
2
π
t
	​

(x)=∑
y∼x
	​

c
t
	​

(x,y)≥2 for every vertex, which is mathematically incompatible with 
sup
⁡
𝑥
𝜋
𝑡
(
𝑥
)
≤
𝜙
(
𝑡
)
=
𝑡
𝛼
sup
x
	​

π
t
	​

(x)≤ϕ(t)=t
α
 at 
𝑡
=
1
t=1 (and for all 
𝑡
<
2
1
/
𝛼
t<2
1/α
). Scaling all conductances by a constant leaves the transition kernels 
𝑃
𝑡
(
𝑥
,
𝑦
)
=
𝑐
𝑡
(
𝑥
,
𝑦
)
/
𝜋
𝑡
(
𝑥
)
P
t
	​

(x,y)=c
t
	​

(x,y)/π
t
	​

(x) invariant, so lowering the floor to 
1
/
2
1/2 is equivalent to keeping 
𝑐
𝑡
≥
1
c
t
	​

≥1 with 
𝜙
(
𝑡
)
=
2
𝑡
𝛼
ϕ(t)=2t
α
. This does not make the problem easier.

Fixed threshold (
𝜂
=
1
/
4
η=1/4) vs. 
log
⁡
(
1
/
𝜂
)
log(1/η) dependence: genuine weakening. For time-homogeneous chains, submultiplicativity of 
𝑑
ˉ
(
𝑡
)
d
ˉ
(t) upgrades a 
1
/
4
1/4 mixing-time bound to 
log
⁡
(
1
/
𝜂
)
log(1/η) automatically. That fails for time-inhomogeneous chains in growing environments, because the chain slows down over time. A functional-inequality upper bound with instantaneous rate 
≍
𝑁
−
2
𝑡
−
𝛼
≍N
−2
t
−α
 typically yields 
𝑡
m
e
r
g
e
(
𝜂
)
≲
(
(
1
−
𝛼
)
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
t
merge
	​

(η)≲((1−α)N
2
log(1/η))
1/(1−α)
. Fixing 
𝜂
=
1
/
4
η=1/4 tests only the 
𝑁
N-exponent 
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
 at constant threshold, not the joint 
(
𝑁
,
𝜂
)
(N,η) scaling. If Question 2.4 asks about the full upper bound including 
𝜂
η, this is a material gap.

On undocumented points a referee must inspect in Conjectures.lean before accepting the formalization as faithful:

Laziness / aperiodicity (critical). On an even cycle 
𝑍
/
(
2
𝑘
)
𝑍
Z/(2k)Z, a non-lazy nearest-neighbour chain is periodic and keeps 
𝛿
0
δ
0
	​

 and 
𝛿
1
δ
1
	​

 at total variation distance 
1
1 forever, making any lower bound trivial for even 
𝑁
N. Conjectures.lean must enforce the same laziness or holding-probability condition as Moumeni (2026) (e.g., 
𝑃
𝑡
l
a
z
y
=
1
2
(
𝐼
+
𝑃
𝑡
)
P
t
lazy
	​

=
2
1
	​

(I+P
t
	​

), or explicit self-loop conductances).

Discrete vs. continuous time. The Abel-summation proof is discrete-time; if Moumeni's Question 2.4 is stated in continuous time, a discrete-time counterexample does not directly answer it without a comparison lemma.

Quantifier order (infinite-horizon chain). The conductance family must depend only on 
(
𝑁
,
𝛼
,
𝑡
)
(N,α,t) and not on the target time horizon 
𝑇
T. The described double-barbell weights 
1
2
max
⁡
(
1
,
𝑡
𝛼
)
2
1
	​

max(1,t
α
) and 
1
/
2
1/2 do satisfy this, provided Conjectures.lean quantifies 
∃
𝑐
,
∀
𝑡
≤
𝑏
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
∃c,∀t≤b(α)N
2/(1−α)
 (or equivalently at 
𝑇
=
⌊
𝑏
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
⌋
T=⌊b(α)N
2/(1−α)
⌋, since TV distance is non-increasing in 
𝑡
t by data processing).

Starting-time uniformity. If Moumeni's merging bound is uniform over starting times 
𝑠
≥
0
s≥0, starting at 
𝑠
=
0
s=0 is actually the hardest case for a lower bound (larger 
𝑠
s gives larger conductances and even slower merging), so specializing to 
𝑠
=
0
s=0 is not a weakening.

2. Adversarial Check of the Construction Argument

Let 
𝑤
𝑡
=
1
2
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

=
2
1
	​

max(1,t
α
) on two antipodal heavy arcs 
𝐴
1
,
𝐴
2
A
1
	​

,A
2
	​

 (lengths 
𝐿
1
,
𝐿
2
≍
𝑁
L
1
	​

,L
2
	​

≍N) and 
1
/
2
1/2 on two light bridges 
𝐵
1
,
𝐵
2
B
1
	​

,B
2
	​

 (lengths 
𝑀
1
,
𝑀
2
≍
𝑁
M
1
	​

,M
2
	​

≍N).

Core mechanism works. Define the piecewise-linear cut potential 
𝑓
∈
[
0
,
1
]
f∈[0,1] with 
𝑓
≡
0
f≡0 on 
𝐴
1
A
1
	​

, 
𝑓
≡
1
f≡1 on 
𝐴
2
A
2
	​

, and linear interpolation on 
𝐵
1
,
𝐵
2
B
1
	​

,B
2
	​

. Then 
(
𝑃
𝑡
𝑓
−
𝑓
)
(
𝑥
)
=
0
(P
t
	​

f−f)(x)=0 on 
𝐴
1
∘
∪
𝐴
2
∘
∪
𝐵
1
∘
∪
𝐵
2
∘
A
1
∘
	​

∪A
2
∘
	​

∪B
1
∘
	​

∪B
2
∘
	​

, 
(
𝑃
𝑡
𝑓
−
𝑓
)
(
𝑥
)
≤
0
(P
t
	​

f−f)(x)≤0 on 
∂
𝐴
2
∂A
2
	​

, and on 
∂
𝐴
1
∂A
1
	​

:

(
𝑃
𝑡
𝑓
−
𝑓
)
(
𝑥
)
≤
1
/
2
𝑤
𝑡
+
1
/
2
⋅
1
min
⁡
(
𝑀
1
,
𝑀
2
)
.
(P
t
	​

f−f)(x)≤
w
t
	​

+1/2
1/2
	​

⋅
min(M
1
	​

,M
2
	​

)
1
	​

.

Dropping the helpful negative drift on 
∂
𝐴
2
∂A
2
	​

 gives

𝐸
[
𝑓
(
𝑋
𝑇
)
]
−
𝐸
[
𝑓
(
𝑋
0
)
]
≤
1
2
min
⁡
(
𝑀
1
,
𝑀
2
)
∑
𝑡
=
1
𝑇
𝑃
(
𝑋
𝑡
−
1
∈
∂
𝐴
1
)
𝑤
𝑡
+
1
/
2
.
E[f(X
T
	​

)]−E[f(X
0
	​

)]≤
2min(M
1
	​

,M
2
	​

)
1
	​

t=1
∑
T
	​

w
t
	​

+1/2
P(X
t−1
	​

∈∂A
1
	​

)
	​

.

Now take the quadratic potential 
𝑔
(
𝑘
)
=
(
2
𝑘
−
𝐿
1
)
2
g(k)=(2k−L
1
	​

)
2
 on 
𝐴
1
=
{
0
,
…
,
𝐿
1
}
A
1
	​

={0,…,L
1
	​

} and 
𝑔
≡
𝐿
1
2
g≡L
1
2
	​

 outside 
𝐴
1
A
1
	​

. Because both edges at any interior vertex 
𝑘
∈
𝐴
1
∘
k∈A
1
∘
	​

 have the same conductance 
𝑤
𝑡
w
t
	​

, the 
𝑤
𝑡
w
t
	​

 cancels out and 
(
𝑃
𝑡
𝑔
−
𝑔
)
(
𝑘
)
=
4
(P
t
	​

g−g)(k)=4 (or 
2
2 if 
1
/
2
1/2-lazy), independent of 
𝑡
t. Outside 
𝐴
1
A
1
	​

, 
(
𝑃
𝑡
𝑔
−
𝑔
)
≡
0
(P
t
	​

g−g)≡0. At 
∂
𝐴
1
=
{
0
,
𝐿
1
}
∂A
1
	​

={0,L
1
	​

}, 
(
𝑃
𝑡
𝑔
−
𝑔
)
(
𝑥
)
=
−
𝑤
𝑡
𝑤
𝑡
+
1
/
2
⋅
4
(
𝐿
1
−
1
)
(P
t
	​

g−g)(x)=−
w
t
	​

+1/2
w
t
	​

	​

⋅4(L
1
	​

−1). Since 
𝑤
𝑡
≥
1
/
2
w
t
	​

≥1/2 implies 
𝑤
𝑡
𝑤
𝑡
+
1
/
2
≥
1
2
w
t
	​

+1/2
w
t
	​

	​

≥
2
1
	​

 uniformly in 
𝑡
t, telescoping 
𝑔
g up to any 
𝑆
≥
1
S≥1 gives

∑
𝑡
=
0
𝑆
−
1
𝑃
(
𝑋
𝑡
∈
∂
𝐴
1
)
≤
2
𝑆
+
𝑔
(
𝑋
0
)
/
2
𝐿
1
−
1
.
t=0
∑
S−1
	​

P(X
t
	​

∈∂A
1
	​

)≤
L
1
	​

−1
2S+g(X
0
	​

)/2
	​

.

Because 
𝑏
𝑡
=
(
𝑤
𝑡
+
1
/
2
)
−
1
b
t
	​

=(w
t
	​

+1/2)
−1
 is positive and non-increasing in 
𝑡
t, Abel summation against 
𝐴
𝑆
=
∑
𝑡
=
1
𝑆
𝑃
(
𝑋
𝑡
−
1
∈
∂
𝐴
1
)
A
S
	​

=∑
t=1
S
	​

P(X
t−1
	​

∈∂A
1
	​

) yields (when 
𝑔
(
𝑋
0
)
=
𝑂
(
1
)
g(X
0
	​

)=O(1)):

∑
𝑡
=
1
𝑇
𝑃
(
𝑋
𝑡
−
1
∈
∂
𝐴
1
)
𝑤
𝑡
+
1
/
2
≤
𝐶
𝐿
1
∑
𝑡
=
1
𝑇
1
𝑤
𝑡
+
1
/
2
≲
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
.
t=1
∑
T
	​

w
t
	​

+1/2
P(X
t−1
	​

∈∂A
1
	​

)
	​

≤
L
1
	​

C
	​

t=1
∑
T
	​

w
t
	​

+1/2
1
	​

≲
(1−α)N
T
1−α
	​

.

Multiplying by 
1
min
⁡
(
𝑀
1
,
𝑀
2
)
≍
1
𝑁
min(M
1
	​

,M
2
	​

)
1
	​

≍
N
1
	​

 gives 
𝐸
[
𝑓
(
𝑋
𝑇
)
]
≲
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
E[f(X
T
	​

)]≲
(1−α)N
2
T
1−α
	​

, and symmetrically for 
1
−
𝑓
1−f starting in 
𝐴
2
A
2
	​

. Since 
𝑑
T
V
(
𝐿
(
𝑋
𝑇
)
,
𝐿
(
𝑌
𝑇
)
)
≥
1
−
𝐸
[
𝑓
(
𝑋
𝑇
)
]
−
𝐸
[
1
−
𝑓
(
𝑌
𝑇
)
]
d
TV
	​

(L(X
T
	​

),L(Y
T
	​

))≥1−E[f(X
T
	​

)]−E[1−f(Y
T
	​

)], the two laws stay 
>
1
/
4
>1/4 apart up to 
𝑇
=
𝑏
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
T=b(α)N
2/(1−α)
 with 
𝑏
(
𝛼
)
≍
(
1
−
𝛼
)
1
/
(
1
−
𝛼
)
b(α)≍(1−α)
1/(1−α)
.

Adversarial weak points to verify in DoubleBarbell.lean and DoubleBarbellOccupation.lean:

Starting-point sensitivity (
𝑔
(
𝑋
0
)
g(X
0
	​

) term). If 
𝑋
0
X
0
	​

 is chosen near 
∂
𝐴
1
∂A
1
	​

 rather than near the midpoint of 
𝐴
1
A
1
	​

, then 
𝑔
(
𝑋
0
)
=
Θ
(
𝐿
1
2
)
g(X
0
	​

)=Θ(L
1
2
	​

). That adds a 
+
𝑂
(
𝐿
1
)
+O(L
1
	​

) constant to 
𝐴
𝑆
A
S
	​

 for all 
𝑆
S, which after Abel summation contributes 
𝑂
(
𝐿
1
𝑏
1
)
=
𝑂
(
𝐿
1
)
O(L
1
	​

b
1
	​

)=O(L
1
	​

), and after dividing by 
𝑀
≍
𝐿
1
M≍L
1
	​

 adds an 
𝑂
(
1
)
O(1) error that does not vanish with 
𝑁
N and can break the 
<
1
/
4
<1/4 bound. The proof requires starting at (or within 
𝑜
(
𝑁
)
o(N) of) the midpoints of 
𝐴
1
A
1
	​

 and 
𝐴
2
A
2
	​

.

Small-
𝑁
N regime (
2
≤
𝑁
≤
5
2≤N≤5). To satisfy exact equality 
sup
⁡
𝑥
𝜋
𝑡
(
𝑥
)
=
𝑡
𝛼
sup
x
	​

π
t
	​

(x)=t
α
 for 
𝑡
>
1
t>1, a heavy arc must contain at least one interior vertex (both incident edges heavy), hence at least 
2
2 edges. Two such arcs plus two light paths of 
≥
1
≥1 edge require 
𝑁
≥
6
N≥6. For 
2
≤
𝑁
≤
5
2≤N≤5, the double barbell cannot be formed as described; the theorem can still hold vacuously by choosing 
𝑏
(
𝛼
)
b(α) small enough that 
𝑏
(
𝛼
)
5
2
/
(
1
−
𝛼
)
<
1
b(α)5
2/(1−α)
<1 (so 
𝑇
=
0
T=0, where distinct Dirac masses have TV distance 
1
1) together with a fallback uniform conductance family—provided 
𝑍
/
2
𝑍
Z/2Z is modeled consistently (a single edge on 2 vertices has degree 1, so 
𝑐
𝑡
=
1
2
𝑡
𝛼
c
t
	​

=
2
1
	​

t
α
 would give 
𝜋
𝑡
=
1
2
𝑡
𝛼
≠
𝑡
𝛼
π
t
	​

=
2
1
	​

t
α

=t
α
, whereas a 2-edge multigraph has degree 2).

Asymmetry when 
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
≡0(mod4). When 
𝐿
1
L
1
	​

 is odd, the midpoint vertex has 
𝑔
(
𝑋
0
)
=
1
g(X
0
	​

)=1 (not 
0
0), which is harmless (
+
𝑂
(
1
/
𝐿
1
)
+O(1/L
1
	​

)) but must be handled explicitly. Also, if 
𝐿
1
≠
𝐿
2
L
1
	​


=L
2
	​

 or 
𝑀
1
≠
𝑀
2
M
1
	​


=M
2
	​

, the graph lacks an automorphism swapping 
𝐴
1
A
1
	​

 and 
𝐴
2
A
2
	​

, so the bound for 
𝑌
𝑡
Y
t
	​

 on 
1
−
𝑓
1−f must be proved without invoking exact symmetry.

Laziness via self-loops vs. mixture. If laziness is implemented as 
𝑃
𝑡
l
a
z
y
=
1
2
(
𝐼
+
𝑃
𝑡
)
P
t
lazy
	​

=
2
1
	​

(I+P
t
	​

), both the 
𝑓
f-drift and 
𝑔
g-drift scale by 
1
/
2
1/2 and the argument goes through unchanged (with a harmless factor of 
2
2 on 
𝑔
(
𝑋
0
)
g(X
0
	​

)). If laziness is implemented via self-loop conductances 
𝑐
𝑡
(
𝑥
,
𝑥
)
>
0
c
t
	​

(x,x)>0, then 
𝜋
𝑡
(
𝑥
)
π
t
	​

(x) includes 
𝑐
𝑡
(
𝑥
,
𝑥
)
c
t
	​

(x,x) and the heavy-edge formula 
1
2
max
⁡
(
1
,
𝑡
𝛼
)
2
1
	​

max(1,t
α
) would violate 
sup
⁡
𝑥
𝜋
𝑡
(
𝑥
)
=
𝑡
𝛼
sup
x
	​

π
t
	​

(x)=t
α
.

Degradation of 
𝑏
(
𝛼
)
b(α) as 
𝛼
↑
1
α↑1. The proof forces 
𝑏
(
𝛼
)
≲
(
1
−
𝛼
)
1
/
(
1
−
𝛼
)
→
0
b(α)≲(1−α)
1/(1−α)
→0 super-exponentially as 
𝛼
→
1
−
α→1
−
. This matches the 
(
1
−
𝛼
)
(1−α) factor from 
∫
1
𝑇
𝑡
−
𝛼
𝑑
𝑡
∫
1
T
	​

t
−α
dt, so it is only an issue if Question 2.4 implicitly asked for uniformity in 
𝛼
α.

3. What Is Missing Before This Could Be Called a Proof

A referee would require the following before accepting the technical note:

Explicit chain and normalization definitions: State whether time is discrete or continuous, whether 
𝑡
t starts at 
0
0 or 
1
1, whether 
𝜋
𝑡
(
𝑥
)
=
∑
𝑦
∼
𝑥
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
y∼x
	​

c
t
	​

(x,y) includes self-loops, and the exact laziness/aperiodicity convention—aligned side-by-side with Moumeni (2026).

Explicit small-
𝑁
N treatment (
2
≤
𝑁
<
𝑁
0
2≤N<N
0
	​

): Define the graph model for 
𝑁
=
2
N=2 (simple 
𝐾
2
K
2
	​

 vs. 2-edge multigraph), specify the fallback conductance family for 
𝑁
<
6
N<6, and verify that 
𝑏
(
𝛼
)
b(α) is chosen small enough to cover 
2
≤
𝑁
<
𝑁
0
2≤N<N
0
	​

 without breaking 
sup
⁡
𝑥
𝜋
𝑡
(
𝑥
)
=
𝑡
𝛼
sup
x
	​

π
t
	​

(x)=t
α
.

Explicit integer rounding for 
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
≡0(mod4): State the exact arc lengths 
𝐿
1
,
𝐿
2
,
𝑀
1
,
𝑀
2
L
1
	​

,L
2
	​

,M
1
	​

,M
2
	​

 and the exact starting vertices 
𝑥
1
∈
𝐴
1
,
𝑥
2
∈
𝐴
2
x
1
	​

∈A
1
	​

,x
2
	​

∈A
2
	​

, with the 
𝑔
(
𝑥
𝑖
)
≤
1
g(x
i
	​

)≤1 bound proved for both even and odd 
𝐿
𝑖
L
i
	​

.

A standalone occupation lemma: State clearly the uniform-in-
𝑆
S bound 
∑
𝑡
=
0
𝑆
−
1
𝑃
𝑥
𝑖
(
𝑋
𝑡
∈
∂
𝐴
𝑖
)
≤
𝐶
𝑆
/
𝑁
∑
t=0
S−1
	​

P
x
i
	​

	​

(X
t
	​

∈∂A
i
	​

)≤CS/N (valid for all 
𝑆
≥
1
S≥1 and 
𝑁
≥
𝑁
0
N≥N
0
	​

) and verify that the Abel summation step uses non-negativity of 
𝑏
𝑆
−
𝑏
𝑆
+
1
b
S
	​

−b
S+1
	​

 and 
𝐴
𝑆
≥
0
A
S
	​

≥0.

Scope disclaimer on 
𝜂
η: Explicitly note that 
𝜂
=
1
/
4
η=1/4 does not imply sharpness of the 
log
⁡
(
1
/
𝜂
)
log(1/η) factor in the time-inhomogeneous setting.

Lean audit (if claiming machine verification): Confirm zero sorrys, standard axioms only (propext, Classical.choice, Quot.sound), and that the formalized definitions of Cycle, NonDecreasingConductances, and TotalVariation have no vacuous edge cases.

4. Prior Art and Novelty

Why the exponent 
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
 is unsurprising: On the static cycle 
𝑍
/
𝑁
𝑍
Z/NZ, the spectral gap is 
Θ
(
𝑁
−
2
)
Θ(N
−2
). When conductances inside a metastable region grow like 
𝜙
(
𝑡
)
=
𝑡
𝛼
ϕ(t)=t
α
 while exit conductances remain 
Θ
(
1
)
Θ(1), the instantaneous mixing/escape rate slows by 
𝜙
(
𝑡
)
−
1
=
𝑡
−
𝛼
ϕ(t)
−1
=t
−α
. Integrating the effective rate 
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
dt≍
(1−α)N
2
T
1−α
	​

≍1 immediately predicts 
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
.

Why the geometry is familiar: Two heavy pockets joined by light bridges is the standard barbell / metastable two-well construction (classic in homogeneous mixing theory, e.g., Levin–Peres–Wilmer, and standard for lower bounds in time-inhomogeneous merging frameworks following Saloff-Coste and Zúñiga). The 
1
/
𝑁
2
1/N
2
 spatial factor is the standard product of two 
1
/
𝑁
1/N effects: 
1
/
𝑁
1/N boundary occupation in a heavy arc of length 
Θ
(
𝑁
)
Θ(N) and 
1
/
𝑁
1/N gambler's ruin crossing probability across a light bridge of length 
Θ
(
𝑁
)
Θ(N).

What is genuinely clean here: In a time-inhomogeneous chain, one cannot appeal to stationarity to bound the boundary occupation 
𝑃
(
𝑋
𝑡
∈
∂
𝐴
1
)
≈
1
/
𝑁
P(X
t
	​

∈∂A
1
	​

)≈1/N. Using a time-independent quadratic potential on the heavy arc—whose interior drift is invariant to 
𝑤
𝑡
w
t
	​

—to get a uniform Cesàro occupation bound 
∑
𝑡
<
𝑆
𝑃
(
𝑋
𝑡
∈
∂
𝐴
1
)
=
𝑂
(
𝑆
/
𝑁
)
∑
t<S
	​

P(X
t
	​

∈∂A
1
	​

)=O(S/N), and then transferring it to the weighted sum 
∑
𝑡
−
𝛼
𝑃
(
𝑋
𝑡
−
1
∈
∂
𝐴
1
)
∑t
−α
P(X
t−1
	​

∈∂A
1
	​

) via Abel summation, is an elegant, elementary workaround that avoids any Nash/heat-kernel machinery.

Verdict

(b) Plausible but underspecified. The core mathematical argument (double barbell + piecewise-linear cut potential + time-independent quadratic arc potential + Abel summation) is sound and genuinely produces the 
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
 scaling at 
𝜂
=
1
/
4
η=1/4. However, because the repository files and paper could not be inspected—and because critical details (laziness/aperiodicity on even cycles, exact 
𝜋
𝑡
π
t
	​

 normalization, small-
𝑁
N handling for 
2
≤
𝑁
≤
5
2≤N≤5, midpoint selection for 
𝑔
(
𝑋
0
)
=
𝑂
(
1
)
g(X
0
	​

)=O(1), and the dropped 
log
⁡
(
1
/
𝜂
)
log(1/η) dependence) are either unverified or underspecified in the summary—the claim cannot be certified as a complete proof from the provided material alone.