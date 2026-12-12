# Gemini 4 Neon — faithfulness audit of `Question_2_4_sharp`

Prompt: whether the Lean statement is faithful to Moumeni, EJP 31 (2026), paper 6,
DOI 10.1214/25-EJP1456 (Question 2.4, p. 12; Definitions 1.11 and 1.14; pp. 2-5).

Model: Gemini 4 Neon, existing chat `cfd46d21b1fdbf96`, 2026-12-12.

Captured verbatim; KaTeX in the page flattens some mathematics into separate lines,
so a few expressions read vertically.

---

Gemini said
#	Item	Verdict	Invalidates claim?
1	Index shift (K_t vs K_{t+1} at 
t→t+1)	Wrong (off-by-one)	Yes, literally — Lean runs 
K
0
	​

⋯K
t−1
	​

 instead of 
K
1
	​

⋯K
t
	​

; shifting c to match turns 
ϕ(t) into 
(t−1)
α
. Mathematically harmless and a 1-line fix in lawAt, so fix it before claiming faithfulness.
2	
T
mer
	​

(η)≥B vs 
∃x,y,∀t<B,d
TV
	​

>η	Faithful	No — exact logical equivalence on finite 
Z/NZ and 
t∈N. Strict t < B and strict d_TV > eta match the non-strict 
T
mer
	​

(η)≥B for both integer and non-integer 
B.
3	Floor (
c
t
	​

≥1/2 vs 
c
t
	​

≥1)	Weaker (forced repair)	Forces a repaired statement — on 
Z/NZ (
N≥3), degree 
2 makes 
c
t
	​

≥1 force 
ϕ(1)≥2>1
α
, so the paper's literal hypotheses are inconsistent. Rescaling 
c
t
	​

↦2c
t
	​

 preserves 
K
t
	​

 and 
T
mer
	​

 and restores 
c
t
	​

≥1, but changes 
ϕ(t) to 
2t
α
.
4	Growth (
sup
x
	​

π
t
	​

(x)=t
α
 vs 
≤t
α
 and attained)	Faithful	No — exact equivalence on a finite state space.
5	
η=1/4 vs 
(1+log(1/η)) factor	Weaker	Yes for the 
η-dependence — proves sharpness of the 
N
2/(1−α)
 scaling at 
η=1/4 (the main open part), not the 
log(1/η) factor as 
η→0.
6	
b(α) uniform in 
N vs 
B(α)	Faithful (slightly stronger on 
N≥2)	No (beyond #5) — 
N-uniformity matches 
B(α), and holding for all 
N≥2 is at least as strong as large-
N asymptotics; fixing 
η=1/4 just absorbs 
1+log4 into 
b.

Bluntly: your theorem answers only a repaired, fixed-
𝜂
η version of Question 2.4, not the literal statement as printed. One gap is an avoidable formalization bug (#1: fix lawAt to step with c (t + 1) so you are running the paper's chain, not a 1-step-delayed one). A second gap is an unavoidable repair of the paper itself (#3: 
𝑐
𝑡
≥
1
c
t
	​

≥1 and 
𝜙
(
𝑡
)
=
𝑡
𝛼
ϕ(t)=t
α
 for 
𝑡
≥
1
t≥1 cannot coexist on a cycle for 
𝑁
≥
3
N≥3, so any valid answer must either lower the floor to 
1
/
2
1/2 or rescale 
𝜙
(
𝑡
)
ϕ(t) to 
2
𝑡
𝛼
2t
α
, and you should state that explicitly). The third is a genuine scope restriction (#5: fixing 
𝜂
=
1
/
4
η=1/4 proves sharpness of the 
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
 exponent—the hard part—but leaves the 
log
⁡
(
1
/
𝜂
)
log(1/η) dependence as 
𝜂
→
0
η→0 open). Once #1 is fixed, the honest claim is that you have proved sharpness of the 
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
 merging-time scaling in Question 2.4 at 
𝜂
=
1
/
4
η=1/4, under the necessary factor-of-2 normalization repair.

---

## Addendum: re-audit after the index fix (`main` at `0c1d7fd`)

`lawAt` now steps with `K_{t+1}` (`EJP/Lib/FinGraph/Cycle.lean`), and the drift and
occupation lemmas were reindexed in `ec25a65`. The same chat was asked to confirm.

Gemini said

Item #1 is closed (now Faithful). With K t = lazyKernel c (t + 1), step t -> t + 1 applies K_{t+1}, lawAt c 0 is 
𝛿
𝑥
δ
x
	​

, and lawAt c t is the exact product 
𝐾
1
⋯
𝐾
𝑡
K
1
	​

⋯K
t
	​

. The unused c 0 is still constrained by Nondecreasing and EdgeLowerBound, which is harmless and consistent with the paper's c_t >= c_0 setup.

No other verdict changes. Items #2, #4, and #6 remain Faithful (with #4 now properly aligned because the growth condition on 
𝑡
≥
1
t≥1 governs the exact conductances 
𝑐
1
,
…
,
𝑐
𝑇
c
1
	​

,…,c
T
	​

 consumed by lawAt). The only remaining caveats are the two substantive ones from before: #3 (the forced factor-of-2 floor/normalization repair on the cycle) and #5 (fixed 
𝜂
=
1
/
4
η=1/4 rather than the 
log
⁡
(
1
/
𝜂
)
log(1/η) factor).

No change to the meaning of b. It remains an explicit, 
𝑁
N-independent constant 
𝑏
(
𝛼
)
>
0
b(α)>0 lower-bounding the exact transition count 
𝑇
m
e
r
(
1
/
4
)
T
mer
	​

(1/4) of Moumeni's chain—now without the 1-step lag in the conductance schedule. The claim "sharpness of the 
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
 merging-time scaling in Question 2.4 at 
𝜂
=
1
/
4
η=1/4 (under the factor-of-2 normalization repair)" is now cleanly supported.