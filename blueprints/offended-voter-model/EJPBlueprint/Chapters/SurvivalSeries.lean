import Verso
import VersoManual
import VersoBlueprint
import EJP.P25_EJP1465.Series

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The survival series and the published typo" =>
%%%
tag := "ch-series"
%%%

What is the limiting survival function governing the midpoint lazy walk, and why does the published statement of Conjecture 4.2 fail? Equation (3.1) of the paper contains a typo whose effect propagates to Conjecture 4.2: it prints the exponent $`(j+1)^2` where the midpoint spectral analysis of {ref "ch-killed-walk"}[the killed lazy walk] produces $`(2j+1)^2`. To keep the mathematics unambiguous, we formalize the two series separately. {bpref "ovmodel_S"}[The corrected series $`S`] is the object of Theorem 3.1 and the open corrected conjecture, whereas {bpref "ovmodel_b"}[the printed series $`b`] is defined solely to prove that the literal printed conjecture is false.

:::group "series"
Survival series.
:::

:::definition "ovmodel_S" (parent := "series") (lean := "EJP.P25_EJP1465.S")
The intended survival function of Theorem 3.1 and the corrected Conjecture 4.2 is
$$`S(x) = \frac4\pi\sum_{j\ge0}\frac{(-1)^j}{2j+1}e^{-\frac{\pi^2}{2}(2j+1)^2x}.`
Only odd Dirichlet modes survive at the midpoint.
:::

:::definition "ovmodel_b" (parent := "series") (lean := "EJP.P25_EJP1465.b")
The series printed in equation (3.1) replaces the exponent $`(2j+1)^2` in $`S(x)` with $`(j+1)^2`.
:::

:::theorem "ovmodel_S_half_gt_b_half" (parent := "series") (lean := "EJP.P25_EJP1465.S_half_gt_b_half")
Here {uses "ovmodel_S"}[$`S`] is the correct random-walk survival function of the midpoint walk, and {uses "ovmodel_b"}[$`b`] is the series printed in equation (3.1); at $`x = 1/2` the former strictly exceeds the latter: $`b(1/2) < S(1/2)`.
:::

:::proof "ovmodel_S_half_gt_b_half"
Compare the two-term lower bound for $`S(1/2)` with the three-term upper bound for $`b(1/2)`; the common $`j=0` terms cancel, and the remaining inequality follows from $`\pi > 3`.
:::

The strict gap $`b(1/2) < S(1/2)` is used once, in {bpref "ovmodel_literal_conj_4_2_false"}[the refutation of the printed Conjecture 4.2]. Everywhere else, the relevant object is $`S`: its identification as the diffusive limit of the midpoint walk is established by {bpref "ovmodel_tendsto_survProb_midpoint_S"}[the midpoint survival limit] in {ref "ch-scaling-limit"}[the diffusive scaling limit].
