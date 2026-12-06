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

Equation (3.1) of the paper contains a typo whose effect propagates to Conjecture 4.2: it uses the exponent $`(j+1)^2` where the midpoint analysis of {ref "ch-killed-walk"}[the killed lazy walk] produces $`(2j+1)^2`. We keep the two series apart. {bpref "ovmodel_S"}[The corrected series] is the object of the open conjecture, whereas {bpref "ovmodel_b"}[the printed series] appears here only to demonstrate that the literal conjecture is false.

:::group "series"
Survival series.
:::

:::definition "ovmodel_S" (parent := "series") (lean := "EJP.P25_EJP1465.S")
The intended survival function of Conjecture 4.2 is
$$`S(x) = \frac4\pi\sum_{j\ge0}\frac{(-1)^j}{2j+1}e^{-\frac{\pi^2}{2}(2j+1)^2x}.`$$
Only odd Dirichlet modes survive at the midpoint.
:::

:::definition "ovmodel_b" (parent := "series") (lean := "EJP.P25_EJP1465.b")
The series printed in equation (3.1) replaces $`(2j+1)^2` with $`(j+1)^2`.
:::

:::theorem "ovmodel_S_half_gt_b_half" (parent := "series") (lean := "EJP.P25_EJP1465.S_half_gt_b_half")
{uses "ovmodel_S"}[] {uses "ovmodel_b"}[] At $`x = 1/2` the corrected series strictly exceeds the printed one: $`b(1/2) < S(1/2)`.
:::

:::proof "ovmodel_S_half_gt_b_half"
Compare the two-term lower bound for $`S` with the three-term upper bound for $`b`; the common
$`j=0` terms cancel, and the remaining gap follows from $`\pi > 3`.
:::

This strict gap is used once, in {bpref "ovmodel_literal_conj_4_2_false"}[the refutation of the printed conjecture]. For everything else the relevant object is $`S`: its identification as the diffusive limit is {bpref "ovmodel_tendsto_survProb_midpoint_S"}[proved in the scaling-limit chapter].
