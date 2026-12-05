import Verso
import VersoManual
import VersoBlueprint
import EJP.Lib.FinGraph.Cut
import EJP.P25_EJP1465.State
import EJP.P25_EJP1465.Events
import EJP.P25_EJP1465.Series

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The finite layer" =>

:::group "states"
States, absorption, and final events.
:::

:::definition "ovmodel_state" (parent := "states") (lean := "EJP.P25_EJP1465.State")
A state on $`\Lambda_N = \{1,\dots,N\}` consists of the set $`Z` of vertices holding opinion 1 and the set $`E` of edges still present (a subset of the edges of the complete graph $`E_N`, without loops).
:::

:::definition "ovmodel_zmin" (parent := "states") (lean := "EJP.P25_EJP1465.State.zMin")
The minority count is
$$`Z^{\min}_n = \min(Z_n, N - Z_n).`$$
Here $`Z_n = |Z \cap \Lambda_N|` is the number of vertices holding opinion 1.
:::

:::definition "ovmodel_absorbed" (parent := "states") (lean := "EJP.P25_EJP1465.State.IsAbsorbed")
A state is absorbed when no discordant edge remains: there is no $`\{x,y\} \in E` with $`x \in Z` and $`y \notin Z`.
:::

:::definition "ovmodel_events" (parent := "states") (lean := "EJP.P25_EJP1465.EventA, EJP.P25_EJP1465.EventB, EJP.P25_EJP1465.EventC")
Definition 2.1 of the paper gives three mutually exclusive final states. Segregation $`A_N`: the final graph is disconnected and $`Z^{\min}_\infty > 0`. Disconnected consensus $`B_N`: the final graph is disconnected and $`Z^{\min}_\infty = 0`. Connected consensus $`C_N`: the final graph is connected and $`Z^{\min}_\infty = 0`.
:::

:::theorem "ovmodel_cut" (parent := "states") (lean := "EJP.Lib.FinGraph.exists_adj_crossing_of_connected")
In a connected graph, if some vertex satisfies a predicate $`p` and another does not, some edge joins a vertex satisfying $`p` to one that does not. This is a generic lemma, independent of the voter model.
:::

:::proof "ovmodel_cut"
Take a walk between the two vertices and stop at the first step where $`p` fails.
:::

:::theorem "ovmodel_absorbed_disconnected" (parent := "states") (lean := "EJP.P25_EJP1465.not_connected_of_absorbed_of_zMin_pos")
{uses "ovmodel_cut"}[] An absorbed state with both opinions present is disconnected.
:::

:::proof "ovmodel_absorbed_disconnected"
Otherwise the cut lemma applied to the set of opinion-1 vertices yields a discordant edge, contradicting absorption.
:::

:::theorem "ovmodel_partition" (parent := "states") (lean := "EJP.P25_EJP1465.absorbed_partition")
{uses "ovmodel_absorbed_disconnected"}[] Every absorbed state lies in $`A_N`, $`B_N` or $`C_N`.
:::

:::proof "ovmodel_partition"
Split on whether $`Z^{\min}=0` and on connectivity.
:::

:::theorem "ovmodel_disjoint" (parent := "states") (lean := "EJP.P25_EJP1465.events_pairwise_disjoint")
The events $`A_N`, $`B_N`, $`C_N` are pairwise disjoint.
:::

:::proof "ovmodel_disjoint"
They differ in $`Z^{\min}` being positive or zero, or in connectivity.
:::

:::group "series"
Survival series and the published typo.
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
