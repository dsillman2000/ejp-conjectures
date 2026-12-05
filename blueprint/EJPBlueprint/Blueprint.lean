import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import EJPBlueprint.Chapters.States
import EJPBlueprint.Chapters.SurvivalSeries
import EJPBlueprint.Chapters.KilledWalk
import EJPBlueprint.Chapters.ScalingLimit

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The offended voter model: formalization blueprint" =>

Partial formalization of Eichhorn–Hermann–Seiler, "The offended voter model", Electron. J. Probab. 31 (2026), paper 4 (arXiv:2502.18619).

We encode a configuration on $`\Lambda_N = \{1,\dots,N\}` by the opinion-1 set $`Z` and the present edges $`E \subseteq E_N`, tracking $`Z_n = |Z|` and $`Z^{\min}_n = \min(Z_n, N - Z_n)`. The blueprint has four chapters. The first classifies absorbing states into $`A_N`, $`B_N`, $`C_N` (Definition 2.1) via a generic graph cut lemma. The second states the corrected survival series $`S` (exponent $`(2j+1)^2`) and the printed series $`b` (exponent $`(j+1)^2`, a typo), and proves $`S(1/2) > b(1/2)`. The third develops finite spectral theory for the killed lazy simple random walk: sine modes, the interior indicator expansion, and the midpoint survival formula. The fourth proves the diffusive scaling limit of the midpoint survival probability to the series of limit terms, by dominated convergence.

The stochastic dynamics of the voting process with voting probability $`q` are not formalized. Conjectures 4.1 and 4.2 remain open: they are neither proved nor formalized here.

{include 0 EJPBlueprint.Chapters.States}
{include 0 EJPBlueprint.Chapters.SurvivalSeries}
{include 0 EJPBlueprint.Chapters.KilledWalk}
{include 0 EJPBlueprint.Chapters.ScalingLimit}

{blueprint_graph}
{blueprint_summary}
