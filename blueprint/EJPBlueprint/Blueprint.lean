import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import EJPBlueprint.Chapters.FiniteLayer

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The offended voter model: formalization blueprint" =>

Partial formalization of the finite, combinatorial layer of Eichhorn–Hermann–Seiler, "The offended voter model", Electron. J. Probab. 31 (2026), paper 4 (arXiv:2502.18619).

We encode a configuration on $`\Lambda_N = \{1,\dots,N\}` by the opinion-1 set $`Z` and the present edges $`E \subseteq E_N`, tracking $`Z_n = |Z|` and $`Z^{\min}_n = \min(Z_n, N - Z_n)`. Only the absorbing-state classification $`A_N` (segregation), $`B_N` (disconnected consensus) and $`C_N` (connected consensus) from Definition 2.1 is formalized, together with the generic graph lemma that drives the partition argument. The stochastic dynamics with voting probability $`q`, the spectral survival series $`\beta(x)`, and Conjectures 4.1--4.2 are *not* formalized or proved here.

{include 0 EJPBlueprint.Chapters.FiniteLayer}

{blueprint_graph}
{blueprint_summary}
