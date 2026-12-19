module

public import EJP.P25_EJP1460.Conjectures
public import EJP.P25_EJP1460.TBRWSurvivalUpper
public import EJP.P25_EJP1460.TBRWWalkerDepthConclusion

public section

namespace EJP.P25_EJP1460

/-!
# Question 1.5: critical height exponents

This module is the readable entry point for the formalization of Question 1.5 of
Blanc-Renaudie–Cazaux–Conchon-Kerjan–Lions–Singh, *A phase transition for the biased
tree-builder random walk* (Electron. J. Probab. 31 (2026), article 23). It re-exports
the two proved exponent forms and points to the main intermediate theorems.

## Headline results

- `question_1_5_tree_height_proved : Question_1_5_tree_height`: the critical tree
  height has exponent `1/2` almost surely.
- `question_1_5_walker_depth_proved : Question_1_5_walker_depth`: the critical walker
  depth has exponent `1/2` in probability.

## Main intermediate theorems

- `tbrwTrajectory_ae_heightLogRatio_upper` (in `TBRWTreeHeight.lean`): the almost-sure
  upper half of the tree-height exponent, via the survival upper bounds and extreme
  value estimates.
- `tbrwTrajectory_tendsto_measureReal_depthLogRatio_upper` (in
  `TBRWWalkerDepthUpper.lean`): the Step 5A upper half of the walker-depth exponent.
- `bpTotalSum_product_charFun_integral_bound` (in `TBRWProductFourier.lean`): the
  uniform product characteristic-function decay `O((log M)^26 / M^2)` underlying the
  anti-concentration step.
- `urnSeenSide_lt_tail_le` (in `TBRWSideSeen.lean`): the exponential side-seen tail
  used to control the root's side colours.
- `depth_side_union_le_concrete` (in `TBRWWalkerDepthFinal.lean`): the Step 5C
  fixed-time union bound assembling the Fourier and side-seen estimates.
- `tbrwTrajectory_tendsto_measureReal_depthLogRatio_lower` (in
  `TBRWWalkerDepthConclusion.lean`): the matching lower half of the walker-depth
  exponent, squeezed along dyadic blocks.
-/

end EJP.P25_EJP1460
