```json
[
  {
    "id": 1,
    "label": "Open question in §1.4",
    "section": "§1.4, Local limit of conditioned Brownian CRT (High regime)",
    "page": 6,
    "statement": "Let $\\beta > 0$, $\\theta \\in \\mathbb{R}$, and let $\\mathcal{T}$ be the Brownian continuum random tree (CRT) under the canonical $\\sigma$-finite excursion measure $\\mathbb{N}^\\theta$ associated with the quadratic continuous-state branching process $Z = (Z_t, t \\ge 0)$ with branching mechanism $\\psi_\\theta(\\lambda) = \\beta\\lambda^2 + 2\\beta\\theta\\lambda$, where $Z_t$ is the total local time at level $t$. In the high regime, where $(a_t, t \\ge 0)$ is a positive deterministic function satisfying $\\lim_{t\\to\\infty} t^{-2} a_t = +\\infty$ if $\\theta = 0$ or $\\lim_{t\\to\\infty} e^{-2\\beta|\\theta|t} a_t = +\\infty$ if $\\theta \\neq 0$, determine and describe the possible local limit in distribution of $\\mathcal{T}$ conditionally on $\\{Z_t = a_t\\}$ as $t \\to \\infty$; in particular, determine whether a condensation phenomenon occurs at the root (as in the discrete geometric Galton–Watson setting) and construct an appropriate extension of the local Gromov–Hausdorff topology beyond complete locally compact trees to capture such non-locally-compact limits.",
    "context_needed": "requires the setup of §1.2, §1.4, and §5.2 (the canonical excursion measure $\\mathbb{N}^\\theta$, the local time mass $Z_t$, and the space $\\mathbb{T}_{\\mathrm{loc-K}}$ of complete locally compact rooted real trees)",
    "self_contained": true,
    "difficulty_estimate": 0.75,
    "difficulty_justification": "Resolving this requires both a non-trivial extension of the local Gromov–Hausdorff topology to non-locally-compact trees and new asymptotic techniques in a regime where the Martin kernel limit degenerates to $1_{\\{s=0, x=1\\}}$.",
    "importance_estimate": 0.7,
    "importance_justification": "Describing the high-regime limit would complete the phase diagram for conditioned Brownian CRTs and establish the continuum analogue of condensation phenomena in conditioned Galton–Watson trees.",
    "likely_status": "open",
    "status_note": "Explicitly stated by the authors as still an open question in this 2026 EJP paper, with the note that it requires a non-trivial extension of the topology on complete locally compact trees."
  }
]

```

Beyond the high-regime question, the paper's methods rely heavily on the explicit Bessel-function transition densities of quadratic CSBPs, leaving open the extension of the moderate-regime local limit and $n$-leaves backbone decomposition to general (non-quadratic) Lévy trees. In addition, the limiting backbone tree $\mathfrak{T}^{\alpha,\theta}$ in the moderate regime fails to satisfy the branching property—a structural limitation the authors note can be addressed only by passing to a weighted tree in future work. Finally, the measurable grafting construction $\mathrm{Graft}_n$ in §7.2 is established only when the base tree is either a single infinite spine or a discrete tree in $\mathbb{T}_{\mathrm{dis}}^{(n)}$, rather than a general complete locally compact real tree.
