```json
[
  {
    "id": 1,
    "label": "Prediction in §1",
    "section": "§1, Introduction",
    "page": 5,
    "statement": "For d = 4, let \\lambda be a simple random walk on \\mathcal{Z}_n = e^{-n}\\mathbb{Z}^4 started at 0 and stopped upon exiting \\mathcal{D} \\cap \\mathcal{Z}_n (where \\mathcal{D} is the unit open ball around 0), and let \\mathcal{A}_\\lambda be its set of cut points. Replacing the normalizing factor in (1.5) by c_1 \\sqrt{n} e^{-2n}, the discrete occupation measure \\nu_n := c_1 \\sqrt{n} e^{-2n} \\sum_{x \\in \\mathcal{Z}_n \\cap \\mathcal{A}_\\lambda} \\delta_x converges (weakly) to a measure on the whole of a 4-dimensional Brownian path defined via its 2-dimensional Minkowski content.",
    "context_needed": "requires the setup of §1 (definitions of \\mathcal{Z}_n, \\mathcal{D}, \\mathcal{A}_\\lambda, and Minkowski content in (1.4)–(1.5))",
    "self_contained": true,
    "difficulty_estimate": 0.45,
    "difficulty_justification": "The authors explicitly note that the four-dimensional case is more tractable than d = 2, 3, as 4D Brownian paths have no double points and the logarithmic intersection probability is well understood.",
    "importance_estimate": 0.45,
    "importance_justification": "Resolving the critical dimension d = 4 would complete the scaling-limit picture for random walk cut points across all dimensions.",
    "likely_status": "open",
    "status_note": "Stated as a prediction by the authors in this 2026 paper and left untreated solely for length considerations."
  },
  {
    "id": 2,
    "label": "Unproved result in §7.1",
    "section": "§7.1, One-point estimate (discussion after proof of Theorem 7.1)",
    "page": 38,
    "statement": "Establish a Komlós–Major–Tusnády (KMT) strong approximation coupling between three-dimensional simple random walk bridges (or point-to-point path measures \\nu_{x_1, 0}^{\\mathcal{B}_n}) and three-dimensional Brownian bridges, analogous to the two-dimensional bridge coupling in Corollary 3.2 of Lawler–Trujillo Ferreras (2007).",
    "context_needed": "requires Theorem 3.4 / Corollary 3.5 (KMT strong approximation) and §3.3 (random walk path measures \\nu_{x,y}^D)",
    "self_contained": true,
    "difficulty_estimate": 0.7,
    "difficulty_justification": "Extending KMT couplings from unconstrained 3D walks to conditioned bridges requires delicate local central limit theorem and Radon–Nikodym derivative control in three dimensions.",
    "importance_estimate": 0.75,
    "importance_justification": "A 3D bridge KMT coupling would be a broadly useful technical tool across 3D random walk, loop soup, and loop-erased random walk scaling-limit problems.",
    "likely_status": "open",
    "status_note": "The authors explicitly state on pages 38–39 that the analogue of the 2D KMT bridge coupling for three dimensions has not been proved yet."
  },
  {
    "id": 3,
    "label": "Open question in Remark 9.15",
    "section": "§9.2, Comparison between the discrete and continuum (Remark 9.15)",
    "page": 59,
    "statement": "For d = 3, let S[0, \\tau_n] be a simple random walk in \\mathbb{Z}^3 stopped upon exiting \\mathcal{B}_n, and let (\\eta^1, \\eta^2) be the pair of paths obtained by applying a first-entry and last-exit decomposition of \\mathcal{B}_{3n/4}(z_n) for S. Show that requiring \\eta^1 and \\eta^2 to intersect each other while being perturbable to disjoint paths within distance \\mathcal{K}n (with \\mathcal{K} the KMT constant) incurs an extra exponential probability cost of O(e^{-un}) for some u > 0, analogous to the d = 2 result in Lemma 5.5 of van de Brug–Camia–Lis (2016).",
    "context_needed": "requires the setup of §9.1–§9.2 (first-entry/last-exit decomposition (9.1), cut ball event K_{3n/4}(z), and event E_1 in Proposition 9.16)",
    "self_contained": true,
    "difficulty_estimate": 0.65,
    "difficulty_justification": "In three dimensions, planar topological tools such as Beurling estimates and disconnection arguments are unavailable, making sharp stability estimates for near-intersecting paths substantially harder.",
    "importance_estimate": 0.5,
    "importance_justification": "Establishing this stability bound would allow the stronger KMT coupling to replace the Skorokhod embedding in mixed discrete–continuum comparisons for 3D random walks.",
    "likely_status": "open",
    "status_note": "The authors state in Remark 9.15 that they do not know how to obtain this O(e^{-un}) cost when d = 3, although they expect it should hold in some sense."
  }
]

```

Beyond these explicit open statements, three methodological gaps in the paper suggest natural next questions. First, the higher-moment bound $\mathbb{E}[\vert{}\mathfrak{A}_n\vert{}^k] \le C^k k! (n^{2-\xi})^k$ in Proposition 5.1 is proved only for $d = 3$ because the summing argument relies on $\xi_3 < 1$ and breaks down for $d = 2$ where $\xi_2 = 5/4 > 1$ (Remark 5.2), leaving sharp $k$-th moment bounds for 2D random walk cut points unestablished. Second, the $L^2$-approximation strategy bypasses proving that the discrete set of random walk cut points converges to the Brownian cut point set in the Hausdorff topology, leaving Hausdorff convergence of the cut point set itself unaddressed. Finally, the main theorems are proved for the unit ball $\mathcal{D}$ and note only briefly that they extend to general simply connected domains, without detailing the boundary regularity assumptions required for the $L^2$ convergence and cut-point Green's function asymptotics in non-smooth domains.
