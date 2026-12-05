# Gemini conjecture detection response

Source: [The smallest singular value of large random rectangular Toeplitz and circulant matrices](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-31/issue-none/The-smallest-singular-value-of-large-random-rectangular-Toeplitz-and/10.1214/25-EJP1462.full) (Onatski–Kargin, EJP 31, 2026, paper 2)

Prompt: `david/prompts/gemini/detect-conjectures.md`

## Response

```json
[
  {
    "id": 1,
    "label": "Question in §1",
    "section": "§1, Introduction",
    "page": 3,
    "statement": "Let {x_i}_{i in Z} be i.i.d. standard normal random variables, and let S = (1/n) X X^T where X is a p x n random rectangular Toeplitz matrix (x_{j-i})_{1 <= i <= p, 1 <= j <= n} or rectangular circulant matrix (x_{(j-i) mod n})_{1 <= i <= p, 1 <= j <= n}, with p, n -> infinity and p/n -> c in (0, 1). Determine whether the support of the limiting spectral distribution of S is bounded away from zero (i.e., whether the infimum of the support is strictly positive) and, if so, find its precise value.",
    "context_needed": "none",
    "self_contained": true,
    "difficulty_estimate": 0.7,
    "difficulty_justification": "Resolving this requires controlling the lower edge of the limiting spectral measure of patterned random matrices beyond the smallest eigenvalue, since o(p) outlier eigenvalues could converge to zero while the bulk support remains bounded away from zero.",
    "importance_estimate": 0.65,
    "importance_justification": "Knowing the exact lower edge of the limiting spectral distribution is a fundamental question in the spectral theory of patterned random matrices and directly informs the conditioning of large sample autocovariance matrices.",
    "likely_status": "open",
    "status_note": "Originally posed by Bose, Gangopadhyay, and Sen (2010) [13] based on Monte Carlo evidence for c = 1/3, and explicitly left open by the authors for future study after noting that their Theorem 2.1 casts doubt on—but does not refute—the hypothesis."
  },
  {
    "id": 2,
    "label": "Open problem in §5",
    "section": "§5, Conclusion (motivated in §3, Monte Carlo)",
    "page": 22,
    "statement": "Let lambda_p be the smallest eigenvalue of S = (1/n) X X^T, where X is a p x n random rectangular Toeplitz or circulant matrix with i.i.d. standard normal entries and p, n -> infinity with p/n -> c in (0, 1]. Prove that the rate of convergence of lambda_p to zero is polynomial in p (as suggested by Monte Carlo simulations indicating quantiles scaling as alpha_{c,k} p^{-theta_c} with theta_c > 0 decreasing in c) and characterize the exact convergence rate precisely.",
    "context_needed": "none",
    "self_contained": true,
    "difficulty_estimate": 0.85,
    "difficulty_justification": "Bridging the wide gap between the subpolynomial upper bound exp(-beta log^{1/3}(p)) of Theorem 2.1 and the non-optimal polynomial lower bounds of Theorems 2.5–2.6 likely requires new analytical techniques beyond Gaussian Fourier pairs and Bernstein-type inequalities.",
    "importance_estimate": 0.75,
    "importance_justification": "Determining the exact polynomial decay exponent would resolve the asymptotic condition number of large rectangular Toeplitz and circulant matrices, which is central to time series analysis, compressed sensing, and randomized numerical linear algebra.",
    "likely_status": "open",
    "status_note": "Explicitly identified by the authors as the primary unresolved problem left by the gap between their upper bound (Theorem 2.1) and lower bounds (Theorems 2.5–2.6)."
  }
]
```

Three structural gaps in the paper suggest natural next questions beyond the explicit open problems above. First, the polynomial lower bounds on \(\lambda_p\) (Theorems 2.5 and 2.6) are established only for rectangular circulant matrices, because the submatrix embedding \(X X^\top - \tilde X \tilde X^\top \ge 0\) transfers upper bounds on \(\lambda_p\) to Toeplitz matrices but not lower bounds. Second, all proofs rely heavily on Gaussianity so that the DFT periodogram values \(|y_s|^2\) are independent \(\mathrm{Exp}(1)\) variables, leaving universality for non-Gaussian i.i.d. entries under moment conditions unresolved. Third, the proof of Theorem 2.5 breaks down at \(c=1/\pi\) due to the \(L^1\) Bernstein inequality constant, forcing a switch to a weaker Stechkin-type argument in Theorem 2.6 for \(c \in [1/\pi,1/2)\) and suggesting that a unified, sharper lower-bound method across \(c \in (0,1]\) is still missing.
