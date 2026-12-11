# Co-Scientist audit: is the Freedman statement faithful to Tropp?

Source: Academia Co-Scientist chat 2b9dda91-7810-4ff0-b62e-6c9911b519ed,
direct answer, captured 2026-12-11. Input: `External/Matrix.lean` plus the consumers
(`EpochFreedman.lean`, `EpochMartingales.lean`) and the quantified-over definitions
(`PathPMF.lean`, `Expect.lean`, `PMF.lean`) at commit 599f54f, with `delta-note-rev2.pdf`.

Provisional: the audit could not build Lean. Its line references are to the attached copies
and were checked against the tree before acting.

---

Verdict: faithful but needs a stated one-line justification. External.DiscreteMatrixFreedmanStatement is a valid fixed-horizon, two-sided corollary, not Tropp’s theorem verbatim. I find no change needed to the Lean statement.

Comparison theorem. Tropp’s Theorem 1.2 assumes a self-adjoint (d)-dimensional matrix martingale starting at zero, with (\lambda_{\max}(X_k)\le R) almost surely and [ W_k=\sum_{j=1}^{k}\mathbb E[X_j^2\mid\mathcal F_{j-1}]. ] For (t\ge0) and (\sigma^2>0), its conclusion is [ \Pr{\exists k\ge0:\lambda_{\max}(M_k)\ge t,\ |W_k|\le\sigma^2} \le d\exp!\left(-\frac{t^2}{2(\sigma^2+Rt/3)}\right). ] Thus Tropp states a one-sided eigenvalue bound with factor (d); the norm bound with factor (2d) follows by applying it to (M) and (-M) and taking a union bound.

The points worth making explicit are:

Variation and indexing match. On the path space defined at PathPMF.lean:20–24, put (X_{n+1}(\omega)=Y,n,(\omega_n),(\omega_{n+1})) and (\mathcal F_n=\sigma(\omega_0,\ldots,\omega_n)). The entrywise finite expectation in Expect.lean:114–130 makes the sum at uploads/External_Matrix(1).lean:62–64 exactly (W_L), with no one-step shift. A bound on every supported path is an almost-sure bound under this finite path law.
The conclusion is weaker than Tropp’s, not different. The event at the single terminal time (L), at External_Matrix(1).lean:65–67, is contained in each relevant one-sided “(\exists k)” event at (k=L). No additional stopping-time theorem is needed. The stopped increments in EpochFreedman.lean:43–90 are simply one eligible increment family.
The Lean premises are somewhat stronger, harmlessly so. Lines 59–61 require symmetry and zero conditional mean for all states, including unreachable ones, and a jump bound on every kernel-supported transition. Tropp requires the corresponding properties almost surely along the process and only (\lambda_{\max}(X_k)\le R). These stronger premises restrict applications but do not invalidate the corollary. The scoped norm is the spectral (\ell^2)-operator norm; there is no dimension or norm substitution.
Endpoints are not an obstruction. Tropp states (\sigma^2>0), whereas Lean permits (V=0) (:58); apply Tropp with every (\sigma^2>0) and let (\sigma^2\downarrow0). The (R=0), (L=0), and (d=0) cases are trivial. There is no extra small-(t) or stopping-time condition for the displayed Bernstein-form exponent.

Minimal textual correction, not a Lean correction: after the PDF’s p. 4 theorem, call its (2d) norm form a corollary of Tropp’s one-sided Theorem 1.2, and add: “On the finite Markov path space, the increment at step (n+1) has conditional-square expectation equal to the kernel expectation in line 63; apply Tropp at (L) to the martingale and its negative, then use the union bound (and a limit when (V=0)).” That establishes the mathematical identification; it does not claim the passage has been formalized in Lean.

