---
# **To:** Raphael Eichhorn, Felix Hermann, Marco Seiler
# **Subject:** Possible typo in equation (3.1) and Conjecture 4.2 of "The offended voter model" (EJP 31 (2026), paper 4)
---
Dear authors,

I'm writing to flag a possible typographical error in the published version of your paper. This was detected with AI assistance from OpenCode, Google Gemini, and a partial literature review by Academia Co-Scientist; we have not attempted to prove or disprove any conjecture.

Equation (3.1) on printed p. 5 defines, for the simple symmetric walk on $\{0,\dots,N\}$ started at $\lfloor N/2\rfloor$ with $\tau_N$ the hitting time of $\{0,N\}$,

$$
\lim_{N\to\infty}\mathbb{P}(\tau_N > N^2 x) = \frac{4}{\pi}\sum_{j=0}^{\infty}\frac{(-1)^j}{2j+1}e^{-\frac{\pi^2}{2}(j+1)^2 x} =: \beta(x).
$$

My AI's and I believe the exponent should be $\frac{\pi^2}{2}(2j+1)^2x$. At the midpoint only the odd Dirichlet eigenmodes $\sin((2j+1)\pi u)$ survive, with eigenvalues $\frac12\pi^2(2j+1)^2$. This is consistent with the Spitzer result [10] you cite: his P5 uses the interval $[0,2N]$ with time $N^2$ and exponent $\frac{\pi^2}{8}(2j+1)^2x$; rescaling to your interval length $N$ and time $N^2$ (replace his $N$ by $N/2$, then $x\mapsto 4x$) gives exponent $\frac{\pi^2}{2}(2j+1)^2x$. The prefactor $\frac12$ in your normalization is correct; only the mode index appears wrong.

This propagates to Conjecture 4.2 (p. 9), which uses $\beta\big(q/(2(1-q))\big)$. With the printed series, a rigorous lower bound from your Theorem 3.1 already exceeds the conjectured limit at $q=1/2$, which suggests a transcription slip rather than a mathematical problem. The intended conjecture remains open as far as we could verify. The same formula appears in the arXiv version and in Eichhorn's dissertation (Conjecture 4.4.2, p. 163), and we found no published erratum.

Could you confirm whether this is indeed a typo? If so, a short corrigendum or note would help readers of the paper and of the conjecture.

Sincerely,

David Sillman
