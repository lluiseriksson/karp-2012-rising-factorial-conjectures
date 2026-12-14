# Resolution of Karp's 2012 Conjectures on Rising-Factorial Toeplitz Polynomials

This repository contains the manuscript, exact zero-float and FLINT-Arb verification suite, 50-digit `mpmath` cross-check, adversarial `pytest` suite, and pure `Init`-only Lean 4.36.0 formalization for:

**Resolution of Karp's 2012 Conjectures on Rising-Factorial Toeplitz Polynomials: Global Multivariate Positivity, Generalized Majorization, Small-Degree Stability, and High-Degree Instability** (Lluís Eriksson, December 2026).

## Main Mathematical Results

1. **Complete Affirmative Resolution of Karp's Conjecture 1 (2011/2012, AIM Problem 3.1):**
   For every $n \ge 2$, every $\alpha, \beta > 0$, and every non-negative log-concave sequence $\{f_k\}_{k=0}^{n}$ without internal zeros, all Maclaurin coefficients $[x^j] Q_n^{\alpha,\beta}(x)$ ($0 \le j \le n-2$) are strictly positive unless $f_{\lfloor n/2 \rfloor} f_{\lceil n/2 \rceil} = 0$ or $f_k = c q^k$. The proof establishes two strictly stronger theorems: every Abel basis polynomial $T_{n,r}(x,\alpha,\beta)$ lies in $\alpha\beta \mathbb{Z}_{\ge 0}[x,\alpha,\beta]$, and positivity holds under arbitrary majorization $(\alpha_1,\beta_1) \prec (\alpha_2,\beta_2)$.
2. **Universal Small-Degree Hurwitz Stability ($3 \le n \le 7$) and Odd-Degree Root:**
   For every odd $n \ge 3$ and every sequence $\{f_k\}$, $x_0 = -(\alpha+\beta+n-1)/2$ is an exact real negative zero of $Q_n^{\alpha,\beta}(x)$. For all $n \in \{3,4,5,6,7\}$, all $\alpha,\beta > 0$, and all non-negative log-concave sequences without internal zeros satisfying $Q_n^{\alpha,\beta} \not\equiv 0$, $Q_n^{\alpha,\beta}(x)$ is Hurwitz stable; likewise $P_n^2(x) = Q_n^{1,1}(x-1)$ is Hurwitz stable for all $n \in \{3,4,5,6,7\}$ whenever $f_1 f_{n-1} > f_0 f_n$.
3. **Definitive Refutation of Karp's Conjecture 2 (Hurwitz Stability of $Q_n^{\alpha,\beta}$):**
   Refuted at $n = 12$ for $(\alpha,\beta) = (1,100)$, refuted at $\alpha = \beta = 1$ for every $n \ge 17$, and refuted for every fixed $(\alpha,\beta) \in (0,\infty)^2$ at all integers $n \ge 40 + \lceil(\alpha+\beta)/4\rceil$.
4. **Definitive Refutation of Karp's Conjecture 5 at $r = 2$ ($P_n^2(x) = Q_n^{1,1}(x-1)$ for $\mathrm{PF}_2$):**
   Refuted for every $n \ge 15$ by explicit strictly log-concave sequences (complementing H. Zweiman's October 2026 proof of real-rootedness for $\mathrm{PF}_\infty$ sequences).

## Verification Layers

- `verify/verify_zero_float.py`: AST `(0,0,0)` zero-float exact-$\mathbb{Q}$ and FLINT-Arb ball-arithmetic verifier (Checks 1 to 6).
- `verify/hp_check.py`: 50-digit `mpmath` cross-check of all 6 unstable root pairs, optimal phase constant $\kappa(c^*) = \arctan(\sqrt{2}/5)$, and 40 random majorization trials.
- `tests/test_all.py`: `pytest -W error` suite including 5 adversarial negative and contrast controls.
- `lean/KarpRisingFactorial.lean` and `lean/AuditAxioms.lean`: Pure `Init`-only Lean 4.36.0 formalization of 19 general-parameter structural lemmas (`-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, axioms strictly inside `{propext, Quot.sound}`).
- `paper/main.tex` and `paper/main.pdf`: Self-contained manuscript compiled with zero LaTeX warnings.

## Running Locally

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
cd lean && lake build KarpRisingFactorial && lake env lean AuditAxioms.lean
```

## License

MIT License. See [LICENSE](LICENSE).
