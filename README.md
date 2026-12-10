# Vector Tomaszewski Inequalities, Exact Small-$n$ Extremals, and Moment Geometry of Rademacher Quadratic Chaos

Companion code, zero-float exact rational verifier, and standalone pure-`Init` Lean 4.36.0 formalization for:

> **Lluís Eriksson**, *Vector Tomaszewski Inequalities, Exact Small-$n$ Extremals, and Moment Geometry of Rademacher Quadratic Chaos* (December 2026).

## Main Results Verified

1. **Shift-Invariance, Orthogonal-Complement Duality, and Rank Separation (`Theorem 1`):**
   - Exact Hilbert-space equivalence $p_\infty(n) = q_\infty(n)$ for all $n \ge 2$ and $p_\infty = q_\infty$.
   - Explicit $5\times 5$ zero-diagonal integer matrix $A_5$ with spectrum $\{2, 2, 2, -1, -5\}$ and $\mathbb{P}(\varepsilon^T A_5 \varepsilon \le 0) = 3/16 < 7/32 < 1/4$.
   - Rank-4 PSD shift $G_5^+ = A_5 + 5 I_5 \succeq 0$ proving $p_4 \le 3/16 < 7/32 < 1/4$.
   - Rank-2 planar PSD shift $G_5^- = 2 I_5 - A_5 = \frac{1}{2} u_0 u_0^T + \frac{3}{2} u_4 u_4^T \succeq 0$ proving $q_2 \le 3/16 < 7/32 = q_1$ via five explicit planar vectors.
2. **Exact Small-$n$ Thresholds for $n \le 6$ (`Theorem 2`):**
   - $p_\infty(1) = 1$, $p_\infty(2) = 1/2$, $p_\infty(3) = p_\infty(4) = 1/4$, and $p_\infty(5) = p_\infty(6) = 3/16$ (and symmetrically for $q_\infty(n)$).
   - Six-line computer-free finite-geometry parity proof via the 15 strength-2 orthogonal subspaces of dual weight type $(3,3,4)$ in $\mathbb{F}_2^5$ (incidence $N(z) \in \{0, 3, 6, 3, 0\}$).
3. **Sharp Rank-$d$ Negative Skewness (`Theorem 3`):**
   - $\mathbb{E}[X^3] / (\mathbb{E}[X^2])^{3/2} \ge -\sqrt{8}\,(d-1)/\sqrt{d(d+1)}$ for all $d \ge 1, n \ge 1$, sharp at the regular $d$-simplex.
4. **Sharp Kurtosis Ceiling $\kappa \le 15$ and All-Dimension Polynomial Minorants (`Theorem 4`):**
   - Exact fourth-moment identity, calculus-free quartic Markov–Stieltjes minorant $B(s, \kappa) \ge (2\sqrt{3}-3)/\kappa$, giving $p_\infty = q_\infty \ge (2\sqrt{3}-3)/15 \approx 0.030940$ and the closed-form all-dimension lower bound law $p_d \ge L_d := \frac{(d+1)^2(2\sqrt{3}-3)}{15 d^2 + 6 d + 15}$ for every integer $d \ge 2$ ($p_2 \ge 0.048010$, $p_3 \ge 0.044200$, $p_4 \ge 0.041586$, $\dots$), plus the half-line cubic minorant $(1-q)(1-\alpha q)^2 \le \mathbf{1}_{q \le 1}$ ($\alpha \in [0, 4]$).
5. **Spectral-Diagonal Self-Gaussianization (`Theorem 5`):**
   - Exact diagonal identity $\sum u_{1,i}^4 = \lambda_1^{-2}\sum R_{ii}^2 \le (1-\lambda_1^2)/\lambda_1^2$ and AM–GM cancellation with Shevtsova's non-i.i.d. Berry–Esseen theorem ($C_{\mathrm{BE}} = 0.56$), lifting $p_\infty = q_\infty \ge 0.031936$.

## Reproducibility

### Layer 1: AST-Audited Zero-Float Exact Rational Verification (Python 3.12+)

```bash
python3 verify_zero_float.py
pytest -v
```

### Layer 2: Standalone Pure-`Init` Lean 4.36.0 Formalization (31 Theorems)

```bash
lean -DwarningAsError=true VectorTomaszewski.lean
```

All 31 theorems compile with zero external dependencies (pure `Init`), zero `sorryAx`, zero `ofReduceBool` (`native_decide`), and zero `trustCompiler`.

## License

MIT License — see [LICENSE](LICENSE).
