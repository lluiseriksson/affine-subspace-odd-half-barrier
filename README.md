# Breaking the $1/2$ Barrier for Odd-Weight Affine Subspace Statistics in $\mathbb{F}_2^n$ via Parity-Sum Obstructions and Self-Convolution

[![CI](https://github.com/lluiseriksson/affine-subspace-odd-half-barrier/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/affine-subspace-odd-half-barrier/actions/workflows/ci.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)

## Headline Results

For integers $d \ge 2$ and odd $1 \le s \le 2^d - 1$, let $\lambda^*(d, s) = \lim_{n \to \infty} \max_{A \subseteq \mathbb{F}_2^n} \mathbb{P}_{F \in \mathrm{Aff}(n, d)}(|F \cap A| = s)$ denote the affine subspace statistics constant introduced by Xu (`arXiv:2604.13402`, 2026) and studied by Chao, Xu, and Zakharov (`arXiv:2607.25920`, 2026). Previously, Xu established the general odd-weight upper bound $\lambda^*(d, s) \le 1/2$ (Theorem 1.3), and Chao–Xu–Zakharov determined $\lambda^*(d, 1) = (1 - 2^{-d})^{2^d - 1}$ exactly, while no upper bound strictly below $1/2$ was known for any odd $3 \le s \le 2^d - 3$.

We shatter the $1/2$ barrier **uniformly across every dimension $d \ge 2$ and every odd $1 \le s \le 2^d - 1$**:

1. **Universal Uniform Odd-Weight Upper Bound (Theorem 1):** Setting $\varepsilon_d := (2^{d+1} - 1)^{-1} \le 1/15$, for every $d \ge 3$ and every odd $1 \le s \le 2^d - 1$,
   $$\lambda^*(d, s) \;\le\; B(\varepsilon_d) \;:=\; \frac{7 + 3\varepsilon_d}{2\!\left(6 + 6\varepsilon_d + \sqrt{2(1 - 3\varepsilon_d)(1 - 7\varepsilon_d)}\right)} \;<\; \frac{1}{2}.$$
   In particular, **uniformly across all $d \ge 2$ and all odd $s$**:
   $$\sup_{d \ge 2,\; s \text{ odd}} \lambda^*(d, s) \;\le\; \frac{27}{47} - \frac{9\sqrt{3}}{188} \;=\; 0.49155075\ldots \;<\; \frac{1}{2}, \qquad \limsup_{d \to \infty}\max_{s \text{ odd}} \lambda^*(d, s) \;\le\; \frac{7(6 - \sqrt{2})}{68} \;=\; 0.47206625\ldots \;<\; \frac{1}{2}.$$
2. **Explicit Quantitative Finite-$n$ Refinement (Theorem 2):** For every finite $n > d \ge 3$ and every odd $1 \le s \le 2^d - 1$,
   $$\lambda^*(n, d, s) \;\le\; B(\varepsilon_d) + \frac{1 + \varepsilon_d}{4(1 - m(\varepsilon_d))(2^{n - d} - 1)} \;<\; B(\varepsilon_d) + \frac{1}{3(2^{n - d} - 1)},$$
   dropping strictly below $1/2$ already at $n \ge d + 6$ ($d = 3$) and $n \ge d + 5$ ($d \ge 4$).
3. **Sturm-Certified Degree-4 Polynomial Bounds for Small Dimensions (Theorem 3):**
   - $\lambda^*(3, 3) = \lambda^*(3, 5) \le \mathbf{48349/100000 = 0.48349}$,
   - $\lambda^*(4, 3) = \lambda^*(4, 13) \le \mathbf{23071/50000 = 0.46142}$,
   - $\lambda^*(3, 2) = \lambda^*(3, 6) \le \mathbf{69497/100000 = 0.69497}$ (even weight $k = 1$, within $0.03872$ of $c(3, 1) = 21/32 = 0.65625$).
4. **Exact Limiting Small-$k$ Hyperplane Constants & Poisson-Scale Asymptotic Bound for $s = 3$ (Theorem 4):** Exact affine isomorphism classification gives $c_{\infty, 3}(3..7) = (1/8, 1/4, 3/8, 1/2, 7/16)$, yielding via a single Sturm-certified cubic + parity polynomial on $\lambda \in [0, 18]$ and Chebyshev on $\lambda \ge 18$:
   $$\limsup_{d \to \infty} \lambda^*(d, 3) \;\le\; \frac{46621}{100000} \;=\; 0.46621 \;<\; B(0) \;=\; 0.472067.$$

## Verification

| Layer | Command | Status |
|---|---|---|
| Primary zero-float verifier (exact `Fraction` Sturm + brackets) | `python3 verify_zero_float.py` | `5/5 PASS` |
| Independent zero-float verifier (`F_2^4` exhaustive 65,536 subsets + Bernstein) | `python3 verify_independent.py` | `4/4 PASS` |
| Constructive Lean 4.31.0 formalization (0 Mathlib, 0 `sorry`, 0 `Classical.choice`) | `cd lean && lake build && lake env lean AuditAxioms.lean` | `23/23 theorems PASS` |
