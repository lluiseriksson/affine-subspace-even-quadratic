# Quadratic-Order Sharp Bounds for Even-Weight Affine Subspace Statistics in $\mathbb{F}_2^n$ via a Multi-Scale Bonferroni–Fourier Hierarchy

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**AIRR.SCIENCE Record:** `ARR-2026-6EXR6BCV149TARQD` (`https://airr.science/papers/ARR-2026-6EXR6BCV149TARQD/`)  
**License:** MIT

## Overview

For integers $n \ge d \ge 2$ and $0 \le s \le 2^d$, let $\lambda^*(n, d, s)$ be the maximum over all subsets $A \subseteq \mathbb{F}_2^n$ of the fraction of affine $d$-flats intersecting $A$ in exactly $s$ points, and let $\lambda^*(d, s) = \lim_{n \to \infty} \lambda^*(n, d, s)$. For even weights $s = j \cdot 2^k$ ($j$ odd, $1 \le k < d$), the parallel-flat construction gives $\lambda^*(d, s) \ge c(d, k) = \prod_{i=k+1}^d (1 - 2^{-i}) = 1 - \alpha_{d,k} + \frac{1}{3}(1 - 2^{-(d-k)})(1 - 2^{1-(d-k)})2^{-2k} + O(2^{-3k})$, where $\alpha_{d,k} := (1 - 2^{-(d-k)})2^{-k}$.

Previous upper bounds established $\lambda^*(d, s) \le 1 - \frac{2}{3}\alpha_{d,k} + O(2^{-2k}) + o_d(1)$ (Xu, `arXiv:2604.13402`) and $\lambda^*(d, s) \le 1 - \alpha_{d,k} + O(2^{-3k/2})$ for sufficiently large $k$ (Chao–Xu–Zakharov, `arXiv:2607.25920`, whose Proposition 3.1 is vacuous at $k = 1$ and weaker than Xu at $k = 2, 3$).

This repository contains the manuscript, publication figure script, constructive dependency-free Lean 4.31.0 formalization, and two independent AST-audited zero-float Python verifiers establishing:

1. **Theorem 1 (Optimal Quadratic-Order Bound for All $k \ge 3$ and $d > k$):** At explicit finite ambient dimension $n = d + 2^k - 3$,
   $$\lambda^*(d, j\cdot 2^k) \le \lambda^*(d + 2^k - 3, d, j\cdot 2^k) \le 1 - (1 - 2^{3-2^k})\alpha_{d,k} + \frac{3}{4}(1 - 2^{-(d-k)})(1 - 2^{1-(d-k)})2^{-2k},$$
   improving Chao–Xu–Zakharov's $O(2^{-3k/2})$ error exponent to the exact quadratic scale $O(2^{-2k})$, reducing the gap to $c(d, k)$ to at most $\frac{5}{12}(1 - 2^{-(d-k)})(1 - 2^{1-(d-k)})2^{-2k} + \frac{1}{21}2^{-3k} + 2^{3-2^k}\alpha_{d,k}$ (up to $68.6\times$ tighter at $k = 8$), and at the boundary $d = k + 1$ ($s = 2^{d-1}$) having $\beta_{k+1,k} = 0$ identically with induction extending to $m = 2^d - 3$ ($\lambda^*(d, 2^{d-1}) \le 1 - (1 - 2^{3-2^d})2^{-d}$ for all $d \ge 3$, matching Xu's exact $1 - 2^{-d}$ up to a doubly-exponential residual).
2. **Theorem 2 (Uniform Concavity-Certified Bounds for $k = 1, 2, 3, 4$):** Using a $d$-independent normalization $y = t'/(2^{d+m} - 1)$ and pure-rational concavity certificates, we strictly improve both Xu (2026) and Chao–Xu–Zakharov (2026) across all small $k$, including $\lambda^*(d, 2j) \le 68407/100000 = 0.68407$ for all $d \ge 20$ (with closed-form $89/128 = 0.6953125$ already at $n = d + 2$), breaking the $4/5$ barrier for $k = 2$ via $\lambda^*(d, 4j) \le 1599/2000 = 0.79950 < 4/5$ for all $d \ge 9$ ($79833/100000 = 0.79833$ for $d \ge 20$), and $\lambda^*(d, 8j) \le 44341/50000 = 0.88682$ for all $d \ge 20$.
3. **Theorem 3 (Hypercube–Affine Strict Separation for Even Weights):** Combining our certified affine bounds with Bodnár–Pikhurko (2025) exact hypercube values and nonzero-column syndrome codes establishes strict separation $\lambda(d, s) > \lambda^*(d, s)$ at $(3, 2)$, $(4, 2)$, $(4, 4)$, and an exponential $(3/2)^d$ deficit separation for $s = 2^{d-2}$ ($d \ge 5$).

## Reproducing Verification

```bash
# Primary AST-audited zero-float verifier (6/6 suites)
python3 verify_zero_float.py

# Independent AST-audited zero-float verifier (4/4 suites, distinct algorithms)
python3 verify_independent.py

# Constructive Lean 4.31.0 formalization of algebraic/combinatorial pillars (33/33 theorems, 0 sorry, 0 Classical.choice)
cd Lean4 && lake build && lake env lean AuditAxioms.lean
```
