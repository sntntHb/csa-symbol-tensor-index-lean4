# Refutation of Problem 9.2 on Common Maximal Subfields for Symbol Algebra Tensor Products (`n >= 4` Composite)

[![Verify Lean 4](https://github.com/sntntHb/csa-symbol-tensor-index-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/csa-symbol-tensor-index-lean4/actions/workflows/verify.yml)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24766196.svg)](https://doi.org/10.5281/zenodo.24766196)
[![Version DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24766197.svg)](https://doi.org/10.5281/zenodo.24766197)
[![unsolved-science PR #4079](https://img.shields.io/badge/unsolved--science-PR%20%234079-informational.svg)](https://github.com/Okidoki9903/unsolved-science/pull/4079)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

This repository resolves **Problem 9.2** (`\label{pr2}`) of Auel, Brussel, Garibaldi, and Vishne (*Open Problems on Central Simple Algebras*, *Transformation Groups* 16 (2011), 219–264; [arXiv:1006.3304v2](https://arxiv.org/abs/1006.3304v2)) **negatively for every composite integer $n \ge 4$**, backed by a standalone pure Lean 4 (`v4.36.0`) core formalization and an exact pure-stdlib symbolic verifier.

---

## Main Theorem

Let $n \ge 4$ be any composite integer, write $n = p m$ with $p$ prime and $m \ge 2$, and let $k$ be any field with $\mathrm{char}(k) \nmid n$ containing a primitive $n$ th root of unity $\xi$. Over either the iterated Laurent series field $F = k((t_1))((t_2))((t_3))((t_4))$ or the finitely generated field $F_0 = k(t_1,t_2,t_3,t_4)$, define the degree $n$ symbol algebras

$$A = (t_1, t_2)_n, \qquad B = (t_1^{-1} t_3^m, t_4)_n.$$

Then:
1. Both $A$ and $B$ are **division algebras** of degree $n$ (and period $n$).
2. Their tensor product satisfies the explicit matrix-algebra decomposition

$$A \otimes_F B \cong M_m\big((t_1, t_2 t_4^{-1})_n \otimes_F (t_3, t_4)_p\big) = M_m(D_{p,m}),$$

where $D_{p,m}$ is a division algebra of degree $p n$; consequently $\mathrm{ind}(A \otimes_F B) = p n < n^2$.
3. There exist **no** degree $n$ symbol algebras $A' = (a',b')$ and $B' = (c',d')$ sharing a common maximal subfield $K$ such that

$$A \otimes_F B \cong (a',b')_n \otimes_F (c',d')_n,$$

because any degree $n$ common maximal subfield $K$ splits both factors and hence splits $D_{p,m}$, forcing $p n \mid n$, which contradicts $p \ge 2$.

Thus the answer to Problem 9.2 is **NO** for every composite $n \ge 4$.

---

## Proof Summary

1. **Valuation Coset Separation Mod $n \mathbb{Z}^4$:** Using the rank $4$ lexicographic valuation $v : F^\times \to \mathbb{Z}^4$ with $v(t_i) = e_i$, any algebra whose basis weights inject modulo $n \mathbb{Z}^4$ and respect the shifted valuation law has a unique minimum-valuation term in any product, hence has no zero divisors. Injectivity holds for $w_A(a,b) = (a,b,0,0)$, $w_B(i,j) = (-i, 0, m i, j)$, and $w_D(a,b,c,d) = (a, b, m c, m d - b)$ across all $0 \le a,b,i,j < n$ and $0 \le c,d < p$.
2. **Tensor Factorization:** Setting $X_1 = u_1 \otimes 1$, $Y_1 = v_1 \otimes v_2^{-1}$, $Z = u_1 \otimes u_2$, and $W = 1 \otimes v_2$ inside $A \otimes_F B$ yields $A \otimes_F B \cong (t_1, t_2 t_4^{-1})_n \otimes_F (t_3^m, t_4)_n$.
3. **Orthogonal-Idempotent Matrix Reduction:** Inside the symbol algebra $C = (t_3^m, t_4)$ of degree $n = pm$, setting $s = t_3^{-1} Z^p$ with $s^m = 1$ and $\eta = \xi^p$ gives pairwise orthogonal idempotents
$$e_k = \frac{1}{m} \sum_{j=0}^{m-1} \eta^{-kj} s^j, \qquad C \cong M_m\big((t_3, t_4)_p\big)$$
via $U = Z e_0$ and $V = W^m e_0$.
4. **Degree-by-Degree Boundary:** $n=2$ is positive by Albert's theorem; $n=3$ is positive via Wedderburn's theorem and $(a, b^{-1})_3^{\otimes 2} \cong M_3((a,b)_3)$ when $F$ admits a cubic extension; composite $n \ge 4$ is refuted above; prime $n = p \ge 5$ remains open.

---

## Repository Contents

* [CentralSimpleAlgebras.lean](CentralSimpleAlgebras.lean) — Pure Lean 4 (`v4.36.0`) core formalization (1,264 lines, 279 declarations, zero external imports, standard axioms `[propext, Classical.choice, Quot.sound]` only).
* [verify_all.py](verify_all.py) — Independent pure-stdlib symbolic verifier performing exact arithmetic in $\mathbb{Q}(\zeta_n)[t_1^{\pm 1}, t_2^{\pm 1}, t_3^{\pm 1}, t_4^{\pm 1}]/(\Phi_n(\zeta_n))$ for composite $4 \le n \le 30$ and $n = 3$.
* [paper/csa_symbol_tensor_index.tex](paper/csa_symbol_tensor_index.tex) — Standalone LaTeX manuscript with the complete proof and 2010–2026 literature audit.
* `lean-toolchain`, `CITATION.cff`, `.zenodo.json`, `LICENSE` — Reproducibility and archival metadata.

## Reproducibility

```bash
lean CentralSimpleAlgebras.lean
python verify_all.py
```
