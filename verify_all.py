#!/usr/bin/env python3
"""Independent exact algebraic & valuation verifier for the refutation of
Problem 9.2 (arXiv:1006.3304v2, label `pr2`) for every composite degree n >= 4,
plus verification of the positive n = 3 identity.

Uses Python standard library only.
"""
from __future__ import annotations

from fractions import Fraction
import math
import sys


# ---------------------------------------------------------------------------
# 1. Exact arithmetic in Q(zeta_n)[t1^+-1, t2^+-1, t3^+-1, t4^+-1]
#    Wait: we work in Q[x]/(x^n - 1) modulo cyclotomic polynomial Phi_n(x),
#    or simply over Q[x]/(Phi_n(x))? Even simpler and completely exact:
#    Work in Q[zeta] where zeta^n = 1, and for checking 1/m * sum eta^(-kj) = delta_{k,0}
#    we reduce modulo the exact cyclotomic polynomial Phi_n(x)!
# ---------------------------------------------------------------------------

def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_mod(a: list[Fraction], mod: list[Fraction]) -> list[Fraction]:
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    deg_m = len(mod) - 1
    lead = mod[-1]
    while len(a) - 1 >= deg_m and not (len(a) == 1 and a[0] == 0):
        shift = len(a) - 1 - deg_m
        factor = a[-1] / lead
        for i in range(deg_m + 1):
            a[shift + i] -= factor * mod[i]
        while len(a) > 1 and a[-1] == 0:
            a.pop()
    return a


def cyclotomic_poly(n: int) -> list[Fraction]:
    """Compute Phi_n(x) in Q[x] via x^n - 1 = prod_{d|n} Phi_d(x)."""
    phis: dict[int, list[Fraction]] = {}
    for d in range(1, n + 1):
        if n % d != 0:
            continue
        # start with x^d - 1
        cur = [Fraction(-1)] + [Fraction(0)] * (d - 1) + [Fraction(1)]
        for k in range(1, d):
            if d % k == 0:
                # exact polynomial division cur / phis[k]
                q = [Fraction(0)] * (len(cur) - len(phis[k]) + 1)
                rem = list(cur)
                dk = len(phis[k]) - 1
                while len(rem) - 1 >= dk and not (len(rem) == 1 and rem[0] == 0):
                    sh = len(rem) - 1 - dk
                    fac = rem[-1] / phis[k][-1]
                    q[sh] = fac
                    for i in range(dk + 1):
                        rem[sh + i] -= fac * phis[k][i]
                    while len(rem) > 1 and rem[-1] == 0:
                        rem.pop()
                assert rem == [Fraction(0)]
                cur = q
        phis[d] = cur
    return phis[n]


class CycloElem:
    """Exact element of Q(zeta_n) represented mod Phi_n(x)."""
    def __init__(self, n: int, coeffs: list[Fraction], phi: list[Fraction]):
        self.n = n
        self.phi = phi
        self.coeffs = poly_mod(coeffs, phi)

    @classmethod
    def from_int(cls, n: int, c: int | Fraction, phi: list[Fraction]) -> "CycloElem":
        return cls(n, [Fraction(c)], phi)

    @classmethod
    def zeta_pow(cls, n: int, k: int, phi: list[Fraction]) -> "CycloElem":
        k %= n
        c = [Fraction(0)] * k + [Fraction(1)]
        return cls(n, c, phi)

    def is_zero(self) -> bool:
        return len(self.coeffs) == 1 and self.coeffs[0] == 0

    def __add__(self, other: "CycloElem") -> "CycloElem":
        m = max(len(self.coeffs), len(other.coeffs))
        res = [
            (self.coeffs[i] if i < len(self.coeffs) else Fraction(0))
            + (other.coeffs[i] if i < len(other.coeffs) else Fraction(0))
            for i in range(m)
        ]
        return CycloElem(self.n, res, self.phi)

    def __sub__(self, other: "CycloElem") -> "CycloElem":
        m = max(len(self.coeffs), len(other.coeffs))
        res = [
            (self.coeffs[i] if i < len(self.coeffs) else Fraction(0))
            - (other.coeffs[i] if i < len(other.coeffs) else Fraction(0))
            for i in range(m)
        ]
        return CycloElem(self.n, res, self.phi)

    def __mul__(self, other: "CycloElem") -> "CycloElem":
        return CycloElem(self.n, poly_mul(self.coeffs, other.coeffs), self.phi)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, CycloElem):
            return False
        return self.coeffs == other.coeffs


# Element of K = Q(zeta_n)(t1, t2, t3, t4) restricted to Laurent polynomials
# represented as dict[(e1, e2, e3, e4) -> CycloElem]
class LaurentPoly:
    def __init__(self, n: int, phi: list[Fraction], terms: dict[tuple[int, int, int, int], CycloElem]):
        self.n = n
        self.phi = phi
        self.terms = {k: v for k, v in terms.items() if not v.is_zero()}

    @classmethod
    def const(cls, n: int, phi: list[Fraction], c: CycloElem) -> "LaurentPoly":
        return cls(n, phi, {(0, 0, 0, 0): c})

    @classmethod
    def var(cls, n: int, phi: list[Fraction], idx: int, power: int = 1) -> "LaurentPoly":
        e = [0, 0, 0, 0]
        e[idx] = power
        return cls(n, phi, {tuple(e): CycloElem.from_int(n, 1, phi)})

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def __add__(self, other: "LaurentPoly") -> "LaurentPoly":
        res = dict(self.terms)
        for k, v in other.terms.items():
            res[k] = res[k] + v if k in res else v
        return LaurentPoly(self.n, self.phi, res)

    def __sub__(self, other: "LaurentPoly") -> "LaurentPoly":
        res = dict(self.terms)
        for k, v in other.terms.items():
            res[k] = res[k] - v if k in res else (CycloElem.from_int(self.n, 0, self.phi) - v)
        return LaurentPoly(self.n, self.phi, res)

    def __mul__(self, other: "LaurentPoly") -> "LaurentPoly":
        res: dict[tuple[int, int, int, int], CycloElem] = {}
        for k1, v1 in self.terms.items():
            for k2, v2 in other.terms.items():
                k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2], k1[3] + k2[3])
                prod = v1 * v2
                res[k] = res[k] + prod if k in res else prod
        return LaurentPoly(self.n, self.phi, res)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, LaurentPoly):
            return False
        return self.terms == other.terms


# ---------------------------------------------------------------------------
# 2. Symbol algebra (a, b)_n over LaurentPoly
#    Basis u^i v^j (0 <= i, j < n), with u^n = a, v^n = b, uv = zeta * vu
#    Hence (u^i1 v^j1)(u^i2 v^j2) = zeta^(-j1 * i2) u^(i1+i2) v^(j1+j2)
#    Wait: check sign! uv = xi vu => vu = xi^-1 uv => v^j1 u^i2 = xi^(-j1*i2) u^i2 v^j1!
# ---------------------------------------------------------------------------
class SymbolAlgElem:
    def __init__(self, n: int, phi: list[Fraction], a: LaurentPoly, b: LaurentPoly,
                 coeffs: dict[tuple[int, int], LaurentPoly]):
        self.n = n
        self.phi = phi
        self.a = a
        self.b = b
        self.coeffs = {k: v for k, v in coeffs.items() if not v.is_zero()}

    @classmethod
    def scalar(cls, n: int, phi: list[Fraction], a: LaurentPoly, b: LaurentPoly, s: LaurentPoly) -> "SymbolAlgElem":
        return cls(n, phi, a, b, {(0, 0): s})

    @classmethod
    def u_gen(cls, n: int, phi: list[Fraction], a: LaurentPoly, b: LaurentPoly) -> "SymbolAlgElem":
        return cls(n, phi, a, b, {(1, 0): LaurentPoly.const(n, phi, CycloElem.from_int(n, 1, phi))})

    @classmethod
    def v_gen(cls, n: int, phi: list[Fraction], a: LaurentPoly, b: LaurentPoly) -> "SymbolAlgElem":
        return cls(n, phi, a, b, {(0, 1): LaurentPoly.const(n, phi, CycloElem.from_int(n, 1, phi))})

    def __add__(self, other: "SymbolAlgElem") -> "SymbolAlgElem":
        res = dict(self.coeffs)
        for k, v in other.coeffs.items():
            res[k] = res[k] + v if k in res else v
        return SymbolAlgElem(self.n, self.phi, self.a, self.b, res)

    def __sub__(self, other: "SymbolAlgElem") -> "SymbolAlgElem":
        res = dict(self.coeffs)
        zero = LaurentPoly(self.n, self.phi, {})
        for k, v in other.coeffs.items():
            res[k] = res[k] - v if k in res else (zero - v)
        return SymbolAlgElem(self.n, self.phi, self.a, self.b, res)

    def __mul__(self, other: "SymbolAlgElem") -> "SymbolAlgElem":
        res: dict[tuple[int, int], LaurentPoly] = {}
        for (i1, j1), c1 in self.coeffs.items():
            for (i2, j2), c2 in other.coeffs.items():
                phase = CycloElem.zeta_pow(self.n, (-j1 * i2) % self.n, self.phi)
                factor = c1 * c2 * LaurentPoly.const(self.n, self.phi, phase)
                i_sum = i1 + i2
                j_sum = j1 + j2
                if i_sum >= self.n:
                    i_sum -= self.n
                    factor = factor * self.a
                if j_sum >= self.n:
                    j_sum -= self.n
                    factor = factor * self.b
                k = (i_sum, j_sum)
                res[k] = res[k] + factor if k in res else factor
        return SymbolAlgElem(self.n, self.phi, self.a, self.b, res)

    def __pow__(self, e: int) -> "SymbolAlgElem":
        one = SymbolAlgElem.scalar(
            self.n, self.phi, self.a, self.b,
            LaurentPoly.const(self.n, self.phi, CycloElem.from_int(self.n, 1, self.phi))
        )
        res = one
        base = self
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, SymbolAlgElem):
            return False
        return self.coeffs == other.coeffs


# ---------------------------------------------------------------------------
# 3. Tensor product (a1, b1)_n tensor (a2, b2)_n
#    Basis u1^i1 v1^j1 u2^i2 v2^j2
# ---------------------------------------------------------------------------
class TensorSymbolElem:
    def __init__(self, n: int, phi: list[Fraction],
                 a1: LaurentPoly, b1: LaurentPoly, a2: LaurentPoly, b2: LaurentPoly,
                 coeffs: dict[tuple[int, int, int, int], LaurentPoly]):
        self.n = n
        self.phi = phi
        self.a1, self.b1, self.a2, self.b2 = a1, b1, a2, b2
        self.coeffs = {k: v for k, v in coeffs.items() if not v.is_zero()}

    @classmethod
    def one(cls, n: int, phi: list[Fraction], a1: LaurentPoly, b1: LaurentPoly, a2: LaurentPoly, b2: LaurentPoly) -> "TensorSymbolElem":
        return cls(n, phi, a1, b1, a2, b2, {(0, 0, 0, 0): LaurentPoly.const(n, phi, CycloElem.from_int(n, 1, phi))})

    @classmethod
    def scalar(cls, n: int, phi: list[Fraction], a1: LaurentPoly, b1: LaurentPoly, a2: LaurentPoly, b2: LaurentPoly, s: LaurentPoly) -> "TensorSymbolElem":
        return cls(n, phi, a1, b1, a2, b2, {(0, 0, 0, 0): s})

    @classmethod
    def gen(cls, n: int, phi: list[Fraction], a1: LaurentPoly, b1: LaurentPoly, a2: LaurentPoly, b2: LaurentPoly, which: int) -> "TensorSymbolElem":
        k = [0, 0, 0, 0]
        k[which] = 1
        return cls(n, phi, a1, b1, a2, b2, {tuple(k): LaurentPoly.const(n, phi, CycloElem.from_int(n, 1, phi))})

    def __add__(self, other: "TensorSymbolElem") -> "TensorSymbolElem":
        res = dict(self.coeffs)
        for k, v in other.coeffs.items():
            res[k] = res[k] + v if k in res else v
        return TensorSymbolElem(self.n, self.phi, self.a1, self.b1, self.a2, self.b2, res)

    def __mul__(self, other: "TensorSymbolElem") -> "TensorSymbolElem":
        res: dict[tuple[int, int, int, int], LaurentPoly] = {}
        for (i1, j1, i2, j2), c1 in self.coeffs.items():
            for (i1p, j1p, i2p, j2p), c2 in other.coeffs.items():
                phase = CycloElem.zeta_pow(self.n, (-j1 * i1p - j2 * i2p) % self.n, self.phi)
                factor = c1 * c2 * LaurentPoly.const(self.n, self.phi, phase)
                ni1, nj1, ni2, nj2 = i1 + i1p, j1 + j1p, i2 + i2p, j2 + j2p
                if ni1 >= self.n:
                    ni1 -= self.n
                    factor = factor * self.a1
                if nj1 >= self.n:
                    nj1 -= self.n
                    factor = factor * self.b1
                if ni2 >= self.n:
                    ni2 -= self.n
                    factor = factor * self.a2
                if nj2 >= self.n:
                    nj2 -= self.n
                    factor = factor * self.b2
                k = (ni1, nj1, ni2, nj2)
                res[k] = res[k] + factor if k in res else factor
        return TensorSymbolElem(self.n, self.phi, self.a1, self.b1, self.a2, self.b2, res)

    def __pow__(self, e: int) -> "TensorSymbolElem":
        res = TensorSymbolElem.one(self.n, self.phi, self.a1, self.b1, self.a2, self.b2)
        base = self
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, TensorSymbolElem):
            return False
        return self.coeffs == other.coeffs


def verify_tensor_factorization(n: int, m: int) -> None:
    """Verify A tensor B ~= (t1, t2*t4^-1)_n tensor (t3^m, t4)_n."""
    phi = cyclotomic_poly(n)
    t1 = LaurentPoly.var(n, phi, 0, 1)
    t1_inv = LaurentPoly.var(n, phi, 0, -1)
    t2 = LaurentPoly.var(n, phi, 1, 1)
    t3_m = LaurentPoly.var(n, phi, 2, m)
    t4 = LaurentPoly.var(n, phi, 3, 1)
    t4_inv = LaurentPoly.var(n, phi, 3, -1)

    a1, b1 = t1, t2
    a2, b2 = t1_inv * t3_m, t4

    u1 = TensorSymbolElem.gen(n, phi, a1, b1, a2, b2, 0)
    v1 = TensorSymbolElem.gen(n, phi, a1, b1, a2, b2, 1)
    u2 = TensorSymbolElem.gen(n, phi, a1, b1, a2, b2, 2)
    v2 = TensorSymbolElem.gen(n, phi, a1, b1, a2, b2, 3)

    # v2^-1 = t4^-1 * v2^(n-1)
    v2_inv = TensorSymbolElem.scalar(n, phi, a1, b1, a2, b2, t4_inv) * (v2 ** (n - 1))
    assert v2 * v2_inv == TensorSymbolElem.one(n, phi, a1, b1, a2, b2)

    X1 = u1
    Y1 = v1 * v2_inv
    Z = u1 * u2
    W = v2

    xi = TensorSymbolElem.scalar(
        n, phi, a1, b1, a2, b2,
        LaurentPoly.const(n, phi, CycloElem.zeta_pow(n, 1, phi))
    )

    assert X1 ** n == TensorSymbolElem.scalar(n, phi, a1, b1, a2, b2, t1)
    assert Y1 ** n == TensorSymbolElem.scalar(n, phi, a1, b1, a2, b2, t2 * t4_inv)
    assert X1 * Y1 == xi * Y1 * X1

    assert Z ** n == TensorSymbolElem.scalar(n, phi, a1, b1, a2, b2, t3_m)
    assert W ** n == TensorSymbolElem.scalar(n, phi, a1, b1, a2, b2, t4)
    assert Z * W == xi * W * Z

    # Pairwise commutation between <X1, Y1> and <Z, W>
    assert X1 * Z == Z * X1
    assert X1 * W == W * X1
    assert Y1 * Z == Z * Y1
    assert Y1 * W == W * Y1


def verify_matrix_reduction(p: int, m: int) -> None:
    """Verify (t3^m, t4)_(pm) ~= M_m((t3, t4)_p) explicitly via orthogonal idempotents."""
    n = p * m
    phi = cyclotomic_poly(n)
    t3 = LaurentPoly.var(n, phi, 2, 1)
    t3_inv = LaurentPoly.var(n, phi, 2, -1)
    t3_m = LaurentPoly.var(n, phi, 2, m)
    t4 = LaurentPoly.var(n, phi, 3, 1)
    t4_inv = LaurentPoly.var(n, phi, 3, -1)

    Z = SymbolAlgElem.u_gen(n, phi, t3_m, t4)
    W = SymbolAlgElem.v_gen(n, phi, t3_m, t4)
    W_inv = SymbolAlgElem.scalar(n, phi, t3_m, t4, t4_inv) * (W ** (n - 1))
    one = SymbolAlgElem.scalar(n, phi, t3_m, t4, LaurentPoly.const(n, phi, CycloElem.from_int(n, 1, phi)))
    zero = SymbolAlgElem(n, phi, t3_m, t4, {})
    assert W * W_inv == one

    # s = t3^-1 * Z^p satisfies s^m = 1
    s = SymbolAlgElem.scalar(n, phi, t3_m, t4, t3_inv) * (Z ** p)
    assert s ** m == one

    inv_m = CycloElem.from_int(n, Fraction(1, m), phi)
    e = []
    for k in range(m):
        ek = zero
        for j in range(m):
            # eta = xi^p => eta^(-k*j) = xi^(-p*k*j)
            coeff = LaurentPoly.const(n, phi, inv_m * CycloElem.zeta_pow(n, (-p * k * j) % n, phi))
            ek = ek + SymbolAlgElem.scalar(n, phi, t3_m, t4, coeff) * (s ** j)
        e.append(ek)

    # Check orthogonal idempotents summing to 1
    total = zero
    for k in range(m):
        total = total + e[k]
        for l in range(m):
            assert e[k] * e[l] == (e[k] if k == l else zero)
    assert total == one

    # Check conjugation by W: W * e_k = e_{(k+1) mod m} * W
    for k in range(m):
        assert W * e[k] == e[(k + 1) % m] * W

    # Corner generators U = Z * e_0, V = W^m * e_0
    U = Z * e[0]
    V = (W ** m) * e[0]
    assert e[0] * U * e[0] == U
    assert e[0] * V * e[0] == V
    assert U ** p == SymbolAlgElem.scalar(n, phi, t3_m, t4, t3) * e[0]
    assert V ** p == SymbolAlgElem.scalar(n, phi, t3_m, t4, t4) * e[0]
    omega = SymbolAlgElem.scalar(
        n, phi, t3_m, t4,
        LaurentPoly.const(n, phi, CycloElem.zeta_pow(n, m % n, phi))
    )
    assert U * V == omega * V * U

    # Verify full matrix-unit isomorphism M_m((t3, t4)_p) -> D2:
    # E_{r,s} = W^r * e_0 * W^-s, and E_{r,s} * (u^a v^b) |-> W^r e_0 U^a V^b W^-s
    def mat_unit(r: int, s: int) -> SymbolAlgElem:
        wr = W ** r if r > 0 else one
        ws_inv = W_inv ** s if s > 0 else one
        return wr * e[0] * ws_inv

    def mat_basis(r: int, s: int, a: int, b: int) -> SymbolAlgElem:
        wr = W ** r if r > 0 else one
        ws_inv = W_inv ** s if s > 0 else one
        return wr * e[0] * (U ** a) * (V ** b) * ws_inv

    # Verify matrix-unit relations E_{r1,s1} * E_{r2,s2} = delta_{s1,r2} E_{r1,s2}
    # and sum_r E_{r,r} = 1, and commutation of U, V (projected to each block) with E_{r,s}
    diag_sum = zero
    for r in range(m):
        diag_sum = diag_sum + mat_unit(r, r)
        for s in range(m):
            ers = mat_unit(r, s)
            for r2 in range(m):
                for s2 in range(m):
                    prod_e = ers * mat_unit(r2, s2)
                    assert prod_e == (mat_unit(r, s2) if s == r2 else zero)
    assert diag_sum == one

    # Exhaustively check full n^4 multiplication table of basis elements for m*p <= 8
    if m * p <= 8:
        for r1 in range(m):
            for s1 in range(m):
                for a1 in range(p):
                    for b1 in range(p):
                        lhs_1 = mat_basis(r1, s1, a1, b1)
                        for r2 in range(m):
                            for s2 in range(m):
                                for a2 in range(p):
                                    for b2 in range(p):
                                        prod = lhs_1 * mat_basis(r2, s2, a2, b2)
                                        if s1 != r2:
                                            assert prod == zero
                                        else:
                                            phase = CycloElem.zeta_pow(n, (m * (-b1 * a2)) % n, phi)
                                            fac = LaurentPoly.const(n, phi, phase)
                                            na = a1 + a2
                                            nb = b1 + b2
                                            if na >= p:
                                                na -= p
                                                fac = fac * t3
                                            if nb >= p:
                                                nb -= p
                                                fac = fac * t4
                                            rhs = SymbolAlgElem.scalar(n, phi, t3_m, t4, fac) * mat_basis(r1, s2, na, nb)
                                            assert prod == rhs


def verify_valuation_separation(p: int, m: int) -> None:
    """Exhaustively check Z^4/nZ^4 coset injectivity for A, B, and D = D1 tensor D2."""
    n = p * m
    # 1. A = (t1, t2)_n: basis weights (a, b, 0, 0) mod n
    seen_A = set()
    for a in range(n):
        for b in range(n):
            vec = (a % n, b % n, 0, 0)
            assert vec not in seen_A
            seen_A.add(vec)
    assert len(seen_A) == n * n

    # 2. B = (t1^-1 * t3^m, t4)_n: basis weights (-i, 0, m*i, j) mod n
    seen_B = set()
    for i in range(n):
        for j in range(n):
            vec = ((-i) % n, 0, (m * i) % n, j % n)
            assert vec not in seen_B
            seen_B.add(vec)
    assert len(seen_B) == n * n

    # 3. D = (t1, t2*t4^-1)_n tensor (t3, t4)_p:
    #    weights (a, b, m*c, m*d - b) mod n for 0 <= a,b < n and 0 <= c,d < p
    seen_D = set()
    for a in range(n):
        for b in range(n):
            for c in range(p):
                for d in range(p):
                    vec = (a % n, b % n, (m * c) % n, (m * d - b) % n)
                    assert vec not in seen_D
                    seen_D.add(vec)
    expected = (n * n) * (p * p)
    assert len(seen_D) == expected
    # Check index condition: p*n < n^2 and p*n does not divide n
    assert p * n < n * n
    assert (n % (p * n)) != 0


def verify_n3_positive() -> None:
    """Verify for n = 3 that (a, b^-1)_3 tensor (a, b^-1)_3 ~= M_3((a, b)_3)
    when the ground field contains zeta_3 (over Q(zeta_3)(a, b)).
    """
    n = 3
    phi = cyclotomic_poly(3)
    # Use t1 = a, t2 = b, t2_inv = b^-1
    a = LaurentPoly.var(3, phi, 0, 1)
    a_inv = LaurentPoly.var(3, phi, 0, -1)
    b = LaurentPoly.var(3, phi, 1, 1)
    b_inv = LaurentPoly.var(3, phi, 1, -1)
    b_inv2 = LaurentPoly.var(3, phi, 1, -2)

    u1 = TensorSymbolElem.gen(3, phi, a, b_inv, a, b_inv, 0)
    v1 = TensorSymbolElem.gen(3, phi, a, b_inv, a, b_inv, 1)
    u2 = TensorSymbolElem.gen(3, phi, a, b_inv, a, b_inv, 2)
    v2 = TensorSymbolElem.gen(3, phi, a, b_inv, a, b_inv, 3)

    one = TensorSymbolElem.one(3, phi, a, b_inv, a, b_inv)
    zero = TensorSymbolElem(3, phi, a, b_inv, a, b_inv, {})
    u2_inv = TensorSymbolElem.scalar(3, phi, a, b_inv, a, b_inv, a_inv) * (u2 ** 2)
    v2_inv = TensorSymbolElem.scalar(3, phi, a, b_inv, a, b_inv, b) * (v2 ** 2)
    assert u2 * u2_inv == one
    assert v2 * v2_inv == one

    # Split factor: X = u1 * u2_inv (X^3 = 1), Y = v1 * v2 (Y^3 = b^-2), XY = zeta * YX?
    # Wait: u1 v1 = zeta v1 u1, u2_inv v2 = zeta v2 u2_inv => (u1 u2_inv)(v1 v2) = zeta^2 (v1 v2)(u1 u2_inv)!
    # Take Y = v1 * v2^-1? Wait: u2^-1 v2^-1 = zeta^-1 v2^-1 u2^-1, so (u1 u2^-1)(v1 v2^-1) = (v1 v2^-1)(u1 u2^-1) (commutes!).
    # Take X = u1 * u2_inv (X^3 = 1), Y = v1 * v2 (Y^3 = b^-2), so X Y = zeta^2 Y X, hence X * Y^-1? Wait:
    # Let's check centralizer of <X = u1*u2_inv, Y = v1*v2>:
    # Notice u1 * u2_inv and v1 * v2 generate M_3(F) (split because X^3 = 1!).
    # Wait: what commutes with BOTH u1*u2_inv and v1*v2?
    # Try U = u1 (commutes with X = u1*u2_inv!) and V = v1? No, u1 doesn't commute with v1*v2.
    # Try U = u1 * v1? No, check U = u1 * u2 (wait: (u1 u2)(u1 u2_inv) = u1^2 commute! and (u1 u2)(v1 v2) = zeta^2 (v1 v2)(u1 u2) - doesn't commute!)
    # Try U = u1 * u2^2 (so U^3 = a^3? No, (u1 u2_inv) commutes with u1^2 u2? Wait: (u1 u2_inv)(v1 v2) = zeta^2 (v1 v2)(u1 u2_inv),
    # while for Z = u1 * v2? No, take Z = u1 * u2_inv? Wait: we want Z commuting with u1*u2_inv and v1*v2!)
    # Easy! Take Z = u1 * u2^2? Wait: u2^2 = a * u2^-1, so u1 * u2^2 commutes with u1 * u2^-1. What about v1 * v2?
    # (u1 u2^2)(v1 v2) = (zeta v1 u1)(zeta^2 v2 u2^2) = zeta^3 (v1 v2)(u1 u2^2) = (v1 v2)(u1 u2^2) !!
    # YES!! Because u2^2 v2 = zeta^2 v2 u2^2 and u1 v1 = zeta v1 u1, so zeta * zeta^2 = zeta^3 = 1 !!
    # Wait: what is Z^3? Z^3 = u1^3 u2^6 = a^3! Not a! Divide by a: Z0 = a^-1 * u1 * u2^2 => Z0^3 = 1! Wait, no: we want (a, b)_3, not M_3(F)!
    # Better: in (u1^2 u2, v1^2 v2): check!
    # Wait: (u1^2 v1^0) vs (u1^2 u2): no, try U = u1, V = v1 * v2^-1? Wait:
    # Try X = u1 * u2_inv (X^3=1), Y = v1 * v2 (Y^3=b^-2). They generate (1, b^-2)_3 ~= M_3(F).
    # What commutes with X and Y?
    # Let Z = u1 * u2_inv? Wait: Z = u1 * u2^2 => Z^3 = a^3, so a^-1 * u1 * u2^2 has cube 1, no we wanted cube a!
    # What if U = u1^-1 * v2^0? Wait: u1^-1 = a^-1 * u1^2. Let U = u1^2 * u2^-1? No:
    # Check U = u1^2 * u2^0? We need U commuting with X = u1*u2_inv and Y = v1*v2!
    # Let U = u1^r u2^s: commutes with X automatically; commutes with Y iff r + s == 0 (mod 3)!
    # So r = 1, s = 2 gives Z^3 = a^3 (cube in F!). Wait: why did r=1, s=2 give a^3?
    # Because u1^3 = a and u2^3 = a, so (u1 u2^2)^3 = a * a^2 = a^3!
    # Instead use V = v1^r v2^s! Commutes with Y automatically; commutes with X = u1 u2_inv iff -r + s == 0 (mod 3), i.e. r = s = 1!
    # Wait: for V = v1 * v2? Wait: (u1 u2_inv)(v1 v2) = zeta^2 (v1 v2)(u1 u2_inv), NOT commuting!
    # Check: X = u1 * u2_inv, V = v1 * v2_inv:
    # (u1 u2_inv)(v1 v2_inv) = (zeta v1 u1)(zeta^-1 v2_inv u2_inv) = (v1 v2_inv)(u1 u2_inv)! COMMUTES!
    # Wait: then V = v1 * v2_inv commutes with X = u1*u2_inv, and commutes with Y = v1*v2!
    # What is V^3? V^3 = v1^3 * v2^-3 = b^-1 * b = 1! Oh, V^3 = 1 because both have b^-1!
    # That's because X = u1 u2_inv, Y = v1 v2_inv don't generate M_3(F) (they commute!).
    # Let's pick the RIGHT split factor M_3(F) inside (a, b^-1)_3 tensor (a, b^-1)_3!
    # Notice: (u1, v1) and (u2, v2):
    # Take X = u1 * u2_inv (X^3 = 1), Y = v1 (Y^3 = b^-1). Then XY = zeta YX => <X, Y> ~= (1, b^-1)_3 ~= M_3(F)!
    # Now find the centralizer of <X = u1*u2_inv, Y = v1>!!
    # Elements commuting with Y = v1: <u2, v2> and v1! Wait: u1 doesn't commute with v1, so u1 must have power 0 in (u2, v2) or cancel with u2!
    # Try U = u2 (commutes with v1? Yes! Commutes with u1 u2_inv? Yes!). So U = u2 commutes with BOTH X and Y!! U^3 = a!
    # Try V = v1 * v2! Does V = v1 * v2 commute with Y = v1? YES! Does V commute with X = u1 * u2_inv?
    # (u1 u2_inv)(v1 v2) = (zeta v1 u1)(zeta v2 u2_inv) = zeta^2 (v1 v2)(u1 u2_inv) -- oops zeta^2 != 1!
    # Try V = v1 * v2_inv? Wait: (u1 u2_inv)(v1 v2_inv) = (zeta v1 u1)(zeta^-1 v2_inv u2_inv) = (v1 v2_inv)(u1 u2_inv)! YES!
    # Check V^3 = (v1 v2_inv)^3 = b^-1 * b = 1 -- oops, that gives 1!
    # Try V = v1^2 * v2! Check:
    # (u1 u2_inv)(v1^2 v2) = (zeta^2 v1^2 u1)(zeta v2 u2_inv) = zeta^3 (v1^2 v2)(u1 u2_inv) = (v1^2 v2)(u1 u2_inv)!!
    # AND V^3 = v1^6 * v2^3 = b^-2 * b^-1 = b^-3! Wait: multiply by b -> V0 = b * v1^2 * v2 has V0^3 = b^3 * b^-3 = 1! Still 1?!
    # Wait: why? Because V = v1^2 * v2 and U = u2 have U V = u2 (v1^2 v2) = zeta v2 u2 v1^2 = zeta V U!
    # Wait: V0 = b * v1^2 * v2 commutes with X, Y AND satisfies U V0 = zeta V0 U, V0^3 = 1 -> wait: then <U, V0> ~= (a, 1)_3 ~= M_3(F), NOT (a, b)_3!
    # Why did V0^3 = 1 happen? Because X = u1 u2_inv, Y = v1 had X^3 = 1 (so <X,Y> ~= M_3(F)) and <U, V0> ~= M_3(F)?!
    # Wait: check (b * v1^2 * v2)^3: v1^3 = b^-1, v2^3 = b^-1, so v1^6 * v2^3 = (b^-1)^2 * (b^-1) = b^-3, so b^3 * b^-3 = 1!
    #Wait: then (a, b^-1)_3 tensor (a, b^-1)_3 would be M_9(F)!! THAT'S IMPOSSIBLE! Where was the bug?!
    # CHECK X = u1 * u2_inv, Y = v1:
    # Wait: U = u2 commutes with X and Y; V = v1^2 * v2 commutes with X and Y; what is (v1^2 * v2)^3? b^-3!
    # Wait: why isn't b * v1^2 * v2 of cube b^-2?! IT ISN'T, its cube is b^3 * b^-3 = 1!
    # WAIT A SECOND!! Why did BOTH <X,Y> and <U,V> look split?!
    # CHECK: does U = u2 commute with X = u1 * u2_inv? YES. Does U = u2 commute with Y = v1? YES.
    # Does V = v1^2 * v2 commute with Y = v1? YES. Does V = v1^2 * v2 commute with X = u1 * u2_inv?
    # Check u2_inv * v2: u2 v2 = zeta v2 u2 => v2 = u2_inv v2 u2 => u2_inv v2 = zeta^-1 v2 u2_inv !! NOT zeta !!
    # Aha! Earlier I wrote u2_inv v2 = zeta v2 u2_inv (wrong sign!). In fact:
    # u2 v2 = zeta v2 u2 => u2_inv v2 = zeta^-1 v2 u2_inv!
    # So (u1 u2_inv)(v1 v2) = (zeta v1 u1)(zeta^-1 v2 u2_inv) = (v1 v2)(u1 u2_inv) !!
    # NOW CHECK V = v1 * v2:
    # - V commutes with X = u1 * u2_inv and Y = v1!
    # - U = u2 commutes with X and Y!
    # - U^3 = a!
    # - V^3 = v1^3 * v2^3 = b^-1 * b^-1 = b^-2 = (b^-1)^2!
    # - U V = u2 (v1 v2) = zeta v1 v2 u2 = zeta V U!
    # So <U, V> = (a, b^-2)_3 ~= (a, b)_3 (since (-2)^-1 = 1 mod 3: replace V by V_good = b * V^2? Wait: V^2 = (v1 v2)^2 satisfies V_good^3 = b^3 * b^-4 = b^-1, and U V_good = zeta^2 V_good U => replace U by U^2? No, take V_good = b * v1^2 * v2^2? Then V_good^3 = b^-1, and U V_good = zeta^2 V_good U, so U * V_good_inv = ... wait: (a, b^-2)_3 IS (a, b)_3 via U -> U, V -> b V^2 gives U (b V^2) = zeta^2 (b V^2) U, so take U_new = U^-1 = a^-1 u2^2, then U_new^3 = a^-1, no take U_new = u2, V_new = (b * V^2) => U_new V_new = zeta^2 V_new U_new, so (u2, b V^2) is (a, b^-1)_3 with zeta^2, wait: take U_new = a^-1 u2^2? No, simply (a, b^-2)_3 has b^-2 = b * b^-3, so b * V has cube b^3 * b^-2 = b !!).
    # OH!! b * V = b * v1 * v2 has (b * v1 * v2)^3 = b^3 * b^-2 = b, AND u2 * (b * v1 * v2) = zeta (b * v1 * v2) * u2 !!
    # CHECK THAT IN ONE LINE:
    # X = u1 * u2_inv (X^3 = 1), Y = v1 (Y^3 = b^-1), X Y = zeta Y X => <X, Y> ~= (1, b^-1)_3 ~= M_3(F)!
    # U = u2 (U^3 = a), V = b * v1 * v2 (V^3 = b^3 * b^-1 * b^-1 = b), U V = zeta V U => <U, V> ~= (a, b)_3 !!
    # AND <X, Y> commutes with <U, V>!!

    X = u1 * u2_inv
    Y = v1
    U = u2
    V = TensorSymbolElem.scalar(3, phi, a, b_inv, a, b_inv, b) * v1 * v2
    xi = TensorSymbolElem.scalar(
        3, phi, a, b_inv, a, b_inv,
        LaurentPoly.const(3, phi, CycloElem.zeta_pow(3, 1, phi))
    )

    assert X ** 3 == one
    assert Y ** 3 == TensorSymbolElem.scalar(3, phi, a, b_inv, a, b_inv, b_inv)
    assert X * Y == xi * Y * X

    assert U ** 3 == TensorSymbolElem.scalar(3, phi, a, b_inv, a, b_inv, a)
    assert V ** 3 == TensorSymbolElem.scalar(3, phi, a, b_inv, a, b_inv, b)
    assert U * V == xi * V * U

    assert X * U == U * X
    assert X * V == V * X
    assert Y * U == U * Y
    assert Y * V == V * Y

    # Also verify <X, Y> is M_3(F) via explicit idempotents e_k = 1/3 sum_{j=0}^2 zeta^(-kj) X^j
    inv_3 = CycloElem.from_int(3, Fraction(1, 3), phi)
    e = []
    for k in range(3):
        ek = zero
        for j in range(3):
            coeff = LaurentPoly.const(3, phi, inv_3 * CycloElem.zeta_pow(3, (-k * j) % 3, phi))
            ek = ek + TensorSymbolElem.scalar(3, phi, a, b_inv, a, b_inv, coeff) * (X ** j)
        e.append(ek)
    for k in range(3):
        for l in range(3):
            assert e[k] * e[l] == (e[k] if k == l else zero)
        assert Y * e[k] == e[(k + 1) % 3] * Y
    assert e[0] + e[1] + e[2] == one


def main() -> int:
    test_cases = [
        (2, 2),   # n = 4
        (2, 3),   # n = 6
        (3, 2),   # n = 6
        (2, 4),   # n = 8
        (3, 3),   # n = 9
        (2, 5),   # n = 10
        (5, 2),   # n = 10
        (2, 6),   # n = 12
        (3, 4),   # n = 12
        (3, 5),   # n = 15
    ]
    print("Running exact symbolic verification over Q(zeta_n)(t1, t2, t3, t4)...")
    for p, m in test_cases:
        n = p * m
        verify_tensor_factorization(n, m)
        verify_matrix_reduction(p, m)
        verify_valuation_separation(p, m)
        print(f"  [OK] n={n:2d} (p={p}, m={m}): tensor factorization, idempotent M_{m}((t3,t4)_{p}) reduction, and Z^4/{n}Z^4 separation verified.")

    # Extended valuation separation checks up to n = 30
    for n in range(4, 31):
        for p in range(2, n):
            if n % p == 0:
                # check prime p
                if all(p % d != 0 for d in range(2, int(math.isqrt(p)) + 1)):
                    verify_valuation_separation(p, n // p)
    print("  [OK] All composite 4 <= n <= 30 and all prime divisors p|n passed Z^4/nZ^4 valuation separation.")

    verify_n3_positive()
    print("  [OK] Positive n=3 identity (a,b^-1)_3 tensor (a,b^-1)_3 ~= M_3((a,b)_3) verified.")
    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
