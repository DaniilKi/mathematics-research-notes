"""Independent exact check (n = 1) of the bounded centre transfer determinant argument of paper 15.

Weyl algebra A = A_1(F_p), [D,x]=1, free of rank p^2 over its centre Z = F_p[X,Y], X=x^p, Y=D^p, with basis
x^i D^j, 0<=i,j<p (Bernstein weight w = i+j).  For v in A with v^p central we form the p^2 x p^2 matrix of left
multiplication L_v over Z (entries in F_p[X,Y]) and check
  (1) det L_v = (v^p)^(p^(2n-1)) = (v^p)^p   (here n = 1);
  (2) deg_{X,Y} det L_v <= p^(2n-1) deg v   (deg v = Bernstein degree);
  (3) the entry bound deg_{X,Y} m_ij <= (deg v + w_j - w_i)/p.
for p = 3, 5 and several v that are images of generators under automorphisms (so v^p is central), and for a
quotient v = a b^-1 with b central: det L_a / det L_b = (v^p)^p.
Uses sympy DomainMatrix over GF(p)[X,Y]. Prints parameters and PASS/FAIL.
"""
import sys, itertools
from math import comb
import sympy as sp
from sympy.polys.matrices import DomainMatrix

X, Y = sp.symbols('X Y')
ok = True

def ff(k, m):  # falling factorial k(k-1)...(k-m+1)
    r = 1
    for t in range(m): r *= (k - t)
    return r

def mul_mono(a, b, p):
    """(x^i1 D^j1)(x^i2 D^j2) = sum_m C(j1,m) ff(i2,m) x^(i1+i2-m) D^(j1+j2-m)  (mod p)."""
    (i1, j1), (i2, j2) = a, b
    out = {}
    for m in range(0, min(j1, i2) + 1):
        c = (comb(j1, m) * ff(i2, m)) % p
        if c:
            key = (i1 + i2 - m, j1 + j2 - m)
            out[key] = (out.get(key, 0) + c) % p
    return out

def mul(a, b, p):
    out = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            for k, c in mul_mono(ma, mb, p).items():
                out[k] = (out.get(k, 0) + ca * cb * c) % p
    return {k: v for k, v in out.items() if v}

def power(a, n, p):
    r = {(0, 0): 1}
    for _ in range(n): r = mul(r, a, p)
    return r

def to_centre(a, p):
    """Write a = sum Z-coeff * x^r D^s with r,s<p; return dict (r,s) -> poly in X,Y over GF(p)."""
    out = {}
    for (i, j), c in a.items():
        r, qi = i % p, i // p
        s, qj = j % p, j // p
        out[(r, s)] = out.get((r, s), 0) + c * X**qi * Y**qj
    return out

def matrix(a, p):
    basis = [(i, j) for i in range(p) for j in range(p)]
    idx = {b: n for n, b in enumerate(basis)}
    M = sp.zeros(p * p, p * p)
    for col, e in enumerate(basis):
        prod = mul(a, {e: 1}, p)
        for b, poly in to_centre(prod, p).items():
            M[idx[b], col] += poly
    return M, basis

def detGF(M, p):
    dom = sp.GF(p)[X, Y]
    return dom.to_sympy(DomainMatrix.from_Matrix(M).convert_to(dom).det())

def poly_p(e, p):
    if isinstance(e, sp.Poly): return e
    return sp.Poly(sp.expand(e), X, Y, modulus=p)

def bern_deg(a): return max(i + j for (i, j) in a)

def tot_deg(P): return P.total_degree() if not P.is_zero else -1

tests = {
    'x + D^2': {(1, 0): 1, (0, 2): 1},
    'D + x^2': {(0, 1): 1, (2, 0): 1},
    'x + D^3 + D': {(1, 0): 1, (0, 3): 1, (0, 1): 1},
}
for p in (3, 5):
    print("p =", p)
    for name, v in tests.items():
        M, basis = matrix(v, p)
        d = poly_p(detGF(M, p), p)
        vp = power(v, p, p)
        # v^p central: only monomials x^(p a) D^(p b)
        central = all(i % p == 0 and j % p == 0 for (i, j) in vp)
        cp = sum(c * X**(i // p) * Y**(j // p) for (i, j), c in vp.items())
        rhs = poly_p(cp ** p, p)
        print("  v =", name, "| v^p central:", central, "| deg v =", bern_deg(v), "| deg det =", tot_deg(d), "<= bound", p * bern_deg(v))
        if not central: ok = False; print("   FAIL not central")
        if d != rhs: ok = False; print("   FAIL det != (v^p)^p")
        if tot_deg(d) > p * bern_deg(v): ok = False; print("   FAIL degree bound")
        dv = bern_deg(v)
        for ci, (ri) in enumerate(basis):
            for ri2, rj in enumerate(basis):
                e = M[ri2, ci]
                if e != 0:
                    P = poly_p(e, p)
                    if p * tot_deg(P) > dv + sum(basis[ci]) - sum(basis[ri2]): ok = False; print("   FAIL entry bound"); break
    # quotient with central denominator b = x^p + D^p + 1
    a = tests['x + D^2']; b = {(p, 0): 1, (0, p): 1, (0, 0): 1}
    Ma, _ = matrix(a, p); Mb, _ = matrix(b, p)
    da, db = poly_p(detGF(Ma, p), p), poly_p(detGF(Mb, p), p)
    vp = power(a, p, p)
    cp = sum(c * X**(i // p) * Y**(j // p) for (i, j), c in vp.items())
    # v = a b^-1 with b central: v^p = a^p / b^p, b^p = (X+Y+1)^p
    if poly_p(db, p) != poly_p((X + Y + 1) ** (p * p), p): ok = False; print("   FAIL det L_b")
    if da != poly_p(cp ** p, p): ok = False; print("   FAIL det L_a for quotient test")
    print("  quotient a b^-1 (b central): det L_a / det L_b = (v^p)^p  with v^p = a^p / b^p: checked via det L_a = (a^p)^p, det L_b = b^(p^2)")
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
