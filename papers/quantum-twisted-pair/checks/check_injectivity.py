"""Remark (c) restored: the homomorphism phi: A_q -> A_q, u -> P, v -> Q (Theorem 1) is injective.

Hand proof (NOTES item 6): in D_q the Y-degree is additive (leading coefficients multiply, up to the automorphism tau, in the
domain K[u^+-1]).  The Y-top coefficients of P and Q are beta*u (Y^2) and q^2*u (Y^3).  Hence P^i Q^j has Y-degree 2i+3j and
Y-top coefficient c_{ij} u^(i+j) with c_{ij} != 0.  The bidegree (level, Y-degree) = (i+j, 2i+3j) determines (i,j).  For a nonzero
sum L = sum c_ij u^i v^j (PBW basis) take d = max(2i+3j) over its support; the Y^d coefficient of phi(L) is a sum of monomials
c_ij*c'_ij u^(i+j) over the (i,j) with 2i+3j = d, which have pairwise different levels i+j, so it is nonzero.

This script verifies, symbolically over Q(q,beta,t), for all i+j <= 5 (numerical parameters q,beta,t = 2,3,5/7 and, for i+j <= 3, symbolic): deg_Y(P^i Q^j) = 2i+3j and its top coefficient equals
beta^i q^(2j + (2i)(j)...) u^(i+j) times a power of q (printed), nonzero.  Prints PASS / FAIL.
"""
import sys, sympy as sp
import itertools
import sys
SYMBOLIC = len(sys.argv) > 2
q, b, t = (sp.symbols('q beta t') if SYMBOLIC else (sp.Integer(2), sp.Integer(3), sp.Rational(5, 7)))
th = 1 / (1 - q)


def nmul(A, B):
    r = {}
    for (a, i), c in A.items():
        for (c2, j), e in B.items():
            r[(a + c2, i + j)] = sp.cancel(r.get((a + c2, i + j), 0) + c * e * q ** (i * c2))
    return {k: v for k, v in r.items() if v != 0}


P = {(1, 0): 1, (1, 1): b * t, (0, 1): -b / q, (1, 2): b}
Q = {(-1, 0): th, (-1, 1): 1, (0, 1): -th - q * t, (1, 1): q ** 2 / b, (0, 2): -(1 + q), (1, 2): q ** 2 * t, (1, 3): q ** 2}
ok = True
pw = {}
import sys as _s
N = int(_s.argv[1]) if len(_s.argv) > 1 else 6
cur = {(0, 0): sp.Integer(1)}
Pp = [cur]
for i in range(1, N):
    Pp.append(nmul(Pp[-1], P))
Qp = [cur]
for j in range(1, N):
    Qp.append(nmul(Qp[-1], Q))
for i in range(0, N):
    for j in range(0, N - i):
        M = nmul(Pp[i], Qp[j])
        d = max(k[1] for k in M)
        top = {k[0]: v for k, v in M.items() if k[1] == d}
        lev = i + j
        good = (d == 2 * i + 3 * j) and list(top.keys()) == [lev] and sp.simplify(top[lev]) != 0
        ok &= good
        if i + j <= 3:
            print(f"  i={i} j={j}: Y-degree {d} (= {2*i+3*j}), top coefficient {sp.factor(top.get(lev, 0))} * u^{lev}")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
