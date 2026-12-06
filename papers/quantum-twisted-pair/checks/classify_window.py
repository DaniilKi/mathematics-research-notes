"""Classification of twisted pairs (P,Q) in R_q with Y-degree(P) <= 2, Y-degree(Q) <= 3 and levels in a window.

Normal form of D_q: dict {(l,j): coeff} = sum coeff * u^l Y^j, product (l,j)(l',j') = q^(j l') (l+l', j+j').
Hypotheses used (all proved in the paper / NOTES): P in K[u][Y] (Lemma 2), Q has lowest level -1 at most (Lemma 2),
pi(P) = alpha*u, pi(Q) = theta/alpha*u^-1 (NOTES, Lemma A and level count), and WLOG alpha = 1 (scaling (P,Q) -> (cP, Q/c)).
Unknowns: P = u + sum_{0<=l<=HP} u^l (p_l1 Y + p_l2 Y^2)   [for l = 1 the u term is the alpha*u],
          Q = u^-1 (Y+theta)(1 + c1 Y + c2 Y^2) + sum_{0<=l<=HQ} u^l (q_l1 Y + q_l2 Y^2 + q_l3 Y^3).
Equations: coefficients of QP - qPQ - 1 (all levels, all Y-degrees) and the divisibility conditions G_k | (level -k of sigma P, sigma Q),
which by Lemma 1 are exactly membership of sigma P, sigma Q in A_q.  q is given as a rational number (generic proxy) or a root of unity.
Solved with sympy groebner over QQ (exact).  Usage: python classify_window.py q HP HQ
"""
import sys, itertools
import sympy as sp
from fractions import Fraction

def build(qv, HP, HQ, dom=sp.QQ):
    q = qv
    eps = 1 - q
    th = 1 / eps
    syms = []
    def S(name):
        s = sp.Symbol(name); syms.append(s); return s
    P = {(1, 0): sp.Integer(1)}
    for l in range(0, HP + 1):
        for j in (1, 2):
            P[(l, j)] = P.get((l, j), 0) + S(f"p{l}_{j}")
    c1, c2 = S("c1"), S("c2")
    # u^-1 (Y+theta)(1 + c1 Y + c2 Y^2)
    poly = sp.Poly((sp.Symbol('Y') + th) * (1 + c1 * sp.Symbol('Y') + c2 * sp.Symbol('Y')**2), sp.Symbol('Y'))
    Q = {}
    for (j,), c in poly.terms():
        Q[(-1, j)] = c
    for l in range(0, HQ + 1):
        for j in (1, 2, 3):
            Q[(l, j)] = Q.get((l, j), 0) + S(f"q{l}_{j}")
    return P, Q, syms

def mul(A, B, q):
    r = {}
    for (a, i), c in A.items():
        for (b, j), e in B.items():
            k = (a + b, i + j)
            r[k] = r.get(k, 0) + c * e * q ** (i * b)
    return r

def sigma(A, q):
    eps = 1 - q
    r = {}
    for (l, j), c in A.items():
        pol = {0: sp.Integer(1)}
        for i in range(j):
            new = {}
            for k, v in pol.items():
                new[k] = new.get(k, 0) + v
                new[k + 1] = new.get(k + 1, 0) - v * eps * q ** (-i)
            pol = new
        for k, v in pol.items():
            r[(l - k, j)] = r.get((l - k, j), 0) + c * v
    return r

def G(k, q, Y):
    th = 1 / (1 - q)
    return sp.prod([Y + th * q ** i for i in range(k)])

def equations(P, Q, q):
    Y = sp.Symbol('Y')
    eqs = []
    R = mul(Q, P, q)
    R2 = mul(P, Q, q)
    keys = set(R) | set(R2)
    for k in keys:
        e = sp.expand(R.get(k, 0) - q * R2.get(k, 0) - (1 if k == (0, 0) else 0))
        if e != 0: eqs.append(e)
    for X in (P, Q, sigma(P, q), sigma(Q, q)):
        lev = {}
        for (l, j), c in X.items():
            lev[l] = lev.get(l, 0) + c * Y ** j
        for l, f in lev.items():
            if l < 0:
                rem = sp.rem(sp.Poly(sp.expand(f), Y), sp.Poly(sp.expand(G(-l, q, Y)), Y))
                for c in rem.all_coeffs():
                    c = sp.expand(c)
                    if c != 0: eqs.append(c)
    return eqs

if __name__ == "__main__":
    qv = sp.Rational(sys.argv[1]) if sys.argv[1] not in ("i",) else sp.I
    HP, HQ = int(sys.argv[2]), int(sys.argv[3])
    print("q =", qv, " P levels 0..%d, Q levels -1..%d" % (HP, HQ))
    P, Q, syms = build(qv, HP, HQ)
    eqs = equations(P, Q, qv)
    print("unknowns", len(syms), "equations", len(eqs))
    dom = sp.QQ if qv != sp.I else sp.QQ_I
    gb = sp.groebner(eqs, *syms, order='grevlex', domain=dom)
    print("Groebner basis size", len(gb.exprs))
    # solutions
    sol = sp.solve(list(gb.exprs), syms, dict=True)
    print("solutions:", len(sol))
    for s in sol: print("  ", s)
