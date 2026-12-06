"""Independent exact check of the (2,3) twisted pair  P, Q  in A_q = K<u,v | v u - q u v = 1>.

Coefficient field: Q(zeta_n) for n given (q = zeta_n), or Q (q rational, not 0, 1).
Exact arithmetic only (Fractions, reduction modulo the cyclotomic polynomial).

Part 1 (direct, PBW basis u^i v^j, rule v u = q u v + 1): builds Y = uv - theta, P, Q as polynomials
        in u and v and checks  Q P - q P Q = 1.
Part 2 (normal form sum u^l f_l(Y), rule Y u = q u Y): checks the same identity, the exact Y-degrees (2,3),
        the divisibility criterion  G_k | (coefficient of u^{-k})  for P, Q, sigma P, sigma Q,
        and that sigma(v) fails the criterion (v is not in R_q).
Prints PASS or FAIL; exits non-zero on failure.
"""
import sys
from fractions import Fraction as Fr
import sympy as sp

X = sp.symbols('x')


def make_field(n, qrat):
    if n:
        phi = [Fr(int(c)) for c in reversed(sp.Poly(sp.cyclotomic_poly(n, X), X).all_coeffs())]
        d = len(phi) - 1
    else:
        phi, d = None, 1

    class F:
        __slots__ = ('c',)

        def __init__(s, c):
            if isinstance(c, (int, Fr)):
                c = [Fr(c)]
            c = [Fr(a) for a in c]
            if phi is None:
                c = [c[0]] if c else [Fr(0)]
            else:
                while len(c) > d:
                    top = c.pop()
                    if top:
                        for i in range(d):
                            c[len(c) - d + i] -= top * phi[i]
                c = c + [Fr(0)] * (d - len(c))
            s.c = tuple(c)

        def __add__(s, o):
            return F([a + b for a, b in zip(s.c, o.c)])

        def __sub__(s, o):
            return F([a - b for a, b in zip(s.c, o.c)])

        def __neg__(s):
            return F([-a for a in s.c])

        def __mul__(s, o):
            if phi is None:
                return F([s.c[0] * o.c[0]])
            r = [Fr(0)] * (2 * d - 1)
            for i, a in enumerate(s.c):
                if a:
                    for j, b in enumerate(o.c):
                        r[i + j] += a * b
            return F(r)

        def iszero(s):
            return all(a == 0 for a in s.c)

        def inv(s):
            if phi is None:
                return F([1 / s.c[0]])
            p = sum(sp.Rational(a.numerator, a.denominator) * X**i for i, a in enumerate(s.c))
            ph = sum(sp.Rational(a.numerator, a.denominator) * X**i for i, a in enumerate(phi))
            r = sp.Poly(sp.invert(p, ph, X), X)
            co = [Fr(int(a.p), int(a.q)) for a in reversed(r.all_coeffs())]
            return F(co)

        def __eq__(s, o):
            return s.c == o.c

        def __hash__(s):
            return hash(s.c)

    one, zero = F(1), F(0)
    q = F([0, 1]) if n else F(qrat)
    if n == 1 or (n and d == 1):  # n=1,2: x = -1 mod phi handled by reduction
        q = F([0, 1]) if d > 1 else F(-1 if n == 2 else 1)
    return F, one, zero, q


def run(n, qrat, params):
    F, one, zero, q = make_field(n, qrat)
    qinv = q.inv()
    eps = one - q
    theta = eps.inv()
    assert not eps.iszero()
    # order of q (n for roots of unity)
    if n:
        w = one
        for k in range(1, n + 1):
            w = w * q
            if w == one:
                assert k == n
                break

    def qpow(k):
        r, b = one, (q if k >= 0 else qinv)
        for _ in range(abs(k)):
            r = r * b
        return r

    def qint(i):
        r, t = zero, one
        for _ in range(i):
            r, t = r + t, t * q
        return r

    def addto(r, k, v):
        w = r.get(k, zero) + v
        if w.iszero():
            r.pop(k, None)
        else:
            r[k] = w

    def add(a, b, c=one):
        r = dict(a)
        for k, v in b.items():
            addto(r, k, c * v)
        return r

    # ---------- Part 1: PBW ----------
    cache = {}

    def vb_ua(b, a):
        if (b, a) in cache:
            return cache[(b, a)]
        if b == 0:
            r = {(a, 0): one}
        else:
            r = {}
            for (aa, bb), c in vb_ua(b - 1, a).items():
                addto(r, (aa, bb + 1), c * qpow(aa))
                if aa > 0:
                    addto(r, (aa - 1, bb), c * qint(aa))
        cache[(b, a)] = r
        return r

    def mul(A, B):
        r = {}
        for (a, b), c in A.items():
            for (c2, d2), e in B.items():
                for (i, j), co in vb_ua(b, c2).items():
                    addto(r, (a + i, j + d2), c * e * co)
        return r

    ONE = {(0, 0): one}
    U = {(1, 0): one}
    V = {(0, 1): one}
    Yel = add(mul(U, V), ONE, -theta)
    Ypow = [ONE]
    for _ in range(5):
        Ypow.append(mul(Ypow[-1], Yel))

    def poly(coefs):
        r = {}
        for (l, j), c in coefs.items():
            r = add(r, mul({(l, 0): one}, Ypow[j]), c)
        return r

    # ---------- Part 2: normal form ----------
    def nmul(A, B):
        r = {}
        for (a, b), c in A.items():
            for (c2, d2), e in B.items():
                addto(r, (a + c2, b + d2), c * e * qpow(b * c2))
        return r

    def sigma(A):
        r = {}
        for (l, j), c in A.items():
            # prod_{i<j} (1 - eps q^{-i} u^{-1}) as polynomial in w=u^{-1}
            pol = {0: one}
            for i in range(j):
                new = {}
                for k, v in pol.items():
                    addto(new, k, v)
                    addto(new, k + 1, -(v * eps * qpow(-i)))
                pol = new
            for k, v in pol.items():
                addto(r, (l - k, j), c * v)
        return r

    def prem_divisible(f, g):
        """f, g: lists low->high of field elements; g monic. True iff g | f."""
        f = list(f)
        dg = len(g) - 1
        while f and f[-1].iszero():
            f.pop()
        while len(f) - 1 >= dg and f:
            cc = f[-1]
            for i in range(dg + 1):
                f[len(f) - 1 - dg + i] = f[len(f) - 1 - dg + i] - cc * g[i]
            while f and f[-1].iszero():
                f.pop()
        return not f

    def G(k):
        g = [one]
        for i in range(k):  # multiply by (Y + theta q^i)
            r0 = theta * qpow(i)
            new = [zero] * (len(g) + 1)
            for a, c in enumerate(g):
                new[a + 1] = new[a + 1] + c
                new[a] = new[a] + c * r0
            g = new
        return g

    def in_Aq(A):
        levels = {}
        for (l, j), c in A.items():
            levels.setdefault(l, {})[j] = c
        for l, pj in levels.items():
            if l < 0:
                top = max(pj)
                f = [pj.get(j, zero) for j in range(top + 1)]
                if not prem_divisible(f, G(-l)):
                    return False
        return True

    def ydeg(A):
        return max(j for (_, j) in A) if A else -1

    ok = True
    for (b_, t_) in params:
        beta, t = F(b_), F(t_)
        binv = beta.inv()
        # Part 1
        P = poly({(1, 0): one, (1, 1): beta * t, (0, 1): -(beta * qinv), (1, 2): beta})
        Q = add(V, poly({(0, 1): -theta - q * t, (1, 1): q * q * binv, (0, 2): -(one + q),
                         (1, 2): q * q * t, (1, 3): q * q}))
        r1 = add(add(mul(Q, P), mul(P, Q), -q), ONE, -one)
        # Part 2
        Pn = {(1, 0): one, (1, 1): beta * t, (0, 1): -(beta * qinv), (1, 2): beta}
        Pn = {k: v for k, v in Pn.items() if not v.iszero()}
        Qn = {(-1, 0): theta, (-1, 1): one, (0, 1): -theta - q * t, (1, 1): q * q * binv,
              (0, 2): -(one + q), (1, 2): q * q * t, (1, 3): q * q}
        # v = u^{-1}(Y + theta)
        Qn = {k: v for k, v in Qn.items() if not v.iszero()}
        r2 = add(add(nmul(Qn, Pn), nmul(Pn, Qn), -q), {(0, 0): one}, -one)
        degs = (ydeg(Pn), ydeg(Qn))
        mem = [in_Aq(Pn), in_Aq(Qn), in_Aq(sigma(Pn)), in_Aq(sigma(Qn))]
        vnf = {(-1, 0): theta, (-1, 1): one}
        vnotin = in_Aq(vnf) and (not in_Aq(sigma(vnf)))
        good = (not r1) and (not r2) and degs == (2, 3) and all(mem) and vnotin
        print(f"  n={n or 'Q'} beta={b_} t={t_}: PBW identity {'ok' if not r1 else 'FAIL'}, "
              f"normal-form identity {'ok' if not r2 else 'FAIL'}, Y-degrees {degs}, "
              f"P,Q,sP,sQ in A_q {mem}, v in A_q and sigma(v) not {vnotin}")
        ok = ok and good
    return ok


if __name__ == "__main__":
    ok = True
    params = [(1, 0), (2, 3), (Fr(-3, 5), Fr(7, 2)), (5, -1)]
    for n in [2, 3, 4, 5, 6, 7, 8, 10, 12]:
        print("q = primitive root of unity of order", n)
        ok = run(n, None, params) and ok
    for qr in [Fr(2), Fr(-3, 7)]:
        print("q rational, not a root of unity:", qr)
        ok = run(0, qr, params) and ok
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)
