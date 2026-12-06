"""Second, independent check of  Q P - q P Q = 1  (Theorem 1 (2)) by a different method.

Representation of A_q on K[x]:  u = multiplication by x,  v = Jackson q-derivative
   (D_q f)(x) = (f(x) - f(q x)) / ((1-q) x),   so  v x^k = [k]_q x^{k-1}.
Check: v u - q u v = 1 on every monomial.  In this representation  Y = uv - theta  acts diagonally,
   Y x^k = ([k]_q - theta) x^k = -theta q^k x^k   (theta = 1/(1-q)).
P and Q are then explicit operators and the identity is tested on x^0..x^N.
No normal-form multiplication in A_q or D_q is used (unlike check_pair.py, check_generic.py, pbw_expand.py).
The representation is faithful for q not a root of unity; at roots of unity it is not, so there it is only
a consistency test (the PBW and normal-form computations are the proofs).
Fields: Q(q,beta,t) symbolic;  Q with q=-3/7, 2;  Q(zeta_n) for n=2..8 (own reduction modulo the cyclotomic polynomial).
Prints PASS / FAIL, exit status 1 on failure.
"""
import sys
import sympy as sp
from fractions import Fraction as Fr

z = sp.Symbol('z')


class Cyc:
    """element of Q[z]/(Phi_n(z)) as a tuple of Fractions; n = 0: plain Q (length-1 tuple)."""
    n = 0
    phi = None   # list of Fractions, low -> high, monic
    d = 1

    def __init__(s, e):
        if isinstance(e, Cyc):
            s.c = e.c
            return
        if isinstance(e, (int, Fr)):
            c = [Fr(e)]
        elif isinstance(e, sp.Basic) and e == z:
            c = [Fr(0), Fr(1)]
        elif isinstance(e, sp.Basic):
            c = [Fr(int(e.p), int(e.q))]
        else:
            c = [Fr(a) for a in e]
        if Cyc.n:
            while len(c) > Cyc.d:
                top = c.pop()
                if top:
                    for i in range(Cyc.d):
                        c[len(c) - Cyc.d + i] -= top * Cyc.phi[i]
            c += [Fr(0)] * (Cyc.d - len(c))
        s.c = tuple(c)

    def __add__(s, o): o = Cyc._c(o); return Cyc([a + b for a, b in zip(s.c, o.c)])
    __radd__ = __add__
    def __sub__(s, o): o = Cyc._c(o); return Cyc([a - b for a, b in zip(s.c, o.c)])
    def __rsub__(s, o): return Cyc._c(o) - s
    def __mul__(s, o):
        o = Cyc._c(o)
        r = [Fr(0)] * (2 * Cyc.d - 1)
        for i, a in enumerate(s.c):
            if a:
                for j, b in enumerate(o.c):
                    r[i + j] += a * b
        return Cyc(r)
    __rmul__ = __mul__
    def __neg__(s): return Cyc([-a for a in s.c])
    def __pow__(s, k):
        r = Cyc(1)
        for _ in range(k): r = r * s
        return r
    def inv(s):
        if Cyc.n == 0:
            return Cyc(1 / s.c[0])
        p = sum(sp.Rational(a.numerator, a.denominator) * z ** i for i, a in enumerate(s.c))
        ph = sum(sp.Rational(a.numerator, a.denominator) * z ** i for i, a in enumerate(Cyc.phi))
        r = sp.Poly(sp.invert(p, ph, z), z)
        return Cyc([Fr(int(a.p), int(a.q)) for a in reversed(r.all_coeffs())])
    def __truediv__(s, o): return s * Cyc._c(o).inv()
    def iszero(s): return all(a == 0 for a in s.c)
    @staticmethod
    def _c(o): return o if isinstance(o, Cyc) else Cyc(o)


def setup(n):
    Cyc.n = n
    if n:
        cp = sp.Poly(sp.cyclotomic_poly(n, z), z)
        Cyc.phi = [Fr(int(a)) for a in reversed(cp.all_coeffs())]
        Cyc.d = len(Cyc.phi) - 1
    else:
        Cyc.phi, Cyc.d = None, 1


def run(qv, bv, tv, N, label):
    one = Cyc(1)
    th = one / (one - qv)

    def U(f): return {k + 1: c for k, c in f.items()}

    def V(f):
        r = {}
        for k, c in f.items():
            if k > 0:
                qk = Cyc(0)
                for i in range(k): qk = qk + qv ** i
                r[k - 1] = r.get(k - 1, Cyc(0)) + c * qk
        return r

    def Yop(f): return {k: c * (-th * qv ** k) for k, c in f.items()}

    def add(*fs):
        r = {}
        for f in fs:
            for k, c in f.items(): r[k] = r.get(k, Cyc(0)) + c
        return r

    def sc(a, f): return {k: a * c for k, c in f.items()}

    qinv = one / qv

    def Pop(f):
        Y1 = Yop(f); Y2 = Yop(Y1)
        return add(U(f), sc(bv, add(sc(tv, U(Y1)), sc(-qinv, Y1))), sc(bv, U(Y2)))

    def Qop(f):
        Y1 = Yop(f); Y2 = Yop(Y1); Y3 = Yop(Y2)
        return add(V(f), sc(-th - qv * tv, Y1), sc(qv ** 2 / bv, U(Y1)),
                   sc(-(one + qv), Y2), sc(qv ** 2 * tv, U(Y2)), sc(qv ** 2, U(Y3)))

    ok = True
    for k in range(N + 1):
        f = {k: one}
        r0 = add(V(U(f)), sc(-qv, U(V(f))), sc(Cyc(-1), f))
        r = add(Qop(Pop(f)), sc(-qv, Pop(Qop(f))), sc(Cyc(-1), f))
        if any(not c.iszero() for c in r0.values()) or any(not c.iszero() for c in r.values()):
            ok = False
            print("  FAIL at x^%d" % k)
    print(f"  {label}: v u - q u v = 1 and QP-qPQ = 1 on x^0..x^{N}: {'ok' if ok else 'FAIL'}")
    return ok


ok = True
for n in range(2, 9):
    setup(n)
    for (bv, tv) in [(1, 0), (2, 3), (sp.Rational(-3, 5), sp.Rational(7, 2))]:
        ok &= run(Cyc(z), Cyc(bv), Cyc(tv), 9, f"q=zeta_{n}, beta={bv}, t={tv}")
setup(0)
for qq in (sp.Integer(2), sp.Rational(-3, 7)):
    for (bv, tv) in [(1, 0), (2, 3), (sp.Rational(-3, 5), sp.Rational(7, 2))]:
        ok &= run(Cyc(qq), Cyc(bv), Cyc(tv), 12, f"q={qq}, beta={bv}, t={tv}")
# symbolic q, beta, t (pure sympy, rational functions)
q, b, t = sp.symbols('q beta t')


class Sym(Cyc):
    pass


Cyc.n = 0
import types
def symrun(N):
    qv, bv, tv = q, b, t
    th = 1 / (1 - qv)
    def U(f): return {k + 1: c for k, c in f.items()}
    def V(f):
        r = {}
        for k, c in f.items():
            if k > 0: r[k - 1] = r.get(k - 1, 0) + c * sum(qv ** i for i in range(k))
        return r
    def Yop(f): return {k: c * (-th * qv ** k) for k, c in f.items()}
    def add(*fs):
        r = {}
        for f in fs:
            for k, c in f.items(): r[k] = r.get(k, 0) + c
        return r
    def sc(a, f): return {k: a * c for k, c in f.items()}
    def Pop(f):
        Y1 = Yop(f); Y2 = Yop(Y1)
        return add(U(f), sc(bv, add(sc(tv, U(Y1)), sc(-1 / qv, Y1))), sc(bv, U(Y2)))
    def Qop(f):
        Y1 = Yop(f); Y2 = Yop(Y1); Y3 = Yop(Y2)
        return add(V(f), sc(-th - qv * tv, Y1), sc(qv ** 2 / bv, U(Y1)), sc(-(1 + qv), Y2),
                   sc(qv ** 2 * tv, U(Y2)), sc(qv ** 2, U(Y3)))
    ok = True
    for k in range(N + 1):
        f = {k: sp.Integer(1)}
        r = add(Qop(Pop(f)), sc(-qv, Pop(Qop(f))), sc(-1, f))
        r0 = add(V(U(f)), sc(-qv, U(V(f))), sc(-1, f))
        for c in list(r.values()) + list(r0.values()):
            if sp.cancel(sp.together(c)) != 0: ok = False
    print(f"  symbolic q,beta,t: relation and identity on x^0..x^{N}: {'ok' if ok else 'FAIL'}")
    return ok
ok &= symrun(14)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
