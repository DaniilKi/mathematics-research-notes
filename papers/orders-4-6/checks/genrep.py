"""Generic-exponent representation of differential and pseudodifferential operators (hardening pass, 6 Dec 2026).
An operator T is a dict {s: c_s(k)} with c_s a rational function of k over Q (class RF), meaning T . z^k = sum_s c_s(k) z^(k+s).
Composition substitutes k -> k+s.  Used by indep_global.py and indep_local.py.  Exact (python-flint fmpq_poly)."""
from flint import fmpq_poly, fmpq

K1 = fmpq_poly([0, 1])
ONE = fmpq_poly([1]); ZERO = fmpq_poly([0])

class RF:
    """rational function num/den in k over Q, reduced, den monic"""
    __slots__ = ('n', 'd')
    def __init__(self, n, d=ONE):
        if d == ZERO: raise ZeroDivisionError
        g = n.gcd(d)
        if g.degree() > 0: n = n // g; d = d // g
        lc = d[d.degree()]
        if lc != 1: n = n / lc; d = d / lc
        self.n, self.d = n, d
    def __add__(self, o): return RF(self.n * o.d + o.n * self.d, self.d * o.d)
    def __sub__(self, o): return RF(self.n * o.d - o.n * self.d, self.d * o.d)
    def __mul__(self, o): return RF(self.n * o.n, self.d * o.d)
    def scale(self, c): return RF(self.n * c, self.d)
    def shift(self, s):
        a = fmpq_poly([s, 1]); return RF(self.n(a), self.d(a))
    def iszero(self): return self.n == ZERO
    def deg(self): return self.n.degree() - self.d.degree()
    def lead(self): return self.n[self.n.degree()] / self.d[self.d.degree()]
    def __eq__(self, o): return self.n == o.n and self.d == o.d

def clean(T): return {s: c for s, c in T.items() if not c.iszero()}
def oadd(A, B, c=1):
    H = dict(A)
    for s, f in B.items():
        g = f.scale(fmpq(c))
        H[s] = H[s] + g if s in H else g
    return clean(H)
def omul(A, B):
    H = {}
    for s, b in B.items():
        for s2, a in A.items():
            t = a.shift(s) * b
            H[s + s2] = H[s + s2] + t if (s + s2) in H else t
    return clean(H)
def ocomm(Q, P): return oadd(omul(Q, P), omul(P, Q), -1)
def opow(A, e):
    R = {0: RF(ONE)}
    for _ in range(e): R = omul(R, A)
    return R
def oscale(A, c): return clean({s: f.scale(fmpq(c)) for s, f in A.items()})
def oeq(A, B): return clean(oadd(A, B, -1)) == {}
ID = {0: RF(ONE)}

