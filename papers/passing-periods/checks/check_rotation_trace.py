"""Item 15: exact check of the rotation-twisted trace on A_1(Q(zeta_m)) for m = 2,3,4,5,6,12.
A = sum c_{a,p} u^a D^p (normal order, [D,u]=1), sigma(u)=zeta u, sigma(D)=zeta^-1 D,
T(u^a D^p) = [a=p] r^p p!,  r = zeta/(1-zeta).   (m=2: r=-1/2, the trace of Lemma 4.)
Checks: (1) T(1)=1; (2) T(AB)=T(B sigma(A)) on random pairs; (3) T([P,Q])=0 for random sigma-invariant P
(all monomials with a-p = 0 mod m) and random Q; (4) control: P=D has T([D,u])=1 != 0 (D not invariant);
(5) the principal-part hypothesis example: u^3 D^15 is invariant for m | 12.
Field arithmetic: fmpq_poly modulo the cyclotomic polynomial (python-flint), exact."""
import random, sys
from fractions import Fraction
from math import comb, factorial
from flint import fmpq_poly, fmpq
random.seed(12345)
X = fmpq_poly([0, 1])
def cyclo(m):
    # Phi_m via x^m - 1 = prod Phi_d
    P = fmpq_poly([-1] + [0] * (m - 1) + [1])
    for dd in range(1, m):
        if m % dd == 0: P = P // cyclo(dd)
    return P
class F:
    __slots__ = ("p",)
    PHI = None
    def __init__(s, p): s.p = p % F.PHI if not isinstance(p, int) else fmpq_poly([p]) % F.PHI
    def __add__(s, o): return F(s.p + o.p)
    def __sub__(s, o): return F(s.p - o.p)
    def __mul__(s, o): return F(s.p * o.p)
    def iszero(s): return s.p == 0
    def inv(s):
        g, a, b = s.p.xgcd(F.PHI)  # a*p + b*PHI = g (constant)
        assert g.degree() == 0
        return F(a * (1 / g[0]))
def Fi(c): return F(fmpq_poly([c]))
def fpow(z, n):
    r = Fi(1)
    for _ in range(n): r = r * z
    return r
def mul(A, B):
    C = {}
    for (a, p), c1 in A.items():
        for (b, q), c2 in B.items():
            cc = c1 * c2
            for t in range(0, min(p, b) + 1):
                coef = comb(p, t) * (factorial(b) // factorial(b - t))
                key = (a + b - t, p + q - t)
                v = cc * Fi(coef)
                C[key] = C[key] + v if key in C else v
    return {k: v for k, v in C.items() if not v.iszero()}
def add(A, B, sgn=1):
    C = dict(A)
    for k, v in B.items():
        w = v if sgn == 1 else Fi(0) - v
        C[k] = C[k] + w if k in C else w
    return {k: v for k, v in C.items() if not v.iszero()}
def run(m):
    F.PHI = cyclo(m)
    zeta = F(X); zinv = fpow(zeta, m - 1)
    assert (zeta * zinv - Fi(1)).iszero()
    om = Fi(1) - zeta
    r = zeta * om.inv()
    def sigma(A): return {(a, p): c * (fpow(zeta, (a - p) % m)) for (a, p), c in A.items()}
    def T(A):
        s = Fi(0)
        for (a, p), c in A.items():
            if a == p: s = s + c * fpow(r, p) * Fi(factorial(p))
        return s
    def rnd(maxo, maxd, inv=False):
        A = {}
        for _ in range(random.randint(1, 7)):
            a, p = random.randint(0, maxd), random.randint(0, maxo)
            if inv:
                a = p + m * ((a - p) // m)
                if a < 0: a += m * (1 + (-a) // m)
            A[(a, p)] = A.get((a, p), Fi(0)) + F(fmpq_poly([random.randint(-5, 5), random.randint(-5, 5)]))
        return {k: v for k, v in A.items() if not v.iszero()}
    assert T({(0, 0): Fi(1)}).p == 1
    for _ in range(60):
        A, B = rnd(4, 6), rnd(4, 6)
        assert (T(mul(A, B)) - T(mul(B, sigma(A)))).iszero(), "twisted trace identity"
    for _ in range(60):
        P, Q = rnd(5, 7, inv=True), rnd(5, 7)
        assert (sigma(P) == P) or all((sigma(P)[k] - P[k]).iszero() for k in P)
        comm = add(mul(P, Q), mul(Q, P), -1)
        assert T(comm).iszero(), "T([P,Q]) != 0 for invariant P"
    D = {(0, 1): Fi(1)}; u = {(1, 0): Fi(1)}
    assert (T(add(mul(D, u), mul(u, D), -1)) - Fi(1)).iszero()   # [D,u]=1, T=1; D not invariant for m>=2
    u3D15 = {(3, 15): Fi(1)}
    inv = all((a - p) % m == 0 for (a, p) in u3D15)
    if m == 3:
        P3 = {(3, 15): Fi(1), (7, 4): Fi(1)}     # shifts -12 and +3, both = 0 mod 3; (7+4) odd: not reflection invariant
        assert all((a - p) % 3 == 0 for (a, p) in P3) and any((a + p) % 2 for (a, p) in P3)
        assert all((sigma(P3)[k] - P3[k]).iszero() for k in P3)
        for _ in range(60):
            Q = rnd(6, 9)
            assert T(add(mul(P3, Q), mul(Q, P3), -1)).iszero()
        print("m=3: P = u^3 D^15 + u^7 D^4 is sigma_zeta-invariant, not reflection invariant; T([P,Q]) = 0 for 60 random Q")
    print("m=%2d  r=%s  trace identity (60 pairs) ok; T([P,Q])=0 for 60 invariant P (all shifts = 0 mod m) ok; u^3D^15 invariant: %s"
          % (m, str(r.p), inv))
for m in (2, 3, 4, 5, 6, 12): run(m)
print("rows: m=2 r=-1/2 reproduces Lemma 4")
print("PASS")
