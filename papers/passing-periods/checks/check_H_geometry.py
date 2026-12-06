"""Exact check of hypothesis (H) and of the constant c = -27/5488 on the cubic H = y(y-2)(y-3).

Setting (research/astra-dec05/cubic-descent/IRREGULAR_GLOBAL_ORDERS.md, ORDER15_QUANTUM_PERIOD.md):
  V = (H')^-1 d_y + (H')^-3,   u = (27 H - 20)/(14 sqrt 7),   D = (14 sqrt 7/27) V,   L = u^2 - 1.
Over Q(sqrt 7) (exact arithmetic, own implementation) with s = y - y_e a local source coordinate at each
critical point y_e = (5 -+ sqrt 7)/3 we verify
  (i)   H(y_e) = (20 +- 14 sqrt 7)/27, i.e. u(y_e) = +-1; [D,u] = 1 ([V,H] = 1);
  (ii)  ord_s(u - e) = 2 and ord_s(L) = 2;
  (iii) V(s^n g) = s^(n-3) * (unit with constant term 1/H''(y_e)^3 + n*0): V lowers the valuation by at most 3,
        exactly 3 for every n;
  (iv)  L^3 D^2 s^n = c s^n + O(s^(n+1)) with c = -27/5488 at both marks, for every integer n: the
        coefficient of s^0 in s^-n L^3 D^2 s^n is a polynomial in n of degree <= 2, checked at 7 values
        of n (so identically); hence K = L^3 D^2 - c maps s^n k[[s]] into s^(n+1) k[[s]] for all n.
Prints parameters and PASS/FAIL."""
import sys
from fractions import Fraction as Fr

class Q7:
    """a + b*sqrt(7), a,b rational"""
    __slots__ = ("a", "b")
    def __init__(self, a=0, b=0):
        self.a, self.b = Fr(a), Fr(b)
    def __add__(s, o):
        o = o if isinstance(o, Q7) else Q7(o)
        return Q7(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return Q7(-s.a, -s.b)
    def __sub__(s, o):
        o = o if isinstance(o, Q7) else Q7(o)
        return Q7(s.a - o.a, s.b - o.b)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        o = o if isinstance(o, Q7) else Q7(o)
        return Q7(s.a * o.a + 7 * s.b * o.b, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def inv(s):
        nrm = s.a * s.a - 7 * s.b * s.b
        return Q7(s.a / nrm, -s.b / nrm)
    def __truediv__(s, o):
        o = o if isinstance(o, Q7) else Q7(o)
        return s * o.inv()
    def __eq__(s, o):
        o = o if isinstance(o, Q7) else Q7(o)
        return s.a == o.a and s.b == o.b
    def iszero(s): return s.a == 0 and s.b == 0
    def __repr__(s): return f"({s.a} + {s.b}*sqrt7)"

NT = 40  # series truncation (terms s^0 .. s^NT-1)

def ser(lst): return [x if isinstance(x, Q7) else Q7(x) for x in (list(lst) + [0] * NT)[:NT]]
def sadd(f, g): return [x + y for x, y in zip(f, g)]
def ssub(f, g): return [x - y for x, y in zip(f, g)]
def sscal(f, c): return [x * c for x in f]
def smul(f, g):
    r = [Q7() for _ in range(NT)]
    for i, x in enumerate(f):
        if x.iszero(): continue
        for j, y in enumerate(g):
            if i + j >= NT: break
            r[i + j] = r[i + j] + x * y
    return r
def sder(f): return [f[i + 1] * (i + 1) for i in range(NT - 1)] + [Q7()]
def sinv(f):
    assert not f[0].iszero()
    r = [Q7() for _ in range(NT)]
    r[0] = f[0].inv()
    for k in range(1, NT):
        acc = Q7()
        for i in range(1, k + 1): acc = acc + f[i] * r[k - i]
        r[k] = -(acc * r[0])
    return r
def shift_left(f, m):  # divide by s^m, require first m coeffs zero
    assert all(x.iszero() for x in f[:m]), "valuation too small"
    return f[m:] + [Q7()] * m

ok = True
def fail(msg):
    global ok; ok = False; print("FAIL:", msg)

r7 = Q7(0, 1)
c_target = Fr(-27, 5488)
for e, ye in ((1, Q7(Fr(5, 3), Fr(-1, 3))), (-1, Q7(Fr(5, 3), Fr(1, 3)))):
    print(f"--- mark e = {e:+d}, critical point y_e = (5 {'-' if e==1 else '+'} sqrt7)/3")
    # H(y_e + s) = (y)(y-2)(y-3) as a series in s
    Y = ser([ye, 1]); Y2 = ser([ye - 2, 1]); Y3 = ser([ye - 3, 1])
    H = smul(smul(Y, Y2), Y3)
    Hp = sder(H)
    assert Hp[0].iszero(), "y_e is not critical"
    Hval = H[0]
    u_e = (Hval * 27 - 20) / (r7 * 14)
    print("  H(y_e) =", Hval, "  u(y_e) =", u_e)
    if not (u_e == e): fail("branch value")
    u = sscal(ssub(sscal(H, 27), ser([20])), (r7 * 14).inv())
    um = ssub(u, ser([e]))
    ordu = next(i for i, x in enumerate(um) if not x.iszero())
    L = ssub(smul(u, u), ser([1]))
    ordL = next(i for i, x in enumerate(L) if not x.iszero())
    print("  ord_s(u-e) =", ordu, "  ord_s(L) =", ordL)
    if ordu != 2 or ordL != 2: fail("valuation of u-e or L")
    H2 = Hp[1]
    print("  H''(y_e) =", H2)
    q = shift_left(Hp, 1)           # H' = s q(s), q(0) = H''(y_e)
    iq = sinv(q)                    # 1/q
    iq3 = smul(smul(iq, iq), iq)
    def V_apply(g, expo):
        """V(s^expo * g) = s^(expo-3) * gnew, gnew a power series:
        s^3 [ (expo*g/s + g') * (iq/s) + g*iq^3/s^3 ] = s*(expo*g + s*g')*iq + g*iq^3"""
        inner = sadd(sscal(g, expo), [Q7()] + sder(g)[:NT - 1])      # expo*g + s*g'
        t1 = [Q7()] + smul(inner, iq)[:NT - 1]                        # s * inner * iq
        return sadd(t1, smul(g, iq3))
    one = ser([1])
    kk = Q7(0, 14) / 27   # 14 sqrt7 / 27
    for nn in range(-3, 4):
        g1 = V_apply(one, nn)                     # V s^nn = s^(nn-3) g1
        if not (g1[0] == (H2.inv() * H2.inv() * H2.inv())):
            fail(f"leading coeff of V s^n at n={nn}")
        g2 = V_apply(g1, nn - 3)                  # V^2 s^nn = s^(nn-6) g2
        lcoef = shift_left(L, 2)                  # L = s^2 * lcoef
        L3 = smul(smul(lcoef, lcoef), lcoef)      # L^3 = s^6 L3
        val = sscal(smul(L3, g2), kk * kk)        # L^3 D^2 s^n = s^n * val(s)
        if not (val[0] == Q7(c_target)):
            fail(f"c at e={e}, n={nn}: {val[0]}")
    print("  V s^n = s^(n-3)*(1/H''^3 + O(s)): valuation drops by exactly 3 (n=-3..3)")
    print("  L^3 D^2 s^n = c s^n + O(s^(n+1)),  c =", val[0], " for n=-3..3 (degree<=2 in n: identically)")
print("c = -27/5488 at both marks:", "PASS" if ok else "FAIL")
print("[D,u] = (14 sqrt7/27)*(27/(14 sqrt7)) [V,H] = (H')^-1 H' = 1")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
