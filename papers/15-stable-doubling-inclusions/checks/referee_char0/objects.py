"""Build the chart / interpolated objects of SECTION.md C.2-C.3 with lw.Ring (own code)."""
from fractions import Fraction as Fr


def h0_J(R):
    # h0 = 1 - 15/4 y^2 + 9/8 y^3 - 99/32 y^2 (y-2)^2 ; J = int_0^y h0
    y = lambda e, c: R.mono(0, e, c)
    # y^2 (y-2)^2 = y^4 - 4y^3 + 4y^2
    h0 = {}
    for e, c in [(0, 1), (2, Fr(-15, 4)), (3, Fr(9, 8)), (4, Fr(-99, 32)), (3, Fr(99 * 4, 32)), (2, Fr(-99 * 4, 32))]:
        h0 = R.add(h0, y(e, c))
    J = {}
    for k, v in h0.items():
        J = R.add(J, R.mono(0, k[1] + 1, Fr(v) / (k[1] + 1) if not R.p else v * pow(k[1] + 1, -1, R.p)))
    return h0, J


def build(R, lam, dlam, t=None, interp=False):
    """lam, dlam: coefficient polynomials (lambda(r), lambda'(r)); t: polynomial or None (-> 24)."""
    one = R.const(1)
    r3 = R.mono(3, 0)
    O = lambda c, a=0, b=0: R.op(c, a, b)
    h0, J = h0_J(R) if interp else ({}, {})
    K = R.oadd(O(r3, 0, 1), O(h0))
    H = R.oadd(K, O(R.mono(3, -1, Fr(-1, 2))))
    yinv = O(R.mono(0, -1))
    Z = R.omul(yinv, R.oadd(R.omul(H, H), O(lam), -1))
    tt = R.const(24) if t is None else t
    A = R.oadd(R.omul(Z, Z), R.oscale(K, tt))
    C = R.oadd(R.omul(Z, K), R.oscale(R.omul(H, Z), R.const(Fr(1, 2))))
    B = R.oadd(R.oadd(R.omul(Z, R.omul(Z, Z)), R.oscale(C, tt)),
               O(R.mul(R.mul(tt, tt), R.mono(0, 1, Fr(3, 8)))))
    out = dict(H=H, K=K, Z=Z, A=A, B=B)
    if t is not None:
        return out
    S = R.oscale(R.oadd(A, O(R.const(24)), -1), R.mono(-2, 0))
    T = R.oscale(B, R.mono(-1, 0, Fr(1, 5184)))
    E = R.oadd(O(R.mono(1, 0, 5), 1, 0), O(R.mono(0, 1, 9), 0, 1))
    if interp:
        E = R.oadd(E, O(R.mul(R.mono(-3, 0), R.add(R.mul(R.mono(0, 1, 9), h0), R.scale(J, -15)))))
    inner = R.oadd(E, R.oscale(Z, R.mul(lam, R.mono(-3, 0))), -1)
    inner = R.oadd(inner, R.oscale(R.omul(S, T), R.const(4)), -1)
    inner = R.oadd(inner, R.oscale(T, R.mono(-2, 0, 144)))
    Dp = R.oscale(inner, R.mono(-1, 0, Fr(1, 5)))
    D = R.oadd(Dp, O(R.mono(-1, 0, Fr(4, 5))))
    D = R.oadd(D, R.oscale(Z, R.mul(dlam, R.mono(-3, 0, Fr(1, 12)))))
    out.update(S=S, T=T, E=E, D=D, Dprime=Dp)
    return out
