"""The doubling construction of paper 15 in the cotangent chart (r, y, d_r, d_y).

chart=True : b = 0 (the paper's step-4 chart): H = r^3 (d_y - 1/(2y)).
chart=False: b = published interpolation, J = int_0^y b:  H = r^3 d_y + b(y) - r^3/(2y).
lam: coefficient polynomial for lambda (may involve r and symbols); its r-derivative
is computed by Ring.dr.  t: coefficient polynomial for the longitudinal scalar (24).
"""
from fractions import Fraction as Fr

# published interpolation b(y) = 1 - 15y^2/4 + 9y^3/8 - 99 y^2 (y-2)^2 / 32
# expand -99/32 y^2 (y^2 - 4y + 4) = -99/32 y^4 + 99/8 y^3 - 99/8 y^2
B_COEFFS = {0: Fr(1), 2: Fr(-15, 4) - Fr(99, 8), 3: Fr(9, 8) + Fr(99, 8), 4: Fr(-99, 32)}
J_COEFFS = {k + 1: v / (k + 1) for k, v in B_COEFFS.items()}


def ypoly(R, coeffs):
    out = {}
    for k, v in coeffs.items():
        out = R.add(out, R.scale(R.var('y', k), v))
    return out


def build(R, lam, t=None, chart=True, with_D=True):
    if t is None:
        t = R.const(24)
    r = lambda e: R.var('r', e)
    y = lambda e: R.var('y', e)
    one = R.const(1)
    a = r(3)
    b = {} if chart else ypoly(R, B_COEFFS)
    J = {} if chart else ypoly(R, J_COEFFS)
    O = {}
    O['r'] = R.op(r(1))
    O['y'] = R.op(y(1))
    # H = a d_y + b - a/(2y),  K = H + a/(2y)
    H = R.oadd(R.op(a, 0, 1), R.op(R.add(b, R.scale(R.mul(a, y(-1)), Fr(-1, 2)))))
    K = R.oadd(H, R.op(R.scale(R.mul(a, y(-1)), Fr(1, 2))))
    Z = R.oscale(R.oadd(R.omul(H, H), R.op(lam), -1), y(-1))
    A = R.oadd(R.omul(Z, Z), R.oscale(K, t))
    # B = Z A + (t/2) H Z + (3/8) t^2 y
    B = R.oadd(R.omul(Z, A), R.oscale(R.omul(H, Z), R.scale(t, Fr(1, 2))))
    B = R.oadd(B, R.op(R.scale(R.mul(R.mul(t, t), y(1)), Fr(3, 8))))
    O.update(H=H, K=K, Z=Z, A=A, B=B, b=b, J=J, lam=lam, t=t)
    if not with_D:
        return O
    S = R.oscale(R.oadd(A, R.op(R.const(24)), -1), r(-2))
    T = R.oscale(B, R.scale(r(-1), Fr(1, 5184)))
    # E = 5 r d_r + 9 y d_y + (9 y b - 15 J)/a
    E = R.oadd(R.op(R.scale(r(1), 5), 1, 0), R.op(R.scale(y(1), 9), 0, 1))
    E = R.oadd(E, R.op(R.mul(R.add(R.scale(R.mul(y(1), b), 9), R.scale(J, -15)), r(-3))))
    lamp = R.dr(lam)
    X = R.oadd(E, R.oscale(Z, R.mul(lam, r(-3))), -1)          # E - lam Z / a
    X = R.oadd(X, R.oscale(R.omul(S, T), R.const(4)), -1)       # - 4 S T
    X = R.oadd(X, R.oscale(T, R.scale(r(-2), 144)))             # + 144 T / r^2
    Dp = R.oscale(X, R.scale(r(-1), Fr(1, 5)))                  # D' = X/(5r)
    D = R.oadd(Dp, R.op(R.scale(r(-1), Fr(4, 5))))              # + 4/(5r)
    D = R.oadd(D, R.oscale(Z, R.scale(R.mul(lamp, r(-3)), Fr(1, 12))))  # + lam' Z/(12a)
    O.update(S=S, T=T, E=E, Dp=Dp, D=D)
    return O


def psi(R, Op, b_poly, J_poly):
    """gauge: d_y -> d_y + b/r^3, d_r -> d_r - 3J/r^4 (coefficients fixed)."""
    dy = R.oadd(R.op(R.const(1), 0, 1), R.op(R.mul(b_poly, R.var('r', -3))))
    drr = R.oadd(R.op(R.const(1), 1, 0), R.op(R.scale(R.mul(J_poly, R.var('r', -4)), -3)))
    out = {}
    for (i, j), c in Op.items():
        term = R.op(c)
        for _ in range(i):
            term = R.omul(term, drr)
        for _ in range(j):
            term = R.omul(term, dy)
        out = R.oadd(out, term)
    return out
