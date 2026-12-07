"""Propositions C.6, C.7 (centre formulas in characteristic p), exact over F_p.

Method: the twisted function representation.  On F_p[v, lam, t][r^±, y^±] let d_y act as
d/dy + v (and d_r as d/dr; the slice P = 0).  A central element phi(R, Y, P, V) of the chart ring
acts as multiplication by phi(r^p, y^p, 0, v^p) (since (d/dy + v)^p = (d/dy)^p + v^p and (d/dy)^p
kills Laurent polynomials).  So for an element W whose p-th power is central (proved in the text),
W^p is identified by W^p(1).  Checked for p in PRIMES:
  chart:  H^p = K^p = X := R^3 V,  Z^p = z := (X^2 - L)/Y,  A_t^p = z^2 + T X,
          B_t^p = z^3 + (3/2) T X z + (3/8) T^2 Y   (lam, t symbols; L = lam^p, T = t^p)
  interpolated:  H^p = R^3 V + h0(Y).
  transverse (chart, t = 24, lambda given by name):  D^p(1) = F(r^p, y^p, v^p)
  with F - F0(R,Y,V) a function of R only, F0 the classical transverse function; prints it.
Cases are chosen on the command line (each run stays under ten minutes):
  python -X utf8 check_centre_modp.py                                   (fibre 7,11; transverse 7:1, 7:1+r^5)
  python -X utf8 check_centre_modp.py fibre=7,11,13,17,19,23 transverse=           (about 20 s)
  python -X utf8 check_centre_modp.py fibre= "transverse=7:1,7:1+r^5,7:1+2r^5+r^9"  (about 35 s)
  python -X utf8 check_centre_modp.py fibre= "transverse=11:1,11:1+r^5"             (about 100 s)
  python -X utf8 check_centre_modp.py fibre= "transverse=13:1,13:1+r^5"             (several minutes)
"""
import sys, time
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
from ops import Ring, report
from construction import build, ypoly, B_COEFFS

# Usage: python check_centre_modp.py [fibre=7,11,...] [transverse=7:1,7:1+r^5,...]
# Default: fibre=7,11 transverse=7:1,7:1+r^5 (about one minute).
ARGS = dict(a.split('=', 1) for a in sys.argv[1:])
PRIMES = [int(x) for x in ARGS.get('fibre', '7,11').split(',') if x]
TRANSVERSE = [(int(c.split(':')[0]), c.split(':')[1]) for c in ARGS.get('transverse', '7:1,7:1+r^5').split(',') if c]
print('check_centre_modp: fibre primes %s, transverse cases %s' % (PRIMES, TRANSVERSE), flush=True)
res = []


def apply_op(R, Op, f):
    """Op = sum c_ij d_r^i d_y^j acting with d_y -> d/dy + v, d_r -> d/dr."""
    out = {}
    vv = R.var('v')
    for (i, j), c in Op.items():
        # (d/dy + v)^j f = sum_m C(j,m) v^(j-m) f^(m)
        acc = {}
        g = f
        from math import comb
        for m in range(j + 1):
            acc = R.add(acc, R.mul(R.scale(R.pw(vv, j - m), comb(j, m)), g))
            g = R.dy(g)
        for _ in range(i):
            acc = R.dr(acc)
        out = R.add(out, R.mul(c, acc))
    return out


def power_on_one(R, Op, e):
    f = R.const(1)
    for _ in range(e):
        f = apply_op(R, Op, f)
    return f


def frob(R, g, p):
    """g(r, y, v, lam, t) -> g(r^p, y^p, v^p, lam^p, t^p) (coefficients in F_p are fixed)."""
    return {tuple(k * p for k in e): v for e, v in g.items()}


for p in PRIMES:
    t0 = time.time()
    R = Ring(extra=['v', 'lam', 't'], modulus=p)
    lam, t = R.var('lam'), R.var('t')
    O = build(R, lam, t=t, chart=True, with_D=False)
    X = R.mul(R.var('r', 3 * p), R.var('v', p))
    Y = R.var('y', p)
    Yinv = R.var('y', -p)
    L = R.var('lam', p)
    T = R.var('t', p)
    z = R.mul(R.add(R.mul(X, X), L, -1), Yinv)
    res.append(('p=%d chart: H^p = X' % p, power_on_one(R, O['H'], p) == X))
    res.append(('p=%d chart: K^p = X' % p, power_on_one(R, O['K'], p) == X))
    res.append(('p=%d chart: Z^p = (X^2-L)/Y' % p, power_on_one(R, O['Z'], p) == z))
    Aexp = R.add(R.mul(z, z), R.mul(T, X))
    res.append(('p=%d chart: A_t^p = z^2 + T X' % p, power_on_one(R, O['A'], p) == Aexp))
    Bexp = R.add(R.add(R.pw(z, 3), R.scale(R.mul(R.mul(T, X), z), Fr(3, 2))),
                 R.scale(R.mul(R.mul(T, T), Y), Fr(3, 8)))
    res.append(('p=%d chart: B_t^p = z^3 + (3/2)TXz + (3/8)T^2 Y' % p, power_on_one(R, O['B'], p) == Bexp))
    Oi = build(R, lam, t=t, chart=False, with_D=False)
    h0Y = frob(R, ypoly(R, B_COEFFS), p)
    res.append(('p=%d interpolated: H^p = R^3 V + h0(Y)' % p, power_on_one(R, Oi['H'], p) == R.add(X, h0Y)))
    print('   p=%d fibre checks done in %.1f s' % (p, time.time() - t0), flush=True)


# ---- transverse coordinate, p = 7
def classical_F0(R, lam):
    """F0(r, y, p_y=v) in the chart: delta = p_r + F0."""
    r = lambda e: R.var('r', e)
    v = R.var('v')
    h = R.mul(r(3), v)
    zeta = R.mul(R.add(R.mul(h, h), lam, -1), R.var('y', -1))
    alpha = R.add(R.mul(zeta, zeta), R.scale(h, 24))
    beta = R.add(R.add(R.pw(zeta, 3), R.scale(R.mul(h, zeta), 36)), R.scale(R.var('y', 1), 216))
    s = R.mul(R.add(alpha, R.const(-24)), r(-2))
    tt = R.scale(R.mul(beta, r(-1)), Fr(1, 5184))
    num = R.scale(R.mul(R.var('y', 1), v), 9)
    num = R.add(num, R.mul(R.mul(lam, zeta), r(-3)), -1)
    num = R.add(num, R.scale(R.mul(s, tt), 4), -1)
    num = R.add(num, R.scale(R.mul(tt, r(-2)), 144))
    F0 = R.scale(R.mul(num, r(-1)), Fr(1, 5))
    F0 = R.add(F0, R.scale(R.mul(R.mul(R.dr(lam), zeta), r(-3)), Fr(1, 12)))
    return F0


for p, lamname in TRANSVERSE:
    t0 = time.time()
    R = Ring(extra=['v'], modulus=p)
    lam = {'1': R.const(1), '1+r^5': R.add(R.const(1), R.var('r', 5)),
           '1+2r^5+r^9': R.add(R.add(R.const(1), R.scale(R.var('r', 5), 2)), R.var('r', 9))}[lamname]
    O = build(R, lam, chart=True)
    Fp = power_on_one(R, O['D'], p)
    frob_ok = all(all(k % p == 0 for k in e) for e in Fp)
    G = R.add(Fp, frob(R, classical_F0(R, lam), p), -1)
    only_r = all(e[1] == 0 and e[2] == 0 for e in G)
    res.append(('p=%d lambda=%s: D^p(1) is a function of (r^p, y^p, v^p)' % (p, lamname), frob_ok))
    res.append(('p=%d lambda=%s: D^p - P - F0^(p) is a function of R alone' % (p, lamname), only_r))
    print('   p=%d lambda=%s: D^p - P - F0^(p) = %s   (%.1f s)' % (p, lamname, G if G else '0', time.time() - t0), flush=True)
report(res)
