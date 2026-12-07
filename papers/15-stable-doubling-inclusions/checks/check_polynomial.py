"""Lemma C.4 (polynomial completions), exact over Q.

For each test lambda, with the published interpolation b, writes every operator W
commuting with r as sum_j c_j(r,y) d_y^j = sum_j c_j (-3r)^(-j) V^j  (V = -3 r d_y
= 3x^2 d_x + (2-6xq) d_q) and checks that each c_j (-3r)^(-j), rewritten in x,q
(r = x y, y = 2 - 3 x q), is a polynomial.  This proves W in Q[x,q][V], inside the
polynomial Weyl algebra A_2 = Q[x,q]<d_x,d_q>.  Checked: H, K, Z, S, T and D - D0,
where D0 = (1+3xq)/2 d_x - 3 q^2 d_q = d_r + (D0 y) d_y, D0 y = -y(2-y)(y-1)/(2r).
lambda: 1, 1+r^5, 1+t r^5+r^9 (t symbolic), 1+r^9, 1+r^5+2r^6-3r^7.
Negative control: in the chart (b=0) Z is not polynomial.
"""
import sys
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
import flint
from ops import Ring, report
from construction import build

ctx = flint.fmpq_mpoly_ctx.get(('x', 'q', 't', 'f0', 'f1', 'f2'), 'lex')
X, Q, Tt, F0, F1, F2 = ctx.gens()
EXTRA = {'t': Tt, 'l0': F0, 'l1': F1, 'l2': F2}
YP = 2 - 3 * X * Q
_ypow = {}


def ypow(n):
    if n not in _ypow:
        _ypow[n] = YP ** n
    return _ypow[n]


def to_xq(R, g):
    """g Laurent in r,y (+ symbol t) -> (is polynomial in x,q,t, polynomial or None)"""
    if not g:
        return True, ctx.from_dict({})
    ri, yi = R.idx['r'], R.idx['y']
    ex = [(R.idx[nm], EXTRA[nm]) for nm in R.names[2:]]
    mons = []
    for e, v in g.items():
        m = e[ri]
        k = e[ri] + e[yi]           # r^m y^n = x^m y^(m+n)
        tt = ctx.from_dict({(0,) * 6: 1})
        for i, G in ex:
            tt = tt * G ** e[i]
        mons.append((m, k, tt, v))
    M = max(0, -min(m for m, _, _, _ in mons))
    N = max(0, -min(k for _, k, _, _ in mons))
    P = ctx.from_dict({})
    for m, k, tt, v in mons:
        P += flint.fmpq(v.numerator, v.denominator) * X ** (m + M) * ypow(k + N) * tt
    den = X ** M * ypow(N)
    qq, rem = divmod(P, den)
    return rem == 0, (qq if rem == 0 else None)


def in_QxqV(R, W):
    """W must have no d_r; returns True if W in Q[x,q][V]."""
    for (i, j), c in W.items():
        if i != 0:
            return False
        g = R.scale(R.mul(c, R.var('r', -j)), Fr(-1, 3) ** j)
        ok, _ = to_xq(R, g)
        if not ok:
            return False
    return True


R = Ring(extra=['t'])
r = lambda e: R.var('r', e)
y = lambda e: R.var('y', e)
# D0 in the chart: d_r + (D0 y) d_y with D0 y = -y(2-y)(y-1)/(2r)
# -y(2-y)(y-1) = -(2y - y^2)(y - 1) = -(2y^2 - 2y - y^3 + y^2) = y^3 - 3y^2 + 2y ; times 1/(2r)
d0y = R.scale(R.mul(R.add(R.add(y(3), R.scale(y(2), -3)), R.scale(y(1), 2)), r(-1)), Fr(1, 2))
D0 = R.oadd(R.op(R.const(1), 1, 0), R.op(d0y, 0, 1))

lams = {
    '1': R.const(1),
    '1+r^5': R.add(R.const(1), r(5)),
    '1+t r^5+r^9': R.add(R.add(R.const(1), R.mul(R.var('t'), r(5))), r(9)),
    '1+r^9': R.add(R.const(1), r(9)),
    '1+r^5+2r^6-3r^7': R.add(R.add(R.add(R.const(1), r(5)), R.scale(r(6), 2)), R.scale(r(7), -3)),
}
res = []
print('check_polynomial: Q (t symbolic), published interpolation')
for name, lam in lams.items():
    O = build(R, lam, chart=False)
    flags = []
    for k in ('H', 'K', 'Z', 'S', 'T'):
        flags.append(in_QxqV(R, O[k]))
    DD = R.oadd(O['D'], D0, -1)
    flags.append(in_QxqV(R, DD))
    res.append(('lambda=%s: H,K,Z,S,T, D-D0 in Q[x,q][V]' % name, all(flags)))
    if not all(flags):
        print('   flags', flags)
# universal case lambda = 1 + r^5 f(r): symbols l0 = f, l1 = f' (polynomial in x,q after substitution)
Rf = Ring(extra=['l0', 'l1', 'l2'])
lamf = Rf.add(Rf.const(1), Rf.mul(Rf.var('r', 5), Rf.var('l0')))
Of = build(Rf, lamf, chart=False)
d0yf = Rf.scale(Rf.mul(Rf.add(Rf.add(Rf.var('y', 3), Rf.scale(Rf.var('y', 2), -3)), Rf.scale(Rf.var('y', 1), 2)), Rf.var('r', -1)), Fr(1, 2))
D0f = Rf.oadd(Rf.op(Rf.const(1), 1, 0), Rf.op(d0yf, 0, 1))
flags = [in_QxqV(Rf, Of[k]) for k in ('H', 'K', 'Z', 'S', 'T')] + [in_QxqV(Rf, Rf.oadd(Of['D'], D0f, -1))]
res.append(('universal lambda=1+r^5 f(r) (symbols f, df): H,K,Z,S,T, D-D0 in Q[x,q,f,df][V]', all(flags)))
# negative control
Oc = build(R, R.const(1), chart=True, with_D=False)
res.append(('control: chart (b=0) Z is NOT polynomial', not in_QxqV(R, Oc['Z'])))
O1 = build(R, R.const(1), chart=False)
res.append(('control: lambda=1, D minus 4/(5r) is NOT polynomial',
            not in_QxqV(R, R.oadd(R.oadd(O1['D'], D0, -1), R.op(R.scale(r(-1), Fr(4, 5))), -1))))
O2 = build(R, R.add(R.const(1), r(1)), chart=False)
res.append(('control: lambda=1+r, S is NOT polynomial', not in_QxqV(R, O2['S'])))
O2b = build(R, R.add(R.const(1), r(2)), chart=False)
res.append(('control: lambda=1+r^2, S,T polynomial but displayed D is NOT',
            in_QxqV(R, O2b['S']) and in_QxqV(R, O2b['T']) and not in_QxqV(R, R.oadd(O2b['D'], D0, -1))))
O3 = build(R, R.add(R.const(1), r(4)), chart=False)
print('   info: lambda=1+r^4: S,T polynomial:', in_QxqV(R, O3['S']) and in_QxqV(R, O3['T']),
      '; displayed D polynomial:', in_QxqV(R, R.oadd(O3['D'], D0, -1)))
# D0 r = 1 and the vector field identities are in check_chart_classical.py
report(res)
