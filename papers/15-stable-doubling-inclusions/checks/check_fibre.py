"""Lemma C.2 (fibre pair), exact over Q with symbolic scalars lam, t.

Checks, in the chart (b=0) and with the published interpolation b:
  [H,y] = r^3,  [A_t,B_t] = 3 r^3 t^3 / 8   (lam, t independent scalars)
  Lax:  t r^3 d_lam A = -2 [Z,A],  t r^3 d_lam B = -2 [Z,B]
  Euler (chart, scalar lam, t=24): [E, H] = 6H, [E - lam Z/r^3, A] = 6A, [E - lam Z/r^3, B] = 9B
  [S,T] = 1 at t = 24 (scalar lam)
  b data: b(0)=1, b'(0)=0, b(2)=-5, b'(2)=-3/2, J(2)=-34/5
"""
import sys
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
from ops import Ring, report
from construction import build, B_COEFFS, J_COEFFS

print('check_fibre: Q, symbols lam,t; chart and published interpolation')
res = []
# interpolation data
bv = lambda y0: sum(v * y0 ** k for k, v in B_COEFFS.items())
bd = lambda y0: sum(k * v * y0 ** (k - 1) for k, v in B_COEFFS.items() if k > 0)
Jv = lambda y0: sum(v * y0 ** k for k, v in J_COEFFS.items())
res.append(('interpolation jets b(0)=1,b\'(0)=0,b(2)=-5,b\'(2)=-3/2,J(2)=-34/5',
            bv(Fr(0)) == 1 and bd(Fr(0)) == 0 and bv(Fr(2)) == -5 and bd(Fr(2)) == Fr(-3, 2)
            and Jv(Fr(2)) == Fr(-34, 5)))

R = Ring(extra=['lam', 't'])
lam = R.var('lam')
t = R.var('t')


def dlam(Op):
    out = {}
    li = R.idx['lam']
    for k, c in Op.items():
        d = {}
        for e, v in c.items():
            if e[li]:
                ee = list(e); ee[li] -= 1
                d[tuple(ee)] = d.get(tuple(ee), 0) + v * e[li]
        d = R.norm(d)
        if d:
            out[k] = d
    return out


for chart in (True, False):
    tag = 'chart' if chart else 'interp'
    O = build(R, lam, t=t, chart=chart, with_D=False)
    H, Z, A, B, y = O['H'], O['Z'], O['A'], O['B'], O['y']
    res.append((tag + ': [H,y] = r^3', R.oeq(R.comm(H, y), R.op(R.var('r', 3)))))
    AB = R.comm(A, B)
    target = R.op(R.scale(R.mul(R.var('r', 3), R.pw(t, 3)), Fr(3, 8)))
    res.append((tag + ': [A_t,B_t] = 3 r^3 t^3/8', R.oeq(AB, target)))
    tr3 = R.mul(t, R.var('r', 3))
    for nm, W in (('A', A), ('B', B)):
        lhs = R.oscale(dlam(W), tr3)
        rhs = R.oscale(R.comm(Z, W), R.const(-2))
        res.append((tag + ': Lax t r^3 d_lam %s = -2[Z,%s]' % (nm, nm), R.oeq(lhs, rhs)))

# Euler identities in the chart with scalar lam, t = 24
O = build(R, lam, chart=True, with_D=True)
H, Z, A, B, E, S, T = (O[k] for k in ('H', 'Z', 'A', 'B', 'E', 'S', 'T'))
res.append(('chart: [E,H] = 6H', R.oeq(R.comm(E, H), R.oscale(H, R.const(6)))))
res.append(('chart: [E,y] = 9y, [E,r] = 5r',
            R.oeq(R.comm(E, O['y']), R.oscale(O['y'], R.const(9))) and
            R.oeq(R.comm(E, O['r']), R.oscale(O['r'], R.const(5)))))
Nab = R.oadd(E, R.oscale(Z, R.mul(lam, R.var('r', -3))), -1)
res.append(('chart: [E - lam Z/a, A] = 6A', R.oeq(R.comm(Nab, A), R.oscale(A, R.const(6)))))
res.append(('chart: [E - lam Z/a, B] = 9B', R.oeq(R.comm(Nab, B), R.oscale(B, R.const(9)))))
res.append(('chart: [S,T] = 1 (scalar lam)', R.oeq(R.comm(S, T), R.op(R.const(1)))))
O2 = build(R, lam, chart=False, with_D=True)
res.append(('interp: [S,T] = 1 (scalar lam)', R.oeq(R.comm(O2['S'], O2['T']), R.op(R.const(1)))))
Nab2 = R.oadd(O2['E'], R.oscale(O2['Z'], R.mul(lam, R.var('r', -3))), -1)
res.append(('interp: [E - lam Z/a, A] = 6A, [.., B] = 9B',
            R.oeq(R.comm(Nab2, O2['A']), R.oscale(O2['A'], R.const(6))) and
            R.oeq(R.comm(Nab2, O2['B']), R.oscale(O2['B'], R.const(9)))))
report(res)
