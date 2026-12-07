"""Lemma C.3 (transverse derivative), exact over Q for an ARBITRARY lambda(r).

lambda is the symbol l0 with d_r l_k = l_{k+1} (so every identity below holds for
every rational function lambda(r)).  Chart (b=0) and published interpolation:
  [S,T] = 1, [D,r] = 1, [D,S] = 0, [D,T] = 0,
  r commutes with S,T, and psi(chart object) = interpolated object for H,K,Z,A,B,S,T,E,D.
"""
import sys
sys.dont_write_bytecode = True
from ops import Ring, report
from construction import build, psi, ypoly, B_COEFFS, J_COEFFS

print('check_transverse: Q, generic lambda(r) = l0 (l_k = k-th derivative)')
R = Ring(extra=['l0', 'l1', 'l2', 'l3'])
lam = R.var('l0')
res = []
objs = {}
for chart in (True, False):
    tag = 'chart' if chart else 'interp'
    O = build(R, lam, chart=chart)
    objs[tag] = O
    one = R.op(R.const(1))
    S, T, D, r = O['S'], O['T'], O['D'], O['r']
    res.append((tag + ': [S,T] = 1', R.oeq(R.comm(S, T), one)))
    res.append((tag + ': [r,S] = [r,T] = 0', R.is_zero(R.comm(r, S)) and R.is_zero(R.comm(r, T))))
    res.append((tag + ': [D,r] = 1', R.oeq(R.comm(D, r), one)))
    res.append((tag + ': [D,S] = 0', R.is_zero(R.comm(D, S))))
    res.append((tag + ': [D,T] = 0', R.is_zero(R.comm(D, T))))
b = ypoly(R, B_COEFFS)
J = ypoly(R, J_COEFFS)
ok = True
for k in ('H', 'K', 'Z', 'A', 'B', 'S', 'T', 'E', 'D'):
    same = R.oeq(psi(R, objs['chart'][k], b, J), objs['interp'][k])
    ok = ok and same
    if not same:
        print('psi mismatch at', k)
res.append(('psi(chart X) = interpolated X for H,K,Z,A,B,S,T,E,D', ok))
# order data used in the text
D = objs['chart']['D']
res.append(('chart: D = d_r + (operator without d_r), d_y-order of D is 10',
            max(i for (i, j) in D) == 1 and set(k for k in D if k[0] == 1) == {(1, 0)}
            and D[(1, 0)] == R.const(1) and max(j for (i, j) in D) == 10))
report(res)
