"""Generate lean/GridSmall.lean: concrete instances (2x2 and 3x3 grids) of grid Theorem 1.  Exact (sympy) data come
from the nullspace of the measurement map; Lean re-verifies everything by linarith / norm_num.  Prints PASS."""
import sympy as sp, sys
src = open('grid_small_instances.py', encoding='utf-8').read().split("ok = True")[0]
exec(src)

def data(n, T):
    mons, ns, mixed, r = analyse(list(range(n)), T)
    mm = [mons[k] for k in mixed]
    lam = sp.symbols(f'l0:{len(ns)}')
    vec = sum((l * v for l, v in zip(lam, ns)), sp.zeros(len(mons), 1))
    piv = [(1, 2)] if n == 2 else [(1, 2), (1, 3)]
    wits = []
    for t in piv:
        eqs = [vec[mons.index(m)] - (1 if m == t else 0) for m in piv]
        sol = sp.solve(eqs, lam, dict=True)[0]
        v = vec.subs(sol).subs({l: 0 for l in lam})
        wits.append({mons[k]: v[k] for k in range(len(mons)) if v[k] != 0})
    # relations: mixed coefficient = sum_t c_t * wit_t[mixed]
    rel = {m: [w.get(m, 0) for w in wits] for m in mm}
    return mons, wits, rel, piv

def frac(q):
    q = sp.Rational(q)
    return f'({q.p}/{q.q})' if q.q != 1 else f'({q.p})'

def witfun(name, w):
    lines = [f'noncomputable def {name} (i j : ℕ) : ℝ :=']
    s = ''
    for (i, j), v in sorted(w.items()):
        s += f'  if i = {i} ∧ j = {j} then {frac(v)} else\n'
    s += '  0'
    return lines[0] + '\n' + s

out = []
d22 = data(2, 4)
d33 = data(3, 6)
ok = True
# verify relations exactly: the mixed-coefficient relations hold for the whole nullspace
for n, T, dd in ((2, 4, d22), (3, 6, d33)):
    mons, ns, mixed, r = analyse(list(range(n)), T)
    mons2, wits, rel, piv = dd
    for v in ns:
        for m, coefs in rel.items():
            lhs = v[mons.index(m)]
            rhs = sum(coefs[t] * v[mons.index(piv[t])] for t in range(len(piv)))
            ok &= sp.simplify(lhs - rhs) == 0
print('relations verified on the whole nullspace:', ok)

def rel_stmt(rel, piv):
    parts = []
    for (i, j), cf in rel.items():
        terms = ' + '.join(f'{frac(cf[t])} * c {piv[t][0]} {piv[t][1]}' for t in range(len(piv)) if cf[t] != 0)
        parts.append(f'c {i} {j} = {terms if terms else "0"}')
    return parts

L = open('gridsmall_header.lean', encoding='utf-8').read() if False else ''
mons, w22, rel22, piv22 = d22
mons3, w33, rel33, piv33 = d33
text = []
text.append(witfun('wit22', w22[0]))
text.append(witfun('wit33a', w33[0]))
text.append(witfun('wit33b', w33[1]))
open('gridsmall_witnesses.lean', 'w', encoding='utf-8').write('\n\n'.join(text) + '\n')
import json
json.dump({'rel22': rel_stmt(rel22, piv22), 'rel33': rel_stmt(rel33, piv33)}, open('gridsmall_rel.json', 'w'))
print('\n'.join(rel_stmt(rel22, piv22)))
print('\n'.join(rel_stmt(rel33, piv33)))
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
