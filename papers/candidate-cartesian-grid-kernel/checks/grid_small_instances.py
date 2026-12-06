"""Exact data for the small Lean instances of grid Theorem 1 (2x2 grid {0,1}^2 and 3x3 grid {0,1,2}^2).

Kernel of the measurement (value and mixed derivative d_x d_y at every node) on polynomials of total degree <= d.
Prints: kernel dimension, additive part dimension, dimension of K/U (= rank of the mixed-coefficient projection),
a basis of the projection and for d = T a witness.  Prints PASS if the dimensions match Theorem 1
(2x2: T = 4, dim 1; 3x3: T = 6, dim 2; below T every kernel element is additive).
"""
import sympy as sp, itertools, sys
x, y = sp.symbols('x y')

def analyse(nodes, d):
    mons = [(i, j) for i in range(d + 1) for j in range(d + 1 - i)]
    cs = sp.symbols(f'c0:{len(mons)}')
    F = sum(c * x**i * y**j for c, (i, j) in zip(cs, mons))
    eqs = []
    for a in nodes:
        for b in nodes:
            eqs.append(F.subs({x: a, y: b}))
            eqs.append(sp.diff(F, x, y).subs({x: a, y: b}))
    M = sp.Matrix([[sp.diff(e, c) for c in cs] for e in eqs])
    ns = M.nullspace()
    mixed = [k for k, (i, j) in enumerate(mons) if i >= 1 and j >= 1]
    proj = sp.Matrix([[v[k] for k in mixed] for v in ns]) if ns else sp.zeros(0, len(mixed))
    return mons, ns, mixed, proj.rank() if ns else 0

ok = True
for n, T in ((2, 4), (3, 6)):
    nodes = list(range(n))
    print('grid', n, 'x', n, 'T =', T)
    for d in range(T - 1, T + 1):
        mons, ns, mixed, r = analyse(nodes, d)
        print(f'  d={d}: kernel dim {len(ns)}, interaction dim (rank of mixed projection) {r}')
        if d < T:
            ok &= (r == 0)
        else:
            ok &= (r == (1 if n == 2 else 2))
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
