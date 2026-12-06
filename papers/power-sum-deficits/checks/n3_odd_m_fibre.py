"""Proposition 9(a) check: for odd m the fibre of pi_{3,m} over y = (0,2,0) (moments of {0,1,-1}) has exactly (m+1)/2 points of
depth 1, no point of depth 2 or 3, and b_0 = N - m(m+1)/2.  Exact: Groebner bases over Q (as fibre_exact.py: number of points of each
depth = dim of Q[e'_1..e'_r, w]/(I_k, w e'_r - 1), r = n-k), then N = sum_k c_k L_k.  Also checks the explicit points: for each a with
a^{m+1} = 1 (cyclotomic arithmetic) the power sums of {0,a,-a} are (0,2,0).
Prints parameters, PASS/FAIL, non-zero exit on failure."""
import sys, time
from math import comb
import sympy as sp
from sympy import groebner, Poly, QQ
from sympy.polys.orderings import grevlex
import guard
guard.start(max_gb=2.0, max_min=14)

def newton_powers(e, upto):
    r = len(e); E = [1] + list(e); p = [r]
    for j in range(1, upto + 1):
        s = 0
        for i in range(1, min(j - 1, r) + 1): s += (-1) ** (i - 1) * E[i] * p[j - i]
        if j <= r: s += (-1) ** (j - 1) * j * E[j]
        p.append(sp.expand(s))
    return p

def quotient_dim(polys, gens):
    G = groebner(polys, *gens, order='grevlex', domain=QQ)
    n = len(gens)
    lms = [Poly(g, *gens).monoms(order=grevlex)[0] for g in G.exprs]
    seen = set(); stack = [tuple([0] * n)]
    while stack:
        mon = stack.pop()
        if mon in seen or any(all(mon[i] >= lm[i] for i in range(n)) for lm in lms): continue
        seen.add(mon)
        if sum(mon) > 600: raise RuntimeError("infinite")
        for i in range(n):
            nm = list(mon); nm[i] += 1; stack.append(tuple(nm))
    return len(seen)

n = 3
ok = True
print("parameters: n=3, m in (3,5,7), y = moments of {0,1,-1} = (0,2,0)")
for m in (3, 5, 7):
    t0 = time.time()
    y = [sum(x ** j for x in (0, 1, -1)) for j in range(m, m + n)]
    assert y == [0, 2, 0]
    N = comb(m + n - 1, n); L = [comb(m + k - 1, k) for k in range(n + 1)]
    c = {}
    for k in range(0, n + 1):
        r = n - k
        if r == 0:
            c[k] = 1 if all(v == 0 for v in y) else 0; continue
        es = sp.symbols('e1:%d' % (r + 1)); w = sp.Symbol('w')
        p = newton_powers(list(es), m + n - 1)
        eqs = [sp.expand(p[m + j] - y[j]) for j in range(n)] + [w * es[-1] - 1]
        c[k] = quotient_dim(eqs, list(es) + [w])
    tot = sum(c[k] * L[k] for k in range(n + 1))
    good = (c[1] == (m + 1) // 2) and c[2] == 0 and c[3] == 0 and tot == N and c[0] == N - m * (m + 1) // 2
    # explicit points
    for j in range(1, m + 2):
        a = sp.exp(2 * sp.pi * sp.I * j / (m + 1))
        ps = [sp.simplify(sp.expand_complex(a ** jj + (-a) ** jj)) for jj in (m, m + 1, m + 2)]
        good = good and all(sp.simplify(x - v) == 0 for x, v in zip(ps, y))
    print("m=%d N=%d c_0..c_3=%s expected c_1=%d, b_0=%d; %s (%.1fs)" % (m, N, [c[k] for k in range(4)], (m + 1) // 2, N - m * (m + 1) // 2, "ok" if good else "FAIL", time.time() - t0), flush=True)
    ok = ok and good
print("PASS n3_odd_m_fibre" if ok else "FAIL n3_odd_m_fibre")
sys.exit(0 if ok else 1)
