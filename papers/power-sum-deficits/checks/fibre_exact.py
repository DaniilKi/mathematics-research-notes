"""Exact fibre computations for consecutive power sums p_m..p_{m+n-1} on unordered n-tuples (char 0, over Q).
For each (n,m) and each target y = moments of an integer multiset (all multisets with entries in a box),
computes with Groebner bases over Q:
  N      = dim_Q K[e_1..e_n]/I            (must equal C(m+n-1,n))
  c_k    = dim of K[e'_1..e'_r, w]/(I_k, w e'_r - 1), r=n-k   (number of points with exactly k zeros, with multiplicity of the
           reduced-coordinate system; for k=0 it is the retained count b_0)
and verifies  N = sum_k c_k L_k  with L_k=C(m+k-1,k)  (i.e. D = N - b_0 = sum_{k>=1} c_k L_k),
and that any two distinct zero-containing points have k+l <= n-1 (via the c_k totals: sum over zero-containing points
is checked through the identity only; pairwise support is checked separately in support_check.py).
Prints parameters, then PASS / FAIL; exits non-zero on failure."""
import sys, itertools
from math import comb
import sympy as sp
from sympy import groebner, Poly, QQ

def newton_powers(e, upto):
    # e = [e_1..e_r] elementary symmetric values (sympy exprs); returns p_0..p_upto, with e_j=0 for j>r
    r = len(e); E = [1] + list(e)
    p = [r]
    for j in range(1, upto + 1):
        s = 0
        for i in range(1, min(j - 1, r) + 1):
            s += (-1) ** (i - 1) * E[i] * p[j - i]
        if j <= r:
            s += (-1) ** (j - 1) * j * E[j]
        p.append(sp.expand(s))
    return p

def quotient_dim(polys, gens):
    G = groebner(polys, *gens, order='grevlex', domain=QQ)
    lms = [Poly(g, *gens).monoms(order='grevlex')[0] for g in G.exprs]
    # count standard monomials (must be finite)
    n = len(gens)
    bound = 60
    cnt = 0
    def divisible(mon):
        return any(all(mon[i] >= lm[i] for i in range(n)) for lm in lms)
    # BFS over standard monomials
    seen = set(); stack = [tuple([0] * n)]
    while stack:
        mon = stack.pop()
        if mon in seen or divisible(mon): continue
        seen.add(mon)
        if sum(mon) > 400: raise RuntimeError("infinite quotient?")
        for i in range(n):
            nm = list(mon); nm[i] += 1; stack.append(tuple(nm))
    return len(seen)

def moments(multiset, m, n):
    return [sum(x ** j for x in multiset) for j in range(m, m + n)]

def profile(n, m, y):
    pw = newton_powers
    out = {}
    for k in range(0, n + 1):
        r = n - k
        if r == 0:
            # point is the origin: contributes iff y == 0
            out[k] = 1 if all(v == 0 for v in y) else 0
            continue
        es = sp.symbols(f'e1:{r+1}'); w = sp.Symbol('w')
        p = pw(list(es), m + n - 1)
        eqs = [sp.expand(p[m + j] - y[j]) for j in range(n)]
        eqs.append(w * es[-1] - 1)
        try:
            out[k] = quotient_dim(eqs, list(es) + [w])
        except RuntimeError:
            out[k] = None
    return out

def main():
    cases = [(2, 1, 3), (2, 2, 3), (2, 5, 3), (2, 6, 3), (3, 1, 2), (3, 2, 2), (3, 3, 2), (3, 4, 2), (3, 5, 1), (4, 2, 1), (4, 3, 1), (5, 2, 1)]
    ok = True; summary = {}
    for (n, m, box) in cases:
        N = comb(m + n - 1, n); L = [comb(m + k - 1, k) for k in range(n + 1)]
        ents = list(range(-box, box + 1))
        seen_y = set(); deficits = set(); count = 0
        for ms in itertools.combinations_with_replacement(ents, n):
            y = tuple(moments(ms, m, n))
            if y in seen_y: continue
            seen_y.add(y)
            prof = profile(n, m, list(y))
            # full-ring length check
            es = sp.symbols(f'e1:{n+1}')
            p = newton_powers(list(es), m + n - 1)
            Nfull = quotient_dim([sp.expand(p[m + j] - y[j]) for j in range(n)], list(es))
            tot = sum(prof[k] * L[k] for k in range(n + 1))
            good = (Nfull == N) and (tot == N)
            if not good:
                ok = False
                print("FAIL", (n, m), ms, y, prof, Nfull, N)
            deficits.add(N - prof[0]); count += 1
        summary[(n, m)] = (N, count, sorted(deficits))
        print(f"n={n} m={m} box=[-{box},{box}] N={N} distinct targets={count} attained deficits={sorted(deficits)}")
        sys.stdout.flush()
    print("PASS fibre_exact" if ok else "FAIL fibre_exact")
    sys.exit(0 if ok else 1)

main()
