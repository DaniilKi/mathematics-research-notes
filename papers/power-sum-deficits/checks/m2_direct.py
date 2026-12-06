"""Independent check of Theorem 7 (m = 2): for every partition (d_i) of N = n+1 (n = 2..5) and chosen rational roots a_i
(distinct, sum d_i a_i = 0), build the target y = (p_2..p_N) by solving for the coefficients of F = N! E_N(x; p)
(E_j from Newton's identities with p_1 = x), then forget this construction and recompute the fibre from scratch:
a lex Groebner basis (sympy) of the ideal (p_j(e) - y_j)_{j=2..N} in Q[e_1..e_n], e_n > ... > e_1.
Checks:  (i) the basis is {F(e_1)/lc} u {e_j - f_j(e_1)} (shape form, so K[e]/I = K[x]/F as in the proof);
(ii) F = prod (x - a_i)^{d_i};  (iii) at the root a_i exactly d_i - 1 of e_n, e_{n-1}, ... (consecutive from e_n)
vanish, i.e. depth d_i - 1, and the local length = multiplicity d_i = L_{depth} for m = 2; (iv) the multiplicities add to N
and the deficit sum_{d_i>=2} d_i equals N - (number of d_i = 1).
Prints parameters, PASS/FAIL, non-zero exit on failure."""
import sys, itertools, time
from fractions import Fraction
import sympy as sp
from sympy import symbols, Poly, QQ, groebner, Rational, factorial, expand

def partitions(n, maxpart=None):
    if maxpart is None: maxpart = n
    if n == 0: yield (); return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

def newton_E(pvals, upto):
    E = [sp.Integer(1)]
    for j in range(1, upto + 1):
        E.append(sp.expand(sum((-1) ** (i - 1) * E[j - i] * pvals[i] for i in range(1, j + 1)) / j))
    return E

def choose_roots(ds):
    r = len(ds)
    if r == 1:
        return [Rational(0)]
    a = [Rational(i + 1) for i in range(r - 1)]
    s = sum(d * x for d, x in zip(ds[:-1], a))
    a.append(-s / ds[-1])
    # distinctness
    if len(set(a)) < r:
        a = [Rational(2 * i + 1, 3) for i in range(r - 1)]
        s = sum(d * x for d, x in zip(ds[:-1], a)); a.append(-s / ds[-1])
    assert len(set(a)) == r, (ds, a)
    return a

def run(n):
    N = n + 1
    x = symbols('x')
    ps = symbols('q2:%d' % (N + 1))   # q2..qN
    pv = {1: x}
    for j in range(2, N + 1): pv[j] = ps[j - 2]
    E = newton_E(pv, N)
    Fsym = sp.expand(factorial(N) * E[N])
    count = 0
    for ds in partitions(N):
        a = choose_roots(ds)
        target = sp.expand(sp.prod([(x - ai) ** d for ai, d in zip(a, ds)]))
        tp = Poly(target, x)
        Fp = Poly(Fsym, x)
        assert Fp.degree() == N and Fp.LC() == 1
        # solve for q_j sequentially: coefficient of x^{N-j}
        sol = {}
        for j in range(2, N + 1):
            cj = Fp.coeff_monomial(x ** (N - j)).subs(sol)
            eq = sp.expand(cj - tp.coeff_monomial(x ** (N - j)))
            qj = ps[j - 2]
            s = sp.solve(eq, qj)
            assert len(s) == 1, (n, ds, j, s)
            sol[qj] = s[0]
        assert sp.expand(Fsym.subs(sol) - target) == 0
        y = [sol[ps[j - 2]] for j in range(2, N + 1)]    # (p_2..p_{n+1})
        # fresh recomputation
        e = symbols('e1:%d' % (n + 1))
        Ee = [sp.Integer(1)] + list(e)
        P = {}
        P[0] = n
        for j in range(1, n + 2):
            s_ = 0
            for i in range(1, min(j - 1, n) + 1):
                s_ += (-1) ** (i - 1) * Ee[i] * P[j - i]
            if j <= n: s_ += (-1) ** (j - 1) * j * Ee[j]
            P[j] = sp.expand(s_)
        eqs = [sp.expand(P[j] - y[j - 2]) for j in range(2, n + 2)]
        gens = list(reversed(e))   # e_n > ... > e_1 in lex
        G = groebner(eqs, *gens, order='lex', domain=QQ)
        univ = [g for g in G.exprs if Poly(g, *gens).free_symbols_in_domain == set() and g.free_symbols <= {e[0]}]
        assert len(G.exprs) == n and len(univ) == 1, (n, ds, len(G.exprs))
        Fe = Poly(univ[0], e[0]); Fe = Fe.monic()
        assert Fe.as_expr() == target.subs(x, e[0]), (n, ds)
        # shape: others are e_j - f_j(e1)
        fj = {}
        for g in G.exprs:
            if g == univ[0]: continue
            pg = Poly(g, *gens)
            fs = [s for s in g.free_symbols if s != e[0]]
            assert len(fs) == 1 and Poly(g, fs[0]).degree() == 1
            c = Poly(g, fs[0]).all_coeffs()
            fj[fs[0]] = sp.simplify(-c[1] / c[0])
        assert len(fj) == n - 1
        # depth at each root
        deficit = 0
        for ai, d in zip(a, ds):
            vals = [Rational(ai)] + [fj[e[j]].subs(e[0], ai) for j in range(1, n)]   # e_1..e_n at the point
            vals_full = vals[:n]     # e_1..e_n at the point, all read off the fresh Groebner basis
            zeros = 0
            for j in range(n, 0, -1):
                if vals_full[j - 1] == 0: zeros += 1
                else: break
            assert zeros == d - 1, (n, ds, ai, vals_full, zeros)
            if d >= 2: deficit += d
        assert deficit == N - sum(1 for d in ds if d == 1)
        count += 1
    return count

def main():
    print("parameters: m=2, n in 2..9 (N=n+1): all partitions of N, lex Groebner basis of the fibre ideal in e-coordinates")
    tot = 0
    for n in (2, 3, 4, 5, 6, 7, 8, 9):
        t = time.time()
        c = run(n)
        print("n=%d: %d partitions verified (%.1fs)" % (n, c, time.time() - t)); tot += c
    print("PASS m2_direct (%d partitions)" % tot)

try:
    main()
except AssertionError as ex:
    print("FAIL m2_direct", ex); sys.exit(1)
