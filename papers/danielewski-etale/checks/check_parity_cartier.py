"""Independent, resultant-free check of the parity formula (paper Lemma 4.1(iii)):
   an irreducible curve C in S with normalisation A^1, parametrised t -> (s,b) = (x(t), B(t)) with s non-constant of degree n,
   has class [C] = -2 (n0 - n1) * ell in Pic(S) = Z*ell, where n_i = number of roots of x (with multiplicity) at which B = i.

Method (different from the proof and from check_degree2.py / referee my_parity.py, which compute orders of vanishing of a
resultant along L_0, L_1):  the class is read off the TRANSITION FUNCTION of the Cartier divisor C.
  * V_0 = S - L_1, V_1 = S - L_0, both = A^2 with coordinates (s, z_i), b = i + s^2 z_i  (z_0 = z_1 + s^-2 on the overlap).
  * C meets V_i in a curve of A^2 with equation g_i(s, z_i) (generator of the elimination ideal, computed by Groebner
    elimination with saturation by x(t); no resultant).  A^2 is factorial, so C is principal on each chart.
  * On the overlap g_0(s, z_1 + s^-2) = lambda * s^k * g_1(s, z_1), and then [C] = k * ell, because ell = [L_0] has local
    equations s on V_0 and 1 on V_1 (transition s), and L_1 has 1 on V_0, s on V_1 (transition 1/s: [L_1] = -ell).
Also checked: the parametrisation is birational onto C (elimination ideal of (s-x, b-B) has b-degree n), C lies on S.
Exact arithmetic over Q; ends with PASS or FAIL (exit code 1)."""
import sympy as sp, random, sys
t, s, b, z, w = sp.symbols('t s b z w')
random.seed(5)

def make_B(roots, labels, mults, extra):
    """B with B = label_r to order 2 e_r at each root r: unknown coefficients, linear system (no CRT)."""
    n = sum(mults)
    deg = 2*n - 1
    cs = sp.symbols('q0:%d' % (deg+1))
    Bq = sum(cs[k]*t**k for k in range(deg+1))
    eqs = []
    for r, l, e in zip(roots, labels, mults):
        for j in range(2*e):
            val = sp.diff(Bq, t, j).subs(t, r)
            eqs.append(val - (l if j == 0 else 0))
    sol = sp.solve(eqs, cs, dict=True)[0]
    Bq = Bq.subs(sol)
    free = [c for c in cs if Bq.has(c)]
    Bq = Bq.subs({c: 0 for c in free})
    x = sp.expand(sp.prod([(t - r)**e for r, e in zip(roots, mults)]))
    return x, sp.expand(Bq + x**2*extra)

def chart_equation(x, B, i):
    """generator of the closure of C in V_i = A^2(s,z):  eliminate t,w from (s - x, z*x^2 - (B - i), 1 - w*x)."""
    G = sp.groebner([s - x, z*x**2 - (B - i), 1 - w*x], t, w, s, z, order='lex')
    el = [g for g in G.exprs if not g.has(t) and not g.has(w)]
    assert len(el) == 1, el          # elimination ideal is principal (irreducible plane curve)
    g = sp.factor_list(el[0])[1]
    assert len(g) == 1 and g[0][1] == 1, g
    return sp.expand(g[0][0])

def birational(x, B):
    G = sp.groebner([s - x, b - B], t, b, s, order='lex')
    el = [g for g in G.exprs if not g.has(t)]
    assert len(el) == 1
    return sp.degree(el[0], b) == sp.degree(x, t)

def cartier_class(g0, g1):
    h = sp.together(g0.subs(z, z + 1/s**2) / g1)
    h = sp.cancel(h)
    num, den = sp.fraction(h)
    # must be lambda * s^k : numerator and denominator monomials in s alone (no z)
    assert not num.has(z) and not den.has(z), h
    pn = sp.Poly(num, s); pd = sp.Poly(den, s)
    assert len(pn.terms()) == 1 and len(pd.terms()) == 1, h
    return pn.terms()[0][0][0] - pd.terms()[0][0][0]

cases = [([0], [0], [1]),                   # graph b = s^2 h, n=1, n0=1  -> -2
         ([0], [1], [1]),                   # n1 = 1 -> +2
         ([0, 1], [0, 1], [1, 1]),         # n0=n1=1 -> 0
         ([0, 1, -1], [1, 0, 0], [1, 1, 1]),
         ([0, 2], [0, 0], [1, 1]),
         ([0, 1, 2], [0, 0, 1], [1, 1, 1]),
         ([0, 1], [0, 1], [2, 1]),         # a double root
         ([0, 3], [1, 0], [2, 1]),
         ([1, 2, 3, 5], [0, 1, 1, 0], [1, 1, 1, 1]),
         ([0, 1], [0, 0], [3, 1])]
ok = True
used = 0
for roots, labels, mults in cases:
    extra = random.choice([1, t, t**2 - 3])
    x, B = make_B(roots, labels, mults, extra)
    assert sp.cancel(B*(B-1)/x**2).is_polynomial(t), "c not regular"
    assert sp.expand(x**2*sp.cancel(B*(B-1)/x**2) - B*(B-1)) == 0
    n0 = sum(e for e, l in zip(mults, labels) if l == 0); n1 = sum(e for e, l in zip(mults, labels) if l == 1)
    bir = birational(x, B)
    g0 = chart_equation(x, B, 0); g1 = chart_equation(x, B, 1)
    k = cartier_class(g0, g1)
    pred = -2*(n0 - n1)
    if not bir:          # parametrisation not birational onto C (e.g. B = x^2): outside the hypothesis of Lemma 4.1(iii)
        print("   (skipped: t -> (x,B) is not birational onto its image)"); continue
    good = (k == pred)
    ok &= good
    used += 1
    print("x=%s, B=%s | birational=%s | n0=%d n1=%d | transition exponent k=%d, predicted %d | %s" %
          (x, B, bir, n0, n1, k, pred, "ok" if good else "MISMATCH"), flush=True)
# sanity on the method itself: L_0, L_1 as curves in the charts
# L_0: g0 = s, g1 = 1 -> k = +1;  L_1: g0 = 1, g1 = s -> k = -1
assert cartier_class(s, sp.Integer(1)) == 1 and cartier_class(sp.Integer(1), s) == -1
print("sanity: [L_0] = +ell, [L_1] = -ell from the same transition rule")
ok &= used >= 9
print("cases used: %d" % used)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
