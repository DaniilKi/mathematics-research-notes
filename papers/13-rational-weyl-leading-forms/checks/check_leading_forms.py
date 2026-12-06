"""Independent exact check for Paper 13 (rational Weyl leading forms).

(1) Critical equation: for F = x^d f(t), t = xi/x, f = prod (t-r_i)^{m_i} with distinct rational r_i,
    a rational leading symbol of a unit-commutator partner at the critical degree 2-d exists iff the
    polynomial G with  d f G' - 2 f' G = d f  exists (G = -d f u).  We solve this linear system exactly for every
    multiplicity partition of d <= 9 (several random root choices) and compare with the classification:
    solvable  <=>  one root, or two roots of unequal multiplicity.
(2) Realisation: in the Weyl algebra [E P^{-1}/(r-s), P] = 1 for P = x^r D^s, E = xD, r != s, checked as
    operators on a generic test function after clearing P:  [E, P] = (r-s) P.
(3) Contrast: P = (x^4+x) D = d/ds with ds = dx/(x^4+x) has a logarithmic primitive, so Q=-s is not rational;
    x^4 D has the rational primitive -1/(3x^3).
Prints parameters and PASS/FAIL.
"""
import sys, random, itertools
import sympy as sp
from sympy.utilities.iterables import partitions

t = sp.symbols('t')
ok = True
random.seed(20261206)

def solvable(mults, roots):
    d = sum(mults)
    f = sp.prod([(t - r)**m for r, m in zip(roots, mults)])
    n = d + 3
    cs = sp.symbols('c0:%d' % (n+1))
    G = sum(c*t**i for i, c in enumerate(cs))
    eq = sp.expand(d*f*sp.diff(G, t) - 2*sp.diff(f, t)*G - d*f)
    eqs = sp.Poly(eq, t).all_coeffs()
    sol = sp.linsolve(eqs, *cs)
    return sol != sp.EmptySet

count = 0
for d in range(1, 10):
    for p in partitions(d):
        mults = sorted([k for k, v in p.items() for _ in range(v)], reverse=True)
        pred = (len(mults) == 1) or (len(mults) == 2 and mults[0] != mults[1])
        for trial in range(2 if d > 6 else 3):
            roots = random.sample(range(-9, 10), len(mults))
            got = solvable(mults, roots)
            count += 1
            if got != pred:
                ok = False; print("FAIL", mults, roots, got, pred)
print("critical-equation cases checked:", count)

# (2) realisation
x = sp.symbols('x'); g = sp.Function('g')(x)
def Dn(e, k):
    for _ in range(k): e = sp.diff(e, x)
    return e
for r in range(0, 6):
    for s in range(0, 6):
        if r == s: continue
        P = lambda e: x**r*Dn(e, s)
        E = lambda e: x*sp.diff(e, x)
        lhs = sp.simplify(E(P(g)) - P(E(g)) - (r - s)*P(g))
        if lhs != 0: ok = False; print("FAIL realisation", r, s)
print("realisation [E,P]=(r-s)P checked for 0<=r,s<=5")

# (3) contrast
y = sp.symbols('y')
prim_mixed = sp.integrate(1/(y**4 + y), y)
prim_pure = sp.integrate(1/y**4, y)
if not prim_mixed.has(sp.log): ok = False; print("FAIL: expected log in primitive of 1/(x^4+x)")
if prim_pure.has(sp.log): ok = False; print("FAIL: x^4 D should have rational primitive")
print("contrast: primitive of dx/(x^4+x) =", prim_mixed)
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
