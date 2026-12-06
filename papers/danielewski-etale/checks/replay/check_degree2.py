"""Section 5 (degree two) and the parity lemma.
(a) parity formula  div_S P = C + 2 n0 L0 + 2 n1 L1  on random polynomially parametrised curves of S (exact, by resultants);
(b) the family eta = theta o e_2 o lambda (theta, lambda in Aut(S) of the form below): lands on S, kappa = const, degree 2,
    omits exactly theta(D_0), (H) holds."""
import sympy as sp, random
from sfun import *
R = Report("check_degree2")
t, X, bb, zz = sp.symbols('t X bb zz')
random.seed(11)

def hermite_B(roots, labels, mults):
    """polynomial B with B = label mod (t-r)^(2e) at each root r of multiplicity e"""
    xs = sp.prod([(t - r)**(2*e) for r, e in zip(roots, mults)])
    B = sp.Integer(0)
    for r, l, e in zip(roots, labels, mults):
        Mj = sp.cancel(xs/(t - r)**(2*e))
        inv = sp.invert(Mj, (t - r)**(2*e), t)
        B += l*Mj*inv
    return sp.expand(sp.rem(B, xs, t))

def parity_case(roots, labels, mults=None):
    mults = mults or [1]*len(roots)
    x = sp.expand(sp.prod([(t - r)**e for r, e in zip(roots, mults)]))
    B = sp.expand(hermite_B(roots, labels, mults) + x**2*random.choice([0, 1, t, t**2 - 3]))
    cc = sp.cancel(B*(B-1)/x**2)
    assert sp.fraction(cc)[1].is_number
    n0 = sum(e for e, l in zip(mults, labels) if l == 0); n1 = sum(e for e, l in zip(mults, labels) if l == 1)
    Pol = sp.resultant(x - X, bb - B, t)
    fl = sp.factor_list(Pol)[1]
    irred = len(fl) == 1 and fl[0][1] == 1
    ords = []
    for i in (0, 1):
        pp = sp.Poly(sp.expand(Pol.subs(bb, i + X**2*zz)), X)
        ords.append(min(m[0] for m, _ in pp.terms()))
    return irred, ords, (2*n0, 2*n1)

cases = [([0, 1, -1], [1, 0, 0]),                       # the control curve with B=(t^2-1)^2 up to the CRT choice
         ([0, 2], [0, 1]), ([0, 1, 2], [0, 0, 1]), ([1, 2, 3, 5], [0, 1, 1, 0]), ([0, 1, 2, 3, 4], [1, 0, 0, 0, 1])]
cases += [([0, 1], [0, 1], [2, 1]), ([0, 3], [1, 0], [2, 2])]
for cs in cases:
    roots, labels = cs[0], cs[1]
    irred, ords, pred = parity_case(*cs)
    R.check("roots %s labels %s: P irreducible=%s, orders along L0,L1 = %s, predicted 2n_i = %s" % (roots, labels, irred, ords, pred),
            irred and tuple(ords) == pred)
# Codex control curve (s,b,c) = (t^3-t, (t^2-1)^2, t^2-2): n0 = 2, n1 = 1
x = t**3 - t; B = (t**2 - 1)**2
R.check("control curve lies on S", sp.expand(x**2*(t**2 - 2) - B*(B-1)) == 0)
Pol = sp.resultant(x - X, bb - B, t)
o = [min(m[0] for m, _ in sp.Poly(sp.expand(Pol.subs(bb, i + X**2*zz)), X).terms()) for i in (0, 1)]
R.check("control curve: orders (4,2) = (2 n0, 2 n1), class -2(n0-n1) = -2", o == [4, 2])

# (b) the family
def aut(eps, lam, hpoly):
    """lambda: (s,Z,c) -> (lam s, eps Z + s^2 h(s), lam^-2 (c + eps Z h/2 + s^2 h^2/4))"""
    def f(m):
        ss, ZZ, cc_ = m
        h = hpoly(ss)
        return (lam*ss, eps*ZZ + ss**2*h, (cc_ + eps*ZZ*h/2 + ss**2*h**2/4)/lam**2)
    return f
def e2(m):
    ss, ZZ, cc_ = m
    return (2*ss*ZZ, 2*ZZ**2 - 1, cc_)
ident = (s, Z, c)
for (eps1, lam1, h1, eps2, lam2, h2) in [
        (1, 1, lambda u: 0*u, 1, 1, lambda u: 0*u),
        (1, 1, lambda u: 1 + 0*u, 1, 1, lambda u: 0*u),
        (-1, 2, lambda u: u + 1, 1, 1, lambda u: 2 + 0*u),
        (1, -1, lambda u: u**2, -1, 3, lambda u: u - 1)]:
    lam_ = aut(eps1, lam1, h1); th = aut(eps2, lam2, h2)
    m = tuple(reduce_S(q) for q in th(e2(lam_(ident))))
    tag = "eps1=%s lam1=%s eps2=%s lam2=%s" % (eps1, lam1, eps2, lam2)
    R.check(tag + ": lands on S", on_S(m))
    k = kappa(m)
    R.check(tag + ": kappa constant = %s (etale)" % k, k.free_symbols == set() and k != 0)
    R.check(tag + ": (H) s | eta^*s", sp.simplify(m[0].subs(s, 0)) == 0 or reduce_S(m[0].subs(s, 0)) == 0)
    # omitted curve theta(D_0): points theta(u,-1,0)
    Dpts = [th((sp.Rational(u), sp.Integer(-1), sp.Integer(0))) for u in (0, 1, -2, 3)]
    Dpts = [tuple(sp.nsimplify(q) for q in p) for p in Dpts]
    R.check(tag + ": fibres over 4 points of theta(D_0) are empty", all(fibre_count(m, p) == 0 for p in Dpts))
    offs = [pt_on_S(2, 3), pt_on_S(sp.Rational(1, 3), 4), (0, 1, 5), (0, -1, 5)]
    R.check(tag + ": generic and special fibres off theta(D_0) have 2 points", all(fibre_count(m, p) == 2 for p in offs if p not in Dpts))
R.finish()
