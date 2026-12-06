"""Exact check of the explicit mate symbol (paper 13, corollary 'the leading symbol of a mate').
Convention (corrected after the referee found a sign error in the first revision): xi <-> D, [D,x] = 1, and
      {u,v} = u_xi v_x - u_x v_xi         (so {xi,x} = 1 and the symbol of [Q,P] is {q,F}).
For F = c l1^m1 l2^m2 with l1 = xi - a x, l2 = xi - b x, m1 != m2, a != b, d = m1+m2, the symbol
      q = - l1 l2 / ((m1-m2) {l1,l2} F),     {l1,l2} = a - b,
is homogeneous of degree 2-d and satisfies {q,F} = 1 exactly.
Single root F = c l^d, l = xi - a x: q0 = - x / (c d l^(d-1)) satisfies {q0,F} = +1 exactly, and the
centraliser element l^(2-d) satisfies {l^(2-d),F} = 0.
Operator tests (the failing counterexample of the first revision): with Dx = xD + 1 acting on a generic g(x),
  P = D^3 - D^2 x  has [P,D] = D^2, so [D^-1,P] = 1 and the top F = xi^2 (xi - x) has symbol q = 1/xi;
  [1/x, x^2 D] = 1 and the top F = x^2 xi has symbol q = 1/x (this form has the roots x=0 and xi=0, so it is outside the
  chart l_i = xi - a_i x; the formula in its covariant form with l1 = xi, l2 = x, {xi,x} = 1 gives 1/x; the covariant form
  {q,F} = 1 is also checked for random pairs of non-proportional linear forms).
Random exact rational parameters. Prints PASS/FAIL.
"""
import sys, random
import sympy as sp
x, xi = sp.symbols('x xi')
g = sp.Function('g')(x)
def pb(u, v): return sp.diff(u, xi)*sp.diff(v, x) - sp.diff(u, x)*sp.diff(v, xi)
random.seed(3)
ok = True
n = 0
# sanity of the convention: {xi,x} = 1 = symbol of [D,x]
if pb(xi, x) != 1: ok = False; print("FAIL convention")
for _ in range(14):
    a, b = random.sample([sp.Rational(k, random.choice([1, 2, 3])) for k in range(-6, 7)], 2)
    if a == b: continue
    m1, m2 = random.sample(range(1, 7), 2)
    c = sp.Rational(random.randint(1, 9), random.randint(1, 5))
    l1 = xi - a*x; l2 = xi - b*x
    F = c*l1**m1*l2**m2
    if pb(l1, l2) != a - b: ok = False; print("FAIL bracket of linear forms")
    q = -l1*l2/((m1 - m2)*pb(l1, l2)*F)
    r = sp.simplify(pb(q, F))
    n += 1
    if r != 1: ok = False; print("FAIL two-root", a, b, m1, m2, c, r)
for _ in range(6):
    a = sp.Rational(random.randint(-5, 5), random.randint(1, 4)); d = random.randint(1, 7)
    c = sp.Rational(random.randint(1, 9), random.randint(1, 5))
    l = xi - a*x
    F = c*l**d
    q0 = -x/(c*d*l**(d - 1))
    r = sp.simplify(pb(q0, F))
    n += 1
    if r != 1: ok = False; print("FAIL single root", a, d, c, r)
    if sp.simplify(pb(l**(2 - d), F)) != 0: ok = False; print("FAIL centraliser")
# operator tests, D = d/dx, products are compositions applied to g
D = lambda f, k=1: sp.diff(f, x, k)
Pg = lambda f: D(f, 3) - D(x*f, 2)            # P = D^3 - D^2 x
comm_PD = sp.expand(Pg(D(g)) - D(Pg(g)))      # [P,D] g
if sp.simplify(comm_PD - D(g, 2)) != 0: ok = False; print("FAIL [P,D] = D^2")
# [D^-1, P] = 1  <=>  D^-1 [P,D] D^-1 = 1 <=> [P,D] = D^2
a_, b_, m1_, m2_ = 0, 1, 2, 1
l1 = xi; l2 = xi - x; F = xi**2*(xi - x)
q = -l1*l2/((m1_ - m2_)*pb(l1, l2)*F)
if sp.simplify(q - 1/xi) != 0 or sp.simplify(pb(q, F) - 1) != 0: ok = False; print("FAIL symbol of D^-1")
comm2 = sp.simplify((1/x)*(x**2*D(g)) - x**2*D(g/x))
if sp.simplify(comm2 - g) != 0: ok = False; print("FAIL [1/x, x^2 D] = 1")
if sp.simplify(pb(1/x, x**2*xi) - 1) != 0: ok = False; print("FAIL symbol of 1/x")
# general linear forms (symplectic covariance of the formula): l1 = al1 xi + be1 x, l2 = al2 xi + be2 x non-proportional,
# F = c l1^m1 l2^m2, q = -l1 l2 / ((m1-m2) {l1,l2} F), {l1,l2} = al1 be2 - be1 al2 (including l1 = xi, l2 = x: F = x^2 xi example)
for (al1, be1, al2, be2, m1c, m2c, cc) in [(1, 0, 0, 1, 1, 2, 1), (1, 0, 0, 1, 3, 1, 5), (0, 1, 2, 3, 2, 5, 7)] +         [tuple(random.choice([-3, -2, -1, 1, 2, 3, 5]) if i < 4 else random.sample(range(1, 7), 2)[0] if i < 6 else 1 for i in range(7))
         for _ in range(6)]:
    l1 = al1*xi + be1*x; l2 = al2*xi + be2*x
    if sp.expand(pb(l1, l2)) == 0 or m1c == m2c: continue
    Fg = cc*l1**m1c*l2**m2c
    qg = -l1*l2/((m1c - m2c)*pb(l1, l2)*Fg)
    n += 1
    if sp.simplify(pb(qg, Fg) - 1) != 0: ok = False; print("FAIL general linear forms", al1, be1, al2, be2, m1c, m2c, cc)
q_x2xi = -xi*x/((1 - 2)*pb(xi, x)*(x**2*xi))
if sp.simplify(q_x2xi - 1/x) != 0: ok = False; print("FAIL F = x^2 xi gives 1/x")
n += 1
n += 3
# the substitution G = d f u turns {q,F} = 1 (q = x^(2-d) u(t), F = x^d f(t), t = xi/x) into equation (1)
tt, dd = sp.symbols('t d')
fu, uu = sp.Function('f')(tt), sp.Function('u')(tt)
Gs = dd*fu*uu
lhs1 = sp.diff(Gs, tt) - (2/dd)*sp.diff(fu, tt)/fu*Gs          # G' - (2/d)(f'/f) G
symb = dd*fu*sp.diff(uu, tt) - (2 - dd)*uu*sp.diff(fu, tt)      # d f u' - (2-d) u f'
if sp.simplify(lhs1 - symb) != 0: ok = False; print("FAIL substitution G = d f u")
# and {q,F} computed in x, xi equals x^(d-2+2-d)... (symbol identity with generic f, u, integer d = 3 test)
fx = sp.Function('f'); ux = sp.Function('u')
for dnum in (3, 5):
    qq = x**(2 - dnum)*ux(xi/x); FF = x**dnum*fx(xi/x)
    br = sp.simplify(pb(qq, FF) - (dnum*fx(xi/x)*sp.diff(ux(tt), tt).subs(tt, xi/x) - (2 - dnum)*ux(xi/x)*sp.diff(fx(tt), tt).subs(tt, xi/x)))
    if br != 0: ok = False; print("FAIL bracket in t-variable", dnum, br)
n += 3
print("cases:", n, "(two-root and single-root cases give {q,F} = 1 exactly; operator tests [P,D]=D^2, [1/x,x^2D]=1)")
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
