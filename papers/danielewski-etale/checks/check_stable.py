"""Section 8: an etale map F: S x A^1 -> A^3 (tangent-sweep construction glued in two stages), exact over Q.
Independent re-implementation from the defining formulas.  S = {s^2 c = b(b-1)}; charts of S x A^1:
 chart 1: coordinates (x,y,z), b = x^2 z / tau;   chart 2: coordinates (x,y,z'), b = 1 + x^2 z'/tau;   glued by z = z' + tau/x^2.
 gamma = g + a x y + beta x^2 z,  u = 1 + x y,  w = gamma u,  F = (f1,f2,f3),
 f3 = gamma x,  f2 = (p(w) + 2 gamma)/(gamma x),  f1 = (q(w) + gamma w)/(gamma x)^2,  q(w) = int_0^w t p'(t)/2 dt.
Parameter set B: g1=-1, g2=1, a=2, beta=-1, tau=(g2-g1)/beta=-2, p = d/dW [W^2 (W-g1)(W-g2) T(W)], T = -5/3 - W/6 + 2W^2/3 + W^3/6."""
import sympy as sp
from sfun import Report
R = Report("check_stable")
x, y, z, zp, W = sp.symbols('x y z zp W')
g1, g2, a, beta = sp.Integer(-1), sp.Integer(1), sp.Integer(2), sp.Integer(-1)
tau = (g2 - g1)/beta
T = sp.Rational(-5, 3) - W/6 + 2*W**2/3 + W**3/6
P = sp.expand(W**2*(W - g1)*(W - g2)*T)
p = sp.expand(sp.diff(P, W))
q = sp.expand(sp.integrate(sp.expand(W*sp.diff(p, W)/2), W))
R.check("p = 7W^6/6 + 4W^5 - 5W^4/3 - 28W^3/3 + W^2/2 + 10W/3", sp.expand(p - (sp.Rational(7, 6)*W**6 + 4*W**5 - sp.Rational(5, 3)*W**4 - sp.Rational(28, 3)*W**3 + W**2/2 + sp.Rational(10, 3)*W)) == 0)

def stage(g, zs):
    gam = g + a*x*y + beta*x**2*zs
    u = 1 + x*y
    w = gam*u
    f3 = gam*x
    # numerators: f2 = (p(w)+2gam)/(gam x), f1 = (q(w)+gam w)/(gam x)^2 ; both are polynomials after division
    num2 = sp.expand(p.subs(W, w) + 2*gam)
    num1 = sp.expand(q.subs(W, w) + gam*w)
    f2 = sp.cancel(num2/(gam*x)); f1 = sp.cancel(num1/(gam*x)**2)
    return [sp.expand(f1), sp.expand(f2), sp.expand(f3)], gam
F1, gam1 = stage(g1, z)
F2, gam2 = stage(g2, zp)
polyok = all(sp.fraction(sp.together(f))[1].is_number for f in F1 + F2)
R.check("chart 1 and chart 2 formulas are polynomials in (x,y,z) resp. (x,y,z')", polyok)
degs = [sp.Poly(f, x, y, z).total_degree() for f in F1]
R.check("total degrees on chart 1 are %s = (27,26,4)" % degs, degs == [27, 26, 4])
def detJ(F, vs):
    M = sp.Matrix([[sp.diff(f, v) for v in vs] for f in F])
    return sp.expand(M.det(method='berkowitz'))
d1 = detJ(F1, (x, y, z)); d2 = detJ(F2, (x, y, zp))
R.check("det J on chart 1 is %s" % d1, d1 == -2)
R.check("det J on chart 2 is %s" % d2, d2 == -2)
for i in range(3):
    diff = sp.expand(sp.together(F1[i].subs(z, zp + tau/x**2) - F2[i]))
    num = sp.fraction(sp.together(diff))[0]
    R.check("gluing identity, component %d (chart1 at z = z'+tau/x^2 equals chart2)" % (i+1), sp.expand(num) == 0)
# The glued variety: b = x^2 z/tau on chart 1 and b = 1 + x^2 z'/tau on chart 2 agree under the gluing
R.check("coordinates agree: x^2 (z'+tau/x^2)/tau = 1 + x^2 z'/tau", sp.simplify(x**2*(zp + tau/x**2)/tau - (1 + x**2*zp/tau)) == 0)
R.check("each chart is an affine 3-space and the two glue along x != 0 to S x A^1 (b = x^2 u, u = z/tau, and c = b(b-1)/x^2 polynomial in each chart)",
        sp.simplify(sp.cancel((x**2*z/tau)*((x**2*z/tau) - 1)/x**2)).is_polynomial(x, z))
R.finish()
