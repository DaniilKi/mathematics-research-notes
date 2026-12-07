"""Lemma C.1 (cotangent chart) and the classical (commutative) model, exact (SymPy, Q).

Chart: r = x(2-3xq), y = 2-3xq  <->  x = r/y, q = y(2-y)/(3r); Jacobian d(r,y)/d(x,q) = -3r;
V = 3x^2 d_x + (2-6xq) d_q = -3r d_y;  D0 = (1+3xq)/2 d_x - 3q^2 d_q = d_r + (D0 y) d_y,
D0 y = -y(2-y)(y-1)/(2r);  the gauge one-form (b/r^3, -3J/r^4) is closed.
Classical model, bracket {f,g} = sum f_{p_i} g_{q_i} - f_{q_i} g_{p_i} (so {p_r, r} = 1), for an
arbitrary function lambda(r):  {s,t} = 1, {r,s} = {r,t} = 0, {delta,r} = 1, {delta,s} = {delta,t} = 0,
{alpha,beta} = 5184 r^3, quartic zeta^4 - 6 alpha zeta^2 + 8 beta zeta - 3 alpha^2 + 1728 lambda = 0,
chart and interpolated models related by the classical gauge.
Polynomiality of the interpolated classical model in (x,q,p_x,p_q) for lambda = 1, 1+r^5, 1+t r^5+r^9.
"""
import sys
sys.dont_write_bytecode = True
import sympy as sp
from ops import report

x, q, r, y, pr, py, px, pq, tt = sp.symbols('x q r y p_r p_y p_x p_q t')
lam = sp.Function('lam')
res = []
print('check_chart_classical: SymPy over Q, generic lambda(r)')

# ---- chart
R_ = x * (2 - 3 * x * q); Y_ = 2 - 3 * x * q
res.append(('inverse chart x=r/y, q=y(2-y)/(3r)',
            sp.simplify((R_ / Y_) - x) == 0 and sp.simplify(Y_ * (2 - Y_) / (3 * R_) - q) == 0))
Jm = sp.Matrix([[sp.diff(R_, x), sp.diff(R_, q)], [sp.diff(Y_, x), sp.diff(Y_, q)]])
res.append(('Jacobian d(r,y)/d(x,q) = -3r', sp.expand(Jm.det() - (-3 * R_)) == 0))
vf = lambda a, b, f: sp.expand(a * sp.diff(f, x) + b * sp.diff(f, q))
Va, Vb = 3 * x ** 2, 2 - 6 * x * q
res.append(('V(r)=0, V(y)=-3r', vf(Va, Vb, R_) == 0 and sp.expand(vf(Va, Vb, Y_) + 3 * R_) == 0))
Da, Db = (1 + 3 * x * q) / 2, -3 * q ** 2
d0y = sp.expand(vf(Da, Db, Y_))
res.append(('D0(r)=1, D0(y) = -y(2-y)(y-1)/(2r)', vf(Da, Db, R_) == 1 and
            sp.simplify(d0y - (-Y_ * (2 - Y_) * (Y_ - 1) / (2 * R_))) == 0))
bY = 1 - sp.Rational(15, 4) * y ** 2 + sp.Rational(9, 8) * y ** 3 - sp.Rational(99, 32) * y ** 2 * (y - 2) ** 2
JY = sp.integrate(bY, (y, 0, y))
res.append(('gauge one-form closed: d_r(b/r^3) = d_y(-3J/r^4)',
            sp.simplify(sp.diff(bY / r ** 3, r) - sp.diff(-3 * JY / r ** 4, y)) == 0))


# ---- classical model
def br(f, g):
    return sp.together(sp.diff(f, pr) * sp.diff(g, r) - sp.diff(f, r) * sp.diff(g, pr)
                       + sp.diff(f, py) * sp.diff(g, y) - sp.diff(f, y) * sp.diff(g, py))


def model(L, interp, t0=24):
    a = r ** 3
    b = bY if interp else 0
    J = JY if interp else 0
    h = a * py + b
    zeta = (h ** 2 - L) / y
    alpha = zeta ** 2 + t0 * h
    beta = zeta ** 3 + sp.Rational(3, 2) * t0 * h * zeta + sp.Rational(3, 8) * t0 ** 2 * y
    s = (alpha - 24) / r ** 2
    t = beta / (5184 * r)
    e = 5 * r * pr + 9 * y * py + (9 * y * b - 15 * J) / a
    delta = (e - L * zeta / a - 4 * s * t + 144 * t / r ** 2) / (5 * r) + sp.diff(L, r) * zeta / (12 * a)
    return dict(h=h, zeta=zeta, alpha=alpha, beta=beta, s=s, t=t, delta=delta)


z0 = lambda e: sp.simplify(e) == 0
for interp in (False, True):
    tag = 'interp' if interp else 'chart'
    M = model(lam(r), interp)
    s, t, d = M['s'], M['t'], M['delta']
    res.append((tag + ': {s,t} = 1', z0(br(s, t) - 1)))
    res.append((tag + ': {r,s} = {r,t} = 0', z0(br(r, s)) and z0(br(r, t))))
    res.append((tag + ': {delta,r} = 1', z0(br(d, r) - 1)))
    res.append((tag + ': {delta,s} = 0', z0(br(d, s))))
    res.append((tag + ': {delta,t} = 0', z0(br(d, t))))
    res.append((tag + ': {alpha,beta} = 5184 r^3', z0(br(M['alpha'], M['beta']) - 5184 * r ** 3)))
    zt = M['zeta']
    res.append((tag + ': quartic in zeta', z0(zt ** 4 - 6 * M['alpha'] * zt ** 2 + 8 * M['beta'] * zt
                                             - 3 * M['alpha'] ** 2 + 1728 * lam(r))))
# classical gauge relates the two models
Mc, Mi = model(lam(r), False), model(lam(r), True)
gauge = {py: py + bY / r ** 3, pr: pr - 3 * JY / r ** 4}
res.append(('classical gauge maps chart model to interpolated model',
            all(z0(Mc[k].subs(gauge, simultaneous=True) - Mi[k]) for k in ('s', 't', 'delta'))))


# ---- polynomiality of the interpolated classical model in physical coordinates
def physical(f):
    # cotangent rule: p_r = x_r p_x + q_r p_q, p_y = x_y p_x + q_y p_q  (x = r/y, q = y(2-y)/(3r))
    xr, qr = sp.diff(r / y, r), sp.diff(y * (2 - y) / (3 * r), r)
    xy, qy = sp.diff(r / y, y), sp.diff(y * (2 - y) / (3 * r), y)
    g = f.subs({pr: xr * px + qr * pq, py: xy * px + qy * pq}, simultaneous=True)
    g = g.subs({r: R_, y: Y_}, simultaneous=True)
    return sp.cancel(sp.together(g))


for name, L in (('1', sp.Integer(1)), ('1+r^5', 1 + r ** 5), ('1+t r^5+r^9', 1 + tt * r ** 5 + r ** 9)):
    M = model(L, True)
    ok = True
    for k in ('s', 't', 'delta'):
        g = physical(M[k])
        num, den = sp.fraction(g)
        if sp.Poly(den, x, q, px, pq).total_degree() != 0:
            ok = False
            print('   not polynomial:', name, k, 'denominator', sp.factor(den))
    res.append(('interp classical model polynomial in (x,q,p_x,p_q), lambda=%s' % name, ok))
report(res)
