"""Section 2 checks: charts, volume form, Poisson bracket, Poisson criterion ingredients.
S: s^2 c = b(b-1); charts V0 = S minus L1: b = s^2 z0, c = z0 (s^2 z0 - 1);  V1 = S minus L0: b = 1 + s^2 z1, c = z1 (s^2 z1 + 1).
Prints parameters; last line RESULT: PASS / FAIL."""
import sympy as sp, itertools, random
from sfun import Report
R = Report("check_basics")
s, z0, z1, b, c = sp.symbols('s z0 z1 b c')
D = b*(b-1)

# 1. charts parametrise S and glue by z0 = z1 + s^-2
b0, c0 = s**2*z0, z0*(s**2*z0 - 1)
b1, c1 = 1 + s**2*z1, z1*(s**2*z1 + 1)
R.check("chart 0 lies on S", sp.expand(s**2*c0 - b0*(b0-1)) == 0)
R.check("chart 1 lies on S", sp.expand(s**2*c1 - b1*(b1-1)) == 0)
R.check("gluing z0 = z1 + s^-2 : b agrees", sp.simplify(b0.subs(z0, z1 + s**-2) - b1) == 0)
R.check("gluing z0 = z1 + s^-2 : c agrees", sp.simplify(c0.subs(z0, z1 + s**-2) - c1) == 0)
# volume form: ds^db = s^2 ds^dz_i
for (bb, zz) in ((b0, z0), (b1, z1)):
    jac = sp.diff(s, s)*sp.diff(bb, zz) - 0
    R.check("ds^db = s^2 ds^dz", sp.simplify(jac - s**2) == 0)

# 2. the bracket {f,g} defined by df^dg = {f,g} omega, omega = ds^db/s^2 : {f,g} = s^2 (f_s g_b - f_b g_s) for f,g in C[s^{+-1}, b]
def br(f, g):
    return sp.expand(s**2*(sp.diff(f, s)*sp.diff(g, b) - sp.diff(f, b)*sp.diff(g, s)))
random.seed(1)
okf = True
for _ in range(25):
    a, e = random.randint(-5, 5), random.randint(-5, 5)
    P = sum(random.randint(-3, 3)*b**k for k in range(4)); Q = sum(random.randint(-3, 3)*b**k for k in range(4))
    lhs = br(s**a*P, s**e*Q)
    rhs = s**(a+e+1)*(a*P*sp.diff(Q, b) - e*sp.diff(P, b)*Q)
    okf = okf and sp.expand(lhs - rhs) == 0
R.check("{s^a P, s^e Q} = s^(a+e+1)(a P Q' - e P' Q) on 25 random cases", okf)

# 3. Jacobian in each chart equals the bracket; both charts agree on the overlap
def jac_chart(f, g, bb, cc, zz):
    F = f.subs({b: bb, c: cc}); G = g.subs({b: bb, c: cc})
    return sp.expand(sp.diff(F, s)*sp.diff(G, zz) - sp.diff(F, zz)*sp.diff(G, s))
okj = True
for _ in range(10):
    f = sum(random.randint(-2, 2)*s**i*b**j*c**k for i in range(3) for j in range(3) for k in range(2))
    g = sum(random.randint(-2, 2)*s**i*b**j*c**k for i in range(3) for j in range(3) for k in range(2))
    J0 = jac_chart(f, g, b0, c0, z0); J1 = jac_chart(f, g, b1, c1, z1)
    okj = okj and sp.simplify(J0.subs(z0, z1 + s**-2) - J1) == 0
    # the bracket evaluated by the formula with c = D/s^2
    ff = f.subs(c, D/s**2); gg = g.subs(c, D/s**2)
    okj = okj and sp.simplify(br(ff, gg).subs(b, b0) - J0) == 0
R.check("Jacobian in chart 0 = {f,g}; chart 1 agrees on overlap (10 random pairs in O(S))", okj)

# 4. f = s has no mate in O(S) (characteristic 0): {s,g}=1 means g_b = s^-2, g = b s^-2 + phi(s).
# O(S) membership: regular in both charts.  Window s^-6..s^6.
phi = sp.symbols('p0:13')   # phi(s) = sum p_k s^(k-6)
g = b/s**2 + sum(phi[k]*s**(k-6) for k in range(13))
G0 = sp.expand(g.subs(b, b0)); G1 = sp.expand(g.subs(b, b1))
eqs = []
for G, zz in ((G0, z0), (G1, z1)):
    P = sp.Poly(sp.expand(G*s**20), s, zz)
    for (i, j), co in P.terms():
        if i < 20:
            eqs.append(co)
sol = sp.linsolve(eqs, *phi)
R.check("no g in O(S) (window) with {s,g}=1: system inconsistent", sol == sp.EmptySet)

# 5. no weight-homogeneous pair: f = s^a P, g = s^e Q, a+e = -1, P,Q in the weight spaces of O(S); a P Q' - e P' Q = 1 impossible
def m_of(w):
    return 0 if w >= 0 else (-w + 1)//2
allok = True
x = sp.symbols('x')
for a in range(-6, 7):
    e = -1 - a
    ma, me = m_of(a), m_of(e)
    for da, de in ((2, 2), (3, 3), (4, 4)):
        pa = sp.symbols('u0:%d' % (da+1)); qa = sp.symbols('v0:%d' % (de+1))
        P = (x*(x-1))**ma*sum(pa[k]*x**k for k in range(da+1))
        Q = (x*(x-1))**me*sum(qa[k]*x**k for k in range(de+1))
        expr = sp.expand(a*P*sp.diff(Q, x) - e*sp.diff(P, x)*Q - 1)
        eqs = sp.Poly(expr, x).all_coeffs()
        G = sp.groebner(eqs, *(pa+qa), order='grevlex')
        allok = allok and list(G.exprs) == [1]
R.check("weights a+e=-1, a in [-6,6], deg bounds (2,2),(3,3),(4,4): a P Q' - e P' Q = 1 has no solution (Groebner = [1])", allok)

# 6. characteristic p: f = s, g = (b - b^p)/s^2 in O(S) with {f,g} = 1 mod p; characteristic 0: {f,g} = 1 - N b^(N-1)
for p in (2, 3, 5, 7, 11):
    gnum = sp.Poly(b - b**p, b, modulus=p)
    q, r = sp.div(gnum, sp.Poly(D, b, modulus=p))
    G_ = q.as_expr()*(-1)        # b - b^p = D * q  =>  g = (b-b^p)/s^2 = c*q(b)
    gg = c*sp.expand(q.as_expr())
    J = sp.Poly(sp.expand(jac_chart(s, gg, b0, c0, z0)), s, z0, modulus=p)
    R.check("p=%d: remainder 0 and {s,(b-b^p)/s^2} = 1 in F_p" % p, r.is_zero and J.as_expr() == 1 % p)
for N in (2, 3, 4, 5, 6):
    q, r = sp.div(sp.Poly(b - b**N, b), sp.Poly(D, b))
    gg = c*q.as_expr()
    J = sp.expand(jac_chart(s, gg, b0, c0, z0))
    R.check("N=%d over Q: g=(b-b^N)/s^2 in O(S), {s,g} = 1 - N b^(N-1)" % N, r.is_zero and sp.expand(J - (1 - N*b0**(N-1))) == 0)
R.finish()
