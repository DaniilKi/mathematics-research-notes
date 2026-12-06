"""Independent exact check of the t^3 = u^3 criterion of Paper 15.
Parameters: lambda_t = 1 + t r^5 + r^9, fixed longitudinal scalar T (symbolic).
1. discriminant of the doubling quartic factorises as K (G^2 - T^6/16), K=-110592
2. K3 symmetry multipliers: z -> zeta z (zeta^4=1) acts on (A,B) with Jacobian zeta^5=zeta;
   (A,B)->(-A, iB) sends G -> -G with Jacobian -i  (so multipliers are 4th roots of unity)
3. kappa = a^3 zeta^-1 forced for h = aR; kappa^4 = a^12; with a^9=1 this is a^3, equal to 1 iff a^3=1
4. Weyl converse: for every a with a^12=1 the cotangent scaling r->ar, y->by, b=a^-3,
   transports H,K,Z,A,B of lambda_1 to d*H,d*K,Z/b,d*A,b*B of lambda_2(r)=lambda_1(ar) (operator identity,
   generic lambda). For a primitive ninth root (a^9=1, a^3!=1) the same transport FAILS.
5. a^12=1 and a^9=1 imply a^3=1; then u = a^5 t gives u^3=t^3; conversely u^3=t^3, t!=0 gives a=(u/t)^(1/5)...
   (a -> a^5 is a bijection on mu_3 since gcd(5,3)=1).
"""
import sys, sympy as sp
ok = True
def need(c, msg):
    global ok
    if not c:
        ok = False; print("FAIL:", msg)

# 1
z, A, B, T, G, I = sp.symbols('z A B T G I')
q = z**4 - 6*A*z**2 + 8*B*z - 3*A**2 + 3*T**2
D = sp.discriminant(q, z)
Gexp = B**2 - A**3 + sp.Rational(3, 4)*T**2*A
need(sp.expand(D - (-110592)*(Gexp**2 - T**6/16)) == 0, "discriminant factorisation")
# 2
zeta = sp.I
need(sp.expand(q.subs({z: zeta*z, A: zeta**2*A, B: zeta**3*B}, simultaneous=True) - zeta**4*q.subs(T, T)) == 0, "root scaling symmetry")
J = sp.Matrix([[sp.diff(zeta**2*A, A), 0], [0, sp.diff(zeta**3*B, B)]]).det()
need(sp.simplify(J - zeta) == 0, "scaling Jacobian")
Gm = Gexp.subs({A: -A, B: sp.I*B}, simultaneous=True)
need(sp.expand(Gm + Gexp) == 0, "G -> -G")
need(sp.simplify(sp.diff(-A, A)*sp.diff(sp.I*B, B) + sp.I) == 0, "jac(-A, iB) = -i")
# 3
a = sp.symbols('a')
for k in range(9):          # a ranges over 9th roots of unity
    av = sp.exp(2*sp.pi*sp.I*k/9)
    for j in range(4):      # zeta = c1/c2 in mu_4
        kap = av**3*sp.I**(-j)  # kappa = a^3 zeta^{-5} = a^3 zeta^{-1}
        is4 = sp.simplify(sp.expand_complex(kap**4)) == 1
        need(is4 == (k % 3 == 0), f"kappa^4=1 iff a^3=1 (k={k})")
# 4 Weyl converse
r, y, aa, bb = sp.symbols('r y a b')
g = sp.Function('g')(r, y)
l1 = sp.Function('l')
def ops(lam):
    def H(f): return r**3*(sp.diff(f, y) - f/(2*y))
    def K(f): return H(f) + r**3*f/(2*y)
    def Zf(f): return (H(H(f)) - lam*f)/y
    def Af(f): return Zf(Zf(f)) + 24*K(f)
    def Bf(f): return Zf(Zf(Zf(f))) + 24*(Zf(K(f)) + H(Zf(f))/2) + 216*y*f
    return H, K, Zf, Af, Bf
lam1 = l1(r); lam2 = l1(aa*r)           # lambda_2(r) = lambda_1(a r)
O1 = ops(lam1); O2 = ops(lam2)
def Phi(f):  return f.subs({r: aa*r, y: bb*y}, simultaneous=True)
def Phii(f): return f.subs({r: r/aa, y: y/bb}, simultaneous=True)
def transport(X):  # Phi X Phi^-1 applied to g, via explicit chain rule
    def Y(f):
        return Phi(X(Phii(f)))
    return Y
def residual(X1, X2, c, avals_ok):
    expr = transport(X1)(g) - c*X2(g)
    expr = sp.expand(sp.simplify(expr.doit()))
    return expr
d = aa**6; b = aa**-3
names = ['H','K','Z','A','B']
scal = {'H': d, 'K': d, 'Z': 1/b, 'A': d, 'B': b}
def reduced_zero(expr, modpoly):
    expr = expr.subs(bb, b)
    expr = sp.expand(expr)
    if expr == 0: return True
    # collect over derivative/function atoms; reduce each coefficient mod modpoly
    atoms = sorted(expr.atoms(sp.Derivative, sp.Function), key=str)
    expr = sp.together(expr)
    num = sp.numer(expr)
    num = sp.expand(num)
    # replace atoms by symbols
    subs = {at: sp.Symbol('S%d' % i) for i, at in enumerate(atoms)}
    num = num.xreplace(subs)
    # lambda derivative terms: l(a r) and its derivatives are treated as atoms already
    P = sp.Poly(num, *[s for s in subs.values()], r, y)
    return all(sp.rem(sp.Poly(c, aa), sp.Poly(modpoly, aa)).is_zero for c in P.coeffs())
for nm, X1, X2 in zip(names, O1, O2):
    res = transport(X1)(g) - scal[nm]*X2(g)
    res = sp.expand(res.doit())
    need(reduced_zero(res, aa**12 - 1), f"transport of {nm} for a^12=1")
    # failure for primitive ninth root a^9=1, a^3!=1  (only the genuinely scaled ones)
    if nm in ('Z', 'A', 'B'):
        ninth = sp.cyclotomic_poly(9, aa)
        need(not reduced_zero(res, ninth), f"transport of {nm} must FAIL for primitive 9th root")
# 5
need(sp.gcd(aa**12 - 1, aa**9 - 1) == aa**3 - 1, "gcd")
need(sp.rem(aa**15 - 1, aa**3 - 1, aa) == 0, "a^5 on mu_3 is a bijection (gcd(5,3)=1)")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
