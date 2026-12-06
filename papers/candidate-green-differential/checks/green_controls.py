"""Independent exact check of the controls of the Green differential note (written from the text of the
note, not from the earlier checker check_quartic_pencil_green.py).

Conventions of the note: P = a D^2 + b D + c, p = b/a, V = (z-c)/a + p'/2 + p^2/4, H(u) = u''' - 4 V u' - 2 V' u,
Delta = G'^2 - 2 G G'' + 4 V G^2, r_pm = (G' pm sqrt(Delta))/(2G), w = G/sqrt(Delta), rho_pm = d_z r_pm.

Checks (sympy, exact):
 1. arbitrary a(x): for P_a = a D^2 + a' D/2 and G = sqrt(a): H(G) = 0 and Delta = 4 z.
 2. a = x: [-x D, P_a] = P_a as operators on a test function.
 3. a = x^2 - 1: residues of dx/y at the two points over infinity are -1 and +1 (nonzero).
 4. a = x^3 - x: dx/y has order 0 at x = 0 (local parameter y), at x = 1, and at infinity (local parameter t, x = t^-2);
    it is regular and nonvanishing, so non-exact on the genus-one curve.
 5. Darboux P = D^2 - 2/x^2, z = k^2: G = 1 - 1/(k^2 x^2) satisfies H(G) = 0, w = (1 - 1/(k^2 x^2))/(2k),
    J = (x + 1/(k^2 x))/(2k) has J' = w, the matrix B = C diag(h) C^-1 + (d_z C) C^-1 with h_+ = J - w rho_+,
    h_- = -J + w rho_- satisfies B' = [A_0, B] + d_z A_0 and is invariant under k -> -k (rational in x, z).
 6. Darboux: S = D - 1/x satisfies P S = S D^2 and Q = S (-x D^-1 / 2) S^-1 is a mate: checked as
    [S (-x D^-1/2) S^-1, P] = 1  via  the identity [ -x D^-1/2 , D^2 ] = 1  (D^-1 formal) and P S = S D^2.
Prints PASS/FAIL; exits non-zero on failure.
"""
import sys
import sympy as sp

x, z, k = sp.symbols('x z k', positive=True)
ok = True


def check(name, cond):
    global ok
    print(("ok   " if cond else "FAIL ") + name)
    ok = ok and bool(cond)


# ---- 1. arbitrary a
a = sp.Function('a')(x)
y = sp.sqrt(a)
p = sp.diff(a, x) / (2 * a)
V = z / a + sp.diff(p, x) / 2 + p ** 2 / 4
H = lambda u, V: sp.diff(u, x, 3) - 4 * V * sp.diff(u, x) - 2 * sp.diff(V, x) * u
check("1a. H(sqrt a) = 0 for arbitrary a", sp.simplify(H(y, V)) == 0)
Delta = sp.diff(y, x) ** 2 - 2 * y * sp.diff(y, x, 2) + 4 * V * y ** 2
check("1b. Delta = 4 z for G = sqrt a", sp.simplify(Delta - 4 * z) == 0)

# ---- 2. a = x control
f = sp.Function('f')(x)
Pa = lambda u: x * sp.diff(u, x, 2) + sp.diff(u, x) / 2           # a = x, a' = 1
comm = -x * sp.diff(Pa(f), x) - Pa(-x * sp.diff(f, x))              # [-xD, P] f
check("2. [-xD, P_x] = P_x", sp.simplify(comm - Pa(f)) == 0)

# ---- 3. a = x^2 - 1 : residues over infinity
u = sp.symbols('u')
for sign in (1, -1):
    xx = 1 / u
    yy = sign * sp.sqrt(1 - u ** 2) / u        # y = +-x sqrt(1-1/x^2)
    form = sp.series(sp.diff(xx, u) / yy, u, 0, 2).removeO()   # coefficient of du
    res = sp.simplify(sp.residue(form, u, 0)) if False else sp.simplify(sp.series(form * u, u, 0, 1).removeO().subs(u, 0))
    check(f"3. a=x^2-1, branch y~{'+' if sign>0 else '-'}x: residue of dx/y at infinity = {res} (nonzero)", res == -sign)

# ---- 4. a = x^3 - x : order of dx/y
t = sp.symbols('t')
# at a finite branch point e (a(e)=0) y is a local parameter and 2 y dy = a'(e..) dx, so dx/y = 2 dy / a'(x):
# it is nonvanishing there iff a'(e) != 0 (squarefree).
aa = x ** 3 - x
roots = sp.roots(aa, x)
check("4a. a=x^3-x: a'(e) != 0 at every finite branch point e in " + str(sorted(roots)),
      all(sp.diff(aa, x).subs(x, e) != 0 for e in roots) and len(roots) == 3)
# infinity: x = t^-2, y = t^-3 sqrt(1 - t^4): dx/y = -2 t^-3 dt / (t^-3 sqrt(1-t^4)) = -2 dt / sqrt(1-t^4)
xx = t ** -2
yy = t ** -3 * sp.sqrt(1 - t ** 4)
check("4b. y^2 = x^3 - x under x=t^-2, y = t^-3 sqrt(1-t^4)", sp.simplify(yy ** 2 - (xx ** 3 - xx)) == 0)
fi = sp.simplify(sp.diff(xx, t) / yy)
check("4c. a=x^3-x at infinity: dx/y = -2 dt/sqrt(1-t^4), order 0 (nonvanishing)", sp.simplify(fi + 2 / sp.sqrt(1 - t ** 4)) == 0)

# ---- 5. Darboux
Vd = z + 2 / x ** 2     # P y = z y with P = D^2 - 2/x^2 gives y'' = (z + 2/x^2) y
Gd = 1 - 1 / (k ** 2 * x ** 2)
Hd = lambda u: sp.diff(u, x, 3) - 4 * Vd.subs(z, k ** 2) * sp.diff(u, x) - 2 * sp.diff(Vd, x) * u
check("5a. Darboux: H(G) = 0", sp.simplify(Hd(Gd)) == 0)
Vk = Vd.subs(z, k ** 2)
Dl = sp.simplify(sp.diff(Gd, x) ** 2 - 2 * Gd * sp.diff(Gd, x, 2) + 4 * Vk * Gd ** 2)
check(f"5b. Darboux: Delta = {Dl} is x-constant", sp.simplify(sp.diff(Dl, x)) == 0)
s_ = sp.sqrt(Dl)               # = 2k
check("5c. sqrt(Delta) = 2k", sp.simplify(s_ - 2 * k) == 0)
s_ = 2 * k
w = Gd / s_
check("5d. w = (1 - 1/(k^2 x^2))/(2k)", sp.simplify(w - (1 - 1 / (k ** 2 * x ** 2)) / (2 * k)) == 0)
J = (x + 1 / (k ** 2 * x)) / (2 * k)
check("5e. J' = w/a with a = 1", sp.simplify(sp.diff(J, x) - w) == 0)
dz = lambda e: sp.diff(e, k) / (2 * k)            # d/dz with z = k^2
rp = (sp.diff(Gd, x) + s_) / (2 * Gd)
rm = (sp.diff(Gd, x) - s_) / (2 * Gd)
check("5f. Riccati r_+' + r_+^2 = V", sp.simplify(sp.diff(rp, x) + rp ** 2 - Vk) == 0)
check("5g. Riccati r_-' + r_-^2 = V", sp.simplify(sp.diff(rm, x) + rm ** 2 - Vk) == 0)
rhop, rhom = dz(rp), dz(rm)
hp = J - w * rhop
hm = -J + w * rhom
check("5h. h_+' = rho_+", sp.simplify(sp.diff(hp, x) - rhop) == 0)
check("5i. h_-' = rho_-", sp.simplify(sp.diff(hm, x) - rhom) == 0)
C = sp.Matrix([[1, 1], [rp, rm]])
A0 = sp.Matrix([[0, 1], [Vk, 0]])
B = C * sp.diag(hp, hm) * C.inv() + C.applyfunc(dz) * C.inv()
B = B.applyfunc(sp.simplify)
dA = sp.Matrix([[0, 0], [1, 0]])                 # d_z A_0 = [[0,0],[1/a,0]], a = 1
resid = (B.diff(x) - (A0 * B - B * A0) - dA).applyfunc(sp.simplify)
check("5j. B' = [A_0, B] + d_z A_0", resid == sp.zeros(2, 2))
inv = (B - B.subs(k, -k)).applyfunc(sp.simplify)
check("5k. B is invariant under k -> -k (rational in x, z)", inv == sp.zeros(2, 2))
print("   B =", B.applyfunc(lambda e: sp.factor(e)))

# ---- 6. Darboux operator identity  P S = S D^2 with S = D - 1/x, P = D^2 - 2/x^2
Pd = lambda u: sp.diff(u, x, 2) - 2 * u / x ** 2
Sop = lambda u: sp.diff(u, x) - u / x
check("6a. P S = S D^2", sp.simplify(Pd(Sop(f)) - Sop(sp.diff(f, x, 2))) == 0)
# [ -x D^-1/2 , D^2 ] = 1:  [x D^-1, D^2] = [x,D^2] D^-1 = -2 D D^-1 = -2  =>  [-x D^-1/2, D^2] = 1
check("6b. [-(x D^-1)/2, D^2] = 1 (from [x, D^2] = -2 D)", sp.simplify(x * sp.diff(f, x, 2) - sp.diff(x * f, x, 2) + 2 * sp.diff(f, x)) == 0)

print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
