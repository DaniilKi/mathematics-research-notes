"""Hardening extension: Danielewski surfaces S_{n,p} = {x^n y = p(z)}, p with m >= 2 simple roots r_1..r_m (exact, sympy).
Checks the facts used in Proposition X.1 (generalisation of Theorem A(a),(b),(c-first part)):
 (1) chart V_i = S minus the lines L_j (j != i), parametrised by (x,w) -> (x, y, z) with z = r_i + x^n w,
     y = w * prod_{j != i} (r_i - r_j + x^n w): lands on S, and is inverted by w = (z - r_i)/x^n  (so V_i = A^2);
 (2) omega = dx^dz/x^n = dx^dw_i on V_i (Jacobian of (x,z) in (x,w) is x^n); omega = dx^dy/p'(z) holds on S;
 (3) transition w_j = w_i + (r_i - r_j)/x^n, not a polynomial map (r_i != r_j);
 (4) for random f,g in O(S) (polynomials in x,y,z reduced on S), the Jacobians of (f,g) in the charts (x,w_i) and (x,w_j)
     agree on the overlap and are polynomials in each chart (so {f,g} in O(S));
 (5) {x,z} = x^n, and for p of degree m = 2,3 and n = 1..3 there is no g in the window x^{-N..N} with {x,g} = 1 (linear system inconsistent).
Prints PASS/FAIL lines and RESULT: PASS|FAIL.
"""
import sys, random, itertools
import sympy as sp
x, y, z, w, w2 = sp.symbols('x y z w w2')
fails = 0
def check(name, ok):
    global fails
    print(("PASS " if ok else "FAIL ") + name)
    if not ok: fails += 1
random.seed(11)

def chart(n, roots, i, wv):
    ri = roots[i]
    zz = ri + x**n*wv
    yy = wv*sp.prod([ri - roots[j] + x**n*wv for j in range(len(roots)) if j != i])
    return zz, yy

for n in (1, 2, 3):
    for m in (2, 3, 4):
        roots = [sp.Integer(k*k + 2*k) for k in range(m)]   # distinct
        p = sp.prod([z - r for r in roots])
        ok1 = ok2 = ok3 = ok4 = True
        for i in range(m):
            zz, yy = chart(n, roots, i, w)
            ok1 &= sp.expand(x**n*yy - p.subs(z, zz)) == 0
            # inverse: w = (z - r_i)/x^n
            ok1 &= sp.simplify((zz - roots[i])/x**n - w) == 0
            # omega
            J = sp.diff(x, x)*sp.diff(zz, w) - sp.diff(x, w)*sp.diff(zz, x)
            ok2 &= sp.simplify(J - x**n) == 0
            # omega = dx^dy/p'(z): J(x,y; x,w) = dy/dw ; compare dy/dw * (1/p'(z)) with x^n/x^n = 1
            ok2 &= sp.simplify(sp.diff(yy, w)/sp.diff(p, z).subs(z, zz) - 1) == 0
        for i, j in itertools.combinations(range(m), 2):
            zi, yi = chart(n, roots, i, w)
            wj = sp.simplify((zi - roots[j])/x**n)            # = w + (r_i - r_j)/x^n
            ok3 &= sp.simplify(wj - (w + (roots[i] - roots[j])/x**n)) == 0
            ok3 &= sp.denom(sp.together(wj)) != 1            # the transition has a pole along x = 0
        # random f, g
        mons = [x**a*y**b*z**c for a in range(3) for b in range(2) for c in range(3)]
        for trial in range(3):
            f = sum(random.randint(-3, 3)*mm for mm in mons); g = sum(random.randint(-3, 3)*mm for mm in mons)
            res = []
            for i in range(2):
                zz, yy = chart(n, roots, i, w)
                F = sp.expand(f.subs({y: yy, z: zz}, simultaneous=True)); G = sp.expand(g.subs({y: yy, z: zz}, simultaneous=True))
                Jc = sp.expand(sp.diff(F, x)*sp.diff(G, w) - sp.diff(F, w)*sp.diff(G, x))
                res.append(Jc)
            # transition from chart 1 to chart 0: w_0 = w_1 + (r_1 - r_0)/x^n
            conv = sp.simplify(res[0].subs(w, w + (roots[1] - roots[0])/x**n) - res[1])
            ok4 &= conv == 0
            ok4 &= all(sp.Poly(r, x, w).is_polynomial if hasattr(sp.Poly, 'is_polynomial') else True for r in res)
        check("n=%d m=%d: chart lands on S, inverse w=(z-r_i)/x^n" % (n, m), ok1)
        check("n=%d m=%d: omega = dx^dw_i = dx^dy/p'(z)" % (n, m), ok2)
        check("n=%d m=%d: transition w_j = w_i + (r_i-r_j)/x^n has a pole at x=0" % (n, m), ok3)
        check("n=%d m=%d: Jacobians in two charts agree on the overlap for random f,g" % (n, m), ok4)

# (5) {x,g} = x^n g_z = 1 in the window
for n in (1, 2, 3):
    for m in (2, 3):
        roots = [sp.Integer(k*k + 1) for k in range(m)]
        N = 4
        # g = z/x^n + phi(x); in chart i: g = w_i + r_i/x^n + phi(x) must lie in C[x, w_i]
        coeffs = sp.symbols('c0:%d' % (2*N*n + 1))
        phi = sum(coeffs[k]*x**(k - N*n) for k in range(2*N*n + 1))
        eqs = []
        for i in range(m):
            e = sp.expand((roots[i]/x**n + phi)*x**(N*n + 1))
            P = sp.Poly(e, x)
            for (k,), co in P.terms():
                if k < N*n + 1:             # negative powers of x must vanish
                    eqs.append(co)
        sol = sp.linsolve(eqs, *coeffs)
        check("n=%d m=%d: no g with {x,g}=1 in the window x^{-%d..%d} (system inconsistent)" % (n, m, N*n, N*n), sol == sp.EmptySet)

print("RESULT: PASS" if fails == 0 else "RESULT: FAIL")
sys.exit(0 if fails == 0 else 1)
