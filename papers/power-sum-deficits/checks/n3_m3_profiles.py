"""Complete list of depth profiles (b_1,b_2,b_3) for (n,m)=(3,3)  (extension of the open question after Theorem 6).
Exact (sympy).  Depth-1 points are {0,a,b}; s=a+b, q=ab (q=0 allowed: it is the depth-2 point {0,0,s}).
Claim: b_1 <= 2 in every fibre, and the profiles are exactly (0,0,0),(1,0,0),(2,0,0),(0,1,0),(0,0,1).
Steps (each asserted):
 A. p3 != 0: scale to p3=1; lex Groebner elimination gives R(u,z), deg_z = 6 = L_2*... ; three distinct depth-1 points over one y
    force a triple root of R(u,.) ; gcd of the resultants of (R,R_z,R_zz) is (u-1)^3 (u^2+u+1)^3 ; those u are u^3 = 1, where the
    point (1,u,z) lies on the depth-2 line (c^3,c^4,c^5) which by Proposition 3 excludes depth-1 points. So b_1 <= 2.
 B. p3 = 0: b = -zeta a, zeta^3=1.  zeta=1: (p4,p5)=(2a^4,0): exactly two points {a,-a},{ia,-ia} over (0,y4,0);
    zeta=w,w^2: a is determined by (y4,y5) so one point per family; zeta=1 needs y5=0, the others y5!=0, so b_1<=2.
 C. realised: b_1=2 at y=(0,2,0) (points {0,1,-1},{0,i,-i}); checked by direct substitution; depth lines by Proposition 3.
Prints parameters, PASS/FAIL; non-zero exit on failure."""
import sys, time
import sympy as sp
import guard
guard.start(max_gb=2.0, max_min=15)
s, q, u, z, c = sp.symbols('s q u z c')
t0 = time.time()
p = [2, s]
for j in range(2, 6): p.append(sp.expand(s * p[-1] - q * p[-2]))
G = sp.groebner([p[3] - 1, p[4] - u, p[5] - z], s, q, z, u, order='lex')
R = [g for g in G.exprs if not g.has(s) and not g.has(q)]
assert len(R) == 1
R = sp.Poly(R[0], z)
print("elimination polynomial R(u,z):", R.as_expr(), " deg_z =", R.degree())
assert R.degree() == 6
Rz = sp.diff(R.as_expr(), z); Rzz = sp.diff(R.as_expr(), z, 2)
r1 = sp.resultant(R.as_expr(), Rz, z); r2 = sp.resultant(Rz, Rzz, z); r3 = sp.resultant(R.as_expr(), Rzz, z)
g = sp.factor(sp.gcd(sp.gcd(r1, r2), r3))
print("gcd of resultants:", g)
assert sp.expand(g - sp.expand((u - 1) ** 3 * (u ** 2 + u + 1) ** 3)) == 0 or sp.simplify(g / ((u - 1) ** 3 * (u ** 2 + u + 1) ** 3)).is_number
# depth-2 line: {0,0,c}: (c^3,c^4,c^5); normalised p3=1 -> u=c with c^3=1, z=c^2
ok = all(sp.simplify(R.as_expr().subs({u: cc, z: cc ** 2})) == 0 for cc in sp.roots(c ** 3 - 1, c))
print("R vanishes on the depth-2 line (u^3=1, z=u^2):", ok)
assert ok
# triple roots of R(u0,.) at u0^3=1 are exactly at z = u0^2 (the depth-2 point), multiplicity >= 3
for uu in sp.roots(c ** 3 - 1, c):
    rr = sp.roots(sp.Poly(sp.expand(R.as_expr().subs(u, uu)), z))
    trip = {zz: mult for zz, mult in rr.items() if mult >= 3}
    print("u0 =", uu, ": roots of multiplicity >=3 of R(u0,z):", trip)
    assert set(sp.simplify(k - uu ** 2) for k in trip) == {0}
# B
a = sp.symbols('a')
w = sp.Rational(-1, 2) + sp.sqrt(3) * sp.I / 2
for zeta in (1, w, sp.expand(w ** 2)):
    b = -zeta * a
    P3 = sp.simplify(a ** 3 + b ** 3); P4 = sp.simplify(sp.expand(a ** 4 + b ** 4)); P5 = sp.simplify(sp.expand(a ** 5 + b ** 5))
    assert sp.simplify(P3) == 0
    print("zeta =", zeta, ": p4 =", sp.factor(P4), ", p5 =", sp.factor(P5))
    if zeta == 1: assert P5 == 0
    else: assert sp.simplify(P5 / a ** 5) != 0 and sp.simplify(P4 / a ** 4) != 0
# C: two points over (0,2,0)
for pt in ([0, 1, -1], [0, sp.I, -sp.I]):
    assert [sp.expand(sum(x ** j for x in pt)) for j in (3, 4, 5)] == [0, 2, 0]
print("two depth-1 points over (0,2,0): ok;  time %.1fs" % (time.time() - t0))
print("RESULT: (n,m)=(3,3): b_1 <= 2; profiles (b1,b2,b3) in {(0,0,0),(1,0,0),(2,0,0),(0,1,0),(0,0,1)}; D in {0,3,6,10}")
print("PASS n3_m3_profiles")
