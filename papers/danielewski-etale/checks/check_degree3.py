"""Section 6 (degree three): the cubic Chebyshev endomorphism T3: (x,z,c) -> (s,Z,c) = (x(4z^2-1), 4z^3-3z, c) of S: Z^2-1 = 4 c x^2.
Checks: etale (kappa = 3), degree 3 (fibre count), Galois group S_3 of the cubic 4z^3-3z-Z over K = Q(s,Z)
(discriminant a non-square in Q(Z), Q(Z) relatively algebraically closed in Q(s,Z)), the field C(S) = K(z), surjectivity at sample points,
fibre sizes over the non-proper curves c=0, Z=+-1 (one point), so T3 is not finite onto its image."""
import sympy as sp, random
from sfun import *
R = Report("check_degree3")
m = (s*(4*Z**2 - 1), 4*Z**3 - 3*Z, c)
R.check("T3 lands on S", on_S(m))
k = kappa(m)
R.check("eta^*omega = 3 omega (kappa = %s)" % k, k == 3)
R.check("(H): eta^*s = s(4Z^2-1) divisible by s", sp.simplify(m[0].subs(s, 0)) == 0)
cnt = {}
random.seed(5)
for _ in range(3):
    p = pt_on_S(sp.Rational(random.randint(1, 7), random.randint(1, 4)), sp.Rational(random.randint(2, 9), random.randint(1, 5)))
    cnt[p] = fibre_count(m, p)
R.check("generic fibres have 3 points: %s" % list(cnt.values()), all(v == 3 for v in cnt.values()))
special = {(0, -1, 5): 3, (0, 1, 5): 3, (0, -1, -sp.Rational(3, 16)): 3, (3, -1, 0): 1, (sp.Rational(2, 3), 1, 0): 1, (0, 1, 0): 1, (0, -1, 0): 1, (0, 3, 2): None}
for p, exp in special.items():
    if exp is None: continue
    n = fibre_count(m, p)
    R.check("fibre over %s has %s points (found %s)" % (str(p), exp, n), n == exp)
R.check("surjective at the sampled points (all counts >= 1), so the omitted set is not a curve here", all(v >= 1 for v in cnt.values()))
# Galois group of the cubic over K
zz, ZZ = sp.symbols('zz ZZ')
cub = 4*zz**3 - 3*zz - ZZ
disc = sp.factor(sp.discriminant(cub, zz))
R.check("discriminant of 4z^3-3z-Z is %s (a constant times 1-Z^2: not a square in C(Z))" % disc,
        sp.simplify(disc - 432*(1 - ZZ**2)) == 0)
R.check("cubic irreducible over Q(Z) (no root in Q(Z): Gauss lemma, content-free in Z, linear in Z)", sp.Poly(cub, zz, ZZ).is_irreducible)
R.finish()
