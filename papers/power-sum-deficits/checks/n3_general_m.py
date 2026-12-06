"""n = 3, general m: depth-1 points of pi_{3,m} (extension of the open question after Theorem 6), exact (sympy).
Case p_m != 0: normalise p_m = 1 and write (p_{m+1},p_{m+2}) = (u,z).  For integer u0 the algebra A_u0 = Q[s,q]/(p_m-1,p_{m+1}-u0)
(s=a+b, q=ab; the fibre of pi_{2,m} over (1,u0)) has dimension L_2 = m(m+1)/2; the characteristic polynomial of multiplication by
p_{m+2} on A_u0 is R(u0,z), where R(u,z) in Z[u,z] is monic in z (the curve p_m=1 is finite over the u-line).  R is recovered by
Lagrange interpolation in u from many integer u0 and verified on further points.  Then: the gcd of the resultants (in z) of
(R,R_z), (R_z,R_zz), (R,R_zz) lists the only u-values where R(u,.) has a root of multiplicity >= 3, necessary for three
distinct depth-1 points over one y.  For each such u0 the roots of multiplicity >= 3 are listed and compared with the depth-2
point z = u0^2 (target (c^m,c^{m+1},c^{m+2}) with c = u0).
usage: python n3_general_m.py m"""
import sys, time
import sympy as sp
from sympy import Poly, QQ, groebner, Matrix, Rational
from sympy.polys.orderings import grevlex
import guard
guard.start(max_gb=2.0, max_min=14)
m = int(sys.argv[1])
s, q, u, z = sp.symbols('s q u z')
t0 = time.time()
P = [2, s]
for j in range(2, m + 3): P.append(sp.expand(s * P[-1] - q * P[-2]))
L2 = m * (m + 1) // 2

def charpoly_at(u0):
    G = groebner([P[m] - 1, P[m + 1] - u0], s, q, order='grevlex', domain=QQ)
    lms = [Poly(g, s, q).monoms(order=grevlex)[0] for g in G.exprs]
    std = []
    seen = set(); stack = [(0, 0)]
    while stack:
        mon = stack.pop()
        if mon in seen or any(mon[0] >= l[0] and mon[1] >= l[1] for l in lms): continue
        seen.add(mon); std.append(mon)
        stack.append((mon[0] + 1, mon[1])); stack.append((mon[0], mon[1] + 1))
    std.sort()
    assert len(std) == L2, (u0, len(std), L2)
    idx = {mon: i for i, mon in enumerate(std)}
    M = sp.zeros(L2, L2)
    for j, mon in enumerate(std):
        f = P[m + 2] * s ** mon[0] * q ** mon[1]
        r = G.reduce(sp.expand(f))[1]
        for (a, b), c in Poly(r, s, q).terms():
            M[idx[(a, b)], j] = c
    return M.charpoly(z).as_expr()

DEG = 2 * L2 + 6
pts = list(range(-DEG // 2, DEG // 2 + 3))
vals = {}
for u0 in pts:
    vals[u0] = Poly(charpoly_at(Rational(u0)), z)
    assert vals[u0].degree() == L2
print("m =", m, "L_2 =", L2, "charpolys at %d points, %.1fs" % (len(pts), time.time() - t0), flush=True)
R = 0
for k in range(L2 + 1):
    data = [(u0, vals[u0].coeff_monomial(z ** k)) for u0 in pts[:-3]]
    pk = sp.interpolate(data, u)
    for u0 in pts[-3:]:                       # verification on three further points
        assert sp.expand(pk.subs(u, u0)) == vals[u0].coeff_monomial(z ** k), ("interpolation", k, u0)
    assert sp.degree(pk, u) <= len(pts) - 4
    R += sp.expand(pk) * z ** k
R = sp.expand(R)
print("R =", R, flush=True)
print("deg_z R =", sp.degree(R, z), " deg_u R =", sp.degree(R, u), flush=True)
# symmetry R(zeta u, zeta^2 z) = R(u,z), zeta^m = 1: all monomials u^a z^b have the same a + 2b mod m
residues = {(a + 2 * b) % m for (a, b), c in Poly(R, u, z).terms()}
assert len(residues) == 1, residues
print("weighted symmetry u -> zeta u, z -> zeta^2 z: ok (a+2b mod m =", residues.pop(), ")", flush=True)
# resultants and gcd with python-flint multivariate polynomials (exact, fast)
from flint import fmpz_mpoly_ctx, fmpz_mpoly, fmpz
den = sp.ilcm(*[sp.fraction(c)[1] for c in Poly(R, u, z).coeffs()])
Rint = sp.expand(R * den)
ctx = fmpz_mpoly_ctx.get(('z', 'u'), 'lex')
def to_flint(expr):
    pol = Poly(expr, z, u)
    return fmpz_mpoly({mon: int(c) for mon, c in pol.terms()}, ctx)
Rf = to_flint(Rint)
Rzf = to_flint(sp.diff(Rint, z)); Rzzf = to_flint(sp.diff(Rint, z, 2))
r1 = Rf.resultant(Rzf, 'z'); r2 = Rzf.resultant(Rzzf, 'z'); r3 = Rf.resultant(Rzzf, 'z')
gg = r1.gcd(r2).gcd(r3)
cont, facs = gg.factor_squarefree()
print("gcd of the three resultants: content", cont, "; squarefree factors (poly in u, exponent):", [(str(f), e) for f, e in facs], flush=True)
um = fmpz_mpoly({(0, m): 1, (0, 0): -1}, ctx)
sqfree_part = fmpz_mpoly({(0, 0): 1}, ctx)
for f, e in facs: sqfree_part = sqfree_part * f
assert sqfree_part == um or sqfree_part == -um, "triple roots occur away from u^m = 1"
print("triple roots of R(u,.) can only occur at u^m = 1", flush=True)
# symmetry (s,q) -> (zeta s, zeta^2 q), zeta^m = 1: R(zeta u, zeta^2 z) = R(u,z); so u0 = zeta is equivalent to u0 = 1
W = Poly(sp.expand(R.subs(u, 1)), z)
_, sq = sp.sqf_list(W.as_expr(), z)
trip = [(f, e) for f, e in sq if e >= 3]
print("R(1,z): square-free decomposition (factor, multiplicity):", sq, flush=True)
assert trip and all(sp.expand(f - (z - 1)) == 0 or sp.expand(f + (z - 1)) == 0 for f, e in trip), "multiple root other than the depth-2 point z=1"
print("R(1,z): the only roots of multiplicity >= 3 are z = 1 (the depth-2 point), multiplicity", [e for f, e in trip])
print("PASS n3_general_m (m=%d): at most 2 depth-1 points over any y with p_m != 0; %.1fs" % (m, time.time() - t0))
