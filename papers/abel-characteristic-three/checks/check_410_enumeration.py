"""Exhaustive search over F_3 in the (f,d)=(4,10) boundary normal form (v=0, L=1, sigma=1).

Data: B monic squarefree quartic, B(0) != 0;  j the unique polynomial of degree < 4 with j^3 = -1/z (mod B)
(Frobenius is bijective on F_3[z]/B), required of degree exactly 3;  a = 1/j_3 (so D monic);  R of degree
<= 2 (all 27, R != 0 not required: weaker);  t in {1,2};  K monic cubic;  s in {1,2}.
D = a^3 + z (a j - R)^3,  B E = t^3 (1 + z j^3).
Counts the tuples satisfying  K^3 D (BE) = s B K  (mod z B^e)  for e = 2 (control, expected > 0) and e = 3 (expected 0).
Also checks the full congruence K^2 D E = s (mod z B^2) with E = BE / B.
Prints PASS iff the e=3 count and the full-congruence count are zero and the e=2 count is positive.
"""
import itertools, sys
from flint import nmod_poly
P = 3
def poly(c): return nmod_poly(c, P)
z = poly([0, 1])
def monic_quartics():
    for c in itertools.product(range(3), repeat=4):
        yield poly(list(c) + [1])
def squarefree(Bp):
    return Bp.gcd(Bp.derivative()) == poly([1])
def cube(Pp):  # Frobenius: P(z)^3 = P(z^3) over F_3
    cs = Pp.coeffs(); out = [0]*(3*len(cs)-2)
    for i, c in enumerate(cs): out[3*i] = int(c)
    return poly(out)
def xgcd_inv(g, B):
    s, t, d = None, None, None
    d, s, t = g.xgcd(B)   # d = s g + t B
    assert d == poly([1])
    return s % B
def cube_root_mod(Bp, target):
    # solve sum e_i z^{3 i} == target mod B with j = sum e_i z^i (e_i in F_3, e_i^3 = e_i)
    import numpy as np
    cols = [ (z**(3*i)) % Bp for i in range(4)]
    M = [[int(cols[i].coeffs()[r]) if r < len(cols[i].coeffs()) else 0 for i in range(4)] for r in range(4)]
    rhs = [int(target.coeffs()[r]) if r < len(target.coeffs()) else 0 for r in range(4)]
    from flint import nmod_mat
    A = nmod_mat(4, 4, [x for row in M for x in row], P)
    if A.det() == 0: return None
    sol = A.solve(nmod_mat(4, 1, rhs, P))
    return poly([int(sol[i, 0]) for i in range(4)])
cnt2 = cnt3 = cntfull = nB = 0
for Bp in monic_quartics():
    if int(Bp[0]) == 0 or not squarefree(Bp): continue
    target = (-xgcd_inv(z, Bp)) % Bp
    j = cube_root_mod(Bp, target)
    if j is None or j.degree() != 3: continue
    assert (cube(j) * z + 1) % Bp == 0
    nB += 1
    a = pow(int(j[3]), -1, P)
    jc = cube(j)
    for R in itertools.product(range(3), repeat=3):
        Rp = poly(list(R)); h = a*j - Rp
        D = a**3 + z*cube(h)
        for t in (1, 2):
            BE = (t**3) * (1 + z*jc)
            E, rem = divmod(BE, Bp); assert rem == 0
            for kc in itertools.product(range(3), repeat=3):
                K = poly(list(kc) + [1]); K3 = cube(K)
                lhs = K3 * D * BE
                for s in (1, 2):
                    diff = lhs - s*Bp*K
                    if diff % (z*Bp**2) == 0: cnt2 += 1
                    if diff % (z*Bp**3) == 0: cnt3 += 1
                    if (K*K*D*E - s) % (z*Bp**2) == 0: cntfull += 1
print("PARAMETERS: field F_3, B monic squarefree quartic with B(0)!=0 and deg j = 3; number of such B:", nB)
print("tuples with K^3 D BE = s B K mod z B^2:", cnt2, "; mod z B^3:", cnt3, "; full congruence K^2 D E = s mod z B^2:", cntfull)
ok = (cnt3 == 0) and (cntfull == 0) and (cnt2 > 0)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
