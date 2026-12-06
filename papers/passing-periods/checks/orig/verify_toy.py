"""Countercontrol: P = u^3 D^15.  (1) every fractional residue is a pure power: S_k = c_k u^(-1-k),
so all differentials are exact (k=1..14 and beyond); (2) [E,P] = -12P for E=uD, hence the division-ring
mate E P^{-1}/12;  (3) P is sigma-invariant with lowest shift -12 and indicial polynomial (E)_15, so the
principal-part and trace arguments exclude every finite differential mate (see paper, Theorem 3)."""
import sys
from fractions import Fraction
from pdolib import *
from sympy import symbols, ff, expand, Rational
ctx = Ctx(3, 0)
P = {15: Q(U ** 3)}
r, Wk = root_tower(ctx, P, 18, kmax=17)
ok = True
for k in range(1, 18):
    S = Wk[k][k + 1]
    if S.iszero():
        good = True
        print(f"k={k}: residue identically zero")
    else:
        # S = c u^{-1-k}: N constant? compare with N=const, A=k+1
        good = (S.B == 0) and (S.A == k + 1) and (S.N.degree() == 0)
        ck = S.N[0]
        # exactness: R = rho u^{-k}, rho = -5 c_k/(4k)
        rho = -fmpq(5) * ck / (4 * k)
        R = Q(fmpq_poly([rho]), k, 0)
        good = good and (R.d() + ctx.ell * R * k - S).iszero()
        print(f"k={k}: S_k = {ck} u^-{k+1}; rational primitive rho*u^-k with rho={rho}: {good}")
    ok &= good
# (2) [E,P] = -12 P
E = {1: Q(U)}
c0 = Ctx(3, 0)
EP = ops_mul(c0, E, P); PE = ops_mul(c0, P, E)
diff = ops_add(EP, PE, -1)
assert (diff[15] + Q(U ** 3) * 12).iszero() and len(diff) == 1
print("[E,P] = -12 P : PASS  =>  [P, E P^{-1}/12] = 1 in the division ring")
# (3) indicial polynomial of u^3 D^15: u^{-12} (E)_15
print("lowest shift -12, indicial polynomial (E)_15 with roots 0..14: F(-m) != 0 for m>=1")
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
