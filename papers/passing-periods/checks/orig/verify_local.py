"""Local exact checks on P*: (a) lowest Euler shift at u=0 and its indicial polynomial,
(b) critical weights at the marks u=+-1 of P* - P0, (c) the critical face of P*."""
import sys
from fractions import Fraction
from math import factorial
from sympy import symbols, Rational, expand, factor, Poly, ff, prod, S
from common import *
from build_ref import P0_dict   # reference operator P0 (lambda = 0)

P, meta = load_P()
Es = symbols("E")
# (a) shifts
terms = {}
for j, a in P.items():
    for m, v in enumerate(a.N.coeffs()):
        if v != 0:
            terms[(m, j)] = Fraction(int(v.p), int(v.q))
smin = min(m - j for (m, j) in terms)
print("lowest shift s = m - j over all monomials u^m D^j of P*:", smin)
F = 0
for (m, j), v in terms.items():
    if m - j == smin:
        F += Rational(v.numerator, v.denominator) * ff(Es, j)
F = expand(F)
print("indicial polynomial at lowest shift:", factor(F))
assert smin == -12
assert expand(F + ff(Es, 15)) == 0, "indicial polynomial is not -(E)_15"
bad = [m for m in range(1, 200) if F.subs(Es, -m) == 0]
assert not bad
print("F(-m) != 0 for m = 1..199 (all roots of F are 0..14): PASS")
# (b) weights of P* - P0 at u = 1 (by symmetry also at -1)
def ordat1(Nq):
    # order of vanishing at u=1 of a Q (numerator minus denominator multiplicity)
    N = Nq
    o = 0
    sh = N
    while sh(1) == 0 and not sh.is_zero():
        sh = sh // fmpq_poly([-1, 1]); o += 1
    return o
def weights(Pop):
    w = {}
    for j, a in Pop.items():
        if a.iszero(): continue
        w[j] = Fraction(3 * j, 2) - ordat1(a.N)
    return w
P0 = P0_dict()
D = ops_add(P, P0, -1)
wd = weights(D); w0 = weights(P0); wP = weights(P)
print("max critical weight of P* - P0 :", max(wd.values()), " (reference weight 3/2)")
assert max(wd.values()) < Fraction(3, 2)
print("critical weights of P0 (order j: weight):", {j: str(w0[j]) for j in sorted(w0, reverse=True)})
print("critical weights of P* :", {j: str(wP[j]) for j in sorted(wP, reverse=True)})
face0 = sorted(j for j in w0 if w0[j] == max(w0.values()))
faceP = sorted(j for j in wP if wP[j] == max(wP.values()))
print("max weight P0:", max(w0.values()), "face orders", face0, "| max weight P*:", max(wP.values()), "face orders", faceP)
assert face0 == faceP and max(w0.values()) == max(wP.values())
# the face symbol: leading Taylor coefficient at u=1 of each face coefficient (same for P* and P0)
def lead1(Nq):
    sh = Nq; o = 0
    while sh(1) == 0: sh = sh // fmpq_poly([-1, 1]); o += 1
    return sh(1)
fs0 = {j: lead1(P0[j].N) for j in face0}; fsP = {j: lead1(P[j].N) for j in faceP}
assert fs0 == fsP
print("face symbols coincide for P* and P0 at u=1: PASS")
# compare with z (8z^2 - c)^6 (8 z^2 - 3c/2)*2^?  : leading coeff at u=1 of u^3*(L^3 z^2 - c)... -> check proportional
z = symbols("z")
cc = Rational(-27, 5488)
sym = sum(Rational(int(fs0[j].p), int(fs0[j].q)) * z ** j for j in face0)
target = z * (8 * z ** 2 - cc) ** 6 * (8 * z ** 2 - Rational(3, 2) * cc)
print("face symbol  :", factor(sym))
ratio = factor(sym / target)
print("ratio to z(8z^2-c)^6(8z^2-3c/2):", ratio)
print("PASS (local checks)")
