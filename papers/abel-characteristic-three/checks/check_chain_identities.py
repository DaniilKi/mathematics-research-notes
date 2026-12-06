"""Exact symbolic checks (characteristic 3) of the identities behind Sections 3 and 4 of the revised paper
(second Wronskian, the polynomial Y, dependence over cubes, the class-two projection, slack identity).

Method: formal differential polynomials over GF(3).  D, F, B, E, K, Y are differential indeterminates
(X0 = X, X1 = X', X2 = X''), z has derivative 1, s is a constant.  No relation between the indeterminates
is used except where a check says "modulo".  Own implementation; does not import the author's verifier.
Prints PASS or FAIL and exits non-zero on failure.
"""
import sys
from sympy import symbols, Poly, GF

z, s = symbols('z s')
names = ['D', 'F', 'B', 'E', 'K', 'Y']
jets = {n: symbols(f'{n}0 {n}1 {n}2') for n in names}
gens = [z, s] + [g for n in names for g in jets[n]]
def P(e): return Poly(e, *gens, modulus=3)
def Z(p):
    """robust zero test: Poly.diff over GF(3) can leave unreduced zero coefficients, so rebuild from the expression"""
    return Poly(p.as_expr(), *p.gens, modulus=3).is_zero
def der(e):
    """formal derivative: z' = 1, s' = 0, Xi' = X(i+1), X2' = X3 (never needed; flagged if it occurs)"""
    p = P(e); out = P(0)
    out = out + p.diff(z)
    for n in names:
        j = jets[n]
        out = out + p.diff(j[0]) * P(j[1]) + p.diff(j[1]) * P(j[2])
        if not p.diff(j[2]).is_zero:
            raise RuntimeError("third derivative needed for " + n)
    return out
D, D1, D2 = jets['D']; F, F1, F2 = jets['F']; B, B1, B2 = jets['B']
E, E1, E2 = jets['E']; K, K1, K2 = jets['K']; Y, Y1, Y2 = jets['Y']
fails = []
def check(name, cond):
    print(("ok   " if cond else "FAIL ") + name)
    if not cond: fails.append(name)

def checkZ(name, poly): check(name, Z(poly))

# (a) Lemma 2.3(1) and the second Wronskian ------------------------------------------------------------
V = z*B**2*D + E
S = D**3 + z**5*F**3
T = D*E**2 + 2*z*B**2*D**2*E - z**7*B**4*F**3
checkZ("Lemma 2.3(1): D V^2 - z^2 B^4 S = D E^2 + 2 z B^2 D^2 E - z^7 B^4 F^3", (P(D*V**2 - z**2*B**4*S) - P(T)))
H = 2*D**2*E - z**6*B**2*F**3
checkZ("T = D E^2 + z B^2 H", (P(T) - P(D*E**2 + z*B**2*H)))
Pp = P(B*E); P1 = der(B*E)
W1 = P(D)*P1 - P(D1)*Pp
checkZ("(B H)' = 2 D W1", (der(B*H) - P(2*D)*W1))
W0 = P(D)*der(F) - P(D1)*P(F)
# (f) D * Wr(D, F, P) = W0 W1' - W0' W1 --------------------------------------------------------------
P2 = der(P1.as_expr())
Wr = (P(D)*(P(F1)*P2 - P(F2)*P1) - P(F)*(P(D1)*P2 - P(D2)*P1) + Pp*(P(D1)*P(F2) - P(D2)*P(F1)))
checkZ("D * Wr(D,F,BE) = W0 W1' - W0' W1", (P(D)*Wr - (W0*der(W1.as_expr()) - der(W0.as_expr())*W1)))
checkZ("(B^3 w)' = B^3 w' (so B^3 | W0 passes to the transfer Wronskian)", (der(B**3*F) - P(B**3)*der(F)))

# (c) the polynomial Y: with B Y = K E (K^2 D E - s) and X := Y V + z B K^3 D^2 E^2,
#     z E X' - (E + z E') X - E [ z V Y' - E Y + s z^2 K W1 ] = z^2 W1 * ( K E (K^2 D E - s) - B Y ) --------
X = Y*V + z*B*K**3*D**2*E**2
lhs = P(z*E)*der(X) - P(E + z*E1)*P(X) - P(E)*(P(z*V)*P(Y1) - P(E*Y) + P(s*z**2*K)*W1)
rhs = P(z**2)*W1*P(K*E*(K**2*D*E - s) - B*Y)
checkZ("Y-identity: zE X' - (E+zE')X - E[zVY' - EY + s z^2 K W1] = z^2 W1 (KE(K^2DE-s) - BY)", (lhs - rhs))
# X/(z E (BK)^3) is the cube (z^2 F)^3 on a solution:  K^2 T = s V  and  B Y = K E (K^2 D E - s)  give
#   B * [ X - z^7 B^3 K^3 E F^3 ] = K E * ... ; check:  B X - z^7 B^4 K^3 E F^3 = K E V (K^2DE - s) + z B^2 K^3 D^2 E^2 - z^7 B^4 K^3 E F^3
#   and  K E * (K^2 T - s V) = the same expression.
lhsX = P(K*E*V*(K**2*D*E - s) + z*B**2*K**3*D**2*E**2 - z**7*B**4*K**3*E*F**3)
checkZ("fibre equation K^2 T = sV  <=>  X = z E (BK)^3 (z^2 F)^3 (given BY = KE(K^2DE-s))", (lhsX - P(K*E)*(P(K**2)*P(T) - P(s*V))))
# derivative of z E c (c' = 0):  (zEc)' zE = zEc (E + zE')  is the relation z E X' = (E + z E') X
# Laurent form: z V (Y' - (KE)^3/(z^2 B^3)) = -[ s K E^2 / B + s z^2 K W1 + (KE)^3 E / (z B^3) ], cleared by z B^3,
#   modulo  z V Y' = E Y - s z^2 K W1  and  B Y = K E (K^2 D E - s):
lhsL = P(z*B**3)*(P(E*Y) - P(s*z**2*K)*W1) - P(V*(K*E)**3*B) * P(1)      # z B^3 * zV*Y'  -  z B^3 * zV*(KE)^3/(z^2 B^3) * ... see below
# z B^3 * [ zV Y' - zV (KE)^3/(z^2 B^3) ] = z B^3 (E Y - s z^2 K W1) - V (KE)^3
lhsL = P(z*B**3)*(P(E*Y) - P(s*z**2*K)*W1) - P(V*(K*E)**3)
rhsL = -(P(s*z*K*E**2*B**2) + P(s*z**3*K*B**3)*W1 + P((K*E)**3*E))
checkZ("Laurent form of Y' (modulo BY = KE(K^2DE-s))", (lhsL - rhsL - P(z*B**2*E)*P(B*Y - K*E*(K**2*D*E - s))))

# (h) class-two and class-zero projections of L^3 B^2 T ------------------------------------------------
A0, A1, J0, J1, Bc, Fc = symbols('A0 A1 J0 J1 Bc Fc')   # cube components (z-free), Bc = B^3, Fc = (z^2 L B^2 F)^3
g2 = [z, A0, A1, J0, J1, Bc, Fc]
def Q(e): return Poly(e, *g2, modulus=3)
LD = A0 + z*A1; LP = J0 + z*J1
big = Q(LD*LP**2 + 2*z*Bc*LD**2*LP - z*Fc)
def cls(p, c):
    out = Q(0)
    for mon, co in p.terms():
        if mon[0] % 3 == c:
            term = co
            for gsym, e in zip(g2, mon): term = term * gsym**e
            out = out + Q(term)
    return out
checkZ("pi_2(L^3 B^2 T) = z^2 (A0 J1 - A1 J0)(J1 - B^3 A0)", (cls(big, 2) - Q(z**2*(A0*J1 - A1*J0)*(J1 - Bc*A0))))
checkZ("Wronskian of LD, LP in components: (LD)(LP)' - (LD)'(LP) = A0 J1 - A1 J0", (Q(LD*J1 - A1*LP) - Q(A0*J1 - A1*J0)))
checkZ("A0 (LP) - J0 (LD) = z (A0 J1 - A1 J0)", (Q(A0*LP - J0*LD) - Q(z*(A0*J1 - A1*J0))))
check("pi_0(L^3 B^2 T) = A0 J0^2 + z^3 A1 (J1^2 + B^3 (A0 J1 - A1 J0) + ... ) [explicit]",
      Z(cls(big, 0) - Q(A0*J0**2 + z**3*A1*(J1**2 + 2*Bc*(2*A0*J1 + A1*J0)))))

# (j) integer identities --------------------------------------------------------------------------------
from sympy import symbols as sy, simplify
f, d, b, k, l, J = sy('f d b k l J')
u = 2*b + 6 + 3*f - 2*d
om = 2*u - b - 2
p_ = b + u
nu = 3*k + 4*u - 3 - 5*b - d
sig = d + f - 1 - 3*b - l
c = l + 2*b + u - 1 - 2*k - om - J
check("slack identity 2 nu + 3 c + 3 sigma + 3 deg J0 = 18 f + 24 - 9 d", simplify(2*nu + 3*c + 3*sig + 3*J - (18*f + 24 - 9*d)) == 0)
check("p - omega = 2d - 3f - 4", simplify(p_ - om - (2*d - 3*f - 4)) == 0)
check("Laurent: nu >= 0  <=>  3d <= k + b + 4f + 7   (nu = 3 (k + b + 4f + 7 - 3d))", simplify(nu - 3*(k + b + 4*f + 7 - 3*d)) == 0)
h_ = d + 2*u - 1 - 2*b
check("b + h = d + 2u - 1 - b = 3(d... ) + 2 mod 3: b + h - 2 = 3 (b + 2f - d + 3)", simplify(b + h_ - 2 - 3*(b + 2*f - d + 3)) == 0)
check("omega = b + h - 1 - d", simplify(om - (b + h_ - 1 - d)) == 0)
check("independence would give 0 <= f - 2b + h - 3 - d = 7f + 8 - 4d", simplify(f - 2*b + h_ - 3 - d - (7*f + 8 - 4*d)) == 0)
check("l + omega + 1 = 7f + 10 - 3d - sigma", simplify(l + om + 1 - (7*f + 10 - 3*d - sig)) == 0)
check("dominance: 3b + (d - p) - (p + l - 1) = 4d - 7f - 10 + sigma", simplify(3*b + d - p_ - (p_ + l - 1) - (4*d - 7*f - 10 + sig)) == 0)
check("deg(E Y) - deg(z V) = 3 (k + u - b) - 2", simplify((3*k + 3*u + d - b) - (2 + 2*b + d) - (3*(k + u - b) - 2)) == 0)
check("third Laurent term minus first: 2 (k+u-b) - 1", simplify((3*k + 4*u - 1 - 3*b) - (k + 2*u - b) - (2*(k + u - b) - 1)) == 0)
check("third Laurent term minus second (omega = 2u-b-2): 2 (k+u-b) - 1", simplify((3*k + 4*u - 1 - 3*b) - (2 + k + om) - (2*(k + u - b) - 1)) == 0)
# boundary d = 2f+2, b = f - v
v, sg = sy('v sg')
sub = {d: 2*f + 2, b: f - v}
check("boundary: u = f - 2v + 2, omega = f - 3v + 2, p = 2f - 3v + 2",
      simplify(u.subs(sub) - (f - 2*v + 2)) == 0 and simplify(om.subs(sub) - (f - 3*v + 2)) == 0 and simplify(p_.subs(sub) - (2*f - 3*v + 2)) == 0)
check("boundary: nu = 3 (k - f - v + 1)", simplify(nu.subs(sub) - 3*(k - f - v + 1)) == 0)
check("boundary: l = 3v + 1 - sigma", simplify(sig.subs(sub) - (3*v + 1 - l)) == 0)
check("boundary: deg R = (omega - l)/3 = (f - 6v + 1 + sigma)/3 with l = 3v+1-sigma",
      simplify((om.subs(sub) - (3*v + 1 - sg))/3 - (f - 6*v + 1 + sg)/3) == 0)
check("boundary: deg J1 = p + l - 1 = 2f + 2 - sigma; deg A1 = d + l - 1 = 2f + 2 + 3v - sigma",
      simplify(p_.subs(sub) + (3*v + 1 - sg) - 1 - (2*f + 2 - sg)) == 0 and simplify(2*f + 2 + (3*v + 1 - sg) - 1 - (2*f + 2 + 3*v - sg)) == 0)

# brute-force audit of every strict inequality used in the proofs of Lemma 4.3 and Theorems 4.4, 4.6 ----------------
bad = []
for ff in range(0, 61):
    for dd in range(2*ff + 2, 4*ff + 20):
        for bb in range(0, (dd + ff - 1)//3 + 1):
            uu = 2*bb + 6 + 3*ff - 2*dd
            if uu < 0: continue
            omg = 2*uu - bb - 2
            if omg < 0: continue
            for ll in range(0, omg + 1):
                if (omg - ll) % 3 or 3*bb + ll > dd + ff - 1: continue
                if (dd + ll) % 3 != 1: continue
                pp = bb + uu
                # A0 != 0 argument: d + 3 > l + omega + 1
                if not dd + 3 > ll + omg + 1: bad.append(("A0", ff, dd, bb, ll))
                if ff >= 3 or dd >= 2*ff + 3:
                    # top cancellation: l + omega + 1 < d  (so < d + deg J0 and the two tops cancel)
                    if not ll + omg + 1 < dd: bad.append(("top", ff, dd, bb, ll))
                    # dominance of B^3 A0 over J1 (deg A0 = d - p + deg J0 >= d - p)
                    if not 3*bb + dd - pp > pp + ll - 1: bad.append(("dom", ff, dd, bb, ll))
                if dd >= 2*ff + 3:
                    # J0 = 0 impossible: deg A0 = l + omega + 1 - p < 0
                    if not ll + omg + 1 - pp < 0: bad.append(("J0", ff, dd, bb, ll))
                if dd == 2*ff + 2 and ff >= 6:
                    if not ll + omg + 1 - pp < 0: bad.append(("J0b", ff, dd, bb, ll))
check("audit of strict inequalities on all profiles with f <= 60 (A0 != 0, top cancellation, dominance, J0 != 0): %d violations" % len(bad), not bad)
# exceptional profiles at d = 2f+2 with J0 = 0 (deg A0 = l + 1 - f >= 0): list them
exc = []
for ff in range(0, 61):
    dd = 2*ff + 2
    for bb in range(0, (dd + ff - 1)//3 + 1):
        uu = 2*bb + 6 + 3*ff - 2*dd
        if uu < 0: continue
        omg = 2*uu - bb - 2
        if omg < 0: continue
        for ll in range(0, omg + 1):
            if (omg - ll) % 3 or 3*bb + ll > dd + ff - 1 or (dd + ll) % 3 != 1: continue
            if (ll + ff) % 3 == 2: continue           # deg(LF) cannot be 2 mod 3
            if ll + 1 - ff >= 0 and (ll + 1 - ff) % 3 == 0:
                exc.append((ff, dd, bb, uu, omg, ll, ff - bb))
print("exceptional profiles (f, d, b, u, omega, l, v) with J0 = 0 possible:", exc)
check("exceptional profiles are exactly f in {1,2,4,5} with (v, l) = (1, f-1), plus v = 0 for f in {1,2}",
      sorted(exc) == sorted([(1, 4, 0, 1, 0, 0, 1), (1, 4, 1, 3, 3, 0, 0), (2, 6, 1, 2, 1, 1, 1), (2, 6, 2, 4, 4, 1, 0),
                             (4, 10, 3, 4, 3, 3, 1), (5, 12, 4, 5, 4, 4, 1)]))
print("PASS" if not fails else "FAIL: " + "; ".join(fails))
sys.exit(1 if fails else 0)
