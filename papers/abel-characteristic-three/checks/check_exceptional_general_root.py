"""Exceptional chart of Theorem C at (f,d) = (4,10), and its analogue at (f,d) = (2,6), with a GENERAL root rho
of the linear factor G1 (no dilation).  Symbolic over GF(3); own implementation.

(4,10):  G1 = z - rho, H1 = z^2 + beta z + delta, Sigma = H1 + r z G1.
  contact at rho:   (Sigma^4 H1)'(rho) = 0  <=>  H1(rho)^4 (2 H1'(rho) + r rho) = 0, so r = H1'(rho)/rho ... (*)
  mark:             H1 Sigma (1 + y z) = kappa (z - rho) mod z^3  =>  rho C0 C2 = C1 (C0 + rho C1)
  claim:            with (*), rho C0 C2 - C1 (C0 + rho C1) = - rho delta^2 (beta - rho)^2, and beta = rho gives r = 0.
(2,6):   B = z, H1 = z - rho, S1 = s0 + s1 z;  S1 H1 (1 + y z) = const mod z^3 forces S1 proportional to H1.
Prints PASS or FAIL; exits non-zero on failure.
"""
import sys
from sympy import symbols, Poly, expand, cancel, together, fraction

z, rho, beta, delta, r, y, s0, s1 = symbols('z rho beta delta r y s0 s1')
fails = []
def check(name, cond):
    print(("ok   " if cond else "FAIL ") + name)
    if not cond: fails.append(name)
def zero3(e, *gens):
    num, den = fraction(together(e))
    return Poly(expand(num), *gens, modulus=3).is_zero

H1 = z**2 + beta*z + delta
G1 = z - rho
Sig = H1 + r*z*G1
# contact: derivative of Sigma^4 H1 at z = rho, divided by Sigma(rho)^3
dS4H = Poly(expand((Sig**4*H1)), z, rho, beta, delta, r, modulus=3).diff(z).as_expr()
val = dS4H.subs(z, rho)
Hrho = H1.subs(z, rho); dH = (2*z + beta).subs(z, rho)
check("(Sigma^4 H1)'(rho) = H1(rho)^4 (2 H1'(rho) + r rho)", zero3(val - Hrho**4*(2*dH + r*rho), rho, beta, delta, r))
# r = H1'(rho)/rho = (2 rho + beta)/rho ; then Sigma = (beta/rho) z^2 + rho z + delta
rr = (2*rho + beta)/rho
check("2 H1'(rho) + r rho = 0 at r = (2 rho + beta)/rho", zero3(2*dH + rr*rho, rho, beta))
Sig2 = (beta/rho)*z**2 + rho*z + delta
check("Sigma = (beta/rho) z^2 + rho z + delta at that r", zero3(Sig.subs(r, rr) - Sig2, z, rho, beta, delta))
prod = Poly(expand(rho*H1*Sig2), z, modulus=3) if False else None
HS = expand(H1*Sig2)
C0 = HS.coeff(z, 0); C1 = HS.coeff(z, 1); C2 = HS.coeff(z, 2)
check("C0 = delta^2, C1 = delta (rho + beta), C2 = delta beta / rho + beta rho + delta",
      zero3(C0 - delta**2, rho, beta, delta) and zero3(C1 - delta*(rho + beta), rho, beta, delta) and zero3(C2 - (delta*beta/rho + beta*rho + delta), rho, beta, delta))
check("eliminant: rho C0 C2 - C1 (C0 + rho C1) = - rho delta^2 (beta - rho)^2",
      zero3(rho*C0*C2 - C1*(C0 + rho*C1) + rho*delta**2*(beta - rho)**2, rho, beta, delta))
check("beta = rho gives r = 0", zero3(rr.subs(beta, rho), rho))
# mark elimination: (C0 + C1 z + C2 z^2)(1 + y z) = kappa (z - rho) mod z^3
c0, c1, c2, kappa = symbols('c0 c1 c2 kappa')
# coefficients: c0 = -kappa rho ; c1 + y c0 = kappa ; c2 + y c1 = 0.  Eliminate kappa = -c0/rho, y = (kappa - c1)/c0:
yy = (-c0/rho - c1)/c0
check("mark: elimination of kappa, y gives rho c0 c2 = c1 (c0 + rho c1)", zero3((c2 + yy*c1)*rho*c0 - (rho*c0*c2 - c1*(c0 + rho*c1)), c0, c1, c2, rho))
# (2,6) analogue: S1 H1 (1 + y z) = const mod z^3, H1 = z - rho, S1 = s0 + s1 z
e = expand((s0 + s1*z)*(z - rho)*(1 + y*z))
k1 = e.coeff(z, 1); k2 = e.coeff(z, 2)
# k1 = s0 - rho s1 - y rho s0 = 0, k2 = s1 + y (s0 - rho s1) = 0.  Substituting s1 = -y^2 rho s0 (from both):
check("(2,6): k2 - y k1 = s1 + y^2 rho s0", zero3(k2 - y*k1 - (s1 + y**2*rho*s0), s0, s1, y, rho))
check("(2,6): k1 at s1 = -y^2 rho s0 equals s0 (1 - rho y + rho^2 y^2) = s0 (rho y + 1)^2 in char 3",
      zero3(k1.subs(s1, -y**2*rho*s0) - s0*(rho*y + 1)**2, s0, y, rho))
check("(2,6): y = -1/rho gives s1 = -s0/rho, i.e. S1 = -(s0/rho)(z - rho)", zero3((-y**2*rho*s0).subs(y, -1/rho) + s0/rho, s0, rho))
print("PASS" if not fails else "FAIL: " + "; ".join(fails))
sys.exit(1 if fails else 0)
