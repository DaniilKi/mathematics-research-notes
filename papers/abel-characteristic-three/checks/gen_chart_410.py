"""Generate a CoCoA-5 input that decides, over F_3-bar, whether the boundary normal form at
(f,d)=(4,10) (v=0, L=1) admits the marked congruence K^2 D E = s (mod z B^2).

Unknowns (all polynomial; cubes are treated as independent unknowns, which is exact because
the Frobenius j -> j^3 is a bijection on F_3-bar):
  J_i = j_i^3 (j cubic),  rho_i = R_i^3 (R quadratic),  tau = t^3,  A3 = a^3,
  B = z^4+b3 z^3+..+b0 (monic),  C = (1+z j^3)/B with coefficients c0..c6,
  K = z^kdeg + k_{kdeg-1} z^{kdeg-1}+... (monic),  s (nonzero), Q (cofactor).
Equations: B*C = 1+z*(J0+J1 z^3+J2 z^6+J3 z^9);  A3*J3 = 1 (D monic);
D = A3 + z*(A3*jcube - rcube);  E = tau*C;  K^2*D*E - s = z*B^2*Q;  tau*s*A3 invertible.
Usage: python gen_chart_410.py <kdeg> <out.cocoa5>
"""
import sys
kdeg = int(sys.argv[1]); out = sys.argv[2]
from sympy import symbols, Poly, expand, GF
z = symbols('z')
J = symbols('J0:4'); rho = symbols('rho0:3'); tau, A3, s, w = symbols('tau A3 s w')
b = symbols('b0:4'); c = symbols('c0:7'); k = symbols('k0:%d' % kdeg)
degQ = 2*kdeg + 10 + 6 - 9
q = symbols('q0:%d' % (degQ + 1))
vars_all = list(J) + list(rho) + [tau, A3, s, w] + list(b) + list(c) + list(k) + list(q)
B = z**4 + sum(b[i]*z**i for i in range(4))
C = sum(c[i]*z**i for i in range(7))
K = z**kdeg + sum(k[i]*z**i for i in range(kdeg))
jc = sum(J[i]*z**(3*i) for i in range(4))
rc = sum(rho[i]*z**(3*i) for i in range(3))
D = A3 + z*(A3*jc - rc)
E = tau*C
Q = sum(q[i]*z**i for i in range(degQ+1))
eqs = []
def coeffs(expr):
    P = Poly(expand(expr), z)
    return [cf for cf in P.all_coeffs()]
eqs += coeffs(B*C - (1 + z*jc))
eqs.append(A3*J[3] - 1)
eqs += coeffs(K**2*D*E - s - z*B**2*Q)
eqs.append(w*tau*s*A3 - 1)
eqs = [expand(e) for e in eqs if expand(e) != 0]
def cc(e):
    return str(e).replace('**', '^')
with open(out, 'w') as fh:
    fh.write("Use R ::= ZZ/(3)[%s];\n" % ",".join(str(v) for v in vars_all))
    fh.write("I := ideal(\n" + ",\n".join(cc(e) for e in eqs) + ");\n")
    fh.write("G := GBasisTimeout(I, 600);\n")
    fh.write("PrintLn \"UNIT \", G=[one(R)];\n")
    fh.write("PrintLn \"NGB \", len(G);\n")
print("kdeg", kdeg, "unknowns", len(vars_all), "equations", len(eqs))
