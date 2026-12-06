"""CoCoA input, second formulation of the (f,d)=(4,10) boundary chart check (characteristic 3).

Normal form (L = 1, v = 0): B monic quartic, D = a^3 + z h^3 monic of degree 10, B*E = t^3 (1 + z j^3),
j cubic.  Marked congruence K^2 D E = s (mod z B^2) is multiplied by B K to give
    K^3 * D * (B E) = s * B * K   (mod z B^3),
whose left side involves only cubes.  Unknowns (cubes of coefficients are independent unknowns J_i,
rho_i, tau, A3 because Frobenius is bijective on F_3-bar):
    J_i = j_i^3 (i=0..3), rho_i = R_i^3 (i=0..2), tau = t^3, A3 = a^3, s, B = z^4+b3 z^3+...+b0,
    K monic of degree kdeg with coefficients k_i, and w (inverse of tau*s*A3).
Equations: B | 1 + z jc  (jc = J0+J1 z^3+J2 z^6+J3 z^9), A3*J3 = 1 (D monic),
D = A3 + z (A3 jc - rc), rc = rho0+rho1 z^3+rho2 z^6, remainder of K^3 D tau (1+z jc) - s B K modulo z B^3 = 0.
Usage: python gen_chart2_410.py <kdeg> <out.cocoa5> [bexp=3]  (modulus z B^bexp; bexp=2 is a weaker control).  kdeg=3: expected unit ideal.  kdeg=5: control (not unit).
"""
import sys
from sympy import ring, GF
kdeg = int(sys.argv[1]); out = sys.argv[2]; bexp = int(sys.argv[3]) if len(sys.argv) > 3 else 3
names = ['J0','J1','J2','J3','rho0','rho1','rho2','tau','A3','s','w','b0','b1','b2','b3'] + ['k%d' % i for i in range(kdeg)]
Rg, *g = ring(",".join(names), GF(3))
G = dict(zip(names, g))
one, zero = Rg.one, Rg.zero
def pmul(p, q):
    o = [zero]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            o[i+j] += x*y
    return o
def padd(p, q):
    n = max(len(p), len(q)); o = [zero]*n
    for i, x in enumerate(p): o[i] += x
    for i, x in enumerate(q): o[i] += x
    return o
def pscal(c, p): return [c*x for x in p]
def ppow(p, n):
    o = [one]
    for _ in range(n): o = pmul(o, p)
    return o
def pdm(num, den):
    num = list(num); dd = len(den)-1
    for i in range(len(num)-1, dd-1, -1):
        cf = num[i]
        if cf != 0:
            for j in range(dd+1):
                num[i-dd+j] -= cf*den[j]
    return num[:dd]
B = [G['b0'], G['b1'], G['b2'], G['b3'], one]
K = [G['k%d' % i] for i in range(kdeg)] + [one]
K3 = [zero]*(3*kdeg+1)
for i, c in enumerate(K): K3[3*i] = c**3
jc = [zero]*10
for i in range(4): jc[3*i] = G['J%d' % i]
rc = [zero]*7
for i in range(3): rc[3*i] = G['rho%d' % i]
z1 = [zero, one]
P1 = padd([one], pmul(z1, jc))                       # 1 + z jc
D = padd([G['A3']], pmul(z1, padd(pscal(G['A3'], jc), pscal(-one, rc))))
eqs = []
eqs += pdm(P1, B)                                    # B | 1 + z jc
eqs.append(G['A3']*G['J3'] - one)
zB3 = pmul(z1, ppow(B, bexp))
lhs = pmul(pmul(K3, D), pscal(G['tau'], P1))
rhs = pscal(G['s'], pmul(B, K))
rem = pdm(padd(lhs, pscal(-one, rhs)), zB3)
eqs += rem
eqs.append(G['w']*G['tau']*G['s']*G['A3'] - one)
lines = [str(e).replace('**', '^') for e in eqs if e != 0]
NL = chr(10)
with open(out, 'w') as fh:
    fh.write('Use R ::= ZZ/(3)[%s];' % ','.join(names) + NL + 'I := ideal(' + NL + (',' + NL).join(lines) + ');' + NL)
    fh.write('G := GBasisTimeout(I, 600);' + NL + 'PrintLn "UNIT ", G=[one(R)];' + NL + 'PrintLn "NGB ", len(G);' + NL)
print('kdeg', kdeg, 'variables', len(names), 'equations', len(lines))
