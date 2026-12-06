"""CoCoA input for the exceptional quartic chart (J0 = 0) at (f,d)=(4,10), characteristic 3.
Structure (from the boundary normal form): L = G*H, G = z-1 (root dilated to 1), H = z^2+b z+c,
B = z G^2, E = const*H^2, L*D = a^3 + z*h^3 with deg h = 4 (h^3 enters through eta_i = h_i^3),
K proportional to S^2, S = H + r z G with deg S = 2.  Marked congruence: K^2 D E = s mod z B^2
i.e.  S^4 * D * H^2 = varsigma (nonzero constant) mod z^3 G^4.
Unknowns: b,c,r,a3,varsigma (nonzero), eta0..eta3 (eta4 = 1: D monic), 1+r nonzero.
Expected: unit ideal.  Usage: python gen_exceptional_410.py out.cocoa5 [--control]
--control weakens the marked congruence to modulus z^2 G^4: the ideal must then NOT be the unit
ideal, which checks that the pipeline can see solutions.
"""
import sys
from sympy import symbols, Poly, GF, expand
out = sys.argv[1]; control = '--control' in sys.argv
z = symbols('z')
b, c, r, a3, vs, w = symbols('b c r a3 vs w')
eta = symbols('eta0:4')
names = [b, c, r, a3, vs, w] + list(eta)
from sympy import ring
Rg, *gens = ring(",".join(str(n) for n in names), GF(3))
gb, gc, gr, ga3, gvs, gw = gens[:6]; geta = gens[6:]
def pmul(p, q):
    out = [Rg.zero]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out
def ppow(p, n):
    out = [Rg.one]
    for _ in range(n): out = pmul(out, p)
    return out
def padd(p, q):
    n = max(len(p), len(q)); out = [Rg.zero]*n
    for i, x in enumerate(p): out[i] += x
    for i, x in enumerate(q): out[i] += x
    return out
def pdivmod_monic(num, den):   # ascending lists, den monic (last coefficient 1)
    num = list(num); dd = len(den)-1; quo = [Rg.zero]*max(len(num)-dd, 1)
    for i in range(len(num)-1, dd-1, -1):
        cf = num[i]
        if cf != 0:
            quo[i-dd] = cf
            for j in range(dd+1):
                num[i-dd+j] -= cf*den[j]
    return quo, num[:dd]
one = Rg.one; zero = Rg.zero
Hl = [gc, gb, one]                     # z^2 + b z + c, ascending
Gl = [-one, one]                       # z - 1
Ll = pmul(Gl, Hl)
Sl = padd(Hl, [gr*x for x in pmul([zero, one], Gl)])   # H + r z G
Nl = [ga3] + [zero]*13
for i in range(4): Nl[1+3*i] += geta[i]
Nl[13] += one
quo, rem = pdivmod_monic(Nl, Ll)
modl = pmul([zero, zero, one], ppow(Gl, 4)) if control else pmul([zero, zero, zero, one], ppow(Gl, 4))   # z^3 G^4 (control: z^2 G^4)
prod = pmul(pmul(ppow(Sl, 4), pmul(Hl, Hl)), quo)
_, rem2 = pdivmod_monic(prod, modl)
NM = 6 if control else 7
rem2 += [zero]*(NM-len(rem2))
eqs = []
eqs += rem
eqs.append(rem2[0] - gvs)
eqs += rem2[1:NM]
D1 = sum(quo, zero)   # D(1)
H1 = one + gb + gc     # H(1)
disc = gb*gb - gc      # discriminant of H (char 3)
eqs.append(gw*gvs*gc*gr*ga3*(one+gr)*H1*disc*D1 - one)
lines = [str(e).replace('**', '^') for e in eqs if e != 0]
with open(out, 'w') as fh:
    fh.write('Use R ::= ZZ/(3)[%s];' % ','.join(str(n) for n in names) + '\nI := ideal(' + '\n' + (',' + '\n').join(lines) + ');' + '\n')
    fh.write('G := GBasisTimeout(I, 300);' + '\n' + 'PrintLn "UNIT ", G=[one(R)];' + '\n' + 'PrintLn "NGB ", len(G);' + '\n')
print('equations', len(lines), 'control' if control else 'main')
