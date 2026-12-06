"""Referee round 2: brute-force count of ordered solutions (a,b), ab != 0, of a^m+b^m=0, a^{m+1}+b^{m+1}=y1, a^{m+2}+b^{m+2}=y2
for the target y of the point (1,eta0), generic-eta0 over Q(zeta_{2m}) handled by adding the variable e with Phi_{2m}(e)=0.
Total ordered solutions over all primitive-2m-th-root e = phi(2m) * 2 * (#classes {eta,1/eta} with kappa(eta)=kappa(eta0)); Prop 9(b) predicts 2*phi(2m).
Also the case y=(0,2,0), m odd: ordered solutions = m+1."""
import sys, itertools
from sympy import symbols, groebner, QQ, cyclotomic_poly, totient, Poly
a, b, e, t = symbols('a b e t')
def count_std(G, gens):
    lms = [Poly(g, *gens).monoms(order='grevlex')[0] for g in G.exprs]
    # zero-dim: count monomials not divisible by any LM, via bounded enumeration
    n = len(gens)
    bound = [max(l[i] for l in lms if all(l[j]==0 for j in range(n) if j!=i)) if any(all(l[j]==0 for j in range(n) if j!=i) and l[i]>0 for l in lms) else None for i in range(n)]
    assert all(x is not None for x in bound), bound
    c = 0
    for mon in itertools.product(*[range(x) for x in bound]):
        if not any(all(mon[i] >= l[i] for i in range(n)) for l in lms): c += 1
    return c
ok = True
for m in range(3, int(sys.argv[1])+1):
    Phi = cyclotomic_poly(2*m, e)
    y1 = 1 - e; y2 = 1 - e**2          # target of the point {0,1,e}
    gens = (t, a, b, e)
    G = groebner([Phi, a**m + b**m, a**(m+1)+b**(m+1)-y1, a**(m+2)+b**(m+2)-y2, t*a*b-1], *gens, order='grevlex', domain=QQ)
    c = count_std(G, gens)
    exp = 2*int(totient(2*m))
    print("m=%d  ordered solutions (with multiplicity) over all e: %d, predicted by Prop 9(b): %d" % (m, c, exp))
    if c != exp: ok = False
    if m % 2 == 1:
        G = groebner([a**m + b**m, a**(m+1)+b**(m+1)-2, a**(m+2)+b**(m+2), t*a*b-1], t, a, b, order='grevlex', domain=QQ)
        c2 = count_std(G, (t, a, b))
        print("   target (0,2,0): ordered solutions %d, predicted m+1 = %d" % (c2, m+1))
        if c2 != m+1: ok = False
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
