"""Shared exact helpers for the Danielewski-surface checks (sympy, exact rationals).
S: s^2 c = b(b-1); Z = 2b-1 so S: Z^2 - 1 = 4 c s^2.  Maps S->S are given by polynomials (s',Z',c') in (s,Z,c)."""
import sympy as sp, itertools, sys
s, Z, c, b = sp.symbols('s Z c b')
rel = Z**2 - 1 - 4*c*s**2          # defining relation of S in (s,Z,c)

def reduce_S(e):
    """Normal form in Q[s,Z,c]/(rel): eliminate Z^2 -> 1+4cs^2."""
    e = sp.expand(e)
    p = sp.Poly(e, Z)
    out = 0
    for (k,), co in p.terms():
        out += co * (1 + 4*c*s**2)**(k//2) * Z**(k % 2)
    return sp.expand(out)

def on_S(maps):
    ns, nZ, nc = maps
    return reduce_S(nZ**2 - 1 - 4*nc*ns**2) == 0

def kappa(maps):
    """eta^*omega = kappa*omega, omega = ds^dZ/(2 s^2); computed with (s,Z) independent, c=(Z^2-1)/(4s^2)."""
    ns, nZ, nc = [sp.together(m.subs(c, (Z**2-1)/(4*s**2))) for m in maps]
    J = sp.diff(ns, s)*sp.diff(nZ, Z) - sp.diff(ns, Z)*sp.diff(nZ, s)
    k = sp.cancel(sp.together(J * s**2 / ns**2))
    return k

def gb_dim(polys, gens):
    """Dimension over Q of Q[gens]/(polys) if finite, else None. Uses a Groebner basis (grevlex)."""
    G = sp.groebner(polys, *gens, order='grevlex')
    if list(G.exprs) == [1]:
        return 0
    lms = [sp.Poly(g, *gens).monoms(order='grevlex')[0] for g in G.exprs]
    n = len(gens)
    # each variable must have a pure power among leading monomials, else infinite
    bounds = []
    for i in range(n):
        pw = [m[i] for m in lms if all(m[j] == 0 for j in range(n) if j != i)]
        if not pw:
            return None
        bounds.append(min(pw))
    cnt = 0
    for mon in itertools.product(*[range(bd) for bd in bounds]):
        if not any(all(mon[j] >= m[j] for j in range(n)) for m in lms):
            cnt += 1
    return cnt

def fibre_count(maps, pt):
    """Number (with multiplicity) of points of the source S over the target point pt=(s0,Z0,c0)."""
    ns, nZ, nc = maps
    polys = [ns - pt[0], nZ - pt[1], nc - pt[2], rel]
    return gb_dim(polys, (s, Z, c))

def pt_on_S(s0, Z0):
    s0 = sp.Rational(s0); Z0 = sp.Rational(Z0)
    return (s0, Z0, (Z0**2-1)/(4*s0**2))

class Report:
    def __init__(self, name):
        self.name = name; self.ok = True
        print("==", name, flush=True)
    def check(self, label, cond):
        print(("PASS " if cond else "FAIL ") + label, flush=True)
        self.ok = self.ok and bool(cond)
    def finish(self):
        print("RESULT: PASS" if self.ok else "RESULT: FAIL", flush=True)
        sys.exit(0 if self.ok else 1)
