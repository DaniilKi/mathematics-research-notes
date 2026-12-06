"""Independent exact check of the primitive equation  g h r' - h' r = g h  (Propositions 5.1-5.2, Remark 5.3 of the paper).
Written 6 Dec 2026 for the hardening pass.  Field: Q (python-flint fmpq_poly, fmpq_mat row reduction); no SymPy solve.

What is computed.  For a given h in Q[x] and integer g >= 1, ALL polynomial solutions r of degree <= deg h + 2 are found
by row reduction of the coefficient system.  (By Proposition 5.2(a) a rational solution is a polynomial when h has at
least two distinct roots, and deg r = deg h / g; that statement is a hand proof and is not re-proved by this script.
The script tests its conclusions on every solution it finds.)
 A. g = 2, h = x^a (x-1)^b, the full range 1 <= a, b <= AMAX (default 14): a solution exists iff a, b are both odd and
    (a,b) != (1,1).  (The paper's script tested 11 of these pairs.)
 B. g = 1, 2, 3 and three-root shapes h = x^a (x-1)^b (x-c)^e, c in {2, 1/2, -1}, exponents <= 5 (g = 1, 2) or <= 6
    (g = 3; solutions need deg h = g deg r): on every solution found the conclusions of Proposition 5.2 hold:
    r(root) = 0, r squarefree, r'(root) = g/(g - mu), mu != g, deg h = g deg r, sum(mu - g) = g N' >= 0, max mu >= g+1.
 C. Named examples: h = x(x-1)^3, r = 2x - 2x^2;  h = x(x-1)(x-1/2)^4, r = 2x(x-1)(2x-1) (the (4,6) shape with deg h = 6);
    h = x, r = 2x (single root: deg h != g deg r, so the hypothesis "two distinct roots" is needed).
Usage: python -X utf8 indep_pe.py [AMAX]     Last line: PASS indep_pe / FAIL indep_pe (exit code 1)."""
import sys
from flint import fmpq_poly, fmpq, fmpq_mat

AMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 14
print("parameters: AMAX =", AMAX, "; field Q")
FAILS = []
def check(name, cond, extra=''):
    print(('  ok   ' if cond else '  FAIL ') + name + (' ' + extra if extra else ''), flush=True)
    if not cond: FAILS.append(name)

x = fmpq_poly([0, 1])
def lin(c): return fmpq_poly([-fmpq(c), 1])

def solve_pe(h, g, D=None):
    """all polynomial r, deg r <= D, with g h r' - h' r = g h.  Returns (particular solution or None, dimension of the affine space)."""
    if D is None: D = h.degree() + 2
    hp = h.derivative()
    cols = []
    for d in range(D + 1):
        mono = x ** d
        cols.append(g * h * mono.derivative() - hp * mono)
    rhs = g * h
    nrow = max([c.degree() for c in cols] + [rhs.degree()]) + 1
    M = fmpq_mat(nrow, D + 2)
    for j, c in enumerate(cols):
        for i in range(c.degree() + 1): M[i, j] = c[i]
    for i in range(rhs.degree() + 1): M[i, D + 1] = rhs[i]
    R, rank = M.rref()
    piv = []
    for i in range(rank):
        j = 0
        while R[i, j] == 0: j += 1
        piv.append(j)
    if (D + 1) in piv: return None, 0
    sol = [fmpq(0)] * (D + 1)
    for i, j in enumerate(piv): sol[j] = R[i, D + 1]
    r = fmpq_poly(sol)
    assert g * h * r.derivative() - hp * r == g * h
    return r, (D + 1) - rank

def prop52(h, g, r, roots):
    """roots: list of (root, multiplicity) of h (all roots).  Checks the conclusions of Proposition 5.2."""
    ok = True
    rp = r.derivative()
    ok &= (r.gcd(rp).degree() == 0)                      # squarefree
    for (c, mu) in roots:
        ok &= (r(fmpq(c)) == 0) and mu != g and rp(fmpq(c)) * (g - mu) == g
    ok &= (h.degree() == g * r.degree())
    N = len(roots); Np = r.degree() - N
    ok &= (sum(mu - g for (_, mu) in roots) == g * Np and Np >= 0)
    ok &= max(mu for (_, mu) in roots) >= g + 1
    return ok

print("Part A: g = 2, h = x^a (x-1)^b, 1 <= a, b <= %d (%d pairs)" % (AMAX, AMAX * AMAX))
ok_pattern = True; ok_concl = True; nsol = 0; unique = True
for a in range(1, AMAX + 1):
    for b in range(1, AMAX + 1):
        h = x ** a * lin(1) ** b
        r, dim = solve_pe(h, 2)
        expect = (a % 2 == 1 and b % 2 == 1 and (a, b) != (1, 1))
        ok_pattern &= ((r is not None) == expect)
        if r is not None:
            nsol += 1; unique &= (dim == 0)
            ok_concl &= prop52(h, 2, r, [(0, a), (1, b)]) and r.degree() == (a + b) // 2
check("solvable exactly when a, b are both odd and (a,b) != (1,1)", ok_pattern, "(%d solvable pairs)" % nsol)
check("each solution is unique and satisfies every conclusion of Proposition 5.2", ok_concl and unique)

print("Part B: three-root shapes, g = 1, 2, 3")
tot = 0; okB = True; g1 = 0; found = {1: [], 2: [], 3: []}
for g in (1, 2, 3):
    emax = 5 if g < 3 else 6
    for c in (fmpq(2), fmpq(1, 2), fmpq(-1)):
        for a in range(1, emax + 1):
            for b in range(1, emax + 1):
                for e in range(0, emax + 1):
                    if g == 3 and (a + b + e) % 3: continue          # deg h = g deg r is necessary; skip the rest for speed
                    h = x ** a * lin(1) ** b * lin(c) ** e
                    r, dim = solve_pe(h, g)
                    if r is None: continue
                    tot += 1
                    roots = [(0, a), (1, b)] + ([(c, e)] if e else [])
                    okB &= prop52(h, g, r, roots)
                    found[g].append((a, b, e, str(c)))
check("every solution found satisfies the conclusions of Proposition 5.2", okB, "(%d solutions: g=1: %d, g=2: %d, g=3: %d)" % (tot, len(found[1]), len(found[2]), len(found[3])))
check("g = 1: no solution in the scanned range (observation; Proposition 5.2 only forces mu != 1 and sum(mu-1) = N')", len(found[1]) == 0, "found %s" % found[1][:6])
print("       g = 2 solvable shapes (a,b,e,c), first 12:", found[2][:12])
print("       g = 3 solvable shapes (a,b,e,c), first 12:", found[3][:12])

print("Part C: named examples")
h = x * lin(1) ** 3; r = 2 * x - 2 * x ** 2
check("h = x(x-1)^3, r = 2x - 2x^2, g = 2", 2 * h * r.derivative() - h.derivative() * r == 2 * h and prop52(h, 2, r, [(0, 1), (1, 3)]))
h = x * lin(1) * lin(fmpq(1, 2)) ** 4; r = 2 * x * lin(1) * (2 * x - 1)
check("h = x(x-1)(x-1/2)^4, r = 2x(x-1)(2x-1), g = 2 (multiplicities 1, 1, 4)", 2 * h * r.derivative() - h.derivative() * r == 2 * h and prop52(h, 2, r, [(0, 1), (1, 1), (fmpq(1, 2), 4)]))
rr, dim = solve_pe(h, 2)
check("  ... and it is the only polynomial solution of degree <= 8", rr == r and dim == 0)
h = x; r = 2 * x
check("h = x, r = 2x, g = 2 (one simple root: solvable, deg h = 1 != 2 deg r = 2)", 2 * h * r.derivative() - h.derivative() * r == 2 * h)
h = x * lin(1)
check("h = x(x-1) (squarefree, two roots): no solution for g = 1, 2, 3", all(solve_pe(h, g)[0] is None for g in (1, 2, 3)))

print("PASS indep_pe" if not FAILS else "FAIL indep_pe: " + '; '.join(FAILS))
sys.exit(0 if not FAILS else 1)
