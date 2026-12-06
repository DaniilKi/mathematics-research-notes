"""Independent exact checks for the local part of the paper "No unit-commutator pair of corrected orders (4,6) ..."
(Section 3.1, Section 6, Remark 10.1).  Hardening pass, 6 Dec 2026.  Field: Q (fractions, python-flint).
Shares no code with the paper's check_orders46.py / winlib.py.

 A  the symbol product (3.2) (own implementation, exponents i, j in Z) agrees with composition of operators in the
    generic-exponent representation of genrep.py (so (3.2) is the product of formal pseudodifferential symbols);
    associativity on random symbols with negative powers of xi and of x; the leading commutator coefficient (S3).
 B  Remark 10.1 (simple root, n = 1): D = x xi^2 + xi/2, P = D^2 = x^2 xi^4 + ..., Q = D^3 - (1/2) (x xi) P^-1 computed
    in Psi(Q[x, 1/x]) to xi-order -M; [Q,P] = 1 holds exactly down to xi-order 4-M; the coefficients of Q at
    xi^-3, xi^-4, xi^-5 are -1/(2x), -3/(2x^2), -45/(8x^3): Q is not regular at x = 0.
 C  Section 6.3: formula (6.2) for the Poisson bracket of t^-D g(z), t^-D' g~(z), z = t^m xi, tested through honest
    monomials t^i xi^j; the grading argument for n = 2 (grade i - j = 0 part of a bracket of symbols supported on
    i >= j vanishes), star and Poisson.
 D  Equation (E)  kappa phi' M - delta phi M' = const:  after the substitution z -> z0 z one may take phi = z(z - 1).
    For every stratum n/2 < m <= n, 2 <= n <= NMAX, all polynomial solutions with deg M <= 2|kappa|/delta + 6 are found
    by exact row reduction.  Expected (and checked): no solution with nonzero constant when kappa = n - m - 1 is 0 or -1
    (this case is also Lean-checked for all delta: lean/Orders46Mate.lean), and for kappa >= 1 a solution exists
    exactly when 2 kappa / delta is an odd positive integer (observation; the list is printed).
Usage: python -X utf8 indep_local.py [NMAX]       Last line: PASS indep_local / FAIL indep_local (exit code 1)."""
import sys, random
from fractions import Fraction as Fr
from flint import fmpq_poly, fmpq, fmpq_mat
from genrep import RF, ONE, K1, omul, oadd, opow, oeq, clean

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
print("parameters: NMAX =", NMAX, "; field Q")
random.seed(60606)
FAILS = []
def check(name, cond, extra=''):
    print(('  ok   ' if cond else '  FAIL ') + name + (' ' + extra if extra else ''), flush=True)
    if not cond: FAILS.append(name)

from symlib import gff, fact, sadd, sstar, scomm, spoisson

print("Part A: the symbol product (3.2) against the generic-exponent representation")
X = {1: RF(ONE)}; XI = {-1: RF(K1)}; XII = {1: RF(ONE, fmpq_poly([1, 1]))}
def to_op(F):
    """symbol with i >= 0 -> operator on generic monomials"""
    out = {}
    for (i, j), c in F.items():
        term = omul(opow(X, i), opow(XI, j) if j >= 0 else opow(XII, -j))
        out = oadd(out, term, fmpq(c.numerator, c.denominator))
    return out
ok = True
for _ in range(25):
    F = {(random.randint(0, 3), random.randint(-3, 3)): Fr(random.randint(1, 4)) for _ in range(3)}
    G = {(random.randint(0, 3), random.randint(-3, 3)): Fr(random.randint(1, 4)) for _ in range(3)}
    ok &= oeq(to_op(sstar(F, G)), omul(to_op(F), to_op(G)))
check("star(F,G) corresponds to composition of operators (25 random pairs, xi-exponents in [-3,3], polynomial coefficients)", ok)
ok = True
for _ in range(15):
    F, G, H = [{(random.randint(0, 3), random.randint(-2, 3)): Fr(random.randint(1, 3)) for _ in range(3)} for _ in range(3)]
    ok &= (sstar(sstar(F, G), H) == sstar(F, sstar(G, H)))
check("associativity (15 random triples, negative xi-powers)", ok)
ok = True
for _ in range(15):
    jF, jG = random.randint(-2, 4), random.randint(-2, 4)
    cF = {i: Fr(random.randint(1, 4)) for i in random.sample(range(5), 2)}; cG = {i: Fr(random.randint(1, 4)) for i in random.sample(range(5), 2)}
    F = {(i, jF): v for i, v in cF.items()}; F[(1, jF - 1)] = Fr(2)
    G = {(i, jG): v for i, v in cG.items()}; G[(2, jG - 2)] = Fr(3)
    br = scomm(F, G)
    c_ = fmpq_poly([fmpq(cF.get(i, 0).numerator, cF.get(i, 0).denominator) if i in cF else 0 for i in range(5)])
    d_ = fmpq_poly([fmpq(cG.get(i, 0).numerator, cG.get(i, 0).denominator) if i in cG else 0 for i in range(5)])
    top = jF * c_ * d_.derivative() - jG * c_.derivative() * d_
    got = {i: v for (i, j), v in br.items() if j == jF + jG - 1}
    ok &= all(j <= jF + jG - 1 for (i, j) in br)
    ok &= all(Fr(int(top[i].p), int(top[i].q)) == got.get(i, 0) for i in range(12))
check("(S3): ord [F,G] <= j + l - 1 and the coefficient there is j c d' - l c' d (15 random cases)", ok)

print("Part B: Remark 10.1, the pair at a simple root (h = x)")
M = 14
D = {(1, 2): Fr(1), (0, 1): Fr(1, 2)}
P = sstar(D, D)
check("P = D^2 has leading term x^2 xi^4 and polynomial coefficients", P.get((2, 4)) == 1 and max(j for (i, j) in P) == 4 and all(i >= 0 for (i, j) in P))
theta = {(1, 1): Fr(1)}
check("[theta, D] = -D and [theta, P] = -2P (theta = x xi)", scomm(theta, D) == {k: -v for k, v in D.items()} and scomm(theta, P) == {k: -2 * v for k, v in P.items()})
Y = {(-2, -4): Fr(1)}
one = {(0, 0): Fr(1)}
for _ in range(6):
    E = sadd({(0, 0): Fr(2)}, sstar(P, Y, jmin=4 - M - 4), -1)
    Y = {k: v for k, v in sstar(Y, E, jmin=-M - 4).items() if k[1] >= -M - 4}
Y = {k: v for k, v in Y.items() if k[1] >= -M}
PY = sstar(P, Y, jmin=4 - M); YP = sstar(Y, P, jmin=4 - M)
check("P^-1 computed to xi-order %d: P * Y = Y * P = 1 down to xi-order %d" % (-M, 4 - M), PY == one and YP == one)
Q = sadd(sstar(D, sstar(D, D)), sstar(theta, Y, jmin=1 - M), Fr(-1, 2))
br = scomm(Q, P, jmin=4 - M)
check("[Q,P] = 1 exactly down to xi-order %d, Q = D^3 - (1/2) theta P^-1" % (4 - M), br == one)
check("Q = x^3 xi^6 + ...; coefficients at xi^-3, xi^-4, xi^-5 are -1/(2x), -3/(2x^2), -45/(8x^3)",
      Q.get((3, 6)) == 1 and {i: v for (i, j), v in Q.items() if j == -3} == {-1: Fr(-1, 2)}
      and {i: v for (i, j), v in Q.items() if j == -4} == {-2: Fr(-3, 2)} and {i: v for (i, j), v in Q.items() if j == -5} == {-3: Fr(-45, 8)})
check("Q has no pole at xi-orders >= -2 and has poles below (so the pair is not regular at x = 0)",
      all(i >= 0 for (i, j) in Q if j >= -2) and any(i < 0 for (i, j) in Q if j <= -3))

print("Part C: formula (6.2) and the grading argument for n = 2")
def from_z(Dg, g, m):
    """t^-Dg * g(z), z = t^m xi, g = {j: coeff} Laurent polynomial -> symbol {(i,j)} with i possibly negative"""
    return {(m * j - Dg, j): c for j, c in g.items()}
ok = True
for _ in range(30):
    m = random.randint(2, 4); D1 = random.randint(-6, 6); D2 = random.randint(-6, 6)
    g = {j: Fr(random.randint(-3, 3)) for j in random.sample(range(-3, 4), 3)}; g = {j: c for j, c in g.items() if c}
    h = {j: Fr(random.randint(-3, 3)) for j in random.sample(range(-3, 4), 3)}; h = {j: c for j, c in h.items() if c}
    lhs = spoisson(from_z(D1, g, m), from_z(D2, h, m))
    # D1 g h' - D2 g' h as a Laurent polynomial in z
    out = {}
    for j1, c1 in g.items():
        for j2, c2 in h.items():
            co = D1 * c1 * c2 * j2 - D2 * c1 * j1 * c2
            if co: out[j1 + j2 - 1] = out.get(j1 + j2 - 1, 0) + co
    out = {j: c for j, c in out.items() if c}
    rhs = from_z(D1 + D2 - (m - 1), out, m)
    ok &= (lhs == rhs)
check("(6.2): {t^-D g(z), t^-D' g~(z)} = t^(m-1-D-D') (D g g~' - D' g' g~)(z)  (30 random cases, m = 2..4)", ok)
ok = True
for mode in ('star', 'poisson'):
    for _ in range(20):
        Pn = {(i, j): Fr(random.randint(-3, 3)) for i in range(0, 8) for j in range(-1, 7) if i >= j and random.random() < 0.3}
        Qn = {(i, j): Fr(random.randint(-3, 3)) for i in range(0, 8) for j in range(-1, 7) if i >= j and random.random() < 0.3}
        Pn = {k: v for k, v in Pn.items() if v}; Qn = {k: v for k, v in Qn.items() if v}
        b = scomm(Qn, Pn) if mode == 'star' else spoisson(Qn, Pn)
        ok &= all(i != j for (i, j) in b) and all(i >= j for (i, j) in b)
check("n = 2 grading: for P, Q supported on i >= j the bracket has no monomial with i = j, star and Poisson (40 random pairs)", ok)

print("Part D: equation (E) with phi = z(z-1), strata n/2 < m <= n, 2 <= n <= %d" % NMAX)
z = fmpq_poly([0, 1]); phi = z * (z - 1); dphi = phi.derivative()
def E_solvable(kappa, delta):
    """is there a polynomial M with kappa phi' M - delta phi M' = 1 ?"""
    Dm = 2 * abs(kappa) // delta + 6
    cols = [kappa * dphi * z ** d - delta * phi * (z ** d).derivative() for d in range(Dm + 1)]
    nrow = Dm + 3
    A = fmpq_mat(nrow, Dm + 2)
    for j, c in enumerate(cols):
        for i in range(c.degree() + 1): A[i, j] = c[i]
    A[0, Dm + 1] = 1
    R, rank = A.rref()
    for i in range(rank):
        j = 0
        while R[i, j] == 0: j += 1
        if j == Dm + 1: return False
    return True
solv = []; ok01 = True; okpat = True; nstrata = 0
for n in range(2, NMAX + 1):
    for m in range(n // 2 + 1, n + 1):
        delta = 2 * m - n; kappa = n - m - 1; nstrata += 1
        sv = E_solvable(kappa, delta)
        if kappa in (0, -1): ok01 &= (not sv)
        expect = kappa >= 1 and (2 * kappa) % delta == 0 and ((2 * kappa) // delta) % 2 == 1
        okpat &= (sv == expect)
        if sv: solv.append((n, m))
check("kappa in {0, -1} (n1 = 1, 0): (E) has no solution with nonzero right side (%d strata scanned in total)" % nstrata, ok01)
check("observation: (E) is solvable exactly when 2 kappa/delta is an odd positive integer", okpat, "solvable strata (n,m): %s" % solv[:14])
check("the control stratum (6,4) of the paper is solvable", (6, 4) in solv)

print("PASS indep_local" if not FAILS else "FAIL indep_local: " + '; '.join(FAILS))
sys.exit(0 if not FAILS else 1)
