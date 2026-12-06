"""Independent decision of the truncated windows of Section 9 (part W) of the paper
"No unit-commutator pair of corrected orders (4,6) ...".  Hardening pass, 6 Dec 2026.
Field: Q; the unknowns live in Q[e0^+-1, a^+-1][window coefficients, c].  Exact arithmetic (fractions).
No Groebner basis and no external solver: the windows are decided by the elimination of winbuild.py
(linear steps with unit pivots, x^k = 0 => x = 0, (x + B)^k = 0 => x = -B, differences of two equations,
and, for the star bracket at the natural slope, branching on the factors of a product; SymPy is used only to
propose factorisations, which are re-expanded and compared exactly before use).

What a window is: the leading shape is (h^2, h^3) at a root of multiplicity n, first edge f = e0 t^n xi^2 + a t^(n-m) xi,
P = f^2 + lower, Q = f^3 + lower; all bracket monomials of weight >= 0 at the slope s0 must vanish except the constant c.
This is a RELAXATION of [Q,P] = c (finitely many of the infinitely many conditions).  "c = 0" means: the relaxation
already forces c = 0.  "consistent" means: the relaxation has solutions with c != 0, e0 a != 0 (an explicit rational point
is produced and substituted into every equation); it says nothing against Theorem C.

Parts
 1  The builder reproduces the sizes of the paper's windows at s0 = 11/10 and, at random rational points, the same
    equation values as the paper's winlib.py (imported read-only; needs SymPy).
 2  Planted commuting pairs (N^2, N^3) satisfy every equation of every window used, with c = 0 (the systems are not
    inconsistent for a trivial reason).
 3  Slope 11/10 (the paper's slope): (3,2) and (4,3) force c = 0 (agrees with the paper's Groebner result);
    (2,2), (3,3), (4,4) (n1 = 0; reported as undecided in the paper) are CONSISTENT with c = 1.
 4  More slopes below m for n1 = 0: (3,3) at s0 = 2 and (4,4) at s0 = 3 are still consistent.
 5  The natural slope s0 = m (the slope of Step 2 of the proof): c = 0 is forced at (3,2), (4,3) (both brackets),
    (2,2) (both brackets) and (3,3) (Poisson; about 150 s; skipped with the flag quick).
    Not decided here: (3,3) star and (4,4) at s0 = m (see DEFERRED_HEAVY.md).
Usage: python -X utf8 indep_windows.py [quick]      Last line: PASS indep_windows / FAIL indep_windows (exit code 1)."""
import sys, os, time, random
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
import winbuild as wb
from symlib import sstar, scomm, spoisson

QUICK = len(sys.argv) > 1 and sys.argv[1] == 'quick'
print("parameters: quick =", QUICK, "; shape (p,q) = (2,3); field Q")
FAILS = []
def check(name, cond, extra=''):
    print(('  ok   ' if cond else '  FAIL ') + name + (' ' + extra if extra else ''), flush=True)
    if not cond: FAILS.append(name)
MODES = (('poisson', 'cl'), ('star', 'qu'))
S11 = Fr(11, 10)

print("Part 1: builder against the paper's windows at s0 = 11/10")
PAPER_SIZES = {(2, 2): (26, 28, 25), (3, 2): (5, 4, 6), (3, 3): (23, 23, 19), (4, 3): (7, 9, 8), (4, 4): (21, 21, 17)}
ok = True
for (n, m), exp in PAPER_SIZES.items():
    for mode, _ in MODES:
        W = wb.Window(2, 3, n, m, S11, mode)
        ok &= ((len(W.SP), len(W.SQ), len(W.eqs)) == exp)
check("window sizes (unknowns of P, unknowns of Q, equations) equal those in the paper's log for all five strata, both brackets", ok)
paper_checks = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'orders-4-6', 'checks'))
try:
    sys.path.insert(0, paper_checks)
    import winlib as PW
    from sympy import QQ
    rnd = random.Random(2026)
    ok = True; cnt = 0
    for (n, m) in PAPER_SIZES:
        for mode, pmode in MODES:
            W = wb.Window(2, 3, n, m, S11, mode)
            B = PW.build(2, 3, n, m, S11, pmode)
            vals = {nm: Fr(rnd.randint(1, 9), rnd.randint(1, 7)) for nm in W.names}
            mine = sorted(W.evaluate(v, [vals[nm] for nm in W.names]) for _, v in W.eqs)
            def pname(nm):
                if nm in ('e0', 'a', 'c'): return nm
                pre, i, j = nm.split('_')
                return '%s_%s_%s%d' % (pre, i, 'm' if int(j) < 0 else 'j', abs(int(j)))
            pvals = {pname(nm): v for nm, v in vals.items()}
            pt = [(g_, QQ(pvals[nm_].numerator, pvals[nm_].denominator) if nm_ in pvals else QQ(0)) for g_, nm_ in zip(B['R'].gens, B['names'])]
            theirs = sorted(Fr(int(QQ.numer(e.evaluate(pt))), int(QQ.denom(e.evaluate(pt)))) for e in B['eqs'])
            ok &= (mine == theirs); cnt += 1
    check("equation values at a random rational point agree with the paper's winlib.py (%d windows)" % cnt, ok)
except ImportError as ex:
    check("paper's winlib.py importable for the cross-check", False, str(ex))

print("Part 2: planted commuting pairs")
def planted(W, rnd):
    n, m, d = W.n, W.m, W.delta; n1 = n - m
    e0 = Fr(rnd.choice([1, 2, -1, 3])); a = Fr(rnd.choice([1, -2, 3, 5]))
    N = {(n, 2): e0, (n1, 1): a}
    for _ in range(6):
        j = rnd.randint(0, 2)
        lo = {0: 0, 1: n1 + 1, 2: n + 1}[j]
        i = rnd.randint(lo, lo + 3)
        if m * j - i <= d - 1: N[(i, j)] = N.get((i, j), 0) + Fr(rnd.randint(-3, 3))
    N = {k: v for k, v in N.items() if v}
    if W.mode == 'star':
        P = sstar(N, N); Q = sstar(P, N); br = scomm(Q, P)
    else:
        from symlib import sadd
        def cm(F, G):
            H = {}
            for (i, j), x in F.items():
                for (k, l), y in G.items(): H[(i + k, j + l)] = H.get((i + k, j + l), 0) + x * y
            return {k_: v for k_, v in H.items() if v}
        P = cm(N, N); Q = cm(P, N); br = spoisson(Q, P)
    vals = []
    for nm in W.names:
        if nm == 'e0': vals.append(e0)
        elif nm == 'a': vals.append(a)
        elif nm == 'c': vals.append(Fr(0))
        else:
            pre, i, j = nm.split('_'); src = P if pre == 'p' else Q
            vals.append(src.get((int(i), int(j)), Fr(0)))
    shape_ok = True
    for src, e in ((P, 2), (Q, 3)):
        fp = {(n * (e - r) + n1 * r, 2 * e - r) for r in range(e + 1)}
        for (i, j), v in src.items():
            if (i, j) in fp: continue
            shape_ok &= (i >= 0 and j <= 2 * e and m * j - i <= e * d - 1 and not (j == 2 * e and i <= e * n))
    return shape_ok and br == {}, all(W.evaluate(v, vals) == 0 for _, v in W.eqs)
WINDOWS_USED = [((3, 2), S11), ((4, 3), S11), ((2, 2), S11), ((3, 3), S11), ((4, 4), S11), ((3, 3), Fr(2)), ((4, 4), Fr(3)),
                ((3, 2), Fr(2)), ((4, 3), Fr(3)), ((2, 2), Fr(2)), ((3, 3), Fr(3))]
rnd = random.Random(77)
ok = True; cache = {}
for (n, m), s in WINDOWS_USED:
    for mode, _ in MODES:
        W = wb.Window(2, 3, n, m, s, mode); cache[(n, m, s, mode)] = W
        a_, b_ = planted(W, rnd); ok &= (a_ and b_)
check("planted (N^2, N^3): hypotheses hold, bracket 0, every window equation vanishes with c = 0 (%d windows)" % (2 * len(WINDOWS_USED)), ok)

def run(n, m, s, mode, expect, tl=200.0):
    W = cache[(n, m, s, mode)]
    t0 = time.time()
    v, log = wb.decide(W, time_limit=tl)
    extra = '%d+%d unknowns, %d equations, %.1f s' % (len(W.SP), len(W.SQ), len(W.eqs), time.time() - t0)
    good = (v == expect)
    if v == 'consistent':
        v2, steps, rem = wb.eliminate(W, time_limit=tl)
        vals, res = wb.solution_point(W, steps, cval=1)
        good &= (v2 == 'consistent' and all(r == 0 for r in res) and vals[W.idx['c']] == 1 and vals[0] != 0 and vals[1] != 0)
        extra += '; explicit rational point with c = 1 satisfies all equations'
    if any('branching' in l for l in log): extra += '; with branching on a product'
    check("(n,m) = (%d,%d), s0 = %s, %s: %s" % (n, m, s, mode, v), good, '(' + extra + ')')

print("Part 3: the paper's slope s0 = 11/10")
for (n, m) in [(3, 2), (4, 3)]:
    for mode, _ in MODES: run(n, m, S11, mode, 'c = 0')
for (n, m) in [(2, 2), (3, 3), (4, 4)]:
    for mode, _ in MODES: run(n, m, S11, mode, 'consistent')
print("Part 4: larger slopes below m, n1 = 0")
for (n, m), s in [((3, 3), Fr(2)), ((4, 4), Fr(3))]:
    for mode, _ in MODES: run(n, m, s, mode, 'consistent')
print("Part 5: the natural slope s0 = m")
for (n, m) in [(3, 2), (4, 3), (2, 2)]:
    for mode, _ in MODES: run(n, m, Fr(m), mode, 'c = 0', tl=300.0)
if QUICK:
    print("  skipped (quick): (3,3), s0 = 3, poisson")
else:
    run(3, 3, Fr(3), 'poisson', 'c = 0', tl=500.0)

print("PASS indep_windows" if not FAILS else "FAIL indep_windows: " + '; '.join(FAILS))
sys.exit(0 if not FAILS else 1)
