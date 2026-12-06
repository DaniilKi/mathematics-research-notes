"""Exact checks for the paper "No unit-commutator pair of corrected orders (4,6), and of order gcd at most two,
in the two-chart intersection algebra" (own code, written 6 Dec 2026; imports only sympy, fractions and winlib.py in this folder).

Parts
 G   global algebra over Q: Weyl algebra [v,u]=1, generators A,B,C, gauge sigma, embedding Phi into symbols (Lemmas 1-4),
     lowest-weight bracket formula (Lemma 5);
 PE  the primitive equation g h R' - h' R = g h (Lemmas 6, 7) on test shapes, including h = x^a (x-1)^b;
 S   the symbol engine: [xi,t] = 1, associativity, leading part of the star commutator = Poisson bracket (Lemma 8.1);
 N2  n = 2 without a tie slope: the grade i - j = 0 part of the bracket vanishes (star and Poisson);
 W   local obstruction at a root of multiplicity n, leading shape (h^2, h^3), exact windows, star and Poisson bracket:
       - unit ideal over Q (sympy Groebner basis) for the strata with n1 = n - m = 1 at n = 3, 4;
       - controls: a planted commuting pair (N^2, N^3) satisfies every window equation of every stratum n = 2, 3, 4 with c = 0;
 E   the mate equation (E): kappa phi' M - delta phi M' = c'' has no polynomial solution with c'' != 0 for the strata of
     n = 2, 3, 4 (kappa in {-1, 0}), and has one at (n,m) = (6,4) (control); the identities behind (5.2) and (M).
Usage: python -X utf8 check_orders46.py [quick]   (quick skips the slow Groebner computation at (n,m) = (4,3); full run a few minutes)
Last line: PASS check_orders46 (exit code 0) or FAIL (exit code 1)."""
import sys, random, time
from fractions import Fraction as Fr
from math import comb
import sympy as sp
import winlib as W

random.seed(20261206)
QUICK = len(sys.argv) > 1 and sys.argv[1] == 'quick'
FAILS = []
def check(name, cond, extra=''):
    print(('  ok   ' if cond else '  FAIL ') + name + (' ' + extra if extra else ''), flush=True)
    if not cond: FAILS.append(name)

# ---------------------------------------------------------------- Weyl algebra C[u,u^-1][v], [v,u] = 1, normal order u^i v^j
def wmul(F, G):
    H = {}
    for (i, j), a in F.items():
        for (k, l), b in G.items():
            for r in range(0, j + 1):
                co = comb(j, r) * W.ff(k, r)
                if co: H[(i + k - r, j + l - r)] = H.get((i + k - r, j + l - r), 0) + a * b * co
    return {k: v for k, v in H.items() if v != 0}
def wadd(F, G, s=1):
    H = dict(F)
    for k, v in G.items(): H[k] = H.get(k, 0) + s * v
    return {k: v for k, v in H.items() if v != 0}
def wcomm(Q, P): return wadd(wmul(Q, P), wmul(P, Q), -1)
def wpow(F, e):
    R = {(0, 0): Fr(1)}
    for _ in range(e): R = wmul(R, F)
    return R
U, V = {(1, 0): Fr(1)}, {(0, 1): Fr(1)}
Uinv = {(-1, 0): Fr(1)}
A_ = U
B_ = {(2, 1): Fr(-1), (1, 0): Fr(-2)}
C_ = {(2, 2): Fr(1), (1, 1): Fr(2), (0, 1): Fr(-1)}
def sigma(T):
    vs = wadd(V, wmul(Uinv, Uinv))              # v + u^-2
    out = {}
    cache = {}
    for (i, j), c in T.items():
        if j not in cache: cache[j] = wpow(vs, j)
        term = wmul(wpow(U, i) if i >= 0 else wpow(Uinv, -i), cache[j])
        out = wadd(out, {k: c * v for k, v in term.items()})
    return out
def corr_order(T): return max(2 * j - i for (i, j) in T)
def face(T):
    l = corr_order(T)
    return l, {j: c for (i, j), c in T.items() if 2 * j - i == l}
def rand_R(maxlen=3, terms=3):
    gens = [A_, B_, C_]
    T = {}
    for _ in range(terms):
        w = {(0, 0): Fr(1)}
        for _ in range(random.randint(1, maxlen)): w = wmul(w, random.choice(gens))
        c = Fr(random.randint(-3, 3))
        T = wadd(T, {k: c * v for k, v in w.items()})
    return {k: v for k, v in T.items() if k != (0, 0)}
b = sp.Symbol('b')
def polyb(fc): return sum(sp.Rational(c.numerator, c.denominator) * b ** j for j, c in fc.items())

print("Part G: global algebra")
check("[v,u] = 1", wcomm(V, U) == {(0, 0): 1})
t_ = {(0, 1): Fr(-1)}                                       # t = -v, K = u
check("B = t K^2 in normal order", wmul(t_, wmul(U, U)) == B_)
check("C = t^2 K^2 + 2 t K + t in normal order", wadd(wadd(wmul(wmul(t_, t_), wmul(U, U)), {k: 2 * v for k, v in wmul(t_, U).items()}), t_) == C_)
check("[A,B] = A^2", wcomm(A_, B_) == wmul(A_, A_))
check("sigma(A) = A, sigma(B) = B - 1", sigma(A_) == A_ and sigma(B_) == wadd(B_, {(0, 0): Fr(1)}, -1))
check("sigma(C) = u^2 v^2 + (2u+1) v", sigma(C_) == {(2, 2): Fr(1), (1, 1): Fr(2), (0, 1): Fr(1)})
check("sigma preserves [v,u] = 1", wcomm(sigma(V), sigma(U)) == {(0, 0): 1})

PHI_U = {(0, -1): Fr(1)}
PHI_V = {(1, 2): Fr(1), (0, 1): Fr(2)}                      # xi^2 x = x xi^2 + 2 xi
def spow(F, e):
    R = {(0, 0): Fr(1)}
    for _ in range(e): R = W.star(R, F)
    return R
def Phi(T):
    out = {}
    for (i, j), c in T.items():
        term = W.star({(0, -i): Fr(1)}, spow(PHI_V, j))
        out = W.add(out, {k: c * v for k, v in term.items()})
    return out
def tau(F):
    out = {}
    for (i, j), c in F.items():
        for k in range(i + 1): out[(k, j)] = out.get((k, j), 0) + c * comb(i, k)
    return {k: v for k, v in out.items() if v != 0}
check("[Phi v, Phi u] = 1 (Lemma 1)", W.comm(PHI_V, PHI_U) == {(0, 0): 1})
ok = True
for _ in range(25):
    S = {(random.randint(-3, 3), random.randint(0, 3)): Fr(random.randint(1, 4)) for _ in range(3)}
    T = {(random.randint(-3, 3), random.randint(0, 3)): Fr(random.randint(1, 4)) for _ in range(3)}
    ok &= (Phi(wmul(S, T)) == W.star(Phi(S), Phi(T)))
check("Phi multiplicative on 25 random pairs of A_loc", ok)
ok1 = ok2 = ok3 = True
for _ in range(25):
    T = {(random.randint(-4, 5), random.randint(0, 4)): Fr(random.randint(1, 5)) for _ in range(4)}
    l, fc = face(T); ph = Phi(T)
    ok1 &= max(j for (i, j) in ph) == l
    ok2 &= {i: c for (i, j), c in ph.items() if j == l} == dict(fc)
    ok3 &= (Phi(sigma(T)) == tau(ph))
check("Lemma 3: ord Phi(T) = l(T), leading coefficient = face (25 random elements of A_loc)", ok1 and ok2)
check("Lemma 2: Phi o sigma = tau o Phi (25 random elements of A_loc)", ok3)
ok1 = ok2 = ok3 = True; nR = 0
for _ in range(40):
    T = rand_R()
    if not T: continue
    nR += 1
    sT = sigma(T)
    ok1 &= all(i >= 0 for (i, j) in sT)
    l, fc = face(T); ls, fs = face(sT)
    Fb = polyb(fc); Fs = polyb(fs)
    ok2 &= (l == ls) and sp.expand(Fs - Fb.subs(b, b + 1)) == 0
    if l >= 1:
        c0 = (l + 1) // 2
        ok3 &= sp.rem(Fb, b ** c0, b) == 0 and sp.rem(Fb, (b - 1) ** c0, b) == 0
check("R subset R_sigma: sigma T in A for %d random elements of <A,B,C>" % nR, ok1)
check("Lemma 4(b): l(sigma T) = l(T) and face(sigma T)(b) = face(T)(b+1)", ok2)
check("(1.2): (b (b-1))^ceil(l/2) divides the face when l >= 1", ok3)
ok = True; cnt = 0
for _ in range(40):
    P, Q = rand_R(), rand_R()
    if not P or not Q: continue
    l, fP = face(P); m, fQ = face(Q)
    br = wcomm(Q, P)
    if not br: continue
    ok &= min(i - 2 * j for (i, j) in br) >= -l - m + 1
    Fp, Gq = polyb(fP), polyb(fQ)
    expr = sp.expand(m * sp.diff(Fp, b) * Gq - l * Fp * sp.diff(Gq, b))
    # the part of weight -l-m+1: monomial u^i v^j with i - 2j = -l-m+1 contributes b^(j+1) ... compare after the shift b^(j) (j = exponent in the bracket
    part = {}
    for (i, j), c in br.items():
        if i - 2 * j == -l - m + 1: part[j] = part.get(j, 0) + c
    ok &= sp.expand(polyb(part) - expr) == 0
    cnt += 1
check("Lemma 5 (*): [Q,P] has weights >= -l-m+1 and the part of that weight is m F'G - l F G' (%d random pairs in R)" % cnt, ok)

print("Part PE: primitive equation  g h R' - h' R = g h")
x = sp.Symbol('x')
def pe_solutions(h, g, maxdeg):
    cs = sp.symbols('c0:%d' % (maxdeg + 1))
    R = sum(cs[i] * x ** i for i in range(maxdeg + 1))
    eq = sp.Poly(sp.expand(g * h * sp.diff(R, x) - sp.diff(h, x) * R - g * h), x).all_coeffs()
    sol = sp.solve(eq, cs, dict=True)
    return [R.subs(s_) for s_ in sol]
ok = True
for (a, bb) in [(1, 3), (3, 3), (3, 5), (5, 7), (1, 1), (2, 2), (1, 2), (2, 3), (4, 1), (2, 4), (4, 4)]:
    h = x ** a * (x - 1) ** bb
    sols = pe_solutions(h, 2, a + bb)
    exp = (a % 2 == 1 and bb % 2 == 1 and max(a, bb) >= 3)
    ok &= (bool(sols) == exp)
    if sols:
        R = sols[0]
        ok &= max(a, bb) >= 3 and sp.degree(R, x) == (a + bb) // 2
        dR = sp.degree(R, x)
        ok &= R.subs(x, 0) == 0 and R.subs(x, 1) == 0 and sp.gcd(sp.Poly(R, x), sp.Poly(sp.diff(R, x), x)).degree() == 0   # R squarefree, vanishes at the roots of h
        ok &= (2 - a) + (2 - bb) + 2 * (dR - 2) == 0                                                                            # residue sum
check("g = 2: h = x^a (x-1)^b (a, b <= 7) has a polynomial R iff a, b both odd and max(a,b) >= 3 (a,b = 1,1 has none); deg R = (a+b)/2, residue sum 0", ok)
h = x * (x - 1) ** 3
check("g = 2: h = x (x-1)^3 with R = 2x - 2x^2", sp.expand(2 * h * sp.diff(2 * x - 2 * x ** 2, x) - sp.diff(h, x) * (2 * x - 2 * x ** 2) - 2 * h) == 0)
h = x * (x - 1) * (x - sp.Rational(1, 2)) ** 4; R = 2 * x * (x - 1) * (2 * x - 1)
check("g = 2: h = x (x-1) (x-1/2)^4 with R = 2x(x-1)(2x-1)  (multiplicities 1,1,4)", sp.expand(2 * h * sp.diff(R, x) - sp.diff(h, x) * R - 2 * h) == 0)
ok = True
for g in (1, 2):
    for (a, bb) in [(2, 2), (2, 3), (3, 3), (1, 1), (1, 2)]:
        h = x ** a * (x - 1) ** bb
        for R in pe_solutions(h, g, a + bb + 2):
            mult = {0: a, 1: bb}
            dR = sp.degree(R, x)
            ok &= R.subs(x, 0) == 0 and R.subs(x, 1) == 0 and sp.gcd(sp.Poly(R, x), sp.Poly(sp.diff(R, x), x)).degree() == 0
            ok &= (g - a) != 0 and (g - bb) != 0 and (g - a) + (g - bb) + g * (dR - 2) == 0 and max(a, bb) >= g + 1
check("g = 1, 2: for every polynomial solution found, s != g at every zero, sum of (g - s) = 0 and a root of multiplicity >= g+1 exists", ok)

print("Part S: symbol engine")
rs = lambda: {(random.randint(0, 3), random.randint(-2, 3)): Fr(random.randint(1, 3)) for _ in range(3)}
F, G, H = rs(), rs(), rs()
check("[xi,t] = 1", W.comm({(0, 1): Fr(1)}, {(1, 0): Fr(1)}) == {(0, 0): 1})
check("associativity of the star product (random symbols, negative xi-powers)", W.star(W.star(F, G), H) == W.star(F, W.star(G, H)))
ok = True
for s_ in [Fr(11, 10), Fr(3, 2), Fr(3)]:
    for _ in range(10):
        F = {(random.randint(0, 6), random.randint(-2, 4)): Fr(random.randint(1, 3)) for _ in range(4)}
        G = {(random.randint(0, 6), random.randint(-2, 4)): Fr(random.randint(1, 3)) for _ in range(4)}
        wF = max(s_ * j - i for (i, j) in F); wG = max(s_ * j - i for (i, j) in G)
        FL = {k: v for k, v in F.items() if s_ * k[1] - k[0] == wF}; GL = {k: v for k, v in G.items() if s_ * k[1] - k[0] == wG}
        br = W.comm(G, F); top = wF + wG - (s_ - 1)
        ok &= all(s_ * j - i <= top for (i, j) in br)
        ok &= {k: v for k, v in br.items() if s_ * k[1] - k[0] == top} == W.poisson(GL, FL)
check("Lemma 8.1(c): the part of [G,F] of weight w(F)+w(G)-(s-1) is {G_L, F_L} (30 random cases, s = 11/10, 3/2, 3)", ok)

print("Part N2: n = 2, no tie slope (all monomials i >= j): grade i - j = 0 part of the bracket vanishes")
ok = True
for mode in ('star', 'poisson'):
    for _ in range(20):
        P = {(i, j): Fr(random.randint(-3, 3)) for i in range(0, 9) for j in range(-1, 7) if i >= j and random.random() < 0.25}
        Q = {(i, j): Fr(random.randint(-3, 3)) for i in range(0, 9) for j in range(-1, 7) if i >= j and random.random() < 0.25}
        P = {k: v for k, v in P.items() if v}; Q = {k: v for k, v in Q.items() if v}
        br = W.comm(Q, P) if mode == 'star' else W.poisson(Q, P)
        ok &= all(i - j != 0 for (i, j) in br)
check("grade-0 part of [Q,P] and of {Q,P} is zero for 40 random P, Q supported on i >= j", ok)

print("Part W: windows at a root of multiplicity n = 2, 3, 4, leading shape (h^2, h^3), orders (4,6); star and Poisson")
def planted(p, q, n, m, mode):
    d = 2 * m - n
    e0 = Fr(random.choice([1, 2, -1, 3])); a = Fr(random.choice([1, -2, 3, 5]))
    N = {(n, 2): e0, (n - m, 1): a}
    for _ in range(10):
        j = random.randint(-2, 1); i = random.randint(0, 2 * n)
        if m * j - i <= d - 1 and (j < 2 or i > n):
            N[(i, j)] = N.get((i, j), 0) + Fr(random.randint(-3, 3))
    N = {k: v for k, v in N.items() if v != 0}
    if mode == 'qu':
        P = {(0, 0): Fr(1)}; Q = {(0, 0): Fr(1)}
        for _ in range(p): P = W.star(P, N)
        for _ in range(q): Q = W.star(Q, N)
    else:
        P = W.cpow(N, p); Q = W.cpow(N, q)
    return e0, a, N, P, Q
def hypotheses_hold(P, p, n, m):
    d = 2 * m - n
    for (i, j), v in P.items():
        if i < 0 or j > 2 * p or (j == 2 * p and i < p * n): return False
        if m * j - i > p * d: return False
    return True
STRATA = [(2, 2), (3, 2), (3, 3), (4, 3), (4, 4)]            # (n, m) with n/2 < m <= n; n1 = n - m
s0 = Fr(11, 10)
for (n, m) in STRATA:
    for mode, tag in (('cl', 'Poisson'), ('qu', 'star')):
        B = W.build(2, 3, n, m, s0, mode)
        e0, a, N, P, Q = planted(2, 3, n, m, mode)
        hp = hypotheses_hold(P, 2, n, m) and hypotheses_hold(Q, 3, n, m)
        brk = W.comm(Q, P) if mode == 'qu' else W.poisson(Q, P)
        vals = {'e0': e0, 'a': a, 'c': Fr(0), 'zz': Fr(0), 'yy': 1 / (e0 * a)}
        for xx in B['WP']: vals[B['nm']('p', xx)] = P.get(xx, Fr(0))
        for xx in B['WQ']: vals[B['nm']('q', xx)] = Q.get(xx, Fr(0))
        pt = [(g_, sp.QQ(vals[nm_].numerator, vals[nm_].denominator)) for g_, nm_ in zip(B['R'].gens, B['names'])]
        bad = sum(1 for e in B['eqs'] if e.evaluate(pt) != 0)
        check("control (n,m)=(%d,%d), n1=%d, %s: planted commuting (N^2,N^3), hypotheses hold, bracket 0; window %d+%d unknowns, %d equations, violated %d"
              % (n, m, n - m, tag, len(B['WP']), len(B['WQ']), len(B['eqs']), bad), hp and brk == {} and bad == 0)
from sympy.polys.groebnertools import groebner as sgb
for (n, m) in [(3, 2), (4, 3)]:
    for mode, tag in (('cl', 'Poisson'), ('qu', 'star')):
        if QUICK and (n, m) == (4, 3):
            print("  skipped (quick): stratum", (n, m), tag); continue
        B = W.build(2, 3, n, m, s0, mode)
        t0 = time.time()
        Gb = sgb(B['eqs'] + B['extra'], B['R'])
        unit = len(Gb) == 1 and Gb[0].is_ground
        check("n = %d, stratum (n,m) = (%d,%d), n1 = 1, %s bracket, slope s0 = %s: unit ideal over Q (%d unknowns, %d equations + c*zz = 1, e0*a*yy = 1; %.0f s)"
              % (n, n, m, tag, s0, len(B['names']) - 5, len(B['eqs']), time.time() - t0), unit)

print("Part E: the mate equation (E)  kappa phi' M - delta phi M' = c''  (M polynomial), phi = z (e0 z + a), kappa = n1 - 1, delta = 2m - n")
z, e0s, as_, cc = sp.symbols('z e0 a cc')
def E_solutions(n, m, maxdeg=12):
    delta = 2 * m - n; kappa = n - m - 1
    phi = z * (e0s * z + as_)
    cs = sp.symbols('m0:%d' % (maxdeg + 1))
    M = sum(cs[i] * z ** i for i in range(maxdeg + 1))
    lhs = sp.expand(kappa * sp.diff(phi, z) * M - delta * phi * sp.diff(M, z) - cc)
    eqs = sp.Poly(lhs, z).all_coeffs()
    return sp.solve(eqs, list(cs) + [cc], dict=True)
for (n, m) in STRATA:
    sol = E_solutions(n, m)
    forced_zero = all(sp.simplify(s_.get(cc, cc)) == 0 for s_ in sol)
    check("(E) at (n,m) = (%d,%d), kappa = %d, delta = %d: every polynomial solution (deg M <= 12) has c'' = 0" % (n, m, n - m - 1, 2 * m - n), forced_zero)
sol = E_solutions(6, 4)
check("control: (E) at (n,m) = (6,4) (kappa = 1, delta = 2) has a solution with c'' != 0", any(sp.simplify(s_.get(cc, cc)) != 0 for s_ in sol))
D, Dp, mm_, dl = sp.symbols('D Dp m delta')
gz = sp.Function('g')(z); gt = sp.Function('gt')(z)
t = sp.Symbol('t', positive=True)
Xe = t ** (-D) * gz; Ye = t ** (-Dp) * gt
d_xi = lambda E: sp.diff(E, z) * t ** mm_
d_t = lambda E: sp.diff(E, t) + sp.diff(E, z) * mm_ * z / t
br = sp.simplify((d_xi(Xe) * d_t(Ye) - d_t(Xe) * d_xi(Ye)) / (t ** (mm_ - 1 - D - Dp)) - (D * gz * sp.diff(gt, z) - Dp * sp.diff(gz, z) * gt))
check("(5.2): {t^-D g(z), t^-D' g~(z)} = t^(m-1-D-D') (D g g~' - D' g' g~)", br == 0)
check("d_xi and d_t commute on t^-d g(z)", sp.simplify(d_xi(d_t(Xe)) - d_t(d_xi(Xe))) == 0)
phi = z * (e0s * z + as_); ok = True
for p in range(1, 7):
    N_ = gz * phi ** p
    lhs = (mm_ - 1) * sp.diff(phi, z) * N_ - dl * phi * sp.diff(N_, z)
    rhs = phi ** p * ((mm_ - 1 - p * dl) * gz * sp.diff(phi, z) - dl * sp.diff(gz, z) * phi)
    ok &= sp.simplify(sp.expand(lhs - rhs)) == 0
check("(M): (m-1) phi' N - delta phi N' = phi^p (D* g phi' - delta g' phi), N = g phi^p, D* = m-1-p delta (p = 1..6)", ok)

print("PASS check_orders46" if not FAILS else "FAIL check_orders46: " + '; '.join(FAILS))
sys.exit(0 if not FAILS else 1)
