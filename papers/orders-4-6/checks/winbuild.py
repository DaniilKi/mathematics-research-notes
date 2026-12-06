"""Own builder and own eliminator for the truncated windows of the local problem (Section 9, part W of the paper).
Hardening pass, 6 Dec 2026.  Shares no code with the paper's winlib.py.  Exact arithmetic over Q (fractions).

Setting (Theorem C, k = 2):  P = f^p + (lower), Q = f^q + (lower) in formal symbols sum c_ij t^i xi^j ([xi,t] = 1),
f = e0 t^n xi^2 + a t^(n-m) xi  (first edge at the integer slope m, n/2 < m <= n), and
  "lower" for P = unknown coefficients at monomials (i,j), i >= 0, j <= 2p, (j = 2p only with i > pn), m j - i <= p(2m-n) - 1.
Relaxation at a slope s0 in (1, m] (s0 = m is the slope at which the proof of Step 2 works): every monomial (I,J) of the bracket with s0 J - I >= 0 must have coefficient 0,
except (0,0), whose coefficient is c.  Only finitely many unknowns can contribute to these (the "window").

Polynomials in the unknowns are dicts {exponent tuple: Fraction}; exponents of e0 and a may be negative
(e0 and a are units: e0 != 0 because ord h = n exactly, a != 0 by Step 1 of the proof)."""
from fractions import Fraction as Fr
from math import comb, floor

def ff(k, r):
    o = 1
    for q in range(r): o *= (k - q)
    return o
def fact(r):
    o = 1
    for q in range(2, r + 1): o *= q
    return o

# ------------------------------------------------------------------ sparse polynomials
def padd(A, B, c=1):
    H = dict(A)
    for e, v in B.items():
        w = H.get(e, 0) + c * v
        if w: H[e] = w
        else: H.pop(e, None)
    return H
def pmul(A, B):
    H = {}
    for e1, v1 in A.items():
        for e2, v2 in B.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            w = H.get(e, 0) + v1 * v2
            if w: H[e] = w
            else: H.pop(e, None)
    return H
def pscale(A, c): return {e: v * c for e, v in A.items()} if c else {}
def ppow(A, k, one):
    R = dict(one)
    for _ in range(k): R = pmul(R, A)
    return R

class Window:
    def __init__(self, p, q, n, m, s0, mode):
        """mode 'star' or 'poisson'"""
        s0 = Fr(s0); d = 2 * m - n; n1 = n - m
        assert Fr(n, 2) < m <= n and 1 < s0 <= m
        self.p, self.q, self.n, self.m, self.s0, self.mode, self.delta = p, q, n, m, s0, mode, d
        w = lambda M: s0 * M[1] - M[0]
        def fpow(e):   # monomials of the commutative power f^e with their coefficients as (binomial, power of e0, power of a)
            return {(n * (e - r) + n1 * r, 2 * e - r): (comb(e, r), e - r, r) for r in range(e + 1)}
        def umax(e):
            best = max(w(M) for M in fpow(e))
            for j in range(0, 2 * e + 1):
                best = max(best, s0 * j - max(0, m * j - e * d + 1))
            return best
        UP, UQ = umax(p), umax(q)
        def allowed(e, lower):
            out = []
            jmin = floor(lower / s0) - 1
            for j in range(min(jmin, 0), 2 * e + 1):
                i = max(0, m * j - e * d + 1)
                while s0 * j - i >= lower:
                    if not (j == 2 * e and i <= e * n): out.append((i, j))
                    i += 1
            return sorted(set(out))
        self.SP = allowed(p, (s0 - 1) - UQ); self.SQ = allowed(q, (s0 - 1) - UP)
        # variables: e0, a, then P-unknowns, then Q-unknowns, then c
        self.names = ['e0', 'a'] + ['p_%d_%d' % M for M in self.SP] + ['q_%d_%d' % M for M in self.SQ] + ['c']
        self.nv = len(self.names)
        self.idx = {nm: k for k, nm in enumerate(self.names)}
        def var(nm, e=1):
            t = [0] * self.nv; t[self.idx[nm]] = e; return {tuple(t): Fr(1)}
        self.var = var
        self.one = {tuple([0] * self.nv): Fr(1)}
        def coef(tr):
            b, x, y = tr
            t = [0] * self.nv; t[0] = x; t[1] = y; return {tuple(t): Fr(b)}
        P = {M: coef(tr) for M, tr in fpow(p).items()}
        Q = {M: coef(tr) for M, tr in fpow(q).items()}
        for M in self.SP: P[M] = var('p_%d_%d' % M)
        for M in self.SQ: Q[M] = var('q_%d_%d' % M)
        self.P, self.Q = P, Q
        H = {}
        for (i, j), x in Q.items():
            for (k, l), y in P.items():
                xy = None
                rmax = 1 if mode == 'poisson' else max(i, k)
                for r in range(1, rmax + 1):
                    co = Fr(ff(j, r) * ff(k, r) - ff(l, r) * ff(i, r), fact(r))
                    if co == 0: continue
                    I, J = i + k - r, j + l - r
                    if s0 * J - I < 0: continue
                    if xy is None: xy = pmul(x, y)
                    H[(I, J)] = padd(H.get((I, J), {}), xy, co)
        H[(0, 0)] = padd(H.get((0, 0), {}), var('c'), -1)
        self.eqs = [(M, v) for M, v in sorted(H.items(), key=lambda kv: (-(s0 * kv[0][1] - kv[0][0]), kv[0])) if v]

    def evaluate(self, poly, vals):
        """vals: list of Fractions in the order of self.names"""
        tot = Fr(0)
        for e, v in poly.items():
            t = v
            for k, ex in enumerate(e):
                if ex: t *= vals[k] ** ex
            tot += t
        return tot

# ------------------------------------------------------------------ linear elimination
def eliminate(W, verbose=False, max_terms=4000, time_limit=120.0, eqs0=None):
    """Decide a window by exact elimination over Q[e0^+-1, a^+-1].  Rules, applied until none applies:
      L  an equation (unit) * x + rest = 0, x an unknown not occurring in rest, unit = (rational) * e0^alpha * a^beta:
         substitute x = -rest/unit everywhere;
      Z  an equation (unit) * x^k = 0 with x an unknown: substitute x = 0 (valid for solutions in a field);
      S  an equation equal to (unit) * (x + B)^k, k >= 2, B free of x (tested by exact expansion): substitute x = -B
         (valid for solutions in a field);
      P  (only when nothing else applies) two equations with the same leading unknown-monomial: replace E_i by
         E_i - (unit) * E_j if that is shorter (an ideal operation);
      C  an equation (unit) * c^k = 0: verdict 'c = 0' (no solution with c != 0).
    If every equation has been used and nothing remains: verdict 'consistent' (the solved unknowns are functions of the
    free ones; c, e0, a are free, so solutions with c != 0 exist).  Otherwise 'stalled' or 'aborted' (size or time cap).
    Returns (verdict, steps, remaining equations); steps = list of (rule, name, expression dict)."""
    import time
    t_start = time.time()
    nv = W.nv; ci = W.idx['c']
    eqs = [dict(v) for _, v in W.eqs] if eqs0 is None else [dict(E) for E in eqs0]
    steps = []
    def single_var_power(E):
        if len(E) != 1: return None
        (e, v), = E.items()
        nz = [k for k in range(2, nv) if e[k]]
        return nz[0] if len(nz) == 1 else None
    while True:
        eqs = [E for E in eqs if E]
        if not eqs: return 'consistent', steps, eqs
        sv = [single_var_power(E) for E in eqs]
        if ci in sv: return 'c = 0', steps, eqs
        if time.time() - t_start > time_limit or max(len(E) for E in eqs) > max_terms:
            return 'aborted', steps, eqs
        zs = [k for k in sv if k is not None]
        if zs:
            k = zs[0]
            steps.append(('Z', W.names[k], {}))
            if verbose: print("   zero ", W.names[k])
            eqs = [{t: v for t, v in F.items() if not t[k]} for F in eqs]
            continue
        best = None
        for ei, E in enumerate(eqs):
            degs = {}
            for e in E:
                for k in range(2, nv):
                    if k != ci and e[k]: degs.setdefault(k, []).append(e)
            for k, terms in degs.items():
                if len(terms) != 1: continue
                e = terms[0]
                if e[k] != 1: continue
                if any(e[r] for r in range(2, nv) if r != k): continue        # coefficient must be a unit (e0, a only)
                occ = sum(1 for F in eqs if any(t[k] for t in F))
                cost = (len(E) - 1) * (occ - 1)
                if best is None or cost < best[0]: best = (cost, ei, k, e)
        if best is None:
            # rule S: an equation equal to (unit) * (x + B)^k with B free of x: substitute x = -B
            found = None
            for ei, E in enumerate(eqs):
                for k in range(2, nv):
                    if k == ci: continue
                    dx = max(t[k] for t in E)
                    if dx < 2: continue
                    tops = [t for t in E if t[k] == dx]
                    if len(tops) != 1 or any(tops[0][r] for r in range(2, nv) if r != k): continue
                    u = E[tops[0]]
                    t0 = list(tops[0]); t0[k] = 0
                    unit = {tuple(t0): u}
                    uinv = {tuple(-x for x in t0): Fr(1) / u}
                    nxt = {}
                    for t, v in E.items():
                        if t[k] == dx - 1:
                            t0 = list(t); t0[k] = 0; nxt[tuple(t0)] = v
                    Bp = pscale(pmul(nxt, uinv), Fr(1, dx))                    # B = (coefficient of x^(dx-1)) / (dx * u)
                    L = padd(W.var(W.names[k]), Bp)
                    full = pmul(unit, ppow(L, dx, W.one))
                    if full == E:
                        found = (ei, k, pscale(Bp, -1), dx); break
                if found: break
            if found is None:
                # rule P: two equations with the same leading unknown-monomial: replace E_i by E_i - (unit) * E_j when shorter
                key = lambda t: tuple(x for r, x in enumerate(t) if r >= 2 and r != ci)
                done = False
                order = sorted(range(len(eqs)), key=lambda r: len(eqs[r]))
                for a_ in order:
                    for b_ in order:
                        if a_ == b_ or done: continue
                        Ea, Eb = eqs[a_], eqs[b_]
                        ta = max((t for t in Ea), key=lambda t: (key(t), t)); tb = max((t for t in Eb), key=lambda t: (key(t), t))
                        if key(ta) != key(tb) or not any(key(ta)): continue
                        ratio = {tuple(x - y for x, y in zip(ta, tb)): Ea[ta] / Eb[tb]}
                        if any(next(iter(ratio))[r] for r in range(2, nv)): continue          # the multiplier must be a unit
                        Dd = padd(Ea, pmul(Eb, ratio), -1)
                        if len(Dd) < len(Ea):
                            eqs[a_] = Dd; steps.append(('P', 'eq', {})); done = True
                            if verbose: print("   pair reduction: %d -> %d terms" % (len(Ea), len(Dd)))
                    if done: break
                if done: continue
                return 'stalled', steps, eqs
            ei, k, expr, dx = found
            eqs.pop(ei)
            steps.append(('S', W.names[k], expr))
            if verbose: print("   power", dx, "solve", W.names[k], "(%d terms)" % len(expr))
            new = []
            for F in eqs:
                if not any(t[k] for t in F): new.append(F); continue
                G = {}
                cache = {0: W.one}
                for t, v in F.items():
                    ex = t[k]
                    if ex not in cache: cache[ex] = ppow(expr, ex, W.one)
                    t0 = list(t); t0[k] = 0
                    G = padd(G, pmul({tuple(t0): v}, cache[ex]))
                new.append(G)
            eqs = new
            continue
        _, ei, k, e = best
        E = eqs.pop(ei)
        piv = E[e]
        inv = list(-x for x in e); inv[k] = 0
        inv = {tuple(inv): Fr(1) / piv}
        rest = {t: v for t, v in E.items() if t != e}
        expr = pscale(pmul(rest, inv), -1)                 # x = expr
        steps.append(('L', W.names[k], expr))
        if verbose: print("   solve", W.names[k], "(%d terms)" % len(expr))
        new = []
        for F in eqs:
            if not any(t[k] for t in F): new.append(F); continue
            G = {}
            cache = {0: W.one}
            for t, v in F.items():
                ex = t[k]
                if ex not in cache: cache[ex] = ppow(expr, ex, W.one)
                t0 = list(t); t0[k] = 0
                G = padd(G, pmul({tuple(t0): v}, cache[ex]))
            new.append(G)
        eqs = new

def solution_point(W, steps, seed=4646, cval=None):
    """For a 'consistent' verdict: build an explicit rational point (free unknowns random, solved unknowns from the steps,
    in reverse order) and return (vals, list of residues of the ORIGINAL equations).  All residues must be 0."""
    import random
    rnd = random.Random(seed)
    vals = [Fr(rnd.randint(1, 7), rnd.randint(1, 5)) for _ in W.names]
    if cval is not None: vals[W.idx['c']] = Fr(cval)
    for rule, nm, expr in reversed(steps):
        if rule == 'P': continue
        vals[W.idx[nm]] = W.evaluate(expr, vals) if rule in ('L', 'S') else Fr(0)
    return vals, [W.evaluate(v, vals) for _, v in W.eqs]


def factor_equation(W, E):
    """Factor E over Q with SymPy (helper only): returns a list of dict-polynomial factors that involve an unknown or c,
    after checking by exact expansion in this module's own arithmetic that (unit) * product(factors^mult) == E.
    Returns None if E is irreducible up to units."""
    import sympy as sp
    syms = sp.symbols(' '.join('v%d' % k for k in range(W.nv)))
    lo = [min(t[k] for t in E) for k in (0, 1)]
    def tosym(F):
        return sp.Add(*[sp.Rational(c.numerator, c.denominator) * sp.Mul(*[syms[k] ** (e - (lo[k] if k < 2 else 0)) for k, e in enumerate(t) if (e - (lo[k] if k < 2 else 0))]) for t, c in F.items()])
    cst, fl = sp.factor_list(sp.Poly(tosym(E), *syms, domain='QQ'))
    facs = []
    prod = {tuple([lo[0], lo[1]] + [0] * (W.nv - 2)): Fr(int(sp.Rational(cst).p), int(sp.Rational(cst).q))}
    for g, mult in fl:
        G = {}
        for mon, co in g.terms():
            co = sp.Rational(co); G[tuple(int(x) for x in mon)] = Fr(int(co.p), int(co.q))
        for _ in range(mult): prod = pmul(prod, G)
        if any(any(t[k] for k in range(2, W.nv)) for t in G): facs.append(G)
    assert prod == E, "factorisation check failed"
    if len(facs) <= 1 and all(mult == 1 for _, mult in fl): return None
    return facs

def decide(W, eqs0=None, depth=0, max_depth=8, time_limit=120.0, max_terms=30000, log=None, budget=None):
    """eliminate(), and when it stalls, branch on the factors of the shortest reducible remaining equation
    (a product vanishes iff a factor vanishes).  Verdict 'c = 0' iff every branch ends with 'c = 0'.
    log collects one line per branch.  budget = [seconds left] is shared by all branches."""
    import time
    if log is None: log = []
    if budget is None: budget = [time_limit]
    t0 = time.time()
    v, steps, rem = eliminate(W, time_limit=max(1.0, budget[0]), max_terms=max_terms, eqs0=eqs0)
    budget[0] -= time.time() - t0
    rules = ''.join(r for r, _, _ in steps)
    if v != 'stalled' or depth >= max_depth or budget[0] <= 0:
        log.append('  ' * depth + '%s after %d steps (%s), %d remaining' % (v, len(steps), rules[-12:], len(rem)))
        return v, log
    for ei in sorted(range(len(rem)), key=lambda r: len(rem[r])):
        if len(rem[ei]) > 400: break
        t0 = time.time(); facs = factor_equation(W, rem[ei]); budget[0] -= time.time() - t0
        if facs is None: continue
        log.append('  ' * depth + 'stalled after %d steps; equation with %d terms = product of %d factors (%s terms): branching'
                   % (len(steps), len(rem[ei]), len(facs), ', '.join(str(len(G)) for G in facs)))
        verdicts = []
        for G in facs:
            sub = [E for r, E in enumerate(rem) if r != ei] + [G]
            vv, _ = decide(W, sub, depth + 1, max_depth, time_limit, max_terms, log, budget)
            verdicts.append(vv)
        if all(x == 'c = 0' for x in verdicts): return 'c = 0', log
        if 'consistent' in verdicts: return 'consistent in a branch', log
        return 'undecided', log
    log.append('  ' * depth + 'stalled after %d steps, no reducible short equation, %d remaining' % (len(steps), len(rem)))
    return 'stalled', log
