"""Independent exact checks for the paper "Boundary values of a non-invertible plane Keller map".

Written from scratch for the paper (third agent); it imports nothing from the Codex package or from the
second agent's folder.  Exact arithmetic only (sympy rationals / symbols, python-flint integer matrices,
exact permutations and free-group words).  Prints its parameters, one line per check, and a final PASS or
FAIL; exit code 1 on failure.

Part A  (Theorem 5 / Proposition 9: the trigonal family u = t^3, v = t A(u) + t^2 B(u))
  A1 implicit cubic and its discriminant, symbolic A, B
  A2 the normalised frame w = v/lambda:  w^3 - 3w = c + 1/c,  c^2 = A^3/(u B^3)
  A3 the real picture of w^3 - 3w = s on -2 < s < 2 and at s = 2, -2
  A4 degree five: J = b^3 u^2 - (a + c u)^3, the tangent locus 4 b^3 = 27 a c^2, the normal form (1,3,2)
  A5 the tangent curve (t^3, t^2 + 3 t^4 + 2 t^5): node at u = -1/8, real picture on (-1/8, 0), isotopy bound
  A6 the family examples: (t^3, t^7 + t^5), binomials, degree four, and the open (3,8) curve

Part B  (Theorem 2: the filling obstruction, checked on every small cover)
  For the closed braids delta^g on d strands (delta = sigma_1 ... sigma_{d-1}) the group
  G = <x_1..x_d | x_i = delta^g(x_i)> is the link group (Artin).  For every transitive action of G on n
  points (n <= NMAX(d)) build the n-sheeted cover of the presentation complex, attach a 2-cell to every
  lifted meridian that closes up after one turn (the filling), and compute b_1 exactly.  The theorem
  predicts: for n >= 2 the filled complex never has trivial fundamental group.  The check verifies the
  stronger homological statement b_1 >= 1 in every case, and b_1 = 0 for n = 1.
  B0 convention checks: abelianisation Z^gcd(d,g); delta^3 on 2 strands and delta^2 on 3 strands (both the
     trefoil) have the same number of homomorphisms to S_3, S_4; delta^1 gives a cyclic group.
  B1 the main loop.
  B2 control: for a marked group that is not a link group (S_3 with two reflections as meridians, acting on
     3 points) the same routine returns b_1 = 0.  So the routine is able to return 0 for n >= 2.

Part C  (Theorem 4: Euler bookkeeping)
  C1 two singleton lines force chi >= n_1 + n_2 - 1; with chi <= -2 this is impossible.

Run:  python -X utf8 check_boundary_values.py            (30 to 60 seconds)
"""
import sys, itertools, math, time
sys.dont_write_bytecode = True
import sympy as sp
from flint import fmpz_mat

T0 = time.time()
fails = []
nchecks = 0


def check(name, cond, info=""):
    global nchecks
    nchecks += 1
    print(("ok   " if cond else "FAIL ") + name + ((" | " + str(info)) if info != "" else ""))
    if not cond:
        fails.append(name)


print("parameters: sympy", sp.__version__, "| exact arithmetic | Part B covers: d=2 n<=6, d=3 n<=5, d=4 n<=4")

# =====================================================================================================
# Part A
# =====================================================================================================
t, u, v, w, lam = sp.symbols("t u v w lambda")
a0, a1, a2, b0, b1, b2 = sp.symbols("a0 a1 a2 b0 b1 b2")

# ---- A1
A = a0 + a1 * u + a2 * u**2
B = b0 + b1 * u + b2 * u**2
vt = t * A.subs(u, t**3) + t**2 * B.subs(u, t**3)
cubic = v**3 - 3 * u * A * B * v - u * A**3 - u**2 * B**3
check("A1 the curve (t^3, tA+t^2B) satisfies v^3 - 3uABv - uA^3 - u^2B^3 = 0 (symbolic A, B of degree 2)",
      sp.expand(cubic.subs({v: vt, u: t**3})) == 0)
check("A1 disc_v = -27 u^2 (A^3 - u B^3)^2",
      sp.expand(sp.discriminant(cubic, v) + 27 * u**2 * (A**3 - u * B**3)**2) == 0)
# the three roots sum to zero (depressed cubic): used for the real picture
check("A1 the cubic has no v^2 term", sp.Poly(cubic, v).coeff_monomial(v**2) == 0)

# ---- A2  with lambda^2 = uAB, c = uA^3/lambda^3:  cubic(lambda w) = lambda^3 (w^3 - 3w - c - 1/c)
expr = cubic.subs(v, lam * w) - lam**3 * (w**3 - 3 * w) + (u * A**3 + u**2 * B**3)
# reduce modulo lambda^2 = uAB
red = sp.rem(sp.expand(expr), lam**2 - u * A * B, lam)
check("A2 cubic(lambda w) = lambda^3 (w^3 - 3w) - (uA^3 + u^2B^3) modulo lambda^2 = uAB", sp.expand(red) == 0)
# c + 1/c = (uA^3 + u^2 B^3)/lambda^3 :  c = uA^3/lambda^3, 1/c = lambda^3/(uA^3) = u^2B^3/lambda^3 since lambda^6 = u^3A^3B^3
check("A2 1/c = u^2 B^3/lambda^3 (uses lambda^6 = u^3 A^3 B^3)",
      sp.expand((u * A**3) * (u**2 * B**3) - (u * A * B)**3) == 0)
check("A2 c^2 = A^3/(u B^3)", sp.simplify((u * A**3)**2 / (u * A * B)**3 - A**3 / (u * B**3)) == 0)

# ---- A3
z, s = sp.symbols("z s")
check("A3 w = z + 1/z gives w^3 - 3w = z^3 + z^-3",
      sp.simplify((z + 1 / z)**3 - 3 * (z + 1 / z) - z**3 - z**-3) == 0)
check("A3 disc_w(w^3 - 3w - s) = 27 (4 - s^2): three distinct real roots for -2 < s < 2",
      sp.expand(sp.discriminant(w**3 - 3 * w - s, w) - 27 * (4 - s**2)) == 0)
check("A3 s = 2: roots 2, -1, -1 (the two SMALLER roots collide)",
      sp.expand(w**3 - 3 * w - 2 - (w - 2) * (w + 1)**2) == 0)
check("A3 s = -2: roots -2, 1, 1 (the two LARGER roots collide)",
      sp.expand(w**3 - 3 * w + 2 - (w + 2) * (w - 1)**2) == 0)

# ---- A4  degree five, lowest exponent two:  v = a t^2 + b t^4 + c t^5,  A = b u, B = a + c u
a, b, c = sp.symbols("a b c")
J5 = b**3 * u**2 - (a + c * u)**3
check("A4 J = (A^3 - uB^3)/u = b^3 u^2 - (a + c u)^3 for A = bu, B = a + cu",
      sp.expand(((b * u)**3 - u * (a + c * u)**3) - u * J5) == 0)
dJ = sp.factor(sp.discriminant(J5, u))
check("A4 disc_u(J) = const * a^3 b^6 c^? (4b^3 - 27 a c^2): multiple root iff 4b^3 = 27ac^2 (abc != 0)",
      sp.expand(sp.discriminant(J5, u) - (-27) * a**3 * b**6 * (4 * b**3 - 27 * a * c**2) * sp.Integer(1)) == 0
      or sp.rem(sp.discriminant(J5, u), 4 * b**3 - 27 * a * c**2, b) == 0, dJ)
facs = sp.factor_list(sp.discriminant(J5, u))[1]
check("A4 the only factors of disc_u(J) are a, b and 4b^3 - 27ac^2",
      set(f for f, _ in facs) <= {a, b, 4 * b**3 - 27 * a * c**2, -4 * b**3 + 27 * a * c**2}, facs)
# on the tangent locus the double root is u = 2a/c and it is not a triple root
u0 = 2 * a / c
onloc = {b**3: sp.Rational(27, 4) * a * c**2}
Jv = sp.expand(J5.subs(u, u0)).subs(onloc)
Jp = sp.expand(sp.diff(J5, u).subs(u, u0)).subs(onloc)
Jpp = sp.expand(sp.diff(J5, u, 2).subs(u, u0)).subs(onloc)
check("A4 on 4b^3 = 27ac^2: J(2a/c) = J'(2a/c) = 0 and J''(2a/c) = -(9/2) a c^2 != 0",
      sp.simplify(Jv) == 0 and sp.simplify(Jp) == 0 and sp.simplify(Jpp + sp.Rational(9, 2) * a * c**2) == 0)
# normal form: t -> s t with s^3 = 2a/c, divide v by a s^2:  coefficients (1, b s^2/a, c s^3/a) = (1, beta, 2), beta^3 = 27
check("A4 normal form: (b s^2/a)^3 = 4 b^3/(a c^2) = 27 on the tangent locus when s^3 = 2a/c",
      sp.simplify((b**3 * (2 * a / c)**2 / a**3).subs(onloc) - 27) == 0)

# ---- A5 tangent curve
vt5 = t**2 + 3 * t**4 + 2 * t**5
At, Bt = 3 * u, 1 + 2 * u
Jt = sp.expand((At**3 - u * Bt**3) / u)
check("A5 tangent curve: J = 27u^2 - (1+2u)^3 = -(u-1)^2 (8u+1)", sp.expand(Jt + (u - 1)**2 * (8 * u + 1)) == 0)
cub5 = v**3 - 3 * u * At * Bt * v - u * At**3 - u**2 * Bt**3
check("A5 at u = -1/8 the fibre is (v - 3/8)(v + 3/16)^2: a real pair collides, the third point is apart",
      sp.expand(cub5.subs(u, sp.Rational(-1, 8)) - (v - sp.Rational(3, 8)) * (v + sp.Rational(3, 16))**2) == 0)
check("A5 t = -1/2 is the real cube root at u = -1/8 and v(-1/2) = 3/8",
      sp.Rational(-1, 2)**3 == sp.Rational(-1, 8) and vt5.subs(t, sp.Rational(-1, 2)) == sp.Rational(3, 8))
# for -1/8 < u < 0: disc < 0 (one real root, a conjugate pair); the real root is v(t0) = t0^2 (1 + 3 t0^2 + 2 t0^3) > 0
q = sp.Poly(1 + 3 * t**2 + 2 * t**3, t)
nroots = sp.Poly(q, t).count_roots(sp.Rational(-1, 2), 0)
check("A5 1 + 3t^2 + 2t^3 has no real root on [-1/2, 0] and is positive there, so v(t0) > 0",
      nroots == 0 and q.eval(sp.Rational(-1, 4)) > 0, "roots in [-1/2,0]: %d" % nroots)
check("A5 disc_v = -27 u^4 J^2 <= 0 for real u, zero only at u in {0, 1, -1/8}",
      sp.expand(sp.discriminant(cub5, v) + 27 * u**4 * Jt**2) == 0
      and sorted(sp.roots(sp.Poly(u * Jt, u)).keys()) == [sp.Rational(-1, 8), 0, 1])
# isotopy v_s = t^2 (1 + s(3t^2 + 2t^3)):  |v_s(t) - v_s(wt)| >= sqrt3 |t|^2 (1 - 3|t|^2 - 2|t|^3) > 0 for 0 < |t| < 1/2
rho = sp.symbols("rho", positive=True)
gbound = 1 - 3 * rho**2 - 2 * rho**3
check("A5 1 - 3 rho^2 - 2 rho^3 > 0 on [0, 1/2) (equals 0 at rho = 1/2): the three points stay distinct on |u| < 1/8",
      gbound.subs(rho, sp.Rational(1, 2)) == 0 and sp.Poly(gbound, rho).count_roots(0, sp.Rational(1, 2)) == 1
      and gbound.subs(rho, sp.Rational(1, 4)) > 0)
omega = sp.Rational(-1, 2) + sp.sqrt(3) * sp.I / 2
check("A5 |1 - omega| = |1 - omega^2| = sqrt 3 and omega^4 = omega, omega^5 = omega^2",
      sp.simplify(sp.Abs(1 - omega) - sp.sqrt(3)) == 0 and sp.simplify(sp.Abs(1 - omega**2) - sp.sqrt(3)) == 0
      and sp.simplify(omega**4 - omega) == 0 and sp.simplify(omega**5 - omega**2) == 0)


# ---- A6 examples
def trig_data(vpoly):
    """v in Q[t] with no exponent divisible by 3.  Return (A, B, r, q, J, n, S, common nonzero roots)."""
    P = sp.Poly(vpoly, t)
    Ae = sum(cf * u**((e - 1) // 3) for (e,), cf in P.terms() if e % 3 == 1)
    Be = sum(cf * u**((e - 2) // 3) for (e,), cf in P.terms() if e % 3 == 2)
    assert all(e % 3 != 0 for (e,), cf in P.terms())
    exps = [e for (e,), cf in P.terms()]
    r, q_ = min(exps), max(exps)
    num = sp.expand(Ae**3 - u * Be**3)
    Jq, rem = sp.div(sp.Poly(num, u), sp.Poly(u**(r - 1), u))
    assert rem.is_zero
    n = q_ - r
    assert Jq.degree() == n and Jq.eval(0) != 0
    fl = sp.factor_list(Jq.as_expr(), u)[1]
    S = sum(sp.Poly(f, u).degree() for f, m in fl if m == 1)
    g = sp.gcd(sp.Poly(Ae, u), sp.Poly(Be, u)) if Ae != 0 and Be != 0 else None
    common = None if g is None else [r_ for r_ in sp.roots(g) if r_ != 0] + ([1] if sp.Poly(g.as_expr() / u**sp.Poly(g, u).terms()[-1][0][0], u).degree() > 0 else [])
    return Ae, Be, r, q_, Jq.as_expr(), n, S, common


Ae, Be, r, q_, Jq, n, S, common = trig_data(t**7 + t**5)
check("A6 (t^3, t^7 + t^5): J = u^2 - 1 squarefree, n = 2, S = 2, 2S > n", sp.expand(Jq - (u**2 - 1)) == 0 and (n, S) == (2, 2))
ok = True
for k in range(1, 6):
    for l in range(1, 3 * k):
        if l % 3 == 0:
            continue
        Ae, Be, r, q_, Jq, n, S, common = trig_data(t**(3 * k + l) + t**(3 * k - l))
        ok &= (S == n) and (n == 2 * l)
check("A6 binomials t^(3k+l) + t^(3k-l), k <= 5: J squarefree (S = n = 2l)", ok)
Ae, Be, r, q_, Jq, n, S, common = trig_data(sp.Integer(5) * t**2 + 7 * t**4)
check("A6 degree four, v = a t^2 + b t^4: J = b^3 u^2 - a^3 squarefree (sample a=5, b=7)", (n, S) == (2, 2))
Ae, Be, r, q_, Jq, n, S, common = trig_data(sp.Integer(3) * t**4 + 2 * t**5)
check("A6 degree five, r = 4: n = S = 1", (n, S) == (1, 1))
Ae, Be, r, q_, Jq, n, S, common = trig_data(t**2 + 3 * t**4 + 2 * t**5)
check("A6 tangent curve: n = 3, S = 1 (arc count does not apply)", (n, S) == (3, 1))
Ae, Be, r, q_, Jq, n, S, common = trig_data(-t**8 + 2 * t**7 + 2 * t**5 - t**4)
check("A6 open (3,8) curve: A = -u + 2u^2, B = 2u - u^2, J = (u-1)(u+1)^3, n = 4, S = 1, no common nonzero root",
      sp.expand(Ae - (-u + 2 * u**2)) == 0 and sp.expand(Be - (2 * u - u**2)) == 0
      and sp.expand(Jq - (u - 1) * (u + 1)**3) == 0 and (n, S) == (4, 1) and common == [], (n, S, common))
# its fibre at u = -1 : values (-6, 3, 3);  at u = 1: a node
cub8 = v**3 - 3 * u * Ae * Be * v - u * Ae**3 - u**2 * Be**3
check("A6 open (3,8) curve: fibre over u = -1 is (v+6)(v-3)^2, over u = 1 is (v-2)(v+1)^2",
      sp.expand(cub8.subs(u, -1) - (v + 6) * (v - 3)**2) == 0 and sp.expand(cub8.subs(u, 1) - (v - 2) * (v + 1)**2) == 0)

# =====================================================================================================
# Part B
# =====================================================================================================
# free-group words: tuples of nonzero ints, +k = x_k, -k = x_k^{-1} (k = 1..d)


def fred(wd):
    out = []
    for g in wd:
        if out and out[-1] == -g:
            out.pop()
        else:
            out.append(g)
    return tuple(out)


def finv(wd):
    return tuple(-g for g in reversed(wd))


def apply_aut(images, wd):
    """images[k] = image word of x_k; apply the endomorphism to wd."""
    out = []
    for g in wd:
        out.extend(images[g] if g > 0 else finv(images[-g]))
    return fred(out)


def sigma(d, i):
    """Artin: x_i -> x_i x_{i+1} x_i^{-1}, x_{i+1} -> x_i."""
    im = {k: (k,) for k in range(1, d + 1)}
    im[i] = (i, i + 1, -i)
    im[i + 1] = (i,)
    return im


def compose(f, g, d):
    """(f o g)(x) = f(g(x))."""
    return {k: apply_aut(f, g[k]) for k in range(1, d + 1)}


def delta_power(d, g):
    ident = {k: (k,) for k in range(1, d + 1)}
    dl = ident
    for i in range(1, d):
        dl = compose(dl, sigma(d, i), d)
    out = ident
    for _ in range(g):
        out = compose(out, dl, d)
    return out


def relators(d, g):
    beta = delta_power(d, g)
    rels = [fred(finv((k,)) + beta[k]) for k in range(1, d + 1)]
    return [r for r in rels if r]


def pmul(p, q):  # first p then q (right action on points: s.(pq) = (s.p).q)
    return tuple(q[i] for i in p)


def pinv(p):
    out = [0] * len(p)
    for i, j in enumerate(p):
        out[j] = i
    return tuple(out)


def weval(wd, gens, ginv, n):
    cur = tuple(range(n))
    for g in wd:
        cur = pmul(cur, gens[g - 1] if g > 0 else ginv[-g - 1])
    return cur


def transitive(gens, n):
    seen = {0}
    stack = [0]
    while stack:
        s_ = stack.pop()
        for p in gens:
            j = p[s_]
            if j not in seen:
                seen.add(j)
                stack.append(j)
    return len(seen) == n


def class_reps(n):
    """one permutation per cycle type."""
    reps = {}
    for p in itertools.permutations(range(n)):
        seen, ct = set(), []
        for i in range(n):
            if i not in seen:
                L, j = 0, i
                while j not in seen:
                    seen.add(j)
                    j = p[j]
                    L += 1
                ct.append(L)
        key = tuple(sorted(ct))
        if key not in reps:
            reps[key] = p
    return list(reps.values())


def filled_b1(gens, rels, n):
    """b_1 of: n-sheeted cover of the presentation complex, plus one 2-cell on every loop edge (meridian fixing a sheet)."""
    d = len(gens)
    ginv = [pinv(p) for p in gens]
    ne = d * n

    def eidx(k, s_):  # edge of generator k (1-based) starting at sheet s_
        return (k - 1) * n + s_

    rows = []
    for rl in rels:
        for s0 in range(n):
            row = [0] * ne
            cur = s0
            for g in rl:
                if g > 0:
                    row[eidx(g, cur)] += 1
                    cur = gens[g - 1][cur]
                else:
                    cur = ginv[-g - 1][cur]
                    row[eidx(-g, cur)] -= 1
            assert cur == s0
            rows.append(row)
    nfilled = 0
    for k in range(1, d + 1):
        for s_ in range(n):
            if gens[k - 1][s_] == s_:
                row = [0] * ne
                row[eidx(k, s_)] = 1
                rows.append(row)
                nfilled += 1
    rk2 = fmpz_mat(rows).rank() if rows else 0
    # connected graph with n vertices and ne edges: rank of d_1 is n - 1
    return ne - (n - 1) - rk2, nfilled


def all_homs(d, rels, n, transitive_only=True):
    """homomorphisms F_d -> S_n killing rels, with x_1 running over class representatives only.
    Every transitive action is conjugate to one of these, so 'for all covers' statements are complete."""
    perms = list(itertools.permutations(range(n)))
    for p1 in class_reps(n):
        for rest in itertools.product(perms, repeat=d - 1):
            gens = (p1,) + rest
            ginv = [pinv(p) for p in gens]
            ident = tuple(range(n))
            if all(weval(rl, gens, ginv, n) == ident for rl in rels):
                if (not transitive_only) or transitive(gens, n):
                    yield gens


def count_homs_full(d, rels, n):
    perms = list(itertools.permutations(range(n)))
    ident = tuple(range(n))
    cnt = 0
    for gens in itertools.product(perms, repeat=d):
        ginv = [pinv(p) for p in gens]
        if all(weval(rl, gens, ginv, n) == ident for rl in rels):
            cnt += 1
    return cnt


# ---- B0 convention checks
ok = True
for d in (2, 3, 4):
    for g in range(1, 7):
        rels = relators(d, g)
        M = [[sum(1 for x in rl if x == k) - sum(1 for x in rl if x == -k) for k in range(1, d + 1)] for rl in rels]
        rk = fmpz_mat(M).rank() if M else 0
        ok &= (d - rk == math.gcd(d, g))
check("B0 abelianisation of <x | x = delta^g x> has rank gcd(d, g) (d = 2,3,4; g = 1..6)", ok)
tre2, tre3 = relators(2, 3), relators(3, 2)
braidrel = [fred((1, 2, 1, -2, -1, -2))]
c = [(count_homs_full(2, tre2, n), count_homs_full(3, tre3, n), count_homs_full(2, braidrel, n)) for n in (3, 4)]
check("B0 delta^3 on 2 strands, delta^2 on 3 strands and <a,b | aba = bab> have equal hom counts to S_3, S_4",
      all(x[0] == x[1] == x[2] for x in c), c)
ok = True
for d in (2, 3, 4):
    rels = relators(d, 1)
    for n in (2, 3, 4):
        for gens in all_homs(d, rels, n, transitive_only=False):
            ok &= all(p == gens[0] for p in gens)
check("B0 g = 1 (the unknot): all generators are equal in every finite quotient tested", ok)
# explicit trefoil relations in the triangle basis (Section 6): x3 = x1 x2 x1^-1 and x1 x2 x1 = x2 x1 x2
d2 = delta_power(3, 2)
check("B0 delta^2 on 3 strands: x1 -> x1 x2 x3 x2^-1 x1^-1, x2 -> x1 x2 x1 x2^-1 x1^-1, x3 -> x1 x2 x1^-1",
      d2[1] == (1, 2, 3, -2, -1) and d2[2] == (1, 2, 1, -2, -1) and d2[3] == (1, 2, -1), d2)

# ---- B1 main loop
NMAX = {2: 6, 3: 5, 4: 4}
GLIST = {2: [1, 2, 3, 4, 5, 6, 7, 8], 3: [1, 2, 3, 4, 5, 6], 4: [1, 2, 3, 4, 5, 6]}
total = 0
bad = []
allfix_total = 0
minb1 = None
for d in (2, 3, 4):
    for g in GLIST[d]:
        rels = relators(d, g)
        cnt = 0
        allfix = 0
        mb = None
        for n in range(1, NMAX[d] + 1):
            for gens in all_homs(d, rels, n):
                b1, nf = filled_b1(gens, rels, n)
                if n == 1:
                    if b1 != 0:
                        bad.append((d, g, n, gens, b1))
                    continue
                cnt += 1
                if all(any(p[s_] == s_ for s_ in range(n)) for p in gens):
                    allfix += 1
                mb = b1 if mb is None else min(mb, b1)
                if b1 < 1:
                    bad.append((d, g, n, gens, b1))
        total += cnt
        allfix_total += allfix
        if mb is not None:
            minb1 = mb if minb1 is None else min(minb1, mb)
        print("     closed braid delta^%d on %d strands: %6d transitive actions on 2..%d points (x_1 up to conjugacy), "
              "%5d with every meridian fixing a sheet, min filled b_1 = %s" % (g, d, cnt, NMAX[d], allfix, mb))
check("B1 every transitive action on n >= 2 points has filled b_1 >= 1; n = 1 has filled b_1 = 0",
      not bad, "actions tested: %d, of which %d pass the fixed-sheet test; min b_1 = %s; violations: %s"
      % (total, allfix_total, minb1, bad[:3]))
check("B1 the test is not vacuous: some actions have a fixed sheet for every meridian", allfix_total > 0, allfix_total)

# ---- B2 control: the code can return b_1 = 0 for n >= 2 when the marked group is not a link group
s3rels = [(1, 1), (2, 2), fred((1, 2, 1, 2, 1, 2))]
zero = []
for gens in all_homs(2, s3rels, 3):
    b1, nf = filled_b1(gens, s3rels, 3)
    if b1 == 0:
        zero.append(gens)
check("B2 control: the marked group S_3 = <x1,x2 | x1^2, x2^2, (x1x2)^3> acting on 3 points has filled b_1 = 0 "
      "(the b_1 test is able to return 0 for n >= 2)", len(zero) > 0, "actions with b_1 = 0: %d" % len(zero))

# =====================================================================================================
# Part C
# =====================================================================================================
ok = True
for g in range(0, 40):
    for r in range(4, 80):
        chi = 2 - 2 * g - r
        for n1 in range(0, 3):
            for n2 in range(0, 3):
                # Suzuki: (n1 - chi) + (n2 - chi) <= 1 - chi
                if (n1 - chi) + (n2 - chi) <= 1 - chi:
                    ok = False
check("C1 with r >= 4 punctures (chi <= -2) two singleton lines violate Suzuki's formula (g < 40, r < 80)", ok)
surv = [(g, r) for g in range(0, 10) for r in range(1, 12) if -2 * (2 - 2 * g - r) <= 1 - (2 - 2 * g - r)]
check("C1 the pairs (g, r) compatible with two singleton lines are exactly those with chi >= -1: (0,1), (0,2), (0,3), (1,1)",
      surv == [(0, 1), (0, 2), (0, 3), (1, 1)], surv)

print("checks: %d, failures: %d, time %.1f s" % (nchecks, len(fails), time.time() - T0))
if fails:
    print("FAIL", fails)
    sys.exit(1)
print("PASS")
