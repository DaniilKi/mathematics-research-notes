"""Round 2 (new). Section 4: the family of Theorem 1 is not exhaustive at q = -1, with an explicit X0 and infinitely many P + u^(2k) X0.
Own implementation over Q (Fractions): D_q = Q[u^+-1][Y;tau], Y u = q u Y, q = -1, theta = 1/2.
Independent of the reviewer's and of the first worker's code.
Membership in A_q is witnessed (not tested by the Lemma 1 criterion): Z = sum c_ij image(u^i v^j),
image(v) = u^-1 (Y + theta), images computed by repeated multiplication.
Steps:
 (1) Q, P from Theorem 1 with beta = 1, t = 0 satisfy QP - qPQ = 1.
 (2) Linear algebra over Q: unknown X = sum_{0<=l<=H, j=1,2} x_lj u^l Y^j; conditions Q X = q X Q, X and sigma X in A_q
     (witness coefficients are extra unknowns); dimension of the solution space for H = 2..9.
 (3) a nonzero solution X0 (printed) is re-verified directly: Q X0 = q X0 Q, witnesses for X0, sigma X0, then
     (P + X0, Q) is a twisted pair of Y-degrees (2,3) with a term at level > 1 (not in the Theorem 1 family).
 (4) u^2 is central in A_{-1} (v u^2 = u^2 v) and sigma(u^2) = u^2, so P + u^(2k) X0 is a twisted pair for every k (checked k = 1..4; k = 0 gives P + X0 = u).
Usage: python check_minus_one_nonexhaustive.py"""
import sys
from fractions import Fraction as Fr

q = Fr(-1); one = Fr(1); zero = Fr(0); eps = one - q; theta = one / eps


def qp(n):
    return q ** n if n >= 0 else (1 / q) ** (-n)


def clean(d):
    return {k: v for k, v in d.items() if v != 0}


def add(a, b, s=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, zero) + s * v
    return clean(r)


def mul(a, b):
    r = {}
    for (l1, j1), c1 in a.items():
        for (l2, j2), c2 in b.items():
            k = (l1 + l2, j1 + j2)
            r[k] = r.get(k, zero) + c1 * c2 * qp(j1 * l2)    # Y^j1 u^l2 = q^(j1 l2) u^l2 Y^j1
    return clean(r)


def sc(c, a):
    return clean({k: c * v for k, v in a.items()})


U = {(1, 0): one}
Y = {(0, 1): one}
ONE = {(0, 0): one}


def upow(l):
    return {(l, 0): one}


V = {(-1, 1): one, (-1, 0): theta}


def sigma(a):
    res = {}
    for (l, j), c in a.items():
        term = {(l, 0): c}
        for i in range(j):
            term = mul(term, {(0, 0): one, (-1, 0): -(eps * qp(-i))})
        res = add(res, {(k[0], k[1] + j): w for k, w in term.items()})
    return res


def ydeg(a):
    return max(j for (l, j) in a) if a else -1


vp = [ONE]
for j in range(1, 8):
    vp.append(mul(vp[-1], V))
assert add(mul(V, U), sc(q, mul(U, V)), -1) == ONE


def word_image(i, j):
    return mul(upow(i), vp[j])


def family(beta, t):
    Y2 = mul(Y, Y); Y3 = mul(Y2, Y)
    P = add(U, mul(add(sc(beta * t, U), ONE, -(beta / q)), Y))
    P = add(P, sc(beta, mul(U, Y2)))
    Q = add(V, mul(add(sc(-theta - q * t, ONE), sc(q * q / beta, U)), Y))
    Q = add(Q, mul(add(sc(-(one + q), ONE), sc(q * q * t, U)), Y2))
    Q = add(Q, sc(q * q, mul(U, Y3)))
    return P, Q


def rref_null(M, n):
    """nullspace basis of the homogeneous system M x = 0 (rows M, n columns), exact"""
    M = [r[:] for r in M]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        iv = 1 / M[r][c]
        M[r] = [x * iv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = [zero] * n
        v[f] = one
        for i, c in enumerate(piv):
            v[c] = -M[i][f]
        basis.append(v)
    return basis


def witness(Z):
    d = ydeg(Z)
    hi = max(l for l, j in Z) if Z else 0
    cols = [(i, j) for j in range(d + 1) for i in range(0, hi + d + 1)]
    imgs = [word_image(i, j) for i, j in cols]
    keys = sorted(set(k for a in imgs for k in a) | set(Z))
    M = [[a.get(k, zero) for a in imgs] + [-Z.get(k, zero)] for k in keys]
    for v in rref_null(M, len(cols) + 1):
        if v[-1] != 0:
            sol = {cols[i]: v[i] / v[-1] for i in range(len(cols)) if v[i] != 0}
            tot = {}
            for (i, j), c in sol.items():
                tot = add(tot, word_image(i, j), c)
            assert tot == Z
            return sol
    return None


fails = []


def ok(name, cond):
    print(("ok   " if cond else "FAIL ") + name)
    if not cond:
        fails.append(name)


def solve_window(H):
    xs = [(l, j) for l in range(0, H + 1) for j in (1, 2)]
    dX = len(xs)
    colsW = [(i, j) for j in range(3) for i in range(0, H + 3)]
    imgs = [word_image(i, j) for i, j in colsW]
    cols = []
    for (l, j) in xs:
        m = {(l, j): one}
        e1 = add(mul(Q, m), mul(m, Q), -q)
        e2 = {(0,) + k: v for k, v in m.items()}
        e3 = {(1,) + k: v for k, v in sigma(m).items()}
        c = {}
        c.update({(2,) + k: v for k, v in e1.items()})
        c.update(e2)
        c.update(e3)
        cols.append(c)
    for im in imgs:
        cols.append({(0,) + k: -v for k, v in im.items()})
    for im in imgs:
        cols.append({(1,) + k: -v for k, v in im.items()})
    n = len(cols)
    keys = sorted(set(k for c in cols for k in c))
    M = [[c.get(k, zero) for c in cols] for k in keys]
    sols = []
    for v in rref_null(M, n):
        X = clean({xs[i]: v[i] for i in range(dX)})
        if X:
            sols.append(X)
    return sols


print("q = -1, theta = 1/2; Theorem 1 with beta = 1, t = 0")
P, Q = family(one, zero)
ok("Theorem 1 identity QP - qPQ = 1 in D_q", add(mul(Q, P), mul(P, Q), -q) == ONE)
ok("u^2 central: v u^2 = u^2 v", mul(V, upow(2)) == mul(upow(2), V))
ok("sigma(u^2) = u^2", sigma(upow(2)) == upow(2))
dims = {}
X0 = None
for H in (2, 3, 4, 5, 6, 7, 8, 9):
    sols = solve_window(H)
    dims[H] = len(sols)
    print("H = %d: dimension of the solution space (levels 0..%d, Y-deg <= 2, pi(X) = 0, QX = qXQ, X and sigma X in A_q) = %d"
          % (H, H, len(sols)))
    if sols and X0 is None:
        X0 = sols[0]
ok("nonzero X exists in a window H <= 9", X0 is not None)
if X0 is not None:
    print("X0 =", {k: str(v) for k, v in sorted(X0.items())})
    ok("Q X0 = q X0 Q", add(mul(Q, X0), mul(X0, Q), -q) == {})
    ok("pi(X0) = 0, Y-deg X0 <= 2", all(j >= 1 for l, j in X0) and ydeg(X0) <= 2)
    for nm, Z in [("P", P), ("Q", Q), ("sigma P", sigma(P)), ("sigma Q", sigma(Q)), ("X0", X0), ("sigma X0", sigma(X0))]:
        ok("witness in A_q: " + nm, witness(Z) is not None)
    ok("k=0: P + X0 = u (so (u, Q) is a twisted pair of Y-degrees (0,3); not of degrees (2,3))", add(P, X0) == U)
    for k in range(1, 5):
        Pk = add(P, mul(X0, upow(2 * k)))
        ok("k=%d: Q Pk - q Pk Q = 1" % k, add(mul(Q, Pk), mul(Pk, Q), -q) == ONE)
        ok("k=%d: Pk and sigma Pk in A_q (witness), Y-degrees (2,3)" % k,
           witness(Pk) is not None and witness(sigma(Pk)) is not None and (ydeg(Pk), ydeg(Q)) == (2, 3))
        ok("k=%d: pi(Pk) = u, top level of Pk = %d (Theorem 1 family: <= 1)" % (k, max(l for l, j in Pk)),
           max(l for l, j in Pk) == 2 * k + 1 and Pk.get((1, 0), zero) == one and all(j >= 1 or l == 1 for l, j in Pk))
ok("negative control: sigma(v) is not in A_q", witness(sigma(V)) is None)
print("dimensions by H:", dims)
print("RESULT: PASS" if not fails else "FAIL: " + "; ".join(fails))
sys.exit(1 if fails else 0)
