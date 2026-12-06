"""Section 4: the family of Theorem 1 is not exhaustive at a primitive cube root of unity q = w (w^2+w+1=0).
Own self-contained implementation (Fractions over Q(w), D_q = Q(w)[u^+-1][Y;tau], Y u = q u Y), independent of the other scripts
and of the reviewer's code.  Membership of an element of D_q in A_q is NOT tested by the Lemma 1 criterion but by an explicit witness:
solve for c_ij with Z = sum c_ij image(u^i v^j), where image(v) = u^-1 (Y + theta) and images are computed by repeated multiplication.
Claims checked (exact):
  (1) X0 below (levels 0..3, Y-deg <= 2, pi(X0)=0) satisfies Q X0 = q X0 Q, X0 and sigma X0 are in A_q (witnessed).
  (2) P' = P + X0 and Q (Theorem 1 family, beta, t) is a twisted pair of exact Y-degrees (2,3), all of P',Q,sigma P',sigma Q in A_q.
  (3) P' is not in the Theorem 1 family (it has level 3, the family has levels <= 1).
  (4) the same for P + X0*u^(3k), k=1,2 (u^3 is central in A_q and fixed by sigma at q^3=1): infinitely many.
Usage: python check_order3_nonexhaustive.py"""
import sys
from fractions import Fraction as Fr

class W:                       # a + b w, w^2 = -1 - w
    __slots__ = ("a", "b")
    def __init__(s, a=0, b=0): s.a = Fr(a); s.b = Fr(b)
    def __add__(s, o): o = W.c(o); return W(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return W(-s.a, -s.b)
    def __sub__(s, o): return s + (-W.c(o))
    def __rsub__(s, o): return W.c(o) - s
    def __mul__(s, o):
        o = W.c(o); return W(s.a*o.a - s.b*o.b, s.a*o.b + s.b*o.a - s.b*o.b)
    __rmul__ = __mul__
    def inv(s):
        n = s.a*s.a - s.a*s.b + s.b*s.b; return W((s.a - s.b)/n, -s.b/n)
    def __truediv__(s, o): return s * W.c(o).inv()
    def __eq__(s, o): o = W.c(o); return s.a == o.a and s.b == o.b
    def __ne__(s, o): return not s == o
    def __hash__(s): return hash((s.a, s.b))
    @staticmethod
    def c(x): return x if isinstance(x, W) else W(x, 0)
    def __repr__(s): return "(%s + %s*w)" % (s.a, s.b)

q = W(0, 1); one = W(1); zero = W(0)
assert q*q*q == one and q*q + q + 1 == zero
eps = one - q; theta = one / eps

def qp(n):
    r = one; base = q if n >= 0 else q.inv()
    for _ in range(abs(n)): r = r*base
    return r
def clean(d): return {k: v for k, v in d.items() if v != 0}
def add(a, b, s=one):
    r = dict(a)
    for k, v in b.items(): r[k] = r.get(k, zero) + s*v
    return clean(r)
def mul(a, b):
    r = {}
    for (l1, j1), c1 in a.items():
        for (l2, j2), c2 in b.items():
            k = (l1 + l2, j1 + j2); r[k] = r.get(k, zero) + c1*c2*qp(j1*l2)   # Y^j1 u^l2 = q^(j1 l2) u^l2 Y^j1
    return clean(r)
def sc(c, a): return clean({k: W.c(c)*v for k, v in a.items()})
U = {(1, 0): one}; Y = {(0, 1): one}; ONE = {(0, 0): one}
def upow(l): return {(l, 0): one}
V = {(-1, 1): one, (-1, 0): theta}
def sigma(a):
    res = {}
    for (l, j), c in a.items():
        term = {(l, 0): c}
        for i in range(j): term = mul(term, {(0, 0): one, (-1, 0): -(eps*qp(-i))})
        res = add(res, {(k[0], k[1] + j): w for k, w in term.items()})
    return res
def ydeg(a): return max(j for (l, j) in a) if a else -1

# images of u^i v^j by repeated multiplication (not by the closed formula)
vp = [ONE]
for j in range(1, 12): vp.append(mul(vp[-1], V))
assert add(mul(V, U), sc(q, mul(U, V)), -one) == ONE      # v u = q u v + 1
def word_image(i, j): return mul(upow(i), vp[j])

def witness(Z, maxj):
    """solve Z = sum c_ij image(u^i v^j) (0<=j<=ydeg Z, i<=maxlevel+j); returns coefficients or None"""
    d = ydeg(Z); hi = max(l for l, j in Z) if Z else 0
    cols = [(i, j) for j in range(d + 1) for i in range(0, hi + d + 1)]
    imgs = [word_image(i, j) for i, j in cols]
    keys = sorted(set(k for a in imgs for k in a) | set(Z))
    M = [[a.get(k, zero) for a in imgs] + [Z.get(k, zero)] for k in keys]
    n = len(cols); r = 0; piv = []
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; iv = M[r][c].inv(); M[r] = [x*iv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [x - f*y for x, y in zip(M[i], M[r])]
        piv.append(c); r += 1
    for i in range(r, len(M)):
        if M[i][n] != 0: return None
    sol = {}
    for i, c in enumerate(piv): sol[cols[c]] = M[i][n]
    # re-verify
    tot = {}
    for (i, j), c in sol.items(): tot = add(tot, word_image(i, j), c)
    assert tot == Z
    return sol

def family(beta, t):
    beta = W.c(beta); t = W.c(t); Y2 = mul(Y, Y); Y3 = mul(Y2, Y)
    P = add(U, mul(add(sc(beta*t, U), ONE, -(beta*q.inv())), Y)); P = add(P, sc(beta, mul(U, Y2)))
    Q = add(V, mul(add(sc(-theta - q*t, ONE), sc(q*q/beta, U)), Y))
    Q = add(Q, mul(add(sc(-(one + q), ONE), sc(q*q*t, U)), Y2)); Q = add(Q, sc(q*q, mul(U, Y3)))
    return P, Q

# X0 for beta = 1, t = 0 (found by exact linear algebra by the reviewing agent; verified here)
def X0():
    X = {(0, 1): -W(Fr(4, 3), Fr(4, 3)), (1, 2): W(Fr(-4, 3)), (2, 1): q, (2, 2): -W(Fr(1, 3), Fr(2, 3)), (3, 2): one}
    return clean(X)

fails = []
def ok(name, cond):
    print(("ok   " if cond else "FAIL ") + name)
    if not cond: fails.append(name)

print("q = w, w^2+w+1 = 0; beta=1, t=0; theta = %s" % theta)
P, Q = family(1, 0)
ok("Theorem 1 identity Q P - q P Q = 1 (family, D_q)", add(mul(Q, P), mul(P, Q), -q) == ONE)
ok("family: Y-degrees (2,3)", (ydeg(P), ydeg(Q)) == (2, 3))
X = X0()
ok("Q X0 = q X0 Q", add(mul(Q, X), mul(X, Q), -q) == {})
ok("pi(X0) = 0 and Y-deg X0 = 2", all(j >= 1 for l, j in X) and ydeg(X) == 2)
for name, Z in [("P", P), ("Q", Q), ("sigma P", sigma(P)), ("sigma Q", sigma(Q)), ("X0", X), ("sigma X0", sigma(X))]:
    ok("witness in A_q: " + name, witness(Z, 0) is not None)
for k in (0, 1, 2):
    Xk = mul(X, upow(3*k)); Pk = add(P, Xk)
    ok("k=%d: Q Pk - q Pk Q = 1" % k, add(mul(Q, Pk), mul(Pk, Q), -q) == ONE)
    ok("k=%d: Y-degrees (2,3), pi(Pk)=u" % k, (ydeg(Pk), ydeg(Q)) == (2, 3) and Pk.get((1, 0), zero) == one and all(j >= 1 or l == 1 for l, j in Pk))
    ok("k=%d: Pk and sigma Pk in A_q (witness)" % k, witness(Pk, 0) is not None and witness(sigma(Pk), 0) is not None)
    ok("k=%d: top level of Pk = %d (family: 1)" % (k, max(l for l, j in Pk)), max(l for l, j in Pk) == 3 + 3*k)
ok("negative control: sigma(v) is not in A_q", witness(sigma(V), 0) is None)
print("RESULT: PASS" if not fails else "FAIL: " + "; ".join(fails))
sys.exit(1 if fails else 0)
