"""Second, independent exact implementation for the hardening pass of the Banach-simple-domain note.

Different method from short-notes/.../check_note1.py: operators are matrices acting on the monomial basis x^k of Q[x]
(u = multiplication by x, v = d/dx), truncated at degree D with a safe margin; every identity is checked on all
basis vectors x^k, k <= K (so degrees never reach the truncation).  Exact Fractions / sympy rationals only.

Checks
 1  Prop 3(a), Lemma 7, simplicity identities (for s = 1..14), (2B+1)^2 = 4CA^2+1
 2  T = X^2-4 has the normal form 16u^4v^2+80u^3v+60u^2-16u^2v-24u, (ad u)T, (ad u)^2 T = 32u^4, (ad u)^3 T = 0
 3  T^m raises degree by exactly 2m (leading coefficient prod of positive integers): T^m != 0 for m <= 40
 4  top coefficient: (ad u)^(2m) T^m = c_m u^(4m) with c_m = prod_{j=1..m} C(2j,2)*32 (m <= 5), as in the Lean proof
 5  new Banach criterion, finite-dimensional sanity: for squarefree p and random integer matrices h, whenever
    [g,h] = p(h) has a solution g, p(h) is nilpotent (trace argument), and the Bezout certificate a p + b p' = 1 is exact
 6  Volterra pair: [M,V] = V^2 on x^k, V^2 non-nilpotent (p = z^2 is not squarefree: nilpotency fails, quasinilpotency holds)
"""
import sys
import random
from fractions import Fraction as Fr
from math import comb, factorial
import sympy as sp

ok = True


def chk(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok = ok and bool(cond)


D = 80          # truncation: vectors are dicts {degree: coeff}
K = 25          # test vectors x^k, k <= K   (operators of v-order <= 4 and u-degree <= 8 keep degrees < D)


def U(f):
    return {k + 1: c for k, c in f.items()}


def V(f):
    return {k - 1: c * k for k, c in f.items() if k > 0}


def add(f, g, s=1):
    r = dict(f)
    for k, c in g.items():
        r[k] = r.get(k, 0) + s * c
    return {k: c for k, c in r.items() if c != 0}


def sc(f, s):
    return {k: c * s for k, c in f.items() if c * s != 0}


def comp(*ops):
    def r(f):
        for o in reversed(ops):
            f = o(f)
        return f
    return r


def lin(*terms):
    def r(f):
        out = {}
        for c, o in terms:
            out = add(out, o(f), c)
        return out
    return r


ID = lambda f: dict(f)
uu = comp(U, U)
Aop = U
Bop = lin((-1, comp(U, U, V)), (-2, U))
Cop = lin((1, comp(U, U, V, V)), (2, comp(U, V)), (-1, V))
Xop = lin((4, comp(U, U, V)), (6, U), (-2, ID))
Gop = lin((4, comp(Aop, Cop)), (-6, Aop), (-6, Bop), (-3, ID))
Top = lin((1, comp(Xop, Xop)), (-4, ID))


def eq(P, Q, kmax=K):
    return all(P({k: Fr(1)}) == Q({k: Fr(1)}) for k in range(kmax + 1))


def commu(P, Q):
    return lin((1, comp(P, Q)), (-1, comp(Q, P)))


def upow(s):
    def r(f):
        return {k + s: c for k, c in f.items()}
    return r


# 1
chk("1 [A,B]=A^2", eq(commu(Aop, Bop), comp(Aop, Aop)))
chk("1 [A,C]=2B+2A+1", eq(commu(Aop, Cop), lin((2, Bop), (2, Aop), (1, ID))))
chk("1 [B,C]=2CA", eq(commu(Bop, Cop), lin((2, comp(Cop, Aop)))))
chk("1 B^2=CA^2-B", eq(comp(Bop, Bop), lin((1, comp(Cop, Aop, Aop)), (-1, Bop))))
chk("1 X=-4B-2A-2", eq(Xop, lin((-4, Bop), (-2, Aop), (-2, ID))))
chk("1 [C,X]=2G, G=4AC-6A-6B-3", eq(commu(Cop, Xop), lin((2, Gop))))
chk("1 [G,X]=X^2-4", eq(commu(Gop, Xop), Top))
chk("1 [X,[X,G]]=0", eq(commu(Xop, commu(Xop, Gop)), lambda f: {}))
tb1 = lin((2, Bop), (1, ID))
chk("1 (2B+1)^2=4CA^2+1", eq(comp(tb1, tb1), lin((4, comp(Cop, Aop, Aop)), (1, ID))))
good = True
for s in range(1, 15):
    us, us1 = upow(s), upow(s - 1)
    lhs = commu(Cop, us)
    rhs = lin((-s, comp(us1, tb1)), (s * (s - 3), us))
    good &= eq(lhs, rhs, 12)
    good &= eq(comp(us1, Cop, uu), comp(us, lin((1, comp(Aop, Cop)), (1, Xop))), 12)
chk("1 [C,u^s]=-s u^(s-1)(2B+1)+s(s-3)u^s and u^(s-1)Cu^2=u^s(AC+X), s=1..14", good)

# 2
u2, u3, u4 = upow(2), upow(3), upow(4)
vv = comp(V, V)
Tnf = lin((16, comp(u4, vv)), (80, comp(u3, V)), (60, u2), (-16, comp(u2, V)), (-24, U))
chk("2 T = 16u^4v^2+80u^3v+60u^2-16u^2v-24u", eq(Top, Tnf))
dl = lambda P: commu(U, P)
chk("2 (ad u)T = -32u^4 v -80u^3+16u^2", eq(dl(Top), lin((-32, comp(u4, V)), (-80, u3), (16, u2))))
chk("2 (ad u)^2 T = 32u^4", eq(dl(dl(Top)), lin((32, u4))))
chk("2 (ad u)^3 T = 0", eq(dl(dl(dl(Top))), lambda f: {}))

# 3  T x^k = a_k a_{k+1} x^(k+2) - 4 a_k x^(k+1), a_k = 4k+6
a = lambda k: 4 * k + 6
good = all(Top({k: Fr(1)}) == {k + 2: Fr(a(k) * a(k + 1)), k + 1: Fr(-4 * a(k))} for k in range(0, 30))
chk("3 T x^k = a_k a_(k+1) x^(k+2) - 4 a_k x^(k+1)", good)
f = {0: Fr(1)}
good = True
for m in range(1, 41):
    f = Top(f)
    good &= (max(f) == 2 * m) and f[2 * m] != 0
chk("3 T^m(1) has degree exactly 2m, m<=40 (so T^m != 0)", good)

# 4  top coefficient of T^m
def apply_pow(P, n, Q):
    # operator Q composed ... represent T^m as python function
    return None


def Tpow(m):
    return comp(*([Top] * m)) if m > 0 else ID


good = True
c = 1
for m in range(1, 6):
    c *= comb(2 * m, 2) * 32
    P = Tpow(m)
    for _ in range(2 * m):
        P = dl(P)
    # apply to test vectors x^k, k<=3  (degrees up to 4m+2m+3 < D)
    good &= all(P({k: Fr(1)}) == {k + 4 * m: Fr(c)} for k in range(0, 4))
chk("4 (ad u)^(2m) T^m = c_m u^(4m), c_m = prod C(2j,2)*32, m<=5 (Lean: dl_top)", good)

# 5  Banach criterion in finite dimensions: whenever [g,h]=p(h) is solvable, p(h) is nilpotent; Bezout exact
z = sp.symbols('z')
random.seed(7)
cnt = 0
bad = False
for p in (z ** 2 - 4, z * (z - 1) * (z + 2), z ** 3 - z, 2 * z + 0 * z ** 2, z ** 2 - 4 * z + 3):
    pol = sp.Poly(p, z)
    dp = pol.diff(z)
    s_, t_, g_ = sp.gcdex(pol.as_expr(), dp.as_expr(), z)
    chk(f"5 Bezout certificate for p={p}: a p + b p' = {g_}  (gcd constant => squarefree)", sp.expand(s_ * p + t_ * dp.as_expr() - g_) == 0 and g_.is_number)
    for _ in range(25):
        n = random.choice([2, 3])
        # h = block upper triangular with eigenvalues drawn from roots of p to make solvability plausible
        roots = [r for r in sp.roots(pol.as_expr(), z)]
        ev = [random.choice(roots + [3]) for _ in range(n)]
        Hm = sp.Matrix(n, n, lambda i, j: (ev[i] if i == j else (random.randint(-2, 2) if j > i else 0)))
        Ph = pol.as_expr().subs(z, 0) * sp.eye(n)
        Ph = sum((c_ * Hm ** k for (k,), c_ in pol.terms()), sp.zeros(n, n))
        gs = sp.Matrix(n, n, lambda i, j: sp.Symbol(f'g{i}{j}'))
        sol = sp.linsolve(list(gs * Hm - Hm * gs - Ph), list(gs))
        if sol != sp.EmptySet:
            cnt += 1
            if Ph ** n != sp.zeros(n, n):
                bad = True
                print("counterexample", p, Hm)
chk(f"5 finite-dim sanity: {cnt} solvable instances, p(h) nilpotent in each", not bad and cnt > 0)

# 6  Volterra: [M,V] = V^2 on x^k (V = integral from 0, M = mult by x), V^2 not nilpotent
def Vint(f):
    return {k + 1: c / (k + 1) for k, c in f.items()}


good = True
for k in range(0, 12):
    fk = {k: Fr(1)}
    lhs = add(U(Vint(fk)), Vint(U(fk)), -1)          # M V - V M
    rhs = Vint(Vint(fk))                              # V^2
    good &= (lhs == rhs)
chk("6 Volterra: [M,V]=V^2 on x^k (k<12), i.e. g=M, h=V, p(z)=z^2", good)
f = {0: Fr(1)}
for _ in range(30):
    f = Vint(Vint(f))
chk("6 V^(2n) 1 != 0 for n<=30 (V^2 not nilpotent; z^2 is not squarefree)", len(f) == 1 and list(f.values())[0] != 0)

print("PASS check_hardening" if ok else "FAIL check_hardening")
sys.exit(0 if ok else 1)
