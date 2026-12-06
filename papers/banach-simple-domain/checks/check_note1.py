"""Independent exact checks (own implementation, Fractions) for the note
'A simple Noetherian domain of Gelfand-Kirillov dimension two with no Banach algebra images'.
Algebra: localised Weyl algebra Q[u,u^-1]<v>, [v,u]=1 (v = d/du); element = dict {(i,j): c} meaning sum c u^i v^j (u to the left).
Product uses  v^j u^k = sum_l C(j,l) k(k-1)...(k-l+1) u^(k-l) v^(j-l)  (valid for negative k).
Checks (each prints PASS/FAIL, exit status non-zero on failure):
 1  relations of A=u, B=-u^2 v-2u, C=u^2 v^2+(2u-1)v;  1 = [A,C-6AC+2BC]-6[B,AC]; B=([A,C]-2A-1)/2
 2  A,B,C lie in the two-gauge ring (sigma(v)=v+u^-2 keeps them polynomial); sigma(B)=B-1
 3  X=4u^2v+6u-2 = -4B-2A-2;  G=[C,X]/2 = 4AC-6A-6B-3;  [G,X]=X^2-4;  [X,[X,C]]=2(X^2-4);  also for Xm = 4uvu-2
 4  simplicity identities, s=1..12
 5  filtration: weights (A,B,C)=(1,2,2): commutators drop weight, B^2-CA^2+B=0; leading monomials of A^a C^k independent (GK>=2)
 6  Kleinecke-Shirokov identity d^n(g^n)=n! (dg)^n when d^2 g=0 (h=v, g=u+a v^2 + b v), n<=6
 7  matrix models: h=2+E12, g=diag(2,-2) solves [g,h]=h^2-4; random h with eigenvalue not in {2,-2}: no g exists
 8  Volterra: [V,M]=-V^2 on x^k (k<=8); Jordan plane: u^i (u^2 v+2u)^j have distinct leading terms
"""
import sys
from fractions import Fraction as Fr
from math import comb, factorial
import random
import sympy as sp

ok = True


def chk(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok = ok and bool(cond)


def clean(a):
    return {k: c for k, c in a.items() if c != 0}


def add(a, b, s=1):
    r = dict(a)
    for k, c in b.items():
        r[k] = r.get(k, 0) + s * c
    return clean(r)


def sc(a, s):
    return clean({k: c * s for k, c in a.items()})


def ff(k, l):
    r = 1
    for t in range(l):
        r *= (k - t)
    return r


def mul(a, b):
    r = {}
    for (i, j), c in a.items():
        for (k, l), d in b.items():
            for q in range(j + 1):
                co = c * d * comb(j, q) * ff(k, q)
                if co:
                    key = (i + k - q, j + l - q)
                    r[key] = r.get(key, 0) + co
    return clean(r)


def com(a, b):
    return add(mul(a, b), mul(b, a), -1)


def lin(*terms):
    r = {}
    for c, x in terms:
        r = add(r, x, Fr(c))
    return r


def pw(a, n):
    r = ONE
    for _ in range(n):
        r = mul(r, a)
    return r


ONE = {(0, 0): Fr(1)}
u = {(1, 0): Fr(1)}
v = {(0, 1): Fr(1)}
u2 = pw(u, 2)
A = u
B = lin((-1, mul(u2, v)), (-2, u))
C = lin((1, mul(u2, mul(v, v))), (2, mul(u, v)), (-1, v))
chk("0 [v,u]=1", com(v, u) == ONE)

# 1
chk("1 [A,B]=A^2", com(A, B) == mul(A, A))
chk("1 [A,C]=2B+2A+1", com(A, C) == lin((2, B), (2, A), (1, ONE)))
chk("1 [B,C]=2CA", com(B, C) == sc(mul(C, A), 2))
chk("1 B^2=CA^2-B", mul(B, B) == lin((1, mul(C, mul(A, A))), (-1, B)))
AC = mul(A, C)
BC = mul(B, C)
chk("1 1=[A,C-6AC+2BC]-6[B,AC]", add(com(A, lin((1, C), (-6, AC), (2, BC))), sc(com(B, AC), 6), -1) == ONE)
chk("1 B=([A,C]-2A-1)/2 (A,C generate)", B == sc(lin((1, com(A, C)), (-2, A), (-1, ONE)), Fr(1, 2)))

# 2
w = {(-2, 0): Fr(1)}
vs = add(v, w)


def sigma(L):
    r = {}
    for (i, j), c in L.items():
        r = add(r, mul({(i, 0): c}, pw(vs, j)))
    return r


def polynomial(L):
    return all(i >= 0 for (i, j) in L)


chk("2 sigma(A)=A, sigma(B)=B-1, sigma(C) polynomial", sigma(A) == A and sigma(B) == add(B, ONE, -1) and polynomial(sigma(C)))
chk("2 sigma(C)=u^2v^2+(2u+1)v", sigma(C) == lin((1, mul(u2, mul(v, v))), (2, mul(u, v)), (1, v)))
chk("2 u^2 v^2 is NOT in the two-gauge ring (sanity), u^4 v^2 is", (not polynomial(sigma(mul(u2, mul(v, v))))) and polynomial(sigma(mul(pw(u, 4), mul(v, v)))))

# 3
X = lin((4, mul(u2, v)), (6, u), (-2, ONE))
chk("3 X = -4B-2A-2", X == lin((-4, B), (-2, A), (-2, ONE)))
Xm = lin((4, mul(u, mul(v, u))), (-2, ONE))
G = sc(com(C, X), Fr(1, 2))
chk("3 G=[C,X]/2 = 4AC-6A-6B-3", G == lin((4, AC), (-6, A), (-6, B), (-3, ONE)))
for name, Y in (("X", X), ("Xm", Xm)):
    Gy = sc(com(C, Y), Fr(1, 2))
    Y2m4 = add(mul(Y, Y), sc(ONE, 4), -1)
    chk(f"3 [G,{name}]={name}^2-4 for G=[C,{name}]/2", com(Gy, Y) == Y2m4)
    chk(f"3 [{name},[{name},C]]=2({name}^2-4)", com(Y, com(Y, C)) == sc(Y2m4, 2))
    chk(f"3 [{name},[{name},G]]=0", com(Y, com(Y, Gy)) == {})
    big = pw(Y2m4, 6)
    chk(f"3 ({name}^2-4)^m != 0, m<=6 (domain; leading term (16u^4v^2)^m)", all(pw(Y2m4, mm) != {} for mm in range(1, 7)))

# 4
twoB1 = lin((2, B), (1, ONE))
chk("4 (2B+1)^2=4CA^2+1", mul(twoB1, twoB1) == lin((4, mul(C, mul(A, A))), (1, ONE)))
good = [True] * 4
for s in range(1, 13):
    us, us1 = pw(u, s), pw(u, s - 1)
    good[0] &= com(C, us) == lin((-s, mul(us1, twoB1)), (s * (s - 3), us))
    good[1] &= com(B, us) == sc(pw(u, s + 1), -s)
    good[2] &= mul(us1, mul(C, mul(A, A))) == mul(us, lin((1, AC), (1, X)))
    good[3] &= com(v, us) == sc(us1, s)
chk("4 [C,u^s]=-s u^(s-1)(2B+1)+s(s-3)u^s", good[0])
chk("4 [B,u^s]=-s u^(s+1)", good[1])
chk("4 u^(s-1) C u^2 = u^s (AC+X)", good[2])
chk("4 [v,u^s]=s u^(s-1)", good[3])
# (ad u)^n of a polynomial in u times v^n gives n! times the top coefficient
g_ = True
for n_ in range(1, 7):
    x = mul(pw(u, 3), pw(v, n_))
    for _ in range(n_):
        x = com(x, u)
    g_ &= x == sc(pw(u, 3), factorial(n_))
chk("4 (ad u)^n(f v^n + lower)=n! f, n<=6 (top coefficient extraction)", g_)

# 5
# weights (A,B,C)=(1,2,2): the relations read [A,B]=A^2 (2<3), [A,C]=2B+2A+1 (<=2<3), [B,C]=2CA (3<4): checked in section 1;
# the only relation with equal weights on both sides is the following one.
# top-symbol relation b^2 = c a^2 : B^2 - C A^2 + B = 0 (weight 4 part cancels, remainder B has weight 2)
chk("5 B^2 - C A^2 + B = 0", add(add(mul(B, B), mul(C, mul(A, A)), -1), B) == {})
# commutator weights: [A,B]=A^2 (2<3), [A,C]=2B+2A+1 (<=2<3), [B,C]=2CA (3<4)
mons = []
for a in range(0, 14):
    for k in range(0, 7):
        if a + 2 * k <= 13:
            mons.append((a, k))
rows = []
for (a, k) in mons:
    el = mul(pw(A, a), pw(C, k))
    lead = max(el.keys(), key=lambda t: (t[1], t[0]))
    rows.append(((a, k), lead))
leads = [r[1] for r in rows]
chk(f"5 leading monomials (max v-degree) of {len(mons)} words A^a C^k (a+2k<=13) are pairwise distinct => GKdim >= 2",
    len(set(leads)) == len(leads) and all(l == (a + 2 * k, 2 * k) for (a, k), l in rows))

# 6 Kleinecke identity in the Weyl algebra
a_, b_ = Fr(3), Fr(-5)
h = v
g = lin((1, u), (a_, mul(v, v)), (b_, v))
dg = com(h, g)
chk("6 d^2 g = 0 for h=v, g=u+3v^2-5v", com(h, dg) == {})
good = True
for n_ in range(1, 7):
    x = pw(g, n_)
    for _ in range(n_):
        x = com(h, x)
    good &= x == sc(pw(dg, n_), factorial(n_))
chk("6 d^n(g^n)=n!(dg)^n, n<=6", good)

# 7 matrix models
Mx = sp.Matrix
N_ = Mx([[0, 1], [0, 0]])
hh = 2 * sp.eye(2) + N_
gg = sp.diag(2, -2)
chk("7 2x2: [g,h]=h^2-4 with h=2+E12, g=diag(2,-2); (h^2-4)^2=0, h^2-4!=0", gg * hh - hh * gg == hh ** 2 - 4 * sp.eye(2) and (hh ** 2 - 4 * sp.eye(2)) ** 2 == sp.zeros(2) and hh ** 2 != 4 * sp.eye(2))


def solvable(hm):
    n = hm.shape[0]
    gs = sp.Matrix(n, n, lambda i, j: sp.Symbol(f'g{i}{j}'))
    eqs = list(gs * hm - hm * gs - (hm ** 2 - 4 * sp.eye(n)))
    sol = sp.linsolve(eqs, list(gs))
    return sol != sp.EmptySet


random.seed(1)
bad = False
cnt = 0
for _ in range(40):
    n = random.choice([2, 3])
    hm = sp.Matrix(n, n, lambda i, j: random.randint(-3, 3))
    ev = set(hm.eigenvals().keys())
    if ev <= {2, -2}:
        continue
    cnt += 1
    if solvable(hm):
        bad = True
        print("solvable?!", hm)
chk(f"7 {cnt} random integer matrices h with an eigenvalue outside {{2,-2}}: [g,h]=h^2-4 has no matrix solution g (Kleinecke step)", not bad)
chk("7 sanity: h=diag(2,-2) is solvable (g=0)", solvable(sp.diag(2, -2)))

# 8 Volterra and Jordan plane
x_ = sp.Symbol('x')
Vop = lambda f: sp.integrate(f, (x_, 0, x_))
good = True
for k in range(0, 9):
    f = x_ ** k
    lhs = Vop(x_ * f) - x_ * Vop(f)
    good &= sp.simplify(lhs + Vop(Vop(f))) == 0
chk("8 Volterra: [V,M]=-V^2 on x^k, k<=8 (so A=V, B=-M satisfies [A,B]=A^2)", good)
lead = {}
good = True
Bj = lin((1, mul(u2, v)), (2, u))
for i in range(0, 9):
    for j in range(0, 9):
        el = mul(pw(u, i), pw(Bj, j))
        l = max(el.keys(), key=lambda t: (t[1], t[0]))
        good &= (l == (i + 2 * j, j))
chk("8 Jordan plane: u^i (u^2 v+2u)^j has leading term u^(i+2j) v^j (injective PBW image)", good)

print("PASS check_note1" if ok else "FAIL check_note1")
sys.exit(0 if ok else 1)
