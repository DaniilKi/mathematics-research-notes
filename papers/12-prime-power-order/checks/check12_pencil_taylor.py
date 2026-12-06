"""Symbolic check of the pencil identities of note 12, Appendix A ("Three coefficients of commuting order-zero operators").

Setting (formal, characteristic 0, so it is an identity of polynomials with rational coefficients in the
derivatives of generic functions; in characteristic p it holds wherever the denominators used here, i.e.
factorials up to 3! and s', are invertible, which is the reason for p >= 7 in the paper).

Algebra: Laurent operators sum_i c_i(u) v^i, i <= 0 here, with v c = c v + c' (v u - u v = 1), so
  v^i c = sum_{k>=0} binom(i,k) c^(k) v^(i-k)   for every integer i.
S = s + S1 v^-1 + S2 v^-2 + S3 v^-3,  T_0 = t, generic functions of u.
Paper's claims, checked here with sympy (exact, no numerics):
 (A) D_0=1, D_{i+1} = D_i S - s D_i has order <= -i and [v^-i] D_i = prod_{j<i} (S1 - j s')   (i<=3);
 (B) Phi_0 = t, Phi_{i+1} = Phi_i'/s'; T = sum_{i<=3} Phi_i/i! D_i satisfies [T,S] = O(v^-5), i.e. the
     coefficients of v^-1..v^-4 of [T,S] vanish identically;
 (C) the coefficient of v^{-j-1} in [T,S] has the form -j s' T_j + (terms in T_0..T_{j-1}, S): checked by
     solving the equations for T_1,T_2,T_3 recursively and comparing with the formula in (B) (uniqueness).
Prints PASS or FAIL; exit code 1 on failure.
"""
import sys
from math import factorial
import sympy as sp

u = sp.symbols('u')
s, t, S1, S2, S3 = [sp.Function(n)(u) for n in ('s', 't', 'S1', 'S2', 'S3')]
LOW = -7  # truncate below v^LOW


def gbinom(i, k):
    r = sp.Integer(1)
    for q in range(k):
        r *= (i - q)
    return r / factorial(k)


def mul(A, B):
    """A, B: dict power -> expr (powers <= 0). (a v^i)(b v^j) = sum_k binom(i,k) a b^(k) v^(i+j-k)."""
    out = {}
    for i, a in A.items():
        for j, b in B.items():
            for k in range(0, 30):
                p = i + j - k
                if p < LOW:
                    break
                c = gbinom(i, k)
                if c == 0:
                    continue
                out[p] = out.get(p, 0) + c * a * sp.diff(b, u, k)
    return out


def add(A, B, cb=1):
    out = dict(A)
    for p, c in B.items():
        out[p] = out.get(p, 0) + cb * c
    return out


def scal(c, A):
    return {p: c * a for p, a in A.items()}


def simp(A):
    return {p: sp.simplify(a) for p, a in A.items() if sp.simplify(a) != 0}


S = {0: s, -1: S1, -2: S2, -3: S3}
sp_ = sp.diff(s, u)

# (A)
D = [{0: sp.Integer(1)}]
for i in range(3):
    Di = D[-1]
    nxt = add(mul(Di, S), mul({0: s}, Di), -1)
    D.append(nxt)
ok = True
for i in range(4):
    top = max((p for p, a in D[i].items() if sp.simplify(a) != 0), default=None)
    lead = sp.simplify(D[i].get(-i, 0))
    expect = sp.Integer(1)
    for j in range(i):
        expect *= (S1 - j * sp_)
    if top is None or top > -i or sp.simplify(lead - expect) != 0:
        ok = False
        print('FAIL (A) at i =', i, 'top', top, 'lead', lead, 'expected', expect)
print('(A) order and leading coefficient of D_i, i<=3:', 'ok' if ok else 'FAIL')

# (B)
Phi = [t]
for i in range(3):
    Phi.append(sp.diff(Phi[-1], u) / sp_)
T = {}
for i in range(4):
    T = add(T, scal(Phi[i] / factorial(i), D[i]))
C = add(mul(T, S), mul(S, T), -1)
bad = [p for p in (-1, -2, -3, -4) if sp.simplify(C.get(p, 0)) != 0]
print('(B) coefficients of v^-1..v^-4 of [T,S] vanish:', 'ok' if not bad else 'FAIL at ' + str(bad))
ok = ok and not bad

# (C) uniqueness: solve the equations order by order for unknown T1,T2,T3 and compare with the formula
U1, U2, U3 = [sp.Function(n)(u) for n in ('U1', 'U2', 'U3')]
Tu = {0: t, -1: U1, -2: U2, -3: U3}
Cu = add(mul(Tu, S), mul(S, Tu), -1)
sol = {}
for j, Uj in ((1, U1), (2, U2), (3, U3)):
    eq = Cu.get(-j - 1, 0)
    eq = eq.subs(sol).doit()
    r = sp.solve(sp.Eq(eq, 0), Uj)
    assert len(r) == 1
    sol[Uj] = sp.simplify(r[0])
matches = all(sp.simplify(sol[U_] - T.get(-j, 0)) == 0 for j, U_ in ((1, U1), (2, U2), (3, U3)))
print('(C) T_1,T_2,T_3 are determined by the equations (coefficient -j s\' on T_j) and equal the formula:',
      'ok' if matches else 'FAIL')
ok = ok and matches

# (D) leading coefficients used in Section 3, Case 1 (positive-order last block Y_2 = c v^d, c constant):
#   X_1 = x1 v^d with x1 = -c/f' solves  d x1 f' + d c = 0  (order d-1 part of [X_1,f]+[Y_2,u]);
#   [Y_2,X_1] has leading term  d c^2 f''/(f')^2 v^(2d-1);  U_2 = c^2 K v^(2d), K = -f''/(2 f'^3), cancels it;
#   [Y_2,U_2] has leading term  d c^3 K' v^(3d-1).
f = sp.Function('f')(u)
c = sp.Symbol('c')
fp = sp.diff(f, u)
x1 = -c / fp
K = -sp.diff(f, u, 2) / (2 * fp**3)
okD = True
for d in range(1, 5):
    Y2 = {d: c}
    X1 = {d: x1}
    U2 = {2 * d: c**2 * K}
    LOW_save = LOW
    comm_YX = add(mul(Y2, X1), mul(X1, Y2), -1)
    comm_XF = add(mul(X1, {0: f}), mul({0: f}, X1), -1)
    comm_Yu = add(mul(Y2, {0: u}), mul({0: u}, Y2), -1)
    comm_UF = add(mul(U2, {0: f}), mul({0: f}, U2), -1)
    comm_YU = add(mul(Y2, U2), mul(U2, Y2), -1)
    t1 = sp.simplify(comm_XF.get(d - 1, 0) + comm_Yu.get(d - 1, 0))
    t2 = sp.simplify(comm_YX.get(2 * d - 1, 0) - d * c**2 * sp.diff(f, u, 2) / fp**2)
    t3 = sp.simplify(comm_YX.get(2 * d - 1, 0) + comm_UF.get(2 * d - 1, 0))
    t4 = sp.simplify(comm_YU.get(3 * d - 1, 0) - d * c**3 * sp.diff(K, u))
    if (t1, t2, t3, t4) != (0, 0, 0, 0):
        okD = False
        print('FAIL (D) at d =', d, t1, t2, t3, t4)
print('(D) leading coefficients of Case 1 (d = 1..4):', 'ok' if okD else 'FAIL')
ok = ok and okD
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
