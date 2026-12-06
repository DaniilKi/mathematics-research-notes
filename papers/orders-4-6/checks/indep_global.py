"""Independent exact check of the global algebra of the paper "No unit-commutator pair of corrected orders (4,6) ..."
(Sections 2-4 and Corollary D of the revised text).  Written 6 Dec 2026 for the hardening pass; shares no code with
checks/check_orders46.py or winlib.py of the paper.

Method (different from the paper's script, which multiplies normally ordered monomials by formula (2.1)/(3.2)):
operators are represented by their ACTION on monomials with a generic exponent k.
  An operator T is a dict {s: c_s(k)}, c_s a rational function of k over Q, meaning  T . z^k = sum_s c_s(k) z^(k+s).
  Weyl side (z = u):   u -> {1: 1},  v = d/du -> {-1: k},  u^-1 -> {-1: 1}.
  Symbol side (z = x): x -> {1: 1},  xi = d/dx -> {-1: k}, xi^-1 -> {1: 1/(k+1)}   (integration; generic k).
Composition is substitution k -> k+s.  The representation is faithful on finite sums (a nonzero operator has a nonzero
coefficient function).  For a symbol sum a_ij x^i xi^j the coefficient function of shift s is sum_j a_(s+j),j * ff(k,j),
where ff(k,j) has degree j in k (also for j < 0), so
  ord = max_s deg_k c_s,   leading coefficient = sum_s (leading coefficient of c_s at k^ord) x^(s+ord).
Field: Q (exact, python-flint fmpq_poly).  Everything in the paper's Sections 2-4 is defined over Q.
Usage: python -X utf8 indep_global.py      Last line: PASS indep_global / FAIL indep_global (exit code 1)."""
import sys, random
from math import comb
from flint import fmpq_poly, fmpq

random.seed(46046)
FAILS = []
def check(name, cond, extra=''):
    print(('  ok   ' if cond else '  FAIL ') + name + (' ' + extra if extra else ''), flush=True)
    if not cond: FAILS.append(name)

from genrep import *

# ---------------------------------------------------------------- Weyl side
U = {1: RF(ONE)}; V = {-1: RF(K1)}; UI = {-1: RF(ONE)}
def from_normal(T):
    """T = {(i,j): c} = sum c u^i v^j (i in Z, j >= 0) -> operator"""
    out = {}
    for (i, j), c in T.items():
        term = omul(opow(U, i) if i >= 0 else opow(UI, -i), opow(V, j))
        out = oadd(out, term, c)
    return out
def to_normal(Op):
    """operator with polynomial coefficient functions -> {(i,j): c}; c_s(k) = sum_j c_(s+j),j ff(k,j)"""
    out = {}
    for s, f in Op.items():
        assert f.d == ONE, "not a differential operator with Laurent coefficients"
        p = f.n; d = p.degree()
        vals = [p(fmpq(t)) for t in range(d + 1)]
        for j in range(d + 1):                       # forward differences at 0: Delta^j p(0) / j!
            dj = sum((-1) ** (j - r) * comb(j, r) * vals[r] for r in range(j + 1))
            fac = 1
            for q in range(2, j + 1): fac *= q
            if dj != 0: out[(s + j, j)] = dj / fac
    return out
def ell(T): return max(2 * j - i for (i, j) in T)
def face(T):
    l = ell(T); co = {}
    for (i, j), c in T.items():
        if 2 * j - i == l: co[j] = c
    return l, fmpq_poly([co.get(j, 0) for j in range(max(co) + 1)])
SIGV = oadd(V, omul(UI, UI))                          # sigma(v) = v + u^-2
def sigma_normal(T):
    out = {}
    for (i, j), c in T.items():
        term = omul(opow(U, i) if i >= 0 else opow(UI, -i), opow(SIGV, j))
        out = oadd(out, term, c)
    return out

print("Part 1: Weyl algebra, generators, gauge (field Q)")
check("[v,u] = 1", oeq(ocomm(V, U), ID))
check("[v + u^-2, u] = 1 (sigma respects the relation)", oeq(ocomm(SIGV, U), ID))
Y = oscale(V, -1)                                      # y = -v, K = u
A_ = U
B_ = omul(Y, omul(U, U))                               # y K^2
C_ = oadd(oadd(omul(omul(Y, Y), omul(U, U)), omul(Y, U), 2), Y)   # y^2 K^2 + 2 y K + y
check("B = yK^2 = -u^2 v - 2u", to_normal(B_) == {(2, 1): fmpq(-1), (1, 0): fmpq(-2)})
check("C = y^2K^2 + 2yK + y = u^2 v^2 + (2u-1) v", to_normal(C_) == {(2, 2): fmpq(1), (1, 1): fmpq(2), (0, 1): fmpq(-1)})
SB = oadd(oscale(omul(omul(U, U), SIGV), -1), U, -2)
SC = oadd(omul(omul(U, U), omul(SIGV, SIGV)), omul(oadd(oscale(U, 2), ID, -1), SIGV))
check("sigma(B) = B - 1", oeq(SB, oadd(B_, ID, -1)))
check("sigma(C) = u^2 v^2 + (2u+1) v", to_normal(SC) == {(2, 2): fmpq(1), (1, 1): fmpq(2), (0, 1): fmpq(1)})
check("[A,B] = A^2 (sanity)", oeq(ocomm(A_, B_), omul(A_, A_)))

GENS = [A_, B_, C_]; SGENS = [U, SB, SC]
def rand_R0(maxlen=3, terms=3):
    T = {}; S = {}
    for _ in range(terms):
        w = ID; sw = ID
        for _ in range(random.randint(1, maxlen)):
            g = random.randrange(3); w = omul(w, GENS[g]); sw = omul(sw, SGENS[g])
        c = random.randint(-3, 3)
        if c: T = oadd(T, w, c); S = oadd(S, sw, c)
    return T, S
def strip0(N): return {k: v for k, v in N.items() if k != (0, 0)}

print("Part 2: embedding Phi (u -> xi^-1, v -> xi^2 x), Lemmas 3.1-3.4")
X = {1: RF(ONE)}; XI = {-1: RF(K1)}; XII = {1: RF(ONE, fmpq_poly([1, 1]))}
check("xi xi^-1 = xi^-1 xi = 1 on generic monomials", oeq(omul(XI, XII), ID) and oeq(omul(XII, XI), ID))
check("[xi, x] = 1", oeq(ocomm(XI, X), ID))
PU = XII; PV = omul(omul(XI, XI), X)
check("Lemma 3.1: [Phi v, Phi u] = 1", oeq(ocomm(PV, PU), ID))
check("Phi(v) = x xi^2 + 2 xi", oeq(PV, oadd(omul(X, omul(XI, XI)), XI, 2)))
def Phi(T):
    out = {}
    for (i, j), c in T.items():
        term = omul(opow(PU, i) if i >= 0 else opow(XI, -i), opow(PV, j))
        out = oadd(out, term, c)
    return out
def sym_order_lead(Op):
    o = max(f.deg() for f in Op.values()); co = {}
    for s, f in Op.items():
        if f.deg() == o: co[s + o] = f.lead()
    assert min(co) >= 0
    return o, fmpq_poly([co.get(i, 0) for i in range(max(co) + 1)])
ok = True; okpoly = True
for _ in range(40):
    T = {(random.randint(-4, 5), random.randint(0, 4)): fmpq(random.randint(1, 5)) for _ in range(4)}
    l, fc = face(T); o, lc = sym_order_lead(Phi(T))
    ok &= (o == l and lc == fc)
check("Lemma 3.3: ord Phi(T) = l(T), leading coefficient = face (40 random elements of A_loc)", ok)
ok = True
for _ in range(15):
    S = {(random.randint(-3, 3), random.randint(0, 3)): fmpq(random.randint(1, 4)) for _ in range(3)}
    T = {(random.randint(-3, 3), random.randint(0, 3)): fmpq(random.randint(1, 4)) for _ in range(3)}
    ST = to_normal(omul(from_normal(S), from_normal(T)))
    ok &= oeq(Phi(ST), omul(Phi(S), Phi(T)))
check("Phi(S T) = Phi(S) Phi(T) with S T normally ordered on the Weyl side first (15 random pairs)", ok)
ok = True
for _ in range(30):
    T = {(random.randint(-4, 5), random.randint(0, 4)): fmpq(random.randint(1, 5)) for _ in range(4)}
    l, fc = face(T); sT = to_normal(sigma_normal(T)); ls, fs = face(sT)
    ok &= (l == ls and fs == fc(fmpq_poly([1, 1])))
    o, lc = sym_order_lead(Phi(sT)); ok &= (o == l and lc == fc(fmpq_poly([1, 1])))
check("Lemma 3.4(b) and 3.2 on leading terms: l(sigma T) = l(T), face(sigma T)(x) = face(T)(x+1) (30 random elements of A_loc)", ok)

print("Part 3: R_0 = <A,B,C> inside R_sigma; Lemma 4.2; Lemma 4.1")
xp = fmpq_poly([0, 1]); xm1 = fmpq_poly([-1, 1])
ok1 = ok2 = True; n = 0; sample = []
while n < 40:
    T, S = rand_R0()
    NT = strip0(to_normal(T)) if T else {}
    if not NT: continue
    n += 1
    NS = to_normal(S)
    ok1 &= all(i >= 0 for (i, j) in NT) and all(i >= 0 for (i, j) in NS)
    ok1 &= (NS == to_normal(sigma_normal(to_normal(T))))          # sigma as a ring map agrees with sigma on normal forms
    l, fc = face(NT)
    if l >= 1:
        e = (l + 1) // 2
        ok2 &= (fc % (xp ** e * xm1 ** e) == ZERO)
    sample.append((T, NT, l, fc))
check("R_0 subset A and sigma(R_0) subset A (40 random elements, words of length <= 3)", ok1)
check("Lemma 4.2: (x(x-1))^ceil(l/2) divides the face (same elements, l >= 1)", ok2)
ok = True; cnt = 0
for _ in range(60):
    (P, NP, l, F), (Q, NQ, lp, G) = random.choice(sample), random.choice(sample)
    br = ocomm(Q, P)
    if not br: continue
    NB = to_normal(br)
    ok &= min(i - 2 * j for (i, j) in NB) >= -(l + lp) + 1
    part = {}
    for (i, j), c in NB.items():
        if 2 * j - i == l + lp - 1: part[j] = c
    top = fmpq_poly([part.get(j, 0) for j in range(max(part) + 1)]) if part else ZERO
    ok &= (top == lp * G * F.derivative() - l * G.derivative() * F)
    cnt += 1
check("Lemma 4.1 / (S3): the part of [Q,P] of corrected order l+l'-1 has face l' G F' - l G' F, nothing above (%d random pairs in R_0)" % cnt, ok)

print("Part 4: Corollary D (Euclid reduction), illustration on elements of R_0")
ok = True; cnt = 0
for (P, NP, l, F) in sample[:12]:
    if l < 1: continue
    for q in (2, 3):
        Pq = opow(P, q); NPq = strip0(to_normal(Pq))
        lq, Fq = face(NPq)
        ok &= (lq == q * l and Fq == F ** q)
        # a "Q" with the same face as beta*P^q plus lower terms: the reduction step lowers the corrected order
        (L, NL, ll, FL) = random.choice(sample)
        if ll < q * l:
            Qop = oadd(oscale(Pq, 5), L); NQ = strip0(to_normal(Qop)); lQ, GQ = face(NQ)
            ok &= (lQ == q * l and GQ == 5 * F ** q)
            red = strip0(to_normal(oadd(Qop, Pq, -5)))
            ok &= (not red) or ell(red) < q * l
            cnt += 1
check("face(P^q) = face(P)^q, l(P^q) = q l(P); Q - (beta/alpha^q) P^q has smaller corrected order (%d cases)" % cnt, ok and cnt > 0)
# arithmetic of Corollary D: orders with no proper divisor >= 3, and the list of reduced pairs up to 18
from math import gcd
bad = [l for l in range(1, 31) if not any(l % d == 0 for d in range(3, l))]
check("orders in 1..30 without a proper divisor >= 3: %s (= 1, 4 and the primes)" % bad,
      bad == [1, 2, 3, 4, 5, 7, 11, 13, 17, 19, 23, 29])
red = [(a, b) for b in range(1, 19) for a in range(1, b) if gcd(a, b) >= 3 and a // gcd(a, b) >= 2]
check("reduced order pairs (gp, gq), g >= 3, p, q >= 2 coprime, up to 18: %s" % red,
      red == [(6, 9), (8, 12), (9, 12), (6, 15), (9, 15), (10, 15), (12, 15), (12, 16), (12, 18), (15, 18)] or
      sorted(red) == sorted([(6, 9), (6, 15), (8, 12), (9, 12), (9, 15), (10, 15), (12, 15), (12, 16), (12, 18), (15, 18)]))

print("PASS indep_global" if not FAILS else "FAIL indep_global: " + '; '.join(FAILS))
sys.exit(0 if not FAILS else 1)
