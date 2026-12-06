"""Independent rebuild of Theorem 1(b): local length L_k at a point of depth k, by a method different from fibre_exact.py.

Method (no saturation, no stratum coordinates): for a target y = moments of an integer multiset, take the
fibre algebra A = Q[e_1..e_n]/(p_{m+j}(e) - y_j) (Groebner basis, grevlex, sympy), build the multiplication
matrices M_j of e_j on the standard-monomial basis (exact rationals), a random integer combination
T = sum c_j M_j, and for every integer multiset P in the box with the same moments compute the dimension of the
generalised eigenspace of T at lambda = sum c_j e_j(P)  (= nullity of (T - lambda)^N, python-flint fmpq_mat).
Two different random c are used; the dimensions must agree and equal L_{depth(P)} = C(m+depth-1, depth).
Also checks dim A = N, and that the sum of the local lengths of the rational points found is <= N.
Prints parameters; ends PASS/FAIL; exit code non-zero on failure."""
import sys, itertools, random, time
from math import comb
import sympy as sp
from sympy import groebner, Poly, QQ
from flint import fmpq_mat, fmpq

random.seed(20261206)


def newton_powers(e, upto):
    r = len(e)
    E = [1] + list(e)
    p = [r]
    for j in range(1, upto + 1):
        s = 0
        for i in range(1, min(j - 1, r) + 1):
            s += (-1) ** (i - 1) * E[i] * p[j - i]
        if j <= r:
            s += (-1) ** (j - 1) * j * E[j]
        p.append(sp.expand(s))
    return p


def esym_vals(ms):
    n = len(ms)
    e = [1] + [0] * n
    for x in ms:
        for j in range(n, 0, -1):
            e[j] += x * e[j - 1]
    return e[1:]


def standard_monomials(lms, n):
    def divisible(mon):
        return any(all(mon[i] >= lm[i] for i in range(n)) for lm in lms)
    seen = set()
    stack = [tuple([0] * n)]
    while stack:
        mon = stack.pop()
        if mon in seen or divisible(mon):
            continue
        seen.add(mon)
        if sum(mon) > 500:
            raise RuntimeError("infinite")
        for i in range(n):
            nm = list(mon)
            nm[i] += 1
            stack.append(tuple(nm))
    return sorted(seen)


def mult_matrices(n, m, y):
    es = sp.symbols(f'e1:{n+1}')
    p = newton_powers(list(es), m + n - 1)
    eqs = [sp.expand(p[m + j] - y[j]) for j in range(n)]
    G = groebner(eqs, *es, order='grevlex', domain=QQ)
    lms = [Poly(g, *es).monoms(order='grevlex')[0] for g in G.exprs]
    basis = standard_monomials(lms, n)
    idx = {b: i for i, b in enumerate(basis)}
    Nn = len(basis)
    mats = []
    for j in range(n):
        M = [[fmpq(0)] * Nn for _ in range(Nn)]
        for col, mon in enumerate(basis):
            expr = es[j] * sp.Mul(*[es[i] ** mon[i] for i in range(n)])
            _, rem = G.reduce(expr)
            if rem == 0:
                continue
            for mm, c in Poly(rem, *es).terms():
                M[idx[mm]][col] = fmpq(int(c.p), int(c.q))
        mats.append(fmpq_mat(Nn, Nn, [x for r in M for x in r]))
    return Nn, mats


def nullity_power(T, lam, Nn):
    I = fmpq_mat(Nn, Nn, [fmpq(1) if i == j else fmpq(0) for i in range(Nn) for j in range(Nn)])
    A = T - I * lam
    return Nn - (A ** Nn).rank()


CASES = [(2, 3, 3), (2, 7, 3), (3, 2, 2), (3, 3, 2), (3, 4, 2), (3, 5, 1), (4, 2, 2), (4, 3, 1), (4, 4, 1),
         (5, 2, 1), (5, 3, 1)]


def main():
    cases = CASES
    if len(sys.argv) > 1 and sys.argv[1] == "quick":
        cases = CASES[:5]
    ok = True
    npts = 0
    byd = {}
    print("parameters: (n,m,box) =", cases)
    for (n, m, box) in cases:
        t0 = time.time()
        N = comb(m + n - 1, n)
        ents = list(range(-box, box + 1))
        byy = {}
        for ms in itertools.combinations_with_replacement(ents, n):
            y = tuple(sum(x ** j for x in ms) for j in range(m, m + n))
            byy.setdefault(y, []).append(ms)
        ncheck = 0
        for y, pts in byy.items():
            Nn, mats = mult_matrices(n, m, list(y))
            if Nn != N:
                ok = False
                print("FAIL dim", n, m, y, Nn, N)
            cs = [[random.randint(-10**6, 10**6) for _ in range(n)] for _ in range(2)]
            Ts = []
            for c in cs:
                T = mats[0] * c[0]
                for j in range(1, n):
                    T = T + mats[j] * c[j]
                Ts.append(T)
            total = 0
            for ms in pts:
                ev = esym_vals(ms)
                d = sum(1 for x in ms if x == 0)
                dims = []
                for c, T in zip(cs, Ts):
                    lam = sum(c[j] * ev[j] for j in range(n))
                    dims.append(nullity_power(T, fmpq(lam), Nn))
                want = comb(m + d - 1, d)
                if not (dims[0] == dims[1] == want):
                    ok = False
                    print("FAIL", (n, m), ms, "depth", d, "dims", dims, "want", want)
                total += want
                ncheck += 1
                nz = [x for x in ms if x != 0]
                rep = len(nz) != len(set(nz))
                byd[(d, rep)] = byd.get((d, rep), 0) + 1
            if total > N:
                ok = False
                print("FAIL total", n, m, y, total, N)
        npts += ncheck
        print(f"n={n} m={m} box=[-{box},{box}] N={N} targets={len(byy)} points checked={ncheck} "
              f"time={time.time()-t0:.1f}s")
        sys.stdout.flush()
    print("points checked in total:", npts)
    print("by (depth, has repeated nonzero root):", sorted(byd.items()))
    print("PASS local_length_eigen" if ok else "FAIL local_length_eigen")
    sys.exit(0 if ok else 1)


main()
