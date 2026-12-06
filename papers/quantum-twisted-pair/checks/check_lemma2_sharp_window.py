"""ROUND 2 (new): derived from check_lemma1_lemma2_window.py (same arithmetic, Part B only, chosen J). Tests the conjecture that the lowest level of R_q cap {Y-degree <= J} is exactly -floor(J/3) (sharp Lemma 2: Y-degree >= 3k) in the window J in JS at q = 2. EVIDENCE ONLY, not a proof.
Original doc: Independent computational rebuild of Lemma 1 and Lemma 2 (and of the level bound b(J)) by linear algebra.

Own arithmetic in D_q (dict {(l,j): coeff}, product (l,j)(l',j') = q^(j l') (l+l', j+j')), over Q(zeta_n) or Q.
NOT used: the closed formula v^j = c_j u^-j G_j(Y) of Lemma 1.  Instead v^j is computed by repeated multiplication by
v = u^-1 (Y + theta), and the span of the images u^i v^j (i - j = l) is computed by Gaussian elimination.

Part A (Lemma 1): for each level l in [-LMAX, 3] and Y-degree bound D: rank of the images {u^i v^j : i - j = l, j <= D}
   (injectivity on this window), and equality of their span with G_{max(0,-l)} K[Y] cap {deg <= D}.
Part B (Lemma 2): the space R_q cap {Y-degree <= J, levels in [-J, J-1]} (constraints: the Lemma 1 criterion for L and for
   sigma L, linear in the coefficients).  Reports the lowest level occurring in it, b(J), and checks that b(J) = 0 for J <= 2
   and b(J) >= -floor((J-1)/2) (the bound of Lemma 2).  The actual values are printed for information.
Prints PASS / FAIL.  Run from the checks/ folder.
"""
import sys
from fractions import Fraction as Fr
import sympy as sp

src = open("check_operator_rep.py").read().split("ok = True\nfor n in range(2, 9):")[0]
ns = {}
exec(compile(src, "cor_head", "exec"), ns)
Cyc, setup, z = ns['Cyc'], ns['setup'], ns['z']


def lin_rank_and_span(rows, ncols):
    M = [list(r) for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        p = None
        for i in range(r, len(M)):
            if not M[i][c].iszero():
                p = i
                break
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = M[r][c].inv()
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and not M[i][c].iszero():
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    return M[:r], piv


def in_span(ech, piv, vec):
    v = list(vec)
    for row, c in zip(ech, piv):
        if not v[c].iszero():
            f = v[c]
            v = [a - f * b for a, b in zip(v, row)]
    return all(x.iszero() for x in v)


def nullspace(rows, ncols):
    ech, piv = lin_rank_and_span(rows, ncols)
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for f in free:
        vec = [Cyc(0)] * ncols
        vec[f] = Cyc(1)
        for row, c in zip(ech, piv):
            vec[c] = -row[f]
        basis.append(vec)
    return basis


def run(n, qv, LMAX=4, D=7, Jmax=6):
    setup(n)
    q = Cyc(z) if n else Cyc(qv)
    one, zero = Cyc(1), Cyc(0)
    qinv = one / q
    eps = one - q
    th = one / eps

    def qp(k):
        r = one
        for _ in range(abs(k)):
            r = r * (q if k >= 0 else qinv)
        return r

    def mul(A, B):
        r = {}
        for (a, i), c in A.items():
            for (b, j), e in B.items():
                k = (a + b, i + j)
                r[k] = r.get(k, zero) + c * e * qp(i * b)
        return {k: v for k, v in r.items() if not v.iszero()}

    U = {(1, 0): one}
    V = {(-1, 0): th, (-1, 1): one}          # v = u^-1 (Y + theta)
    ONE = {(0, 0): one}
    vu = mul(V, U)
    uv = mul(U, V)
    rel = dict(vu)
    for k, c in uv.items():
        rel[k] = rel.get(k, zero) - q * c
    rel[(0, 0)] = rel.get((0, 0), zero) - one
    assert all(c.iszero() for c in rel.values()), "relation fails in model"

    vpow = [ONE]
    for _ in range(D + LMAX + 1):
        vpow.append(mul(vpow[-1], V))
    upow = [ONE]
    for _ in range(D + 4):
        upow.append(mul(upow[-1], U))

    def G(k):
        g = {0: one}
        for i in range(k):
            r0 = th * qp(i)
            new = {}
            for d, c in g.items():
                new[d + 1] = new.get(d + 1, zero) + c
                new[d] = new.get(d, zero) + c * r0
            g = new
        return g

    okA = True
    for l in range(-LMAX, 4):
        rows = []
        for j in range(max(0, -l), D + 1):
            i = l + j
            elt = mul(upow[i], vpow[j])
            assert all(k[0] == l for k in elt) and max(k[1] for k in elt) == j
            rows.append([elt.get((l, d), zero) for d in range(D + 1)])
        ech, piv = lin_rank_and_span(rows, D + 1)
        inj = (len(ech) == len(rows))
        k0 = max(0, -l)
        good = inj and len(ech) == D + 1 - k0
        g = G(k0)
        for m in range(0, D + 1 - k0):
            vec = [zero] * (D + 1)
            for d, c in g.items():
                vec[d + m] = c
            good = good and in_span(ech, piv, vec)
        okA = okA and good
    print(f"  Part A  n={n or 'Q'} q={'zeta' if n else qv}: images of u^i v^j span exactly G_k K[Y] at every level in [-{LMAX},3] (D={D}); injective: {okA}")

    def sigma(A):
        r = {}
        for (l, j), c in A.items():
            pol = {0: one}
            for i in range(j):
                new = {}
                for k, v in pol.items():
                    new[k] = new.get(k, zero) + v
                    new[k + 1] = new.get(k + 1, zero) - v * eps * qp(-i)
                pol = new
            for k, v in pol.items():
                r[(l - k, j)] = r.get((l - k, j), zero) + c * v
        return r

    def divisibility_rows(elt_basis, levels_neg):
        """linear conditions 'G_k divides the coefficient polynomial at level -k' as rows over the unknown vector."""
        rows = []
        for k in levels_neg:
            g = G(k)
            gl = [g.get(d, zero) for d in range(k + 1)]
            maxdeg = max([jj for e in elt_basis for (ll, jj) in e if ll == -k] + [-1])
            if maxdeg < 0:
                continue
            red = {}
            for jj in range(maxdeg + 1):
                v = [zero] * (jj + 1)
                v[jj] = one
                for t in range(jj, k - 1, -1):
                    c = v[t]
                    if not c.iszero():
                        for d in range(k + 1):
                            v[t - k + d] = v[t - k + d] - c * gl[d]
                red[jj] = (v + [zero] * k)[:k]
            for d in range(k):
                row = []
                for e in elt_basis:
                    s = zero
                    for (ll, jj), c in e.items():
                        if ll == -k:
                            s = s + c * red[jj][d]
                    row.append(s)
                rows.append(row)
        return rows

    resB = {}
    okB = True
    for J in JS:
        lev = list(range(-J, J))
        mons = [(l, j) for l in lev for j in range(J + 1)]
        basis = [{m: one} for m in mons]
        sb = [sigma(e) for e in basis]
        rows = divisibility_rows(basis, range(1, J + 2)) + divisibility_rows(sb, range(1, 2 * J + 2))   # sigma L has levels down to -2J
        if rows:
            ns_ = nullspace(rows, len(mons))
        else:
            ns_ = [[Cyc(1) if a == b else Cyc(0) for a in range(len(mons))] for b in range(len(mons))]
        lowest = 0
        for vec in ns_:
            for c, (l, j) in zip(vec, mons):
                if not c.iszero():
                    lowest = min(lowest, l)
        resB[J] = (lowest, len(ns_))
        print(f"    J={J}: lowest level {lowest}, dim {len(ns_)}, floor(J/3) = {J // 3}", flush=True)
        if lowest != -(J // 3):
            okB = False
    print(f"  Part B  n={n or 'Q'}: lowest level of R_q cap {{Y-deg <= J}}, J=0..{Jmax}: "
          + ", ".join(f"J={J}:{resB[J][0]}" for J in resB) + f"   Lemma 2 bound respected: {okB}")
    return okB


JS = [int(a) for a in sys.argv[2:]] or [7, 8, 9]
if __name__ == "__main__":
    qq = Fr(sys.argv[1]) if len(sys.argv) > 1 else Fr(2)
    print("q =", qq, "J values", JS)
    ok = run(0, qq, LMAX=1, D=1, Jmax=0)
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)
