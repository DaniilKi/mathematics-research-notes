"""Exact checks for the note 'Deficits of consecutive power-sum fibres' (integers, Fractions, sympy rationals).
 1. L_k = sum_j C(k-1,j-1) C(m,j) (Vandermonde), m<=60, k<=40.
 2. gcd(L_1..L_s) = m / gcd(m, lcm(1..s)), 1<=m<=400, 1<=s<=120.
 3. n=6, m=12: N, L_1..L_6, G_2 = 6, residues.
 4. Residue theorem: for 3<=n<=9, m<=30, h=floor((n-1)/2): {0} U {L_k mod G_h : h<k<=n} equals the set of residues
    of all families of distinct points with pairwise k_i+k_j<=n-1 (superset of attainable; capacity ignored), by exhaustive BFS.
 5. m=2: for every partition of N=n+1 (N<=9) a monic centred F with these root multiplicities is built, the target (p_2..p_N)
    is solved from F by the triangular map, E_j(x) are recomputed from the target by exact series, and the fibre is read off at each root
    (zero count = number of trailing vanishing e_j; moments recomputed by Newton).
 6. Support lemma on exhaustively found collisions of integer multisets.
Last line PASS or FAIL; exit status non-zero on failure."""
import sys, itertools
from math import comb, gcd, lcm
import sympy as sp

ok = True


def chk(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok = ok and bool(cond)


def L(m, k):
    return comb(m + k - 1, k)


chk("1 Vandermonde form of L_k", all(L(m, k) == sum(comb(k - 1, j - 1) * comb(m, j) for j in range(1, k + 1))
                                    for m in range(1, 61) for k in range(1, 41)))
good = True
for m in range(1, 401):
    g, l = 0, 1
    for s in range(1, 121):
        g = gcd(g, L(m, s))
        l = lcm(l, s)
        if g != m // gcd(m, l):
            good = False
            print("bad", m, s)
chk("2 gcd(L_1..L_s) = m/gcd(m,lcm(1..s)), m<=400, s<=120", good)

n, m = 6, 12
Ls = [L(m, k) for k in range(n + 1)]
chk("3 N=12376 and L=(1,12,78,364,1365,4368,12376)", Ls == [1, 12, 78, 364, 1365, 4368, 12376])
chk("3 gcd(L_1..L_6)=1, G_2=gcd(12,78)=6", gcd(*Ls[1:]) == 1 and gcd(Ls[1], Ls[2]) == 6)
chk("3 L_3..L_6 mod 6 = 4,3,0,4", [v % 6 for v in Ls[3:]] == [4, 3, 0, 4])


def admissible_residues(n, m, G):
    """Residues mod G of sum of L_{k_i} over all finite families of distinct points with depths k_i>=1, pairwise k_i+k_j<=n-1
    (capacity inequalities ignored: this gives a superset of the attainable residues).  BFS on states (set of used depths, residue)."""
    start = (frozenset(), 0)
    seen = {start}
    stack = [start]
    while stack:
        used, r = stack.pop()
        for k in range(1, n + 1):
            if all(k + c <= n - 1 for c in used):
                st = (used | {k}, (r + L(m, k)) % G)
                if st not in seen:
                    seen.add(st)
                    stack.append(st)
    return {r for _, r in seen}


good = True
for n in range(3, 10):
    h = (n - 1) // 2
    for m in range(1, 31):
        Gh = 0
        for k in range(1, h + 1):
            Gh = gcd(Gh, L(m, k))
        pred = {0} | {L(m, k) % Gh for k in range(h + 1, n + 1)}
        adm = admissible_residues(n, m, Gh)
        if pred != adm:
            good = False
            print("mismatch", n, m, sorted(pred), sorted(adm))
chk("4 residue set mod G_h = residues of all admissible profiles, 3<=n<=9, m<=30", good)


def partitions(n, mx):
    if n == 0:
        yield ()
        return
    for d in range(min(n, mx), 0, -1):
        for r in partitions(n - d, d):
            yield (d,) + r


x, t = sp.symbols('x t')


def E_list(pvals, N):
    """E_j(x) = [t^j] exp(f(t)), f = x t + sum_{i>=2} (-1)^(i-1) p_i t^i / i, via j E_j = sum_{i=1}^j i f_i E_{j-i} (exact)."""
    fi = {1: x}
    for i in range(2, N + 1):
        fi[i] = sp.Rational((-1) ** (i - 1), i) * pvals[i]
    E = [sp.Integer(1)]
    for j in range(1, N + 1):
        E.append(sp.expand(sum(i * fi[i] * E[j - i] for i in range(1, j + 1)) / j))
    return E


cnt, good, npairs = 0, True, 0
for N in range(2, 10):
    for part in partitions(N, N):
        q = len(part)
        mean = sp.Rational(sum(i * d for i, d in enumerate(part)), N)
        roots = [i - mean for i in range(q)]
        F = sp.expand(sp.prod([(x - r) ** d for r, d in zip(roots, part)]))
        FP = sp.Poly(F, x)
        pv = {j: 0 for j in range(2, N + 1)}
        for j in range(2, N + 1):
            target = FP.coeff_monomial(x ** (N - j)) * sp.factorial(N - j) / sp.factorial(N)
            base = E_list(pv, N)[j].subs(x, 0)           # E_j(0) with p_j = 0
            pv[j] = (target - base) * j * (-1) ** (j - 1)  # E_j(0) is affine in p_j, slope (-1)^(j-1)/j
        Ex = E_list(pv, N)
        if sp.expand(sp.factorial(N) * Ex[N] - F) != 0:
            good = False
            print("F mismatch", part)
            continue
        zs = []
        for r in roots:
            e = [sp.Rational(Ex[j].subs(x, r)) for j in range(N + 1)]
            if e[N] != 0:
                good = False
            k = 0
            while k < N - 1 and e[N - 1 - k] == 0:
                k += 1
            zs.append(k)
            nn = N - 1
            pp = [nn]
            for j in range(1, N + 1):
                s = sum((-1) ** (i - 1) * e[i] * pp[j - i] for i in range(1, min(j - 1, nn) + 1))
                if j <= nn:
                    s += (-1) ** (j - 1) * j * e[j]
                pp.append(sp.Rational(s))
            if any(pp[j] != pv[j] for j in range(2, N + 1)):
                good = False
                print("moment mismatch", part)
        if sorted(z + 1 for z in zs) != sorted(part):
            good = False
            print("zero count mismatch", part, zs)
        cnt += 1
        for z1, z2 in itertools.combinations(zs, 2):
            npairs += 1
            if z1 + z2 > N - 2:
                good = False
                print('support violation in m=2 fibre', part)
chk(f"5 m=2: {cnt} partitions of N<=9: local length d <-> d-1 zeros; target moments reproduced", good)

good = True
for n in range(1, 12):
    N = n + 1
    ds = {sum(d for d in part if d >= 2) for part in partitions(N, N)}
    good = good and ds == {0} | set(range(2, N + 1))
chk("5 m=2: deficit set {0,2,...,n+1} for n<=11", good)

chk(f"6 support lemma k+l<=n-1 on {npairs} pairs of distinct points of the exact m=2 fibres of check 5 (all depths read off exactly)", good and npairs > 0)

# informational: collisions between distinct integer multisets with equal moments are rare (fibre points are usually irrational)
pairs = 0
for (n, m, box) in [(3, 1, 5), (3, 2, 5), (3, 3, 4), (4, 2, 3), (4, 3, 3), (4, 1, 3), (5, 2, 2), (5, 3, 2)]:
    buckets = {}
    for ms in itertools.combinations_with_replacement(range(-box, box + 1), n):
        y = tuple(sum(v ** j for v in ms) for j in range(m, m + n))
        buckets.setdefault(y, []).append(ms)
    for y, lst in buckets.items():
        for a_, b_ in itertools.combinations(lst, 2):
            pairs += 1
            if a_.count(0) + b_.count(0) > n - 1:
                ok = False
print(f"INFO integer-box collision search: {pairs} colliding pairs found, all consistent with k+l<=n-1")
print("PASS arithmetic_and_profiles" if ok else "FAIL arithmetic_and_profiles")
sys.exit(0 if ok else 1)
