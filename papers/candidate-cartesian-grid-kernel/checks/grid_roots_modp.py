"""Independent check of Section 6 (complex square grid of n-th roots of unity), done over F_p.

For a prime p = 1 mod n the n-th roots of unity are in F_p.  We compute dim(K_d/U_d) for the two axes both equal to
mu_n, at d = n+1 and d = n+2, and for random node sets (not cosets of mu_n) at d = 2n-1 and 2n.
Since rank over F_p <= rank over Q(zeta_n), dim ker_p >= dim ker_char0.  A value equal to the claimed one,
which is also a lower bound in char 0 (additive part, resp. the explicit witness x y (x^n - y^n)),
sandwiches the char-0 value.  Claim: dim(K_{n+1}/U_{n+1}) = 0, dim(K_{n+2}/U_{n+2}) = 1; for non-polygon axes the
real/generic values 2n-1 -> 0 and 2n -> n-1.   Prints PASS/FAIL.
"""
import sys, random
from itertools import combinations, product
from flint import nmod_mat

random.seed(4)


def monos(d):
    return [(a, e - a) for e in range(d + 1) for a in range(e + 1)]


def dims(P, nodesx, nodesy, d):
    mons = monos(d)
    rows = []
    for x in nodesx:
        for y in nodesy:
            r0, r1 = [], []
            for a, b in mons:
                r0.append(pow(x, a, P) * pow(y, b, P) % P)
                r1.append(a * b * pow(x, a - 1, P) * pow(y, b - 1, P) % P if a and b else 0)
            rows.append(r0); rows.append(r1)
    nc = len(mons)
    M = nmod_mat(len(rows), nc, [v for r in rows for v in r], P)
    kernel = nc - M.rank()
    keep = [t for t, (a, b) in enumerate(mons) if a == 0 or b == 0]
    Ma = nmod_mat(len(rows), len(keep), [r[t] for r in rows for t in keep], P)
    additive = len(keep) - Ma.rank()
    return kernel - additive


def find_prime(n):
    P = 10007
    while True:
        if all(P % q for q in range(2, int(P ** 0.5) + 1)) and (P - 1) % n == 0:
            return P
        P += 1


ok = True
for n in (3, 4, 5, 6, 7):
    P = find_prime(n)
    g = next(g for g in range(2, P) if all(pow(g, (P - 1) // q, P) != 1 for q in range(2, P) if (P - 1) % q == 0 and all(q % r for r in range(2, q))))
    z = pow(g, (P - 1) // n, P)
    mu = [pow(z, k, P) for k in range(n)]
    a = dims(P, mu, mu, n + 1); b = dims(P, mu, mu, n + 2)
    # affine image of the polygon on each axis (still a regular polygon)
    mu2 = [(3 * u + 5) % P for u in mu]; mu3 = [(7 * u - 2) % P for u in mu]
    a2 = dims(P, mu2, mu3, n + 1); b2 = dims(P, mu2, mu3, n + 2)
    good = (a, b, a2, b2) == (0, 1, 0, 1)
    ok &= good
    print(f"n={n}, p={P}: mu_n x mu_n: dims at n+1, n+2 = {a}, {b}; affine images: {a2}, {b2}  {'ok' if good else 'MISMATCH'}")
    # non-polygon axes
    while True:
        A = random.sample(range(P), n); B = random.sample(range(P), n)
        break
    c = dims(P, A, B, 2 * n - 1); e = dims(P, A, B, 2 * n)
    good2 = (c, e) == (0, n - 1)
    ok &= good2
    print(f"   random nodes mod p: dims at 2n-1, 2n = {c}, {e}; generic claim 0, {n-1}  {'ok' if good2 else 'MISMATCH'}")
    # one axis polygon, the other not: threshold is not n+2
    f1 = dims(P, mu, B, n + 2)
    print(f"   mu_n x random: dim at n+2 = {f1} (expected 0: both axes must be polygons)")
    ok &= (f1 == 0)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
