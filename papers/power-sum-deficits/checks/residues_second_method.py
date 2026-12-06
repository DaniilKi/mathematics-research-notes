"""Second, structurally different recomputation of Theorem 5 (gcd) and Theorem 6 (residues).

(1) gcd: G_s = gcd(L_1..L_s) is recomputed prime by prime from the p-adic valuations of L_k itself
    (valuations via Legendre's formula on the factorial product k! L_k = m(m+1)...(m+k-1)), and compared with
    m / gcd(m, lcm(1..s)); m <= 300, s <= 60.  (The earlier script used Python's gcd of binomials.)
(2) residues: for 3 <= n <= 8, 2 <= m <= 20, every *combinatorially admissible* family of depths
    (k_1 >= ... >= k_r >= 1 with k_i + k_j <= n-1 for all i != j, sum L_{k_i} <= N, and the origin k=n only alone)
    is enumerated by depth-first search (counts capped at G_h, which cannot change the residue set because every
    smaller count is also admissible), the residues of D = sum L_{k_i} modulo G_h are collected and compared with
    Theorem 6: {0} u {L_k mod G_h : h < k <= n}.  The cap argument: b copies of depth k contribute b L_k and
    G_h | L_k for k <= h, so only b mod G_h matters for k <= h.
Prints parameters and PASS/FAIL; exit code non-zero on failure."""
import sys
from math import comb, gcd, lcm


def L(m, k):
    return comb(m + k - 1, k)


def vp_fact(p, k):
    v, q = 0, p
    while q <= k:
        v += k // q
        q *= p
    return v


def vp_int(p, x):
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def primes_upto(x):
    return [p for p in range(2, x + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def vp_L(p, m, k):
    # v_p(L_k) = sum_{i<k} v_p(m+i) - v_p(k!)
    return sum(vp_int(p, m + i) for i in range(k)) - vp_fact(p, k)


def check_gcd(M=300, S=60):
    for m in range(1, M + 1):
        ps = [p for p in primes_upto(m + S)]
        for s in range(1, S + 1):
            # G_s via valuations
            g = 1
            for p in ps:
                v = min(vp_L(p, m, k) for k in range(1, s + 1))
                g *= p ** v
            want = m // gcd(m, lcm(*range(1, s + 1)))
            if g != want:
                print("FAIL gcd", m, s, g, want)
                return False
    return True


def residues_enum(n, m):
    N = L(m, n)
    h = (n - 1) // 2
    Gh = 0
    for k in range(1, h + 1):
        Gh = gcd(Gh, L(m, k))
    depths = list(range(1, n))  # depth n handled separately (origin alone)
    res = set()

    def dfs(idx, chosen_max_pair, total, cur):
        # chosen: list cur of depths nonincreasing; admissible check is incremental
        res.add(total % Gh)
        for k in range(idx, 0, -1):
            if k > n - 1:
                continue
            # pairwise condition with all chosen
            if any(k + c > n - 1 for c in cur):
                continue
            if total + L(m, k) > N:
                continue
            # cap: copies of depth k <= h beyond Gh add nothing: skip if already Gh copies
            if k <= h and cur.count(k) >= Gh:
                continue
            cur.append(k)
            dfs(k, None, total + L(m, k), cur)
            cur.pop()

    dfs(n - 1, None, 0, [])
    res.add(L(m, n) % Gh)  # the origin alone
    return res, Gh, h


def check_res(nmax=8, mmax=20):
    for n in range(3, nmax + 1):
        for m in range(2, mmax + 1):
            res, Gh, h = residues_enum(n, m)
            want = {0} | {L(m, k) % Gh for k in range(h + 1, n + 1)}
            if res != want:
                print("FAIL residues", n, m, sorted(res), sorted(want))
                return False
    return True


def main():
    print("parameters: gcd check m<=300, s<=60; residue check 3<=n<=8, 2<=m<=20")
    ok1 = check_gcd()
    print("gcd via p-adic valuations of L_k:", "ok" if ok1 else "FAIL")
    ok2 = check_res()
    print("residue sets by depth-first enumeration of admissible families:", "ok" if ok2 else "FAIL")
    if ok1 and ok2:
        print("PASS residues_second_method")
        sys.exit(0)
    print("FAIL residues_second_method")
    sys.exit(1)


main()
