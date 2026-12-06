"""Independent certificate for Proposition 5 (ratio two, unit rows): D_s = s + floor((s-1)/3).

Written from the statement, with a different decision procedure from the earlier checker:
the earlier script evaluates the determinant of one chosen square minor per test; this one
computes the exact rank (mod p) of the whole coefficient matrix.

Reduction (re-derived here, see NOTES.md): for the chart l = X+Xi, m = X+2 Xi, unit row y_ij = 1,
and s <= deg F < 2s every solution has F = 1 + A(l)u(l) + A(m)v(m), deg u, deg v <= t = deg F - s,
and condition 3 reads, for 0 <= j <= J = floor((s+t)/2),
    sum_{h=0}^{t} A_{2j-h} (u_h + 2^j v_h) = -delta_{j0}.
Let M_t be the (J+1) x 2(t+1) matrix of this system, t0 = floor((s-1)/3).

  (a) degree s+t0 is attained   <=  rank_p M_{t0} = J+1  (full row rank, so solvable);
  (b) degree s+t0-1 is not      <=  rows 1..J of M_{t0-1} have rank_p = 2 t0 (full column
      rank, so u = v = 0 is forced, and row 0 then reads 0 = -1).
A rank over F_p is at most the rank over Q, so both certificates are valid over Q.
(Solvability is monotone in the degree, so (a) and (b) give D_s exactly; D_s >= s trivially.)

Usage: python ratio_two_rank.py S_MIN S_MAX [PRIME]   prints PASS/FAIL and a running checksum.
"""
import sys, hashlib
import numpy as np
from flint import nmod_mat, nmod_poly

P = int(sys.argv[3]) if len(sys.argv) > 3 else 1000000007
smin, smax = int(sys.argv[1]), int(sys.argv[2])
print(f"ratio two rank certificate, s in [{smin},{smax}], prime p={P}")


def coeffs_of_A(s):
    A = nmod_poly([1], P)
    for i in range(1, s + 1):
        A *= nmod_poly([-i, 1], P)
    return [int(A[n]) for n in range(s + 1)]


def matrix(Acoef, s, t, jlo):
    """rows j = jlo..J, columns [h=0..t unscaled | h=0..t scaled by 2^j]."""
    J = (s + t) // 2
    ext = np.zeros(2 * J + t + 3, dtype=np.int64)  # index n + t + 1 holds A_n, n in [-(t+1), 2J+1]
    off = t + 1
    for n, v in enumerate(Acoef):
        if n + off < len(ext):
            ext[n + off] = v
    rows = []
    pw = 1
    pows = []
    for j in range(J + 1):
        pows.append(pw)
        pw = pw * 2 % P
    for j in range(jlo, J + 1):
        base = [int(ext[2 * j - h + off]) if 0 <= 2 * j - h + off < len(ext) else 0 for h in range(t + 1)]
        rows.append(base + [(pows[j] * b) % P for b in base])
    return rows, J


def rank_mod(rows):
    import time
    nr, nc = len(rows), len(rows[0])
    flat = [v for r in rows for v in r]
    for attempt in range(30):          # the machine is shared; retry on transient memory pressure
        try:
            return nmod_mat(nr, nc, flat, P).rank()
        except MemoryError:
            time.sleep(10)
    raise MemoryError("persistent")


ok = True
digest = hashlib.sha256()
for s in range(smin, smax + 1):
    Ac = coeffs_of_A(s)
    t0 = (s - 1) // 3
    rows, J = matrix(Ac, s, t0, 0)
    ra = rank_mod(rows)
    good_a = (ra == J + 1)
    good_b = True
    rb = -1
    if t0 >= 1:
        rows, J2 = matrix(Ac, s, t0 - 1, 1)
        rb = rank_mod(rows)
        good_b = (rb == 2 * t0)
    else:
        # t0 = 0: nothing between degree s-1 and s to certify except D_s >= s (constant forced)
        pass
    digest.update(f"{s},{ra},{rb};".encode())
    if not (good_a and good_b):
        ok = False
        print(f"FAIL at s={s}: rank(M_t0)={ra} (need {J+1}), rank homogeneous part={rb} (need {2*t0})")
    if s % 100 == 0 or s == smax:
        print(f"  s={s}: ok so far={ok}", flush=True)
print(f"checksum sha256 over (s, rankA, rankB): {digest.hexdigest()}")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
