"""Independent verifier for the integral certificates of note 12 (prime-power lifts of a Weyl pair).

Different method from rring.py (original verifier, copied in orig/): no normal ordering formula.
Operators sum c_ij u^i v^j (v = d/du) are treated as operators on Z[u]: the row of shift s is the
integer-valued function e_s(n) = sum_{i-j=s} c_ij * n(n-1)...(n-j+1) (action on u^n -> u^(n+s)).
Composition uses (Q P)_s(n) = sum_{s2} q_{s-s2}(n+s2) p_{s2}(n).  The coefficients of the bracket are
recovered from the values e_s(0..J) by Newton forward differences:  c_{s+j,j} * j! = Delta^j e_s (0).
We then require  [Q,P] - 1  == 0 mod p^k  coefficientwise (Delta^j e_s(0) divisible by j! * p^k).
Exact integer arithmetic only.
"""
import json, sys
from math import comb, factorial
from pathlib import Path
HERE = Path(__file__).resolve().parent

def rows_of(op):
    rows = {}
    for (i, j), c in op.items():
        rows.setdefault(i - j, []).append((j, c))
    return rows

def ff(n, j):
    r = 1
    for k in range(j):
        r *= (n - k)
    return r

def row_value(rows, s, n):
    return sum(c * ff(n, j) for j, c in rows.get(s, ()))

def comp_row(Qr, Pr, s, n):
    """(Q P)_s(n) = sum_{s2} q_{s-s2}(n+s2) p_{s2}(n)."""
    tot = 0
    for s2 in Pr:
        if (s - s2) in Qr:
            tot += row_value(Qr, s - s2, n + s2) * row_value(Pr, s2, n)
    return tot

def bracket_error_coeffs(Q, P, maxj):
    """integers Delta^j E_s(0) for E = [Q,P] - 1, all shifts s that can occur, j = 0..maxj."""
    Qr, Pr = rows_of(Q), rows_of(P)
    shifts = {a + b for a in Qr for b in Pr}
    out = {}
    for s in sorted(shifts):
        vals = []
        for n in range(maxj + 1):
            e = comp_row(Qr, Pr, s, n) - comp_row(Pr, Qr, s, n) - (1 if s == 0 else 0)
            vals.append(e)
        for j in range(maxj + 1):
            d = sum((-1) ** (j - k) * comb(j, k) * vals[k] for k in range(j + 1))
            if d:
                out[(s, j)] = d
    return out

def check(label, p, k, row):
    N = p ** k
    P = {(i, j): c for i, j, c in row["P"]}
    Q = {(i, j): c for i, j, c in row["Q"]}
    maxj = max(j for (_, j) in P) + max(j for (_, j) in Q) + 1
    err = bracket_error_coeffs(Q, P, maxj)
    for (s, j), d in err.items():
        assert d % (factorial(j) * N) == 0, (label, s, j)
    # reductions: P = u (mod p), Q = v - u^(2p-2) v^p (mod p)
    redP = {key: c % p for key, c in P.items() if c % p}
    redQ = {key: c % p for key, c in Q.items() if c % p}
    assert redP == {(1, 0): 1}, redP
    assert redQ == {(0, 1): 1, (2 * p - 2, p): p - 1}, redQ
    chain = []
    for e in range(1, k + 1):
        m = p ** e
        chain.append(tuple(max([j for (i, j), c in A.items() if c % m] or [0]) for A in (P, Q)))
    print(label, "bracket == 1 mod", N, "(Newton-difference method); reductions ok; orders along the chain", chain)
    return P, Q, chain

if __name__ == "__main__":
    data = json.loads((HERE / "order_jump_pairs.json").read_text())
    print("parameters: certificates", list(data))
    _, _, c7 = check("7^5", 7, 5, data["7"])
    assert c7 == [(0, 7), (6, 13), (12, 13), (18, 13), (18, 13)]
    _, _, c76 = check("7^6", 7, 6, data["7-six"])
    assert c76 == [(0, 7), (6, 13), (12, 13), (18, 18), (18, 18), (18, 18)]
    _, _, c5 = check("5^5", 5, 5, data["5"])
    print("RESULT: PASS: all certificates verified independently; table rows (12,13)/(18,13)/(18,13)/(18,18) at 7^3,7^4,7^5,7^6 reproduced")
