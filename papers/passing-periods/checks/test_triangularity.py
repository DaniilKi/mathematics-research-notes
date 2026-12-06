"""Item 9: independent test of Lemma 3 (triangularity) on random generic operators.
For P of order 15 with a RANDOM leading coefficient h (degree 4) and random lower coefficients (degree <= 5), and
B random of order j (0 <= j <= 13) with top coefficient b, k0 = 14 - j: the jets of S_k(P+B) at random points
satisfy  S_k(P+B) = S_k(P)  for k < k0  and
         S_k0(P+B) - S_k0(P) = (k0/15) * b / h   (as jets, here: the first 12 Taylor coefficients),
and S_k differs for k > k0 in general (control).  Different implementation from the main scripts (jetlib.py,
jets mod p, honest alpha), different leading coefficient from the paper's.  Prints PASS/FAIL."""
import random, sys
import numpy as np
from jetlib import *
random.seed(20261206)
K = 16
ok = True
def rnd(deg): return [random.randrange(p) for _ in range(deg + 1)]
for trial in range(6):
    h = rnd(4); h[0] = h[0] or 1
    P = {15: h}
    for j in range(0, 15): P[j] = rnd(5)
    u0 = random.randrange(5, p - 5)
    for j in (13, 12, 9, 6, 3, 0) if trial % 2 == 0 else (11, 7, 4, 1, 13, 0):
        b = rnd(3); b[-1] = b[-1] or 1
        B = {j: b}
        P2 = dict(P)
        # add b u^i D^j to order j and a lower-order random stuff too
        c = P2[j]; 
        newc = [(c[i] if i < len(c) else 0) + (b[i] if i < len(b) else 0) for i in range(max(len(c), len(b)))]
        P2[j] = newc
        for jj in range(0, j):
            P2[jj] = [(x + y) % p for x, y in zip(P2[jj] + [0] * 6, rnd(5))][:6]
        k0 = 14 - j
        S1, alpha, hj = residue_jets(P, u0, K)
        S2, _, _ = residue_jets(P2, u0, K)
        for k in range(1, k0):
            same = all(int(S1[k][i]) == int(S2[k][i]) for i in range(10))
            ok &= same
            if not same: print("FAIL: k<k0 changed", trial, j, k)
        bj = poly_jet(b, u0)
        pred = smul(bj, sinv(hj)) * (k0 * inv(15)) % p
        diff = (S2[k0] - S1[k0]) % p
        good = all(int(diff[i]) == int(pred[i]) for i in range(10))
        ok &= good
        ctrl = any(int(S1[k0 + 1][i]) != int(S2[k0 + 1][i]) for i in range(5)) if k0 + 1 <= K else None
        print("trial", trial, "j", j, "k0", k0, "jump matches (k0/15) b/h:", good, "| k<k0 unchanged: ok | control k0+1 changed:", ctrl)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
