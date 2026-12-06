"""Exact verification: P* (pstar.json) is reflection invariant, order 15, lc = h = u^3 L^21, and
the fractional-residue differentials res_D(P^{k/15}) du are exact for k = 1..14 (and 15);
reports k = 16, 17.  Exits non-zero on failure."""
import sys, time
from common import *

FILE = sys.argv[1] if len(sys.argv) > 1 else "pstar.json"
KTOP = int(sys.argv[2]) if len(sys.argv) > 2 else 17
P, meta = load_P(FILE)
ok = True
assert max(P) == 15 and (P[15] - Q(U**3 * LL**21)).iszero(), "leading coefficient"
for j, a in P.items():
    assert a.A == 0 and a.B == 0, f"coefficient D^{j} is not a polynomial"
    N = a.N
    par = (-1) ** j
    assert all(N[i] == 0 for i in range(N.degree() + 1) if (-1) ** i != par), f"reflection parity fails at D^{j}"
print("P*: order 15, polynomial coefficients, orders", sorted(P), "max degree", max(a.N.degree() for a in P.values()))
print("reflection invariance (u,D)->(-u,-D): PASS")
t = time.time()
r, Wk = root_tower(ctx, P, KTOP + 1, kmax=KTOP)
print("root tower computed to deficit 17 in %.1fs" % (time.time() - t))
# W^15 must be P/h exactly: orders 15..0 and nothing below
hinv = Q(ONE, 3, 21)
for m in range(0, KTOP + 1):
    tgt = P[15 - m] * hinv if (15 - m) in P else Q(ZERO)
    assert (Wk[15][m] - tgt).iszero(), f"W^15 differs from P at deficit {m}"
print("W^15 = P (all deficits 0..17): PASS")
results = {}
for k in range(1, KTOP + 1):
    S = Wk[k][k + 1]
    cols = ([Q(ONE, a, 0) for a in range(1, S.A + 2)] + [Q((U + 1) ** a, 0, a) for a in range(1, S.B + 3)]
            + [Q((U - 1) ** a, 0, a) for a in range(1, S.B + 3)] + [Q(U ** i) for i in range(0, 60)])
    cols = [x.d() + ctx.ell * x * k for x in cols]
    sol, nul = solve_columns(cols, S)
    if sol is None:
        status = "NOT exact (no rational primitive in the ansatz)"
        if k <= 15: ok = False  # k>=16 are reported only
    else:
        # rebuild R and recheck identity exactly
        basis = ([Q(ONE, a, 0) for a in range(1, S.A + 2)] + [Q((U + 1) ** a, 0, a) for a in range(1, S.B + 3)]
                 + [Q((U - 1) ** a, 0, a) for a in range(1, S.B + 3)] + [Q(U ** i) for i in range(0, 60)])
        R = Q(ZERO)
        for x, b in zip(sol, basis):
            if x != 0: R = R + b * x
        assert (R.d() + ctx.ell * R * k - S).iszero()
        status = f"exact: R = rational, pole orders (0:{R.A}, +-1:{R.B}), poly deg {max(R.N.degree()-R.A-2*R.B,0)}; identity R'+k*ell*R=S_k checked"
    print(f"k={k:2d} S_k: denominator u^{S.A} L^{S.B}, numerator degree {S.N.degree()}  ->  {status}")
    results[k] = sol is not None
if all(results[k] for k in range(1, 16)):
    print("PASS: all periods k=1..14 exact (k=15 residue zero as expected)")
else:
    print("FAIL"); sys.exit(1)
print('exact periods among 1..%d:' % KTOP, [k for k in results if results[k]])
