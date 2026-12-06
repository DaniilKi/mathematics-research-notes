"""P_0 (no repair) has S_1 not exact; P_lambda is exact exactly at lambda = 168/25 (S_1 + lambda/(15 L^2) form)."""
import sys
from common import *
from build_ref import P0_dict
P0 = P0_dict()
def S1(P):
    r, Wk = root_tower(ctx, P, 2)
    return Wk[1][2]
def exact(S, k=1):
    cols = ([Q(ONE, a, 0) for a in range(1, 5)] + [Q((U + 1) ** a, 0, a) for a in range(1, 6)] +
            [Q((U - 1) ** a, 0, a) for a in range(1, 6)] + [Q(U ** i) for i in range(0, 10)])
    cols = [x.d() + ctx.ell * x * k for x in cols]
    sol, _ = solve_columns(cols, S)
    return sol is not None
s0 = S1(P0)
print("P_0: S_1 =", s0, " exact?", exact(s0))
assert not exact(s0)
shift = Q(ONE, 0, 2) * fmpq(1, 15)     # change of S_1 per unit lambda: 1/(15 L^2)
K = {2: Q(LL ** 3), 0: Q(fmpq_poly([-c]))}
from build_ref import pw
K6D = ops_mul(ctx, pw(K, 6), {1: Q(ONE)})
rep = ops_left(Q(U ** 3 * LL), K6D)
for lam in (fmpq(168, 25), fmpq(1), fmpq(0)):
    Sl = S1(ops_add(P0, ops_left(Q(fmpq_poly([lam])), rep)))
    print("lambda =", lam, " exact?", exact(Sl), " S_1 - S_1(P_0) - lambda/(15L^2) = 0 :", (Sl - s0 - shift * lam).iszero())
    assert exact(Sl) == (lam == fmpq(168, 25))
print("PASS")
