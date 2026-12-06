"""Proposition 5 (bounded-order exclusion from a flat germ): if P-S^3 has all coefficients divisible
by u^N, S^3 is sigma-invariant, and Q is regular of order n with N > n+15, then T([P,Q]) = 0.
Exact test with S = L^7 D^4 (uD), random flat perturbations and random Q; plus a control N<=n+15."""
import random
from fractions import Fraction
from verify_trace import T, sigma, comm, mul, rand_op, ctx0
from pdolib import *
random.seed(7)
S = ops_mul(ctx0, {0: Q(LL ** 7)}, ops_mul(ctx0, {4: Q(ONE)}, {1: Q(U)}))
S3 = mul(mul(S, S), S)
assert max(S3) == 15
assert all((sigma(S3)[j] - S3[j]).iszero() for j in S3), "S^3 is sigma-invariant"
def flat(N):
    pert = {j: Q(U ** N * fmpq_poly([random.randint(-3, 3) for _ in range(4)])) for j in range(0, 16)}
    return ops_add(S3, pert)
bad = 0
for n in (1, 2, 3, 4):
    N = n + 16
    for _ in range(4):
        P = flat(N); Qr = rand_op(n, 5)
        if T(comm(P, Qr)) != 0: bad += 1
print("N = n+16: T([P,Q]) = 0 in all trials:", bad == 0)
assert bad == 0
# control: with N = 3 the same T is generally nonzero
nz = 0
for _ in range(6):
    P = flat(3); Qr = rand_op(2, 5)
    nz += (T(comm(P, Qr)) != 0)
print("control N=3 (not flat enough): nonzero in", nz, "of 6 trials")
assert nz > 0
print("PASS")
