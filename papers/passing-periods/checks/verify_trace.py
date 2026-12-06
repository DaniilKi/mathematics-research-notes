"""Twisted-trace checks.  T(sum c u^a D^b) = sum c * [a==b] * b! * (-1/2)^b on operators with
polynomial coefficients written u^a D^b (coefficients on the left).  sigma: u->-u, D->-D.
Checks (exact, rational arithmetic):
  1. T(1)=1 and T(AB)=T(B sigma(A)) for 300 random pairs A,B (orders<=5, degrees<=7);
  2. T([P*,Q])=0 for 60 random Q (order<=4, degree<=6): P* reflection invariant;
  3. controls: a non-invariant operator with T([P,Q]) != 0 for some Q;
     P=u^3 D (invariant, positive shift) has the meromorphic mate -1/(2u^2) (pole needed)."""
import random, sys
from fractions import Fraction
from math import factorial
from common import *

random.seed(12345)

def T(op):
    s = Fraction(0)
    for j, a in op.items():
        co = a.N.coeffs()
        if j < len(co):
            v = co[j]
            s += Fraction(int(v.p), int(v.q)) * factorial(j) * Fraction(-1, 2) ** j
    return s

def sigma(op):
    r = {}
    for j, a in op.items():
        N = fmpq_poly([v * (-1) ** i for i, v in enumerate(a.N.coeffs())]) * (-1) ** j
        r[j] = Q(N)
    return r

def rand_op(maxord, maxdeg):
    r = {}
    for j in range(maxord + 1):
        co = [random.randint(-5, 5) for _ in range(maxdeg + 1)]
        r[j] = Q(fmpq_poly(co))
    return {j: v for j, v in r.items() if not v.iszero()}

ctx0 = Ctx(3, 21)  # only ops_mul with twist 0 is used
def mul(a, b): return ops_mul(ctx0, a, b)
def comm(a, b): return ops_add(mul(a, b), mul(b, a), -1)

assert T({0: Q(ONE)}) == 1
bad = 0
for _ in range(300):
    A, B = rand_op(5, 7), rand_op(5, 7)
    if T(mul(A, B)) != T(mul(B, sigma(A))): bad += 1
print("T(AB)=T(B sigma(A)) on 300 random pairs: failures =", bad)
assert bad == 0
P, _ = load_P()
assert all((sigma(P)[j] - P[j]).iszero() for j in P) and set(sigma(P)) == set(P)
print("sigma(P*) = P*: PASS")
vals = []
for _ in range(60):
    Qr = rand_op(4, 6)
    vals.append(T(comm(P, Qr)))
print("T([P*,Q]) over 60 random Q:", set(vals))
assert set(vals) == {0}
# control: P1 = P* + u D^0 * (odd perturbation) breaks invariance; find Q with T([P1,Q]) != 0
P1 = ops_add(P, {0: Q(U)})   # adds the odd term u (not invariant)
nz = [T(comm(P1, rand_op(2, 3))) for _ in range(20)]
print("non-invariant control: some T([P1,Q]) nonzero:", any(v != 0 for v in nz))
assert any(v != 0 for v in nz)
# T of the identity commutator for the Weyl pair [D,u]=1 is 1 - but D,u are not both invariant
print("T([D,u]) =", T(comm({1: Q(ONE)}, {0: Q(U)})), "(D is not sigma-invariant)")
# pole control: P = u^3 D invariant, mate g = -1/(2u^2): [P,g] = u^3 g' = 1
g = Q(Fraction(-1, 2) and fmpq_poly([fmpq(-1, 2)]), 2, 0)
assert (Q(U ** 3) * g.d() - Q(ONE)).iszero()
print("control: [u^3 D, -1/(2u^2)] = 1 (meromorphic mate exists when the lowest shift is positive): PASS")
print("PASS")
