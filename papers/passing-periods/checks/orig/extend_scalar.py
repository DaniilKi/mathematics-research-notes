"""Beyond fourteen: add to P* a scalar (order-0) even polynomial b with
   b = (15/14) h (R' + 14 ell R)   (so period 14 stays exact),
chosen so that periods 16..KMAX also become exact.  S_k (k <= 28) is AFFINE in b (a b-insertion
costs 15 units of order, two insertions cost 30), which the script verifies, so the choice of b is
exact linear algebra.  Output: pstar2.json (P** = P* + b)."""
import json, sys, time
from common import *

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 19
DR = int(sys.argv[2]) if len(sys.argv) > 2 else 30
P, _ = load_P()
hQ = Q(U ** 3 * LL ** 21)

def tower(Pop):
    r, Wk = root_tower(ctx, Pop, KMAX + 1, kmax=KMAX)
    return {k: Wk[k][k + 1] for k in range(16, KMAX + 1)}

t0 = time.time()
base = tower(P)
print("base computed", time.time() - t0, flush=True)

# R basis for b: even, poles <=2 at 0 (u^-2 only), <=20 at +-1, polynomial part up to DR
Rb = parity_basis_R(2, 20, DR, +1)
bs = []
for phi in Rb:
    b = (phi.d() + ctx.ell * phi * 14) * hQ * fmpq(15, 14)
    assert b.A == 0 and b.B == 0, "b must be polynomial"
    bs.append(b)
print("number of b basis elements:", len(bs), "max degree", max(b.N.degree() for b in bs), flush=True)

resp = []   # resp[i][k] = S_k(P*+b_i) - S_k(P*)
for i, b in enumerate(bs):
    Pi = ops_add(P, {0: b})
    Si = tower(Pi)
    resp.append({k: Si[k] - base[k] for k in Si})
    if i == 0 or i % 5 == 0:
        print("response", i, "t=%.0fs" % (time.time() - t0), flush=True)
# affineness check: two elements together
if len(bs) >= 2:
    Pij = ops_add(P, {0: bs[0] + bs[1]})
    Sij = tower(Pij)
    for k in Sij:
        assert (Sij[k] - base[k] - resp[0][k] - resp[1][k]).iszero(), "not affine"
    print("affineness in b verified on a pair", flush=True)

nx = len(bs)
blocks = []   # each: (dict var->Q, rhs)
cols_all = []
Rbases = {}
off = nx
for k in range(16, KMAX + 1):
    S = base[k]
    maxA = max([S.A] + [r[k].A for r in resp]); maxB = max([S.B] + [r[k].B for r in resp])
    RB = parity_basis_R(maxA + 2, maxB + 3, 45, (-1) ** k)
    Rbases[k] = (off, RB)
    cols = {}
    for i in range(nx):
        cols[i] = resp[i][k]
    for m, phi in enumerate(RB):
        cols[off + m] = -(phi.d() + ctx.ell * phi * k)
    off += len(RB)
    blocks.append((cols, -S))      # sum x_i Delta + (-(R'+k ell R)) = -S
print("unknowns:", off, flush=True)

# stack
rows = []
mats = []
from flint import fmpq_mat
numrows = 0
lifted = []
for cols, rhs in blocks:
    allq = list(cols.values()) + [rhs]
    A = max(q.A for q in allq); B = max(q.B for q in allq)
    deg = max(q._lift(A, B).degree() for q in allq if not q.iszero())
    lifted.append((cols, rhs, A, B, deg + 1))
    numrows += deg + 1
M = fmpq_mat(numrows, off + 1)
r0 = 0
for cols, rhs, A, B, nr in lifted:
    for v, q in cols.items():
        for ri, val in enumerate(q._lift(A, B).coeffs()):
            M[r0 + ri, v] = val
    for ri, val in enumerate(rhs._lift(A, B).coeffs()):
        M[r0 + ri, off] = val
    r0 += nr
print("matrix", numrows, "x", off + 1, "t=%.0fs" % (time.time() - t0), flush=True)
R, rank = M.rref()
piv = []
for ri in range(numrows):
    for ci in range(off + 1):
        if R[ri, ci] != 0:
            piv.append((ri, ci)); break
if any(ci == off for _, ci in piv):
    print("NO SOLUTION: inconsistent"); sys.exit(2)
x = [fmpq(0)] * off
for ri, ci in piv:
    x[ci] = R[ri, off]
bsum = Q(ZERO)
for i in range(nx):
    if x[i] != 0: bsum = bsum + bs[i] * x[i]
print("solution found; b has degree", bsum.N.degree(), "nullity", off - len(piv))
P2 = ops_add(P, {0: bsum})
out = {"P": {str(j): {"N": [str(c) for c in v.N.coeffs()], "A": v.A, "B": v.B} for j, v in P2.items()}, "b": [str(c) for c in bsum.N.coeffs()]}
json.dump(out, open("pstar2.json", "w"))
print("saved pstar2.json")
