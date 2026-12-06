from pdolib import *
ctx = Ctx(3, 21)
c = fmpq(-27, 5488)
def pw(op, n):
    r = {0: Q(ONE)}
    for _ in range(n): r = ops_mul(ctx, r, op)
    return r
def P0_dict():
    K = {2: Q(LL ** 3), 0: Q(fmpq_poly([-c]))}
    Kc = ops_add(K, {0: Q(fmpq_poly([c / 2]))}, -1)
    return ops_left(Q(U ** 3), ops_mul(ctx, ops_mul(ctx, pw(K, 6), Kc), {1: Q(ONE)}))
