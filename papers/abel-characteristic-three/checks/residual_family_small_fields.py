"""EVIDENCE ONLY (not a proof): the residual family R of Proposition 7.3 has no point with coordinates in GF(3),
GF(9) or GF(27).

R: (f,d,b) = (2,6,2), ordinary normal form, k in {1,2}.  Coordinates: lam, b1, b0 (L = z - lam, B = z^2 + b1 z + b0),
A = a^3, tau = t^3, the coefficients of the monic K, all in GF(q), q = 3, 9, 27.  A point of R over the algebraic
closure may have coordinates in a larger field, so an empty search proves nothing about R.

For each squarefree G = L B with G(0) != 0 the cubes g_i = j_i^3 are found from G | 1 + z J(z^3) (3 x 3 linear
system), then  Qc(w) = g2^2 w + 2 g1 g2 - (b1^3 - lam^3) g2^2,  H(w) = A J(w) + tau (w - lam^3) Qc(w),
               M = L B V = tau + z (A B^F(z^3) + tau J(z^3)) + z^2 B^F(z^3) H(z^3).
Conditions tested:
  (2) D monic: g2 (A + tau g2) = 1;       (3) A tau K^F(w) = s * class-zero part of L^2 B K   [relation (7.1)]
  (4) -tau^2 L K^2 Qc(z^3) = s B' mod B   [relation (7.1)];      (5) K^2 | M;      K prime to z G.
Control: the number of tuples that satisfy everything except the mark relations (3), (4) is printed; it must be
positive for q = 9 (so the search is not vacuous).
Prints PARAMETERS, counts, and PASS (no point found and control positive) / FAIL; exits non-zero on failure.
Usage: python residual_family_small_fields.py [maxdeg]   (maxdeg = 1, 2 or 3: fields GF(3^e), e <= maxdeg; default 3)
"""
import sys, time, itertools
from flint import fq_default_ctx

def run(e):
    ctx = fq_default_ctx(3, e, var='x')
    g = ctx.gen()
    zero, one = ctx(0), ctx(1)
    elems = [sum((ctx(c)*g**i for i, c in enumerate(cs)), zero) for cs in itertools.product(range(3), repeat=e)]
    q = len(elems)
    nz = [x for x in elems if x != zero]
    def padd(p, r):
        n = max(len(p), len(r)); out = [zero]*n
        for i, c in enumerate(p): out[i] = out[i] + c
        for i, c in enumerate(r): out[i] = out[i] + c
        return out
    def pmul(p, r):
        out = [zero]*(len(p) + len(r) - 1)
        for i, c in enumerate(p):
            if c != zero:
                for jx, dd in enumerate(r): out[i + jx] = out[i + jx] + c*dd
        return out
    def prem(p, m):                       # remainder by a monic polynomial m
        dm = len(m) - 1; p = list(p) + [zero]*max(0, dm - len(p))
        for i in range(len(p) - 1, dm - 1, -1):
            c = p[i]
            if c != zero:
                for jx in range(dm + 1): p[i - dm + jx] = p[i - dm + jx] - c*m[jx]
        return p[:dm]
    def peval(p, x):
        acc = zero
        for c in reversed(p): acc = acc*x + c
        return acc
    def inflate(p):                       # p(w) -> p(z^3)
        out = [zero]*(3*(len(p) - 1) + 1)
        for i, c in enumerate(p): out[3*i] = c
        return out
    found = 0; control = 0; ngood = 0
    for lam in nz:
        for b1 in elems:
            for b0 in nz:
                B = [b0, b1, one]; L = [-lam, one]
                if peval(B, lam) == zero: continue
                if b1*b1 - b0 == zero: continue                      # disc B = b1^2 - 4 b0 = b1^2 - b0 in char 3
                Gp = pmul(L, B)
                # G | g2 z^7 + g1 z^4 + g0 z + 1 : remainders of z, z^4, z^7 modulo G
                r1 = prem([zero, one], Gp); r4 = prem([zero]*4 + [one], Gp); r7 = prem([zero]*7 + [one], Gp)
                rows = [[r1[i], r4[i], r7[i]] for i in range(3)]; rhs = [-one, zero, zero]
                # solve 3x3 by Cramer
                def det3(m): return (m[0][0]*(m[1][1]*m[2][2] - m[1][2]*m[2][1]) - m[0][1]*(m[1][0]*m[2][2] - m[1][2]*m[2][0])
                                     + m[0][2]*(m[1][0]*m[2][1] - m[1][1]*m[2][0]))
                dt = det3(rows)
                if dt == zero: continue
                sol = []
                for col in range(3):
                    mm = [[rhs[i] if jx == col else rows[i][jx] for jx in range(3)] for i in range(3)]
                    sol.append(det3(mm)/dt)
                g0, g1, g2 = sol
                if g2 == zero: continue
                ngood += 1
                Jw = [g0, g1, g2]
                Qw = [g1*g2 + g1*g2 - (b1**3 - lam**3)*g2*g2, g2*g2]
                BF = [b0**3, b1**3, one]
                L2B = pmul(pmul(L, L), B)
                for tau in nz:
                    A = one/g2 - tau*g2                              # (2)
                    if A == zero: continue
                    Hw = padd([A*c for c in Jw], pmul([tau*(-lam**3), tau], Qw))
                    M = padd(padd([tau], pmul([zero, one], padd([A*c for c in inflate(BF)], [tau*c for c in inflate(Jw)]))),
                             pmul([zero, zero, one], pmul(inflate(BF), inflate(Hw))))
                    Bp = [b1, one + one]
                    At = A*tau
                    c0, c1, c2, c3 = L2B[0], L2B[1], L2B[2], L2B[3]
                    if q <= 9:                                                       # control: mark dropped
                        for k in (1, 2):
                            for Kc in itertools.product(elems, repeat=k):
                                K = list(Kc) + [one]
                                if K[0] == zero: continue
                                if all(c == zero for c in prem(M, pmul(K, K))): control += 1
                    cands = []                                                       # (K, s) passing (3)
                    for kap in nz:                                                   # k = 1, K = z - kap
                        for s in (one, -one):
                            if At == s*(c2 - kap*c3) and At*kap*kap == s*c0: cands.append(([-kap, one], s))
                    if At == one or At == -one:                                      # k = 2 needs A tau = s
                        s = At
                        for k0 in nz:
                            if k0*k0 != c0: continue
                            for k1 in elems:
                                if k1**3 == c1 + c2*k1 + c3*k0: cands.append(([k0, k1, one], s))
                    for K, s in cands:
                        # re-check (3) in full from the definition
                        LBK = pmul(L2B, K); KF = [c**3 for c in K]
                        assert all((At*KF[i] if i < len(KF) else zero) == s*(LBK[3*i] if 3*i < len(LBK) else zero) for i in range(3))
                        if any(c != zero for c in prem(M, pmul(K, K))): continue          # (5)
                        lhs4 = pmul([-tau*tau*c for c in pmul(L, pmul(K, K))], inflate(Qw))
                        if any(c != zero for c in prem(padd(lhs4, [-s*c for c in Bp]), B)): continue   # (4)
                        found += 1
                        print("  POINT FOUND: q=%d lam=%s B=%s A=%s tau=%s K=%s s=%s" % (q, lam, B, A, tau, K, s))
    return q, ngood, control, found

if __name__ == '__main__':
    maxdeg = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    print("PARAMETERS: residual family R, (f,d,b) = (2,6,2), k in {1,2}; coordinates in GF(3^e), e = 1..%d; evidence only" % maxdeg)
    bad = False; ctl9 = None
    for e in range(1, maxdeg + 1):
        t0 = time.time()
        q, ngood, control, found = run(e)
        if q == 9: ctl9 = control
        print("GF(%d): admissible G: %d; tuples (G, tau, K) with D monic and K^2 | M (control, mark dropped): %s; points of R: %d  (%.1f s)"
              % (q, ngood, (control if q <= 9 else "not computed"), found, time.time() - t0), flush=True)
        bad |= (found != 0)
    if ctl9 is not None and ctl9 == 0: bad = True
    print("FAIL" if bad else "PASS")
    sys.exit(1 if bad else 0)
