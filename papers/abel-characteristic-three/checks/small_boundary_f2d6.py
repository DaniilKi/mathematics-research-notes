"""The last small boundary profile: (f,d) = (2,6), b = 2, ordinary normal form (l = 1, v = 0, sigma = 0), k in {1,2}.

Reduction (paper, Proposition 7.3): L = z - lam, B = z^2 + b1 z + b0, G = L B, 1 + z j^3 = G C with deg j = 2,
a, t nonzero constants, Q = -R/t linear with deg(j^2 - G Q) <= 2, and
      D = a^3 B C - z L^2 R^3 (monic of degree 6),   E = t^3 C,   V = z B^2 D + E,   Theta = C^2 - z^2 G Q^3.
Necessary conditions for a marked solution with deg K = k:
  (i)   G | 1 + z j^3;                        (ii)  D monic;
  (iii) K^2 D E = s  (mod z B^2);             (iv)  K^2 | V;            (v)  K | Theta.
Unknowns over GF(3): the cubes A = a^3, tau = t^3, g_i = j_i^3 (Frobenius is bijective on the algebraic closure,
so this loses nothing), lam, b1, b0, the coefficients of K, and one Rabinowitsch variable for A tau != 0.
Q^3 = g2^2 z^3 + (2 g1 g2 - (b1 - lam)^3 g2^2) is forced by deg(j^2 - G Q) <= 2.
A Groebner basis {1} means: no solution over the algebraic closure of GF(3).
Prints one line per (k, s), then PASS / FAIL; exits non-zero on failure.  Option --control drops (iii).
"""
import sys, time
from sympy import symbols, Poly, groebner, expand

z = symbols('z')
METHOD = 'f5b' if '--f5b' in sys.argv else 'buchberger'
A, g0, g1, g2, tau, lam, b1, b0, w = symbols('A g0 g1 g2 tau lam b1 b0 w')
base = [A, g0, g1, g2, tau, lam, b1, b0]

def zcoeffs(expr, unk):
    p = Poly(expand(expr), z, *unk, modulus=3)
    out = {}
    for mon, co in p.terms():
        term = co
        for g, ex in zip(unk, mon[1:]): term = term * g**ex
        out[mon[0]] = out.get(mon[0], 0) + term
    return {e: Poly(v, *unk, modulus=3) for e, v in out.items()}

def monic_divmod(num, den, unk):
    """division by a polynomial that is monic in z; returns (quotient, remainder) as expressions"""
    N = zcoeffs(num, unk); Dn = zcoeffs(den, unk)
    dd = max(Dn)
    assert Dn[dd].as_expr() == 1
    N = {e: c for e, c in N.items() if not c.is_zero}
    q = {}
    while N and max(N) >= dd:
        e = max(N); lead = N[e]
        q[e - dd] = lead
        for de, dc in Dn.items():
            cur = N.get(e - dd + de, Poly(0, *unk, modulus=3)) - lead*dc
            cur = Poly(cur.as_expr(), *unk, modulus=3)
            if cur.is_zero: N.pop(e - dd + de, None)
            else: N[e - dd + de] = cur
    qe = sum(c.as_expr()*z**e for e, c in q.items())
    re_ = sum(c.as_expr()*z**e for e, c in N.items())
    return qe, re_

def run(control=False, projection=True, only=None):
    ok = True
    L = z - lam; B = z**2 + b1*z + b0; G = expand(L*B)
    Pi = g2*z**7 + g1*z**4 + g0*z + 1
    C, remC = monic_divmod(Pi, G, base)
    Qc = g2**2*z**3 + (2*g1*g2 - (b1**3 - lam**3)*g2**2)          # Q^3
    D = expand(A*B*C + z*L**2*tau*Qc)                             # R^3 = -tau Q^3
    E = expand(tau*C)
    V = expand(z*B**2*D + E)
    Theta = expand(C**2 - z**2*G*Qc)
    for k in (1, 2):
        ks = list(symbols('k0:%d' % k))
        K = z**k + sum(ks[i]*z**i for i in range(k))
        for s in (1, 2):
            if only and (k, s) not in only: continue
            unk = base + ks + [w]
            eqs = list(zcoeffs(remC, unk).values())
            eqs.append(Poly(g2*(A + tau*g2) - 1, *unk, modulus=3))
            if not control:
                _, rem = monic_divmod(expand(K**2*D*E - s), expand(z*B**2), unk)
                eqs += list(zcoeffs(rem, unk).values())
            if not control and projection:
                # (vi) cube projection of the mark:  a t K = s * pi(L^2 B K)  (exact equality, degrees < deg zB = 3).
                # In cubes: A tau K(z)^{(3)} = s * (class-zero part of L^2 B K), where K^{(3)} has coefficients k_i^3.
                LBK = zcoeffs(expand(L**2*B*K), unk)
                kc = ks + [1]
                for i in range(0, 3):
                    lhs = (A*tau*kc[i]**3) if i <= k else 0
                    rhs = LBK.get(3*i, Poly(0, *unk, modulus=3)).as_expr()
                    eqs.append(Poly(lhs - s*rhs, *unk, modulus=3))
            _, rem = monic_divmod(V, expand(K**2), unk)
            eqs += list(zcoeffs(rem, unk).values())
            _, rem = monic_divmod(Theta, K, unk)
            eqs += list(zcoeffs(rem, unk).values())
            eqs.append(Poly(w*A*tau - 1, *unk, modulus=3))
            eqs = [e for e in eqs if not Poly(e.as_expr(), *unk, modulus=3).is_zero]
            t0 = time.time()
            Gb = groebner([e.as_expr() for e in eqs], *unk, modulus=3, order='grevlex', method=METHOD)
            unit = (len(Gb.exprs) == 1 and Gb.exprs[0] == 1)
            print("f2d6 k=%d s=%d%s  equations %2d unknowns %2d  basis size %3d  unit ideal: %s  (%.1f s)"
                  % (k, s, " control" if control else "", len(eqs), len(unk), len(Gb.exprs), unit, time.time() - t0), flush=True)
            ok &= (unit != control)
    return ok

if __name__ == '__main__':
    control = '--control' in sys.argv
    projection = '--no-projection' not in sys.argv
    only = None
    for arg in sys.argv[1:]:
        if arg.startswith('--only='):      # e.g. --only=1:1,1:2
            only = [tuple(int(x) for x in part.split(':')) for part in arg[7:].split(',')]
    print("PARAMETERS: field GF(3); (f,d,b) = (2,6,2), l = 1, k in {1,2}, s in {1,2};",
          "CONTROL (mark congruence and its projection dropped: non-unit expected)" if control else
          ("full necessary system" + (" with the cube projection (vi)" if projection else " without (vi)")),
          "; cases:", only if only else "all", flush=True)
    ok = run(control, projection, only)
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)
