"""Residual family R of Proposition 7.3: (f,d,b) = (2,6,2), ordinary normal form, k in {1,2}.
Second, lighter encoding ("evaluated at the roots of K"); Groebner basis over GF(3) with SymPy only.

Unknowns (all in the algebraic closure of GF(3); cubes are used as coordinates, which loses nothing because
Frobenius is bijective):  lam, b1, b0  (L = z - lam, B = z^2 + b1 z + b0, G = L B),
   g0, g1, g2  (j^3 = J(z^3), J(w) = g2 w^2 + g1 w + g0),   A = a^3,  tau = t^3,
   the roots kap_i of K (K is squarefree and prime to z G by Theorem B), Rabinowitsch variables.
Derived:  Pi = 1 + z J(z^3);   Q^3 = Qc(z^3), Qc(w) = g2^2 w + 2 g1 g2 - (b1^3 - lam^3) g2^2   (deg(j^2 - G Q) <= 2);
          h^3 = H(z^3), H(w) = A J(w) + tau (w - lam^3) Qc(w);     L D = A + z H(z^3);     L B E = tau Pi;
          M = L B V = tau + z (A B^3 + tau J(z^3)) + z^2 B^3 H(z^3),  B^3 = B^F(z^3) (coefficients cubed).
Equations (all necessary for a marked solution in R):
  (1) G | Pi:              Pi(lam) = 0,  Pi = 0 mod B;
  (2) D monic:             g2 (A + tau g2) = 1;
  (3) mark, class zero:    A tau K^F(w) = s * (class-zero part of L^2 B K)          (relation (7.1), first part)
  (4) mark at roots of B:  - tau^2 L K^2 Qc(z^3) = s B'  mod B                      (relation (7.1), second part)
  (5) K^2 | V:             M(kap) = 0 and M'(kap) = 0, M' = (A B^3 + tau J) - z B^3 H, at every root kap of K;
  (6) K | Theta:           Pi(kap)^2 = kap^2 G(kap)^3 Qc(kap^3);
  (7) open conditions:     A tau != 0;  for k = 2 the two roots of K are different.
Usage:  python small_boundary_f2d6_eval.py [--only=k:s,...] [--control] [--f5b]
A Groebner basis {1} means: no solution over the algebraic closure.  --control drops (3) and (4) and expects a
non-unit ideal.  Prints one line per case and PASS / FAIL; exits non-zero on failure.
"""
import sys, time
from sympy import symbols, Poly, groebner, expand
from small_boundary_f2d6 import zcoeffs, monic_divmod

z = symbols('z')
METHOD = 'f5b' if '--f5b' in sys.argv else 'buchberger'
A, g0, g1, g2, tau, lam, b1, b0, w, w2 = symbols('A g0 g1 g2 tau lam b1 b0 w w2')
base = [A, g0, g1, g2, tau, lam, b1, b0]

def P3(expr, unk):
    return Poly(expand(expr), *unk, modulus=3)

def run(control=False, only=None):
    ok = True
    L = z - lam; B = z**2 + b1*z + b0; G = expand(L*B)
    J = lambda x: g2*x**2 + g1*x + g0
    Qc = lambda x: g2**2*x + (2*g1*g2 - (b1**3 - lam**3)*g2**2)
    H = lambda x: A*J(x) + tau*(x - lam**3)*Qc(x)
    BF = lambda x: x**2 + b1**3*x + b0**3
    Pi = lambda x: 1 + x*J(x**3)
    for k in (1, 2):
        kap = list(symbols('kap1:%d' % (k + 1)))
        K = 1
        for c in kap: K = K*(z - c)
        K = expand(K)
        for s in (1, 2):
            if only and (k, s) not in only: continue
            unk = base + kap + [w] + ([w2] if k == 2 else [])
            eqs = []
            # (1)
            eqs.append(P3(Pi(lam), unk))
            _, rem = monic_divmod(Pi(z), B, unk); eqs += list(zcoeffs(rem, unk).values())
            # (2)
            eqs.append(P3(g2*(A + tau*g2) - 1, unk))
            if not control:
                # (3)
                LBK = zcoeffs(expand(L**2*B*K), unk)
                KF = 1
                for c in kap: KF = KF*(z - c**3)          # K^F in the variable w (called z here)
                KFc = zcoeffs(expand(KF), unk)
                for i in range(0, 3):
                    lhs = A*tau*KFc[i].as_expr() if i in KFc else 0
                    rhs = LBK[3*i].as_expr() if 3*i in LBK else 0
                    eqs.append(P3(lhs - s*rhs, unk))
                # (4)
                _, rem = monic_divmod(expand(-tau**2*L*K**2*Qc(z**3) - s*(2*z + b1)), B, unk)
                eqs += list(zcoeffs(rem, unk).values())
            for c in kap:
                Mc = tau + c*(A*BF(c**3) + tau*J(c**3)) + c**2*BF(c**3)*H(c**3)
                Mp = (A*BF(c**3) + tau*J(c**3)) - c*BF(c**3)*H(c**3)
                eqs.append(P3(Mc, unk)); eqs.append(P3(Mp, unk))                     # (5)
                Gc = (c - lam)*(c**2 + b1*c + b0)
                eqs.append(P3(Pi(c)**2 - c**2*Gc**3*Qc(c**3), unk))                  # (6)
            eqs.append(P3(w*A*tau - 1, unk))                                         # (7)
            if k == 2: eqs.append(P3(w2*(kap[0] - kap[1]) - 1, unk))
            eqs = [e for e in eqs if not Poly(e.as_expr(), *unk, modulus=3).is_zero]
            degs = sorted(e.total_degree() for e in eqs)
            t0 = time.time()
            Gb = groebner([e.as_expr() for e in eqs], *unk, modulus=3, order='grevlex', method=METHOD)
            unit = (len(Gb.exprs) == 1 and Gb.exprs[0] == 1)
            print("f2d6-eval k=%d s=%d%s  equations %2d unknowns %2d  degrees %s  basis size %3d  unit ideal: %s  (%.1f s)"
                  % (k, s, " control" if control else "", len(eqs), len(unk), degs, len(Gb.exprs), unit, time.time() - t0), flush=True)
            ok &= (unit != control)
    return ok

if __name__ == '__main__':
    control = '--control' in sys.argv
    only = None
    for arg in sys.argv[1:]:
        if arg.startswith('--only='):
            only = [tuple(int(x) for x in part.split(':')) for part in arg[7:].split(',')]
    print("PARAMETERS: field GF(3); residual family (f,d,b) = (2,6,2), k in {1,2}, s in {1,2}; evaluated encoding;",
          "CONTROL (mark relations (3),(4) dropped: non-unit expected)" if control else "full system",
          "; method", METHOD, "; cases:", only if only else "all", flush=True)
    ok = run(control, only)
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)
