"""Second, independent encoding of the computation of Proposition 7.2 ((f,d,b) = (1,4,1)); Groebner bases over GF(3).

It does not use the polynomials V, E or the system (2.1).  Unknowns: D = z^4 + ep z + al (the shape proved by hand
in Proposition 7.2), B = z + be, F = f1 z + f0, K monic of degree k (k = 0..3), and the polynomial T of Lemma 2.1,
T = s z^(7-2k) + lower terms with unknown coefficients (deg T = d + 2b + 1 - 2k, leading coefficient s = +-1).
Equations (necessary for a marked solution, by Lemma 2.1: U = K^4 D T, U - 1 = z^2 B^4 N, N T = D^3 + z^5 F^3):
      (K^4 D T - 1) * T  =  z^2 B^4 (D^3 + z^5 F^3),
      B^3 | D F' - D' F   (here: f1 al - ep f0 + f0 be^3 = 0),
      al f1 != 0  (Rabinowitsch variable).
A Groebner basis {1} over GF(3) means: no solution over the algebraic closure.
Option --control: the divisibility B^3 | D F' - D' F and the two lowest coefficient equations (the mark at z = 0)
are dropped; the script then only reports whether the ideal is still the unit ideal (no assertion).
By default only k = 0 is run (about 10 s).  With --all also k = 1, 2, 3: on 6 December 2026 the case k = 1 did not
finish within 160 s (SymPy), so k >= 1 is confirmed only by small_boundary.py f1d4.
Prints one line per (k, s) and PASS / FAIL; exits non-zero on failure.
"""
import sys, time
from sympy import symbols, Poly, groebner, expand

z = symbols('z')
al, ep, be, f1, f0, w = symbols('al ep be f1 f0 w')

def coeff_eqs(expr, unk):
    p = Poly(expand(expr), z, *unk, modulus=3)
    eqs = {}
    for mon, co in p.terms():
        term = co
        for g, ex in zip(unk, mon[1:]): term = term * g**ex
        eqs[mon[0]] = eqs.get(mon[0], 0) + term
    return {e: Poly(v, *unk, modulus=3) for e, v in eqs.items()}

def run(control=False, kset=(0,)):
    ok = True
    D = z**4 + ep*z + al; B = z + be; F = f1*z + f0
    for k in kset:
        ks = list(symbols('k0:%d' % k)) if k else []
        K = z**k + sum(ks[i]*z**i for i in range(k))
        dT = 7 - 2*k
        ts = list(symbols('t0:%d' % dT))
        for s in (1, 2):
            T = s*z**dT + sum(ts[i]*z**i for i in range(dT))
            unk = [al, ep, be, f1, f0] + ks + ts + [w]
            ce = coeff_eqs((K**4*D*T - 1)*T - z**2*B**4*(D**3 + z**5*F**3), unk)
            if control:
                ce = {e: v for e, v in ce.items() if e >= 2}
            eqs = list(ce.values())
            if not control:
                eqs.append(Poly(f1*al - ep*f0 + f0*be**3, *unk, modulus=3))
            eqs.append(Poly(w*al*f1 - 1, *unk, modulus=3))
            eqs = [e for e in eqs if not Poly(e.as_expr(), *unk, modulus=3).is_zero]
            t0 = time.time()
            Gb = groebner([e.as_expr() for e in eqs], *unk, modulus=3, order='grevlex')
            unit = (len(Gb.exprs) == 1 and Gb.exprs[0] == 1)
            print("f1d4-alt k=%d s=%d%s  equations %2d unknowns %2d  basis size %3d  unit ideal: %s  (%.1f s)"
                  % (k, s, " control" if control else "", len(eqs), len(unk), len(Gb.exprs), unit, time.time() - t0), flush=True)
            if not control: ok &= unit
    return ok

if __name__ == '__main__':
    control = '--control' in sys.argv
    print("PARAMETERS: field GF(3); (f,d,b) = (1,4,1), k = 0 (all k in 0..3 with --all), s in {1,2}; encoding through T (no V, E);",
          "CONTROL (report only)" if control else "full system", flush=True)
    ok = run(control, (0, 1, 2, 3) if "--all" in sys.argv else (0,))
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)
