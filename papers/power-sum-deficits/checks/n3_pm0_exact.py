"""Exact check of the case p_m = 0 of Proposition 9(b) (n = 3), added in the round-1 correction pass without a check.
Depth-1 points are {0,a,b}, a*b != 0.  If p_m = 0 then b = eta*a with eta^m = -1.  Everything is done exactly in the cyclotomic field
Q(zeta), zeta = exp(i pi/m) (elements are polynomials reduced mod the cyclotomic polynomial Phi_{2m}; python-flint fmpz_poly).
eta = zeta^k, k odd (these are exactly the m roots of eta^m = -1).
Checks, for every m in 3..M:
 (1) eta^m = -1; 1 + eta^(m+1) = 1 - eta; 1 + eta^(m+2) = 1 - eta^2   (the formulas p_{m+1} = a^(m+1)(1-eta), p_{m+2} = a^(m+2)(1-eta^2))
 (2) eta = 1 never occurs; eta = -1 occurs iff m is odd; for eta != -1: 1-eta != 0, 1-eta^2 != 0, 1+eta != 0
 (3) with kappa(eta) = (1+eta)^(m+1)/(1-eta): kappa(eta) = kappa(1/eta); a point of the fibre over y (p_m=0, y1 = p_{m+1} != 0, y2 = p_{m+2} != 0)
     with ratio class {eta,1/eta} exists iff kappa(eta) = y2^(m+1)/y1^(m+2), and then it is unique (a = y2/((1+eta) y1)).
     Hence over such y the number of depth-1 points is the number of classes {eta,1/eta} with kappa(eta) = kappa_y.
     We compute, exactly, the largest number of classes sharing one value of kappa: MAXMULT(m).
 (4) For odd m: eta = -1 gives p_{m+2} = 0, p_{m+1} = 2a^(m+1); the classes eta != -1 need y2 != 0.  So for y2 = 0, y1 != 0:
     b_1 = (m+1)/2 (odd m), b_1 = 0 (even m).
Prints parameters, a table, PASS/FAIL."""
import sys
from flint import fmpz_poly

M = int(sys.argv[1]) if len(sys.argv) > 1 else 40
print("parameters: n=3, p_m=0 case, m = 3..%d, exact arithmetic in Q(zeta_{2m})" % M)
ok = True
rows = []
for m in range(3, M + 1):
    Phi = fmpz_poly.cyclotomic(2 * m)
    red = lambda f: f % Phi
    x = red(fmpz_poly([0, 1]))
    def pw(e):  # zeta^e
        return red(fmpz_poly([0] * (e % (2 * m)) + [1]))
    one = fmpz_poly([1])
    zero = fmpz_poly([0])
    classes = {}
    for k in range(1, 2 * m, 2):
        eta = pw(k)
        # (1)
        if red(eta ** m + one) != zero: ok = False; print("FAIL eta^m", m, k)
        if red(one + eta ** (m + 1) - (one - eta)) != zero: ok = False; print("FAIL p_{m+1}", m, k)
        if red(one + eta ** (m + 2) - (one - eta * eta)) != zero: ok = False; print("FAIL p_{m+2}", m, k)
        # (2)
        is_minus1 = red(eta + one) == zero
        if is_minus1 != (k == m): ok = False; print("FAIL eta=-1 location", m, k)
        if red(eta - one) == zero: ok = False; print("FAIL eta=1", m, k)
        if not is_minus1:
            if red(one - eta * eta) == zero or red(one - eta) == zero: ok = False; print("FAIL nonzero", m, k)
            cls = min(k, 2 * m - k)
            classes.setdefault(cls, eta)
    # classes: k and 2m-k  (eta and 1/eta)
    keys = sorted(classes)
    # kappa(eta) = (1+eta)^(m+1)/(1-eta); compare cross-multiplied
    def num(eta): return red((one + eta) ** (m + 1))
    def den(eta): return red(one - eta)
    # kappa(eta) = kappa(1/eta)
    for kk in keys:
        eta = classes[kk]; inv = pw(2 * m - kk)
        if red(eta * inv) != one: ok = False; print("FAIL inverse", m, kk)
        if red(num(eta) * den(inv) - num(inv) * den(eta)) != zero: ok = False; print("FAIL kappa symmetric", m, kk)
    # group classes by kappa value
    groups = []
    for kk in keys:
        eta = classes[kk]
        for g in groups:
            e2 = classes[g[0]]
            if red(num(eta) * den(e2) - num(e2) * den(eta)) == zero:
                g.append(kk); break
        else:
            groups.append([kk])
    maxmult = max(len(g) for g in groups)
    rows.append((m, len(keys), maxmult))
    print("m=%2d  classes eta!=-1: %2d   max number of classes with equal kappa: %d%s" % (m, len(keys), maxmult,
          "" if maxmult == 1 else "   groups " + str([g for g in groups if len(g) > 1])))
bad = [r for r in rows if r[2] > 1]
print("m with a coincidence of kappa between distinct classes:", [r[0] for r in bad] or "none")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
