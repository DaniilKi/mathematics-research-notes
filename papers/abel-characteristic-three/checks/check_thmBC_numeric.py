"""Numerical (exact, python-flint over GF(3)) test of every identity in the proofs of Theorems B and C on random
instances of the ordinary normal form.  Different library and method from the symbolic SymPy checks.

An instance: random j, a divisor G = L*B of 1 + z j^3 (L, B products of irreducible factors), random a, R, t, F, K.
Then  h = a j - L R,  D = (a^3 + z h^3)/L,  E = t^3 (1 + z j^3)/(L B),  V = z B^2 D + E,
      T := D E^2 + 2 z B^2 D^2 E - z^7 B^4 F^3   (Lemma 2.3(1); no marked solution is needed for the identities).
Checked on every instance:
  1. L | a^3 + z h^3 and D = a^3 B C - z L^2 R^3;
  2. class-zero part of L^3 B^2 T equals (t^2 a + z t h (t j^2 + B L R))^3;
  3. G Xi = 1 + z j c,  C Theta = Xi^3 - z^2 Q^3   (Q = -R/t, c = j^2 - G Q, Xi = C - z j Q, Theta = C^2 - z^2 G Q^3);
  4. M = L B V = t^3 + z al^3 + z^2 be^3 (al = B a + t j, be = B h),  M' = al^3 - z be^3,
     M + z M' = t^3 - z al^3,  be^3 M - M'^2 = (t be - al^2)^3;
  5. V = - C Upsilon - t^3 G Theta,  Upsilon = t^3 - z al^3;
  6. class-two part of L^3 B^2 T equals z^2 L^2 W1 (J1 - B^3 A0) with LD = A0 + z A1, L BE = J0 + z J1, W1 = D (BE)' - D' (BE);
  6b. (relations (7.1)) B' K^2 D E = t^3 L K^2 R^3 (mod B);  class-zero part of K^3 (LD)(LBE) is (a t K)^3 for constant a;
  7. (Theorem C) class-zero part of K^3 D (BE) is (a t K)^3 when L = 1 and a is constant; class-zero part of z B^3 X
     is (z B X2)^3.
Prints PARAMETERS, the number of instances, PASS / FAIL; exits non-zero on failure.
"""
import sys, random
from flint import nmod_poly
P = 3
random.seed(20261206)
def poly(c): return nmod_poly(list(c), P)
z = poly([0, 1]); one = poly([1])
def rnd(d, monic=False, nonzero_const=False):
    c = [random.randrange(3) for _ in range(d + 1)]
    c[d] = 1 if monic else random.randrange(1, 3)
    if nonzero_const and c[0] == 0: c[0] = random.randrange(1, 3)
    return poly(c)
def cube(X):        # X(z)^3 = X(z^3) over GF(3)
    return X*X*X
def cls(X, r):      # part of X with exponents = r mod 3
    co = [int(c) for c in X.coeffs()]
    return poly([c if i % 3 == r else 0 for i, c in enumerate(co)])
def cuberoot(X):    # X with only exponents divisible by 3
    co = [int(c) for c in X.coeffs()]
    assert all(c == 0 for i, c in enumerate(co) if i % 3)
    return poly(co[0::3])
fails = []; count = 0
def need(name, cond):
    if not cond: fails.append(name)
for trial in range(4000):
    m = random.randrange(1, 6)
    j = rnd(m)
    Pi = one + z*cube(j)
    lc, facs = Pi.factor()
    facs = [g for g, e in facs for _ in range(e)]
    random.shuffle(facs)
    cut1 = random.randrange(0, len(facs) + 1); cut2 = random.randrange(cut1, len(facs) + 1)
    L = one; B = one
    for g in facs[:cut1]: L = L*g
    for g in facs[cut1:cut2]: B = B*g
    G = L*B
    a = rnd(random.randrange(0, 3)); R = rnd(random.randrange(0, 3)); t = random.randrange(1, 3)
    F = rnd(random.randrange(0, 4)); K = rnd(random.randrange(0, 4), monic=True)
    h = a*j - L*R
    LD = cube(a) + z*cube(h)
    D, rem = divmod(LD, L); need("L | a^3 + z h^3", rem == 0)
    C, rem = divmod(Pi, G); need("G | 1 + z j^3", rem == 0)
    E = (t**3 % P)*C
    need("D = a^3 B C - z L^2 R^3", D == cube(a)*B*C - z*L*L*cube(R))
    V = z*B*B*D + E
    T = D*E*E + 2*z*B*B*D*D*E - z**7*B**4*cube(F)
    X = cube(L)*B*B*T
    root0 = t*t*a + z*t*h*(t*j*j + B*L*R)
    need("class-zero part of L^3 B^2 T", cls(X, 0) == cube(root0))
    tinv = pow(t, -1, P)
    Q = (-tinv % P)*R
    c = j*j - G*Q; Xi = C - z*j*Q; Theta = C*C - z*z*G*cube(Q)
    need("G Xi = 1 + z j c", G*Xi == one + z*j*c)
    need("C Theta = Xi^3 - z^2 Q^3", C*Theta == cube(Xi) - z*z*cube(Q))
    al = B*a + t*j; be = B*h
    M = L*B*V
    need("M = t^3 + z al^3 + z^2 be^3", M == poly([t**3 % P]) + z*cube(al) + z*z*cube(be))
    Mp = M.derivative()
    need("M' = al^3 - z be^3", Mp == cube(al) - z*cube(be))
    need("M + z M' = t^3 - z al^3", M + z*Mp == poly([t**3 % P]) - z*cube(al))
    need("be^3 M - M'^2 = (t be - al^2)^3", cube(be)*M - Mp*Mp == cube(t*be - al*al))
    Ups = poly([t**3 % P]) - z*cube(al)
    need("V = -C Upsilon - t^3 G Theta", V == -(C*Ups) - (t**3 % P)*G*Theta)
    # class-two projection with components
    LP = (t**3 % P)*Pi
    A0 = cls(LD, 0); A1 = poly([int(x) for x in cls(LD, 1).coeffs()][1:]) if cls(LD, 1) != 0 else poly([0])
    J0 = cls(LP, 0); J1 = poly([int(x) for x in cls(LP, 1).coeffs()][1:]) if cls(LP, 1) != 0 else poly([0])
    need("LD, LP have no class-two part", cls(LD, 2) == 0 and cls(LP, 2) == 0)
    BE = B*E
    W1 = D*BE.derivative() - D.derivative()*BE
    need("L^2 W1 = A0 J1 - A1 J0", L*L*W1 == A0*J1 - A1*J0)
    need("class-two part of L^3 B^2 T", cls(X, 2) == z*z*L*L*W1*(J1 - cube(B)*A0))
    need("A0 P - J0 D = z L W1", A0*BE - J0*D == z*L*W1)
    # (B H)' = 2 D W1
    Hm = 2*D*D*E - z**6*B*B*cube(F)
    need("(B H)' = 2 D W1", (B*Hm).derivative() == 2*D*W1)
    need("T = D E^2 + z B^2 H = D V^2 - z^2 B^4 S", T == D*E*E + z*B*B*Hm and T == D*V*V - z*z*B**4*(cube(D) + z**5*cube(F)))
    # relation (7.1), second part: B' K^2 D E = t^3 L K^2 R^3 (mod B) holds in the normal form, without the mark
    need("B' K^2 D E = t^3 L K^2 R^3 mod B", (B.derivative()*K*K*D*E - (t**3 % P)*L*K*K*cube(R)) % B == 0)
    # relation (7.1), first part: the class-zero part of K^3 (LD)(LBE) is (a t K)^3 when a is constant
    if a.degree() == 0:
        need("class-zero part of K^3 (LD)(LBE) is (a t K)^3", cls(cube(K)*LD*LP, 0) == cube(t*a*K))
    # Theorem C projection (L = 1, a constant)
    a0 = random.randrange(1, 3); h2 = rnd(random.randrange(0, 4)); j2 = rnd(random.randrange(0, 4))
    D2 = poly([a0**3 % P]) + z*cube(h2); BE2 = (t**3 % P)*(one + z*cube(j2))
    need("class-zero part of K^3 D (BE) is (a t K)^3", cls(cube(K)*D2*BE2, 0) == cube((a0*t % P)*K))
    X2 = rnd(random.randrange(0, 7))
    comp2 = cls(X2, 2)
    Y2 = poly([int(x) for x in comp2.coeffs()][2:]) if comp2 != 0 else poly([0])   # X2 = ... + z^2 * Y2, Y2 a cube
    need("class-zero part of z B^3 X is (z B X_2)^3", cls(z*cube(B)*X2, 0) == cube(z*B*cuberoot(Y2)))
    count += 1
print("PARAMETERS: field GF(3); 4000 random instances of the ordinary normal form (seed 20261206); deg j in 1..5")
print("instances checked:", count, "; failed identities:", sorted(set(fails)))
print("PASS" if not fails else "FAIL")
sys.exit(1 if fails else 0)
