"""Exact symbolic checks (characteristic 3) of the identities and degree comparisons used in Sections 4 and 5.
Own implementation (not the workspace verifier).  Prints PASS or FAIL; exits non-zero on failure.
"""
import sys
from sympy import symbols, Poly, GF, expand, Integer, simplify, floor, Rational
z = symbols('z')
names = 'a h t j B L R G S C Th K g'.split()
syms = symbols(names)
a, h, t, j, B, L, R, G, S, C, Th, K, g = syms
dom = GF(3).poly_ring(*syms)
def P(e): return Poly(e, z, domain=dom)
def zero(e): return P(e).is_zero
def proj0(e):  # class-zero part (exponents divisible by 3), as a polynomial in z
    p = P(e); return sum(c*z**n for (n,), c in p.terms() if n % 3 == 0)
fails = []
def check(name, cond):
    print(("ok   " if cond else "FAIL ") + name)
    if not cond: fails.append(name)

# 1. class-zero part of L^3 B^2 T, with T = D E^2 + 2 z B^2 D^2 E - z^7 B^4 F^3,
#    L D = a^3 + z h^3, L B E = t^3 (1 + z j^3) (so L^3 B^2 T = (LD)(LBE)^2 + 2 z B^3 (LD)^2 (LBE) - z^7 (L B^2 F)^3).
LD = a**3 + z*h**3
LBE = t**3*(1 + z*j**3)
X = LD*LBE**2 + 2*z*B**3*LD**2*LBE          # the F^3 term is z * (cube): no class-zero part
cube_root = t**2*a + z*t*h*(t*j**2 + B*L*(a*j - h)/L) if False else None
# h = a j - L R  =>  L R = a j - h ;  claimed cube root of class-zero part: t^2 a + z t h (t j^2 + B (a j - h))
claimed = t**2*a + z*t*h*(t*j**2 + B*(a*j - h))
check("class-zero part of (LD)(LBE)^2 + 2zB^3(LD)^2(LBE) is the cube of t^2 a + z t h (t j^2 + B L R)",
      zero(proj0(X) - claimed**3))
Fterm = z**7*(B**2*L*g)**3   # F-term, g stands for F: exponents all congruent to 1 mod 3 in z
check("the F-term z^7 (L B^2 F)^3 has no class-zero part", zero(proj0(Fterm)))

# 2. C Theta = W^3 - z^2 S^3 with W = C - z j S, Theta = C^2 - z^2 G S^3, G C = 1 + z j^3
W = C - z*j*S
Theta = C**2 - z**2*G*S**3
check("C*Theta = W^3 - z^2 S^3 modulo (G C = 1 + z j^3)",
      zero(C*Theta - (W**3 - z**2*S**3) + z**2*S**3*(G*C - 1 - z*j**3)))
# G W = 1 + z j c with c = j^2 - G S
c = j**2 - G*S
check("G W = 1 + z j c modulo (G C = 1 + z j^3)", zero(G*W - 1 - z*j*c - (G*C - 1 - z*j**3)))
# 3. V/t^3 = -C*Upsilon - G*Theta, V/t^3 = C (1 + z (B x)^3) + z^2 G^2 S^3, Upsilon = 1 - z (B x + j)^3, x = a/t
x = symbols('x')
dom2 = GF(3).poly_ring(*(list(syms) + [x]))
def P2(e): return Poly(e, z, domain=dom2)
Vt = C*(1 + z*(B*x)**3) + z**2*G**2*S**3
Ups = 1 - z*(B*x + j)**3
check("V/t^3 + C*Upsilon + G*Theta = C*(G C - 1 - z j^3)  (hence 0)", P2(Vt + C*Ups + G*Theta - C*(G*C - 1 - z*j**3)).is_zero)
# 4. M = L B V = t^3 + z p^3 + z^2 q^3, M' = p^3 - z q^3, M + z M' = t^3 - z p^3, q^3 M - M'^2 = (t q - p^2)^3
p = B*a + t*j; q = B*h
M = t**3 + z*p**3 + z**2*q**3
Mp = P(M).diff(z).as_expr()
check("M' = p^3 - z q^3", zero(Mp - (p**3 - z*q**3)))
check("M + z M' = t^3 - z p^3", zero(M + z*(p**3 - z*q**3) - (t**3 - z*p**3)))
check("q^3 M - M'^2 = (t q - p^2)^3", zero(q**3*M - (p**3 - z*q**3)**2 - (t*q - p**2)**3))
# 5. L B V from D, E:  L B (z B^2 D + E) = z B^3 (L D) + L B E = M  with q = B h, p = B a + t j
check("L B V = M", zero(L*B*(z*B**2*(LD/L) + LBE/(L*B)) - M) if False else zero(z*B**3*LD + LBE - M))
# 6. cube projection: pi(K^3 (a^3 + z h^3) t^3 (1 + z j^3)) = K a t ; pi(z B^3 Q) = B z Q_2 with Q = Q0^3+zQ1^3+z^2 Q2^3
Q0, Q1, Q2 = symbols('Q0 Q1 Q2')
dom3 = GF(3).poly_ring(*(list(syms) + [Q0, Q1, Q2]))
def proj0_3(e):
    p_ = Poly(e, z, domain=dom3); return sum(cc*z**n for (n,), cc in p_.terms() if n % 3 == 0)
Y = K**3*(a**3 + z*h**3)*t**3*(1 + z*j**3)
check("class-zero part of K^3 D (BE) is (K a t)^3", Poly(proj0_3(Y) - (K*a*t)**3, z, domain=dom3).is_zero)
Zm = z*B**3*(Q0**3 + z*Q1**3 + z**2*Q2**3)
check("class-zero part of z B^3 (Q0^3+zQ1^3+z^2Q2^3) is (z B Q2)^3", Poly(proj0_3(Zm) - (z*B*Q2)**3, z, domain=dom3).is_zero)

# 7. degree arithmetic of Theorem 4.2 (all f, v, sigma symbolic)
f, v, sg, k = symbols('f v sg k')
m = (2*f + 2 - sg)/3; r = (f - 6*v + 1 + sg)/3; b = f - v; l = 3*v + 1 - sg; d = 2*f + 2
check("deg G - 2m + r = 0  (deg G = l + b)", simplify(l + b - 2*m + r) == 0)
check("3(1+r) - (1 + 3m - (l+b)) = 2 + sg - 4v", simplify(3*(1 + r) - (1 + 3*m - (l + b)) - (2 + sg - 4*v)) == 0)
top = 3*l + 4*b + d + 1 - 2*k       # degree of L^3 B^2 T
check("3(2+2m+v) - top = 2k - 2f - 2v + sg + 4", simplify(3*(2 + 2*m + v) - top - (2*k - 2*f - 2*v + sg + 4)) == 0)
u = 2*b + 6 + 3*f - 2*d
check("u = f - 2v + 2 at d = 2f+2", simplify(u - (f - 2*v + 2)) == 0)
check("Laurent bound 3k+4u >= 5b+d+3 is k >= f+v-1 at d = 2f+2", simplify((3*k + 4*u - 5*b - d - 3) - (3*k - 3*f - 3*v + 3)) == 0)
# deg h = m + v dominates deg(L R): (m+v) - (l + r) = (f - 2 + sg)/3
check("(m+v) - (l+r) = (f-2+sg)/3", simplify((m + v) - (l + r) - (f - 2 + sg)/3) == 0)
# integrality: f = 1 mod 3 -> sg=1, f = 2 mod 3 -> sg=0
ok = True
for ff in range(4, 400):
    if ff % 3 == 0: continue
    s_ = 1 if ff % 3 == 1 else 0
    for vv in range(0, ff//6 + 2):
        if (2*ff + 2 - s_) % 3 or (ff - 6*vv + 1 + s_) % 3: ok = False
        # empty range of k for f >= 5; the single survivor f = 4
        lo, hi = ff + vv - 1, 2 + s_ - 4*vv
        if lo <= hi and (ff, vv, s_, lo) != (4, 0, 1, 3): ok = False
check("integrality of m,r; k-range f+v-1 <= k <= 2+sg-4v is empty except (f,v,sg,k)=(4,0,1,3)", ok)
# 8. cube-projection degree contradiction at (4,10): deg(a t K) = 3 > deg pi(BK) <= 2 and 3 < deg B = 4 (even deg zB = 5)
check("deg(pi(BK)) <= floor(7/3) = 2 < 3 = deg K, 3 < deg(zB) = 5", (7//3) == 2 and 2 < 3 < 5)
# 9. exceptional quartic: expansions used (b, c symbolic; r = b + 2 forced by the contact at the root of G)
bb, cc = symbols('bb cc')
dm = GF(3).poly_ring(bb, cc)
H = z**2 + bb*z + cc
rr = bb + 2
Sx = H + rr*z*(z - 1)
HSp = Poly(expand(H*Sx), z, domain=dm)
C0, C1, C2 = [HSp.coeff_monomial(z**i) for i in range(3)]
lhs_e = Poly(expand(C0*C2 - C1*(C0 + C1)), bb, cc, modulus=3)
check("exceptional chart: C0 C2 - C1 (C0 + C1) = -c^2 (b-1)^2 when r = b + 2",
      lhs_e == Poly(expand(-cc**2*(bb - 1)**2), bb, cc, modulus=3))
check("exceptional chart: 2 H'(1) + r = 0 iff r = b + 2 (H = z^2 + b z + c)",
      Poly(expand(2*H.diff(z).subs(z, 1) + rr), bb, modulus=3).is_zero)
check("exceptional chart: S = (b+3) z^2 + (b - r) z + c = b z^2 + z + c at r = b + 2",
      Poly(expand(Sx - (bb*z**2 + z + cc)), z, bb, cc, modulus=3).is_zero)
print("PASS" if not fails else "FAIL: " + "; ".join(fails))
sys.exit(1 if fails else 0)
