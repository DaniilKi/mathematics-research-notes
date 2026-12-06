"""Independent check (hardening): Theorem C Step 5 normalisation.
D = {b = i' + s^2 h(s)} (i' in {0,1}); automorphism alpha_{1,1,k}: (s,Z,c)->(s, Z+s^2 k(s), c + Z k/2 + s^2 k^2/4).
Claim in paper: alpha_{1,1,-h} maps D to D_0={b=c=0} (for i'=0).  Here b=(Z+1)/2, so D: Z=-1+2 s^2 h(s).
We test which k works."""
import sympy as sp
s,Z,c,h0,h1,h2,k = sp.symbols('s Z c h0 h1 h2 k')
h = h0+h1*s+h2*s**2
def alpha(kk):
    return (s, Z+s**2*kk, c+Z*kk/2+s**2*kk**2/4)   # eps=1, lambda=1
# D parametrised by s: b = s^2 h, so Z = -1+2 s^2 h, c = b(b-1)/s^2
bD = s**2*h
pt = (s, 2*bD-1, sp.cancel(bD*(bD-1)/s**2))
ok=True
for kk,name in [(-h,'-h'),(-2*h,'-2h')]:
    a = alpha(kk)
    img = [sp.expand(e.subs({s:pt[0],Z:pt[1],c:pt[2]},simultaneous=True)) for e in a]
    bimg = sp.expand((img[1]+1)/2)
    print("k =",name," image b =",bimg," image c =",sp.expand(img[2]), " image s =", img[0])
# check alpha preserves S for general k
a=alpha(k)
rel = sp.expand(4*a[2]*a[0]**2 - (a[1]**2-1))
rel0 = sp.expand(rel.subs(c,(Z**2-1)/(4*s**2)))
print("alpha preserves S:", sp.simplify(rel0)==0)
good = [sp.expand(((alpha(-2*h)[1].subs({s:pt[0],Z:pt[1]},simultaneous=True))+1)/2)==0]
print("RESULT:", "PASS (alpha_{1,1,-2h} sends D to D_0; alpha_{1,1,-h} does not)" if good[0] else "FAIL")
import sys; sys.exit(0 if good[0] else 1)
