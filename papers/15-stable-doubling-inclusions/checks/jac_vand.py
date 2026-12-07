"""Jacobian of (A,B,s) with respect to (u,v,w) vs Vandermonde of the four roots (paper 15, step 3)."""
import sympy as sp, sys
u,v,w=sp.symbols('u v w')
A=(u**2+v**2+w**2)/3; B=-u*v*w
s=sp.Rational(4,9)*(u**4+v**4+w**4-u**2*v**2-u**2*w**2-v**2*w**2)
J=sp.Matrix([[sp.diff(f,x) for x in (u,v,w)] for f in (A,B,s)])
d=sp.expand(J.det())
r=[u+v+w,u-v-w,-u+v-w,-u-v+w]
V=1
for i in range(4):
    for j in range(i+1,4): V*=(r[i]-r[j])
V=sp.expand(V)
c=sp.cancel(d/V)
print("J =",J.tolist()); print("det/V =",c)
ok=c.is_number and c!=0
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
