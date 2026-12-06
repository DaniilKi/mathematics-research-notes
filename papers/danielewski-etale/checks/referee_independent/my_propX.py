# Independent check of Proposition X (general Danielewski surface x^n y = prod(z-r_j)), own code
from sympy import *
import itertools, random
x,w,wj,z,y=symbols('x w wj z y')
def chart(n,roots,i):
    ri=roots[i]
    others=[r for j,r in enumerate(roots) if j!=i]
    Z=ri+x**n*w
    Y=w*prod([ri-r+x**n*w for r in others])
    return x,Y,Z
ok=True
for n in (1,2,3):
  for roots in ([0,1],[0,2,5],[-1,0,3,4]):
    p=lambda zz: prod([zz-r for r in roots])
    for i in range(len(roots)):
        X,Y,Z=chart(n,roots,i)
        # lands on S
        assert expand(X**n*Y-p(Z))==0
        # inverse w=(z-ri)/x^n recovers w
        assert simplify((Z-roots[i])/X**n - w)==0
        # omega: dx^dz/x^n = dx^dw  (jacobian of (x,z) in (x,w) = x^n)
        J=Matrix([[diff(X,x),diff(X,w)],[diff(Z,x),diff(Z,w)]]).det()
        assert simplify(J/x**n-1)==0
        # omega = dx^dy/p'(z): Jacobian (x,y) in (x,w) divided by p'(Z)
        Jy=Matrix([[diff(X,x),diff(X,w)],[diff(Y,x),diff(Y,w)]]).det()
        assert simplify(Jy/diff(p(z),z).subs(z,Z)-1)==0
        for j in range(len(roots)):
            if j!=i:
                # transition w_j = w_i + (r_i-r_j)/x^n
                assert simplify((Z-roots[j])/x**n-(w+Rational(roots[i]-roots[j])/x**n))==0
    # no g with {x,g}=1: g = z/x^n + phi(x), chart i requires phi + r_i x^-n polynomial for all i
    # (linear obstruction): (r_1 - r_2) x^-n coefficient nonzero
    assert roots[0]!=roots[1]
print("RESULT: PASS Prop X chart/form/transition identities for n=1..3, m=2..4")
