# Independent check of Theorem F: Jacobian -2 on both charts (exact rationals at random points), polynomiality of f1,f2 via exact division, gluing
from sympy import *
import random
x,y,z,zp=symbols('x y z zp')
W=symbols('W'); tt=symbols('t')
p=Rational(7,6)*W**6+4*W**5-Rational(5,3)*W**4-Rational(28,3)*W**3+Rational(1,2)*W**2+Rational(10,3)*W
# check the factored form given in the paper
alt=diff(W**2*(W+1)*(W-1)*(-Rational(5,3)-W/6+Rational(2,3)*W**2+W**3/6),W)
assert expand(alt-p)==0
q=integrate(expand(tt*diff(p,W).subs(W,tt)/2),(tt,0,W))
def maps(g,zz):
    gam=g+2*x*y-x**2*zz
    u=1+x*y; w=gam*u
    f3=gam*x
    f2=(p.subs(W,w)+2*gam)/(gam*x)
    f1=(q.subs(W,w)+gam*w)/(gam*x)**2
    return f1,f2,f3,gam
for (g,zz,name) in [(-1,z,'chart1'),(1,zp,'chart2')]:
    f1,f2,f3,gam=maps(g,zz)
    # polynomiality: exact division of numerators
    n2=expand(numer(together(f2))); d2=expand(denom(together(f2)))
    # use polynomial division in Q[x,y,zz]
    num2=Poly(expand(p.subs(W,gam*(1+x*y))+2*gam),x,y,zz)
    q2,r2=div(num2,Poly(expand(gam*x),x,y,zz))
    num1=Poly(expand(q.subs(W,gam*(1+x*y))+gam*gam*(1+x*y)),x,y,zz)
    q1,r1=div(num1,Poly(expand((gam*x)**2),x,y,zz))
    print(name,'remainders zero:',r2.is_zero,r1.is_zero,'total degrees',q1.total_degree(),q2.total_degree(),Poly(expand(gam*x),x,y,zz).total_degree())
    assert r2.is_zero and r1.is_zero
    F1=q1.as_expr(); F2=q2.as_expr()
    J=Matrix([[diff(F,v) for v in (x,y,zz)] for F in (F1,F2,expand(gam*x))])
    d=expand(J.det())
    print(name,'det =',d)
    assert d==-2
# gluing: F1(x,y,z) with z=zp-2/x^2 equals F2 chart2
f1a,f2a,f3a,_=maps(-1,z); f1b,f2b,f3b,_=maps(1,zp)
for fa,fb in [(f1a,f1b),(f2a,f2b),(f3a,f3b)]:
    assert simplify(fa.subs(z,zp-2/x**2)-fb)==0
print("RESULT: PASS")
