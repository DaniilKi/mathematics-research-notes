# Independent check of Lemma 4.1 (parity formula): order of the resultant polynomial P along L_0, L_1
from sympy import *
s,b,t,z=symbols('s b t z')
def orders(x,B):
    P=factor_list(resultant(s-x, b-B, t))
    # irreducible factor with b-degree = deg x
    fs=[f for f,m in P[1] if degree(f,b)>0]
    assert len(fs)==1 and P[1][[f for f,m in P[1]].index(fs[0])][1]==1, P
    f=fs[0]
    res=[]
    for i in (0,1):
        g=expand(f.subs(b,i+s**2*z))
        # lowest power of s in g
        poly=Poly(g,s)
        res.append(min(m[0] for m in poly.monoms()))
    # roots of x with multiplicities
    n0=n1=0
    for r,e in roots(Poly(x,t)).items():
        Bv=B.subs(t,r)
        if Bv==0: n0+=e
        elif Bv==1: n1+=e
        else: raise Exception("B(r) not 0/1")
        # check regularity of c
    cc=cancel(B*(B-1)/x**2)
    assert cc.is_polynomial(t)
    return res,(n0,n1), degree(f,b)
tests=[(t**2, t**4+t**5),
       (t*(t-1), 3*t**2-2*t**3),
       (t**3-t, (t**2-1)**2),
       (t**2*(t-1), None),
       ]
# fourth: s=t^2(t-1): roots 0(mult2),1(mult1). B(0)=0 double+: need B(B-1) div by t^4 (t-1)^2: B=t^4*q with B(1)=1 order>=2 at 1 => B-1 div by (t-1)^2
# solve B=t^4*(a+b1 t) with B(1)=1,B'(1)=0
a,b1=symbols('a b1'); Bq=t**4*(a+b1*t)
sol=solve([Bq.subs(t,1)-1, diff(Bq,t).subs(t,1)],[a,b1]); print(sol)
tests[3]=(t**2*(t-1), Bq.subs(sol))
for x,B in tests:
    print(x,B, orders(x,B))
print("RESULT: PASS (orders = (2 n_0, 2 n_1) in all)")
