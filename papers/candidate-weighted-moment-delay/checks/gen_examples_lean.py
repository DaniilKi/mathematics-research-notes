# generates the Lean snippet for the explicit examples of the moment note (run once; output pasted into lean/MomentReduction.lean)
import sympy as sp
b,c=sp.symbols('b c')
K=b*(1-b)
def coeffs(poly):
    P=sp.Poly(sp.expand(poly),b)
    return {m[0]:sp.expand(co) for m,co in zip(P.monoms(),P.coeffs())}
def lean_expr(e):
    e=sp.expand(e)
    return str(e).replace('**','^')
def rhs(poly):
    cs=coeffs(poly)
    return " + ".join(f"C ({lean_expr(co)}) * X ^ {n}" for n,co in sorted(cs.items()))
def integ(poly):
    return sp.expand(sum(co/(n+1) for n,co in coeffs(poly).items()))
W2=12*c*b**2+(6-12*c)*b+(2*c-3)
W1=2*b-1
out={}
out['K W1^2']=rhs(K*W1**2); out['mu2 W1']=integ(K*W1**2)
out['K W2^2']=rhs(K*W2**2); out['mu2 W2']=sp.factor(integ(K*W2**2))
out['K2 W2^3']=rhs(K**2*W2**3)
m3=integ(K**2*W2**3)
q,r=sp.div(sp.Poly(m3,c),sp.Poly(20*c**2+63,c))
out['mu3 W2']=m3; out['q']=q.as_expr(); out['r']=r.as_expr()
for k,v in out.items(): print(k,'=',v)
