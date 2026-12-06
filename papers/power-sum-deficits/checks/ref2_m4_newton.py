"""Referee round 2: independent numerical certificate for the (3,4) double point.
Unknowns a,b,A,B (the roots, not s,q).  Equations: power sums of {0,a,b} and {0,A,B} for exponents 4,5,6 equal each other,
and p4 = 1.  4 equations, 4 unknowns.  Newton at 120 digits from the paper's approximate (s,q,S,Q), then
(i) residual, (ii) nonsingular Jacobian + Kantorovich-type bound with a crude Lipschitz constant, (iii) two points distinct, depth exactly 1,
(iv) the elimination polynomial of the worker's script (degree 20 in Q) vanishes at Q."""
import mpmath as mp
mp.mp.dps = 120
s0 = mp.mpc(0, '0.0903314404270609'); q0 = mp.mpf('-0.715290090156894')
S0 = mp.mpc(0, '2.06429476247519');  Q0 = mp.mpf('-1.16625330756969')
def roots(s, q):
    d = mp.sqrt(s*s - 4*q); return (s+d)/2, (s-d)/2
a, b = roots(s0, q0); A, B = roots(S0, Q0)
def F(v):
    a, b, A, B = v
    P = lambda j: (a**j + b**j, A**j + B**j)
    return [a**4+b**4-1, A**4+B**4-1, (a**5+b**5)-(A**5+B**5), (a**6+b**6)-(A**6+B**6)]
x = [a, b, A, B]
for it in range(12):
    f = F(x)
    J = mp.matrix(4, 4)
    ex = {0: [4,5,6], }
    a_,b_,A_,B_ = x
    J[0,0]=4*a_**3; J[0,1]=4*b_**3; J[0,2]=0; J[0,3]=0
    J[1,0]=0; J[1,1]=0; J[1,2]=4*A_**3; J[1,3]=4*B_**3
    J[2,0]=5*a_**4; J[2,1]=5*b_**4; J[2,2]=-5*A_**4; J[2,3]=-5*B_**4
    J[3,0]=6*a_**5; J[3,1]=6*b_**5; J[3,2]=-6*A_**5; J[3,3]=-6*B_**5
    dx = mp.lu_solve(J, mp.matrix(f))
    x = [x[i]-dx[i] for i in range(4)]
res = max(abs(v) for v in F(x))
print("residual after Newton:", mp.nstr(res, 3))
a_,b_,A_,B_ = x
print("a,b =", mp.nstr(a_,12), mp.nstr(b_,12)); print("A,B =", mp.nstr(A_,12), mp.nstr(B_,12))
for name, pts in (("point1", (a_, b_)), ("point2", (A_, B_))):
    print(name, [mp.nstr(pts[0]**j+pts[1]**j, 15) for j in (4,5,6)])
# nonsingular J
beta = mp.norm(mp.inverse(J), 1)
print("||J^-1||_1 =", mp.nstr(beta, 6), " cond-ish; det J =", mp.nstr(mp.det(J), 6))
# distinct and nonzero
q1, q2 = a_*b_, A_*B_
print("q=ab:", mp.nstr(q1,10), " Q=AB:", mp.nstr(q2,10), " q-Q:", mp.nstr(q1-q2,10), " |a|,|b|,|A|,|B| min:", mp.nstr(min(abs(v) for v in x),6))
# same multiset? the two multisets {a,b},{A,B} differ iff no matching
same = (abs(a_-A_)+abs(b_-B_) < 1e-30) or (abs(a_-B_)+abs(b_-A_) < 1e-30)
print("same multiset:", same)
# Kantorovich: eta = beta*res ; K bound for Lipschitz of J on ball r=1e-6: entries up to 30*|v|^4 -> second derivs <= 120*(R)^3 ; R = max|x|+1
R = max(abs(v) for v in x) + 1
K = 4*(6*5*R**4)  # crude: sum of |second derivative| entries (generous)
h = beta*K*beta*res
print("Kantorovich h = beta^2 K res =", mp.nstr(h, 3), "(< 1/2 => exact root within", mp.nstr(2*beta*res, 3), ")")
# worker's degree-20 polynomial at Q
Qv = q2
poly = 1600*Qv**20 - 12800*Qv**18 + 44000*Qv**16 - 80800*Qv**14 + 75700*Qv**12 - 13560*Qv**10 - 41280*Qv**8 + 33660*Qv**6 + 225*Qv**4 - 9720*Qv**2 + 2916
polyq = 0
for Qc in (q1, q2):
    pv = 1600*Qc**20 - 12800*Qc**18 + 44000*Qc**16 - 80800*Qc**14 + 75700*Qc**12 - 13560*Qc**10 - 41280*Qc**8 + 33660*Qc**6 + 225*Qc**4 - 9720*Qc**2 + 2916
    print("degree-20 polynomial at", mp.nstr(Qc, 8), "=", mp.nstr(pv, 3))
good = res < mp.mpf(10)**-100 and abs(q1-q2) > 0.1 and not same and h < 0.5 and min(abs(v) for v in x) > 0.1
print("PASS" if good else "FAIL")
