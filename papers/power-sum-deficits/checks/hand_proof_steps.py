"""Step checks for the hand proof of Theorem 1(b) (exact, sympy).
(1) Jacobian identity: det d(p_d,...,p_{d+r-1})/d(e_1..e_r) = (-1)^{?} * prod_{j=d}^{d+r-1} j * e_r^{d-1}  (up to sign), r<=4, d<=6,
    with p_j expressed in the elementary symmetric functions e_i of r variables via Newton's identities.
(2) Newton step: with S_j the power sums of k variables written in the elementary u_1..u_k, S_j lies in the ideal
    m*J, m=(u_1..u_k), J=(S_m,...,S_{m+k-1}), for m<=4 and j = m+k, ..., m+k+3 (k=1,2,3), by Groebner-basis membership.
(3) Length: dim K[u]/J = C(m+k-1,k) for k<=3, m<=5 (weights 1..k, standard monomials of a Groebner basis), the number the Hilbert series gives.
Prints parameters, PASS/FAIL, exit non-zero on failure."""
import sys
from math import comb
import sympy as sp
from sympy.polys.orderings import grevlex
from sympy import symbols, Poly, QQ, groebner, Matrix

def power_sums_in_e(e, upto):
    r = len(e); E = [1] + list(e); p = [r]
    for j in range(1, upto + 1):
        s = 0
        for i in range(1, min(j - 1, r) + 1):
            s += (-1) ** (i - 1) * E[i] * p[j - i]
        if j <= r: s += (-1) ** (j - 1) * j * E[j]
        p.append(sp.expand(s))
    return p

def check_jacobian():
    for r in range(1, 5):
        e = symbols('e1:%d' % (r + 1))
        p = power_sums_in_e(e, 6 + r)
        for d in range(1, 7):
            M = Matrix([[sp.diff(p[d + a], e[b]) for b in range(r)] for a in range(r)])
            det = sp.expand(M.det())
            pr = 1
            for j in range(d, d + r): pr *= j
            want = sp.expand(pr * e[r - 1] ** (d - 1))
            if sp.expand(det - want) != 0 and sp.expand(det + want) != 0:
                print("FAIL jacobian", r, d, det, want); return False
    return True

def check_membership_and_length():
    for k in (1, 2, 3):
        u = symbols('u1:%d' % (k + 1))
        for m in range(1, 6):
            S = power_sums_in_e(u, m + k + 4)
            J = [S[m + i] for i in range(k)]
            mJ = [ui * g for ui in u for g in J]
            G = groebner(mJ, *u, order='grevlex', domain=QQ)
            if m <= 4:
                for j in range(m + k, m + k + 4):
                    if not G.contains(S[j]):
                        print("FAIL membership", k, m, j); return False
            GJ = groebner(J, *u, order='grevlex', domain=QQ)
            lms = [Poly(g, *u).monoms(order=grevlex)[0] for g in GJ.exprs]
            seen = set(); st = [tuple([0] * k)]
            while st:
                mon = st.pop()
                if mon in seen or any(all(mon[i] >= lm[i] for i in range(k)) for lm in lms): continue
                seen.add(mon)
                if sum(mon) > 200: print("FAIL infinite"); return False
                for i in range(k):
                    nm = list(mon); nm[i] += 1; st.append(tuple(nm))
            if len(seen) != comb(m + k - 1, k):
                print("FAIL length", k, m, len(seen)); return False
    return True

def main():
    print("parameters: Jacobian r<=4,d<=6; membership k<=3,m<=4,j=m+k..m+k+3; length k<=3,m<=5")
    ok = check_jacobian(); print("jacobian identity:", ok)
    ok2 = check_membership_and_length(); print("S_j in mJ and dim K[u]/J = L_k:", ok2)
    if ok and ok2: print("PASS hand_proof_steps"); sys.exit(0)
    print("FAIL hand_proof_steps"); sys.exit(1)
main()
