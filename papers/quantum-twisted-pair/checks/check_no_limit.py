"""Remark (b): the pole at q = 1 cannot be removed by rescaling.

PBW coefficients of P and Q (own expansion, pbw_expand.py).  Three of them:
   p00 = coefficient of u^0 v^0 in P  =  beta / (q (1-q)),
   r00 = coefficient of u^0 v^0 in Q  = -q (1 - (1-q) t) / (1-q)^2,
   r10 = coefficient of u^1 v^0 in Q  = -q^2 (beta (1-(1-q) t) + (1-q)^2) / (beta (1-q)^3),
and the exact identity   1/beta = r00/q - (1-q) r10 / q^2    (identity in Q(q,beta,t)).
Consequence (Proposition): let O be a local domain with maximal ideal m, fraction field K, q in O with 1-q in m (so q is a unit).
If beta, c in K^x and t in K are such that cP and c^-1 Q have all PBW coefficients in O, then
   c*beta = q(1-q) * (c p00 / ... ) in (1-q)O   [from c p00 in O]   and   1/(c beta) in O  [from the identity applied to c^-1 Q],
so 1 = (c beta)(1/(c beta)) in (1-q)O, contradicting 1-q in m.   This script checks the three coefficients and the identity.
"""
import sys, sympy as sp
sys.path.insert(0, '.')
import pbw_expand as pe
q, b, t = pe.q, pe.b, pe.t
p00 = pe.P[(0, 0)]; r00 = pe.Q[(0, 0)]; r10 = pe.Q[(1, 0)]
e = 1 - q
ok = True
ok &= sp.cancel(p00 - b / (q * e)) == 0
ok &= sp.cancel(r00 + q * (1 - e * t) / e ** 2) == 0
ok &= sp.cancel(r10 + q ** 2 * (b * (1 - e * t) + e ** 2) / (b * e ** 3)) == 0
ok &= sp.cancel(1 / b - (r00 / q - e * r10 / q ** 2)) == 0
print("coefficients and identity 1/beta = r00/q - (1-q) r10/q^2 verified over Q(q,beta,t):", ok)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
