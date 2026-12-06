"""Round 2: the 'two coefficient identities' of note 12, Section 4 (end), checked on the stored p=7 pair of order_jump_pairs.json.
Claims: on the canonical mod-49 branch  x = [v^(p-1)]X_0 = 6u^13 (x' = f = u^12),  y = [v^(2p-1)]Q-digit = 5u^24 (= -f' x),
and the forced new top monomial of P modulo 7^4 is exactly 343 u^37 v^18 (coefficient -c y^3 u^? with c=u^-35).
Exact integer arithmetic.  Prints PASS or FAIL."""
import json, sys
from pathlib import Path
d = json.load(open(Path(__file__).with_name('order_jump_pairs.json')))
P, Q = d['7']['P'], d['7']['Q']
def red(L, m): return {(i, j): c % m for i, j, c in L if c % m}
ok = True
p = 7
# x: P = u + 7 X + ...: coefficient of u^13 v^6 modulo 49 is 7*6
ok &= red(P, 49).get((13, 6)) == 7 * 6
# y: Q = v - u^12 v^7 + 7 Y + ...: coefficient of u^24 v^13 modulo 49 is 7*5
ok &= red(Q, 49).get((24, 13)) == 7 * 5
# arithmetic of the formulas: x' = f  <=> 13 x_coef = 1 mod 7;  y = -f' x
f = (12 % p)            # f = u^12 -> f' = 12 u^11
xc = 6                  # x = 6 u^13
ok &= (13 * xc) % p == 1
ok &= (-(12 * xc)) % p == 5
# the forced top monomial: -c y^3 = -(5)^3 = 1 mod 7 times u^(-35+72) = u^37, scaled by p^3
ok &= (-(5 ** 3)) % p == 1
t = red(P, p ** 4)
top = {k: v for k, v in t.items() if k[1] == 18}
ok &= top == {(37, 18): 343}
print('top-order terms of P mod 7^4:', top)
print('PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
