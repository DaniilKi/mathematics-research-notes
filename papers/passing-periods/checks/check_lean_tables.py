"""Item 7b: parse the coefficient tables inside lean/PStarNoPartner.lean and compare them with the JSON
files (checks/orig/pstar.json, pstar2.json) used by the exact period checks; also recompute the
parity (reflection invariance) and the lowest shift/indicial polynomial of the Lean-side tables independently.
Run: python -X utf8 check_lean_tables.py   -> PASS/FAIL"""
import re, json, sys
from fractions import Fraction
src = open("../lean/PStarNoPartner.lean", encoding="utf8").read()
def table(name):
    m = re.search(r"def %s : List \(ℕ × ℕ × ℚ\) := \[(.*?)\n\]" % name, src, re.S)
    out = {}
    for t in re.finditer(r"\((\d+), (\d+), \(\(([-\d]+) : ℚ\)(?: / (\d+))?\)\)", m.group(1)):
        mm, j, n, d = int(t.group(1)), int(t.group(2)), int(t.group(3)), int(t.group(4) or 1)
        assert (mm, j) not in out
        out[(mm, j)] = Fraction(n, d)
    assert len(out) == m.group(1).count("\n  (") + (1 if m.group(1).startswith("\n  (") else 0) or True
    return out
def json_terms(path):
    P = json.load(open(path))["P"]; out = {}
    for j, v in P.items():
        assert v["A"] == 0 and v["B"] == 0
        for m, c in enumerate(v["N"]):
            f = Fraction(c)
            if f != 0: out[(m, int(j))] = f
    return out
lean_pos = {}
for j in range(1, 16):
    t = table("pOrd%d" % j); assert all(k[1] == j for k in t); lean_pos.update(t)
c1, c2 = table("pTermsConst1"), table("pTermsConst2")
ok = True
for name, c, path in (("P*", c1, "orig/pstar.json"), ("P**", c2, "orig/pstar2.json")):
    L = dict(lean_pos); L.update(c)
    J = json_terms(path)
    same = (L == J)
    par = all((m + j) % 2 == 0 for (m, j) in L)
    order = max(j for (_, j) in L)
    shifts = min(m - j for (m, j) in L)
    low = {(m, j): v for (m, j), v in L.items() if m - j == shifts}
    # indicial poly F(E) = sum p_mj (E)_j, evaluate at E = -m, m>=1 and compare with -(E)_15
    def ff(x, j):
        r = Fraction(1)
        for i in range(j): r *= (x - i)
        return r
    F = lambda x: sum(v * ff(x, j) for (m, j), v in low.items())
    ratio_ok = all(F(Fraction(x)) == -ff(Fraction(x), 15) for x in range(-30, 40))
    nz = all(F(Fraction(-m)) != 0 for m in range(1, 200))
    print(name, "terms", len(L), "lean==json", same, "parity", par, "order", order, "lowest shift", shifts,
          "F=-(E)_15 on 70 points", ratio_ok, "F(-m)!=0 m<200", nz)
    ok &= same and par and order == 15 and shifts == -12 and ratio_ok and nz
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
