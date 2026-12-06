"""Emit lean/Note12Cert.lean from order_jump_pairs.json (integer certificates of note 12),
note12_header.part, note12_lemmas.part and note12_tail.part.  Usage: python gen12_lean.py"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
data = json.loads((HERE / "order_jump_pairs.json").read_text())
NL = "\n"


def lst(name, rows):
    body = ", ".join("(%d, %d, (%d : ℤ))" % (i, j, c) for i, j, c in rows)
    return "[%s]" % body


def gdef(name, rows, g):
    """name+'g' : groups of g terms; name : flattened."""
    groups = [rows[i:i + g] for i in range(0, len(rows), g)]
    body = ("," + NL + "  ").join(lst(None, grp) for grp in groups)
    return "def %sg : List (List (Tm ℤ)) := [%s  %s]%sdef %s : List (Tm ℤ) := %sg.flatten%s" % (
        name, NL, body, NL, name, name, NL)


def weights(P, Q):
    return sorted({a - b + a2 - b2 for (a, b, _) in P for (a2, b2, _) in Q})


def wdef(name, P, Q, cs):
    ws = weights(P, Q)
    assert 0 in ws
    chs = [ws[i:i + cs] for i in range(0, len(ws), cs)]
    txt = ""
    for k, ch in enumerate(chs, 1):
        txt += "def %s%d : List ℤ := [%s]" % (name, k, ", ".join(str(x) for x in ch)) + NL
    txt += "def %s : List ℤ := %s" % (name, " ++ ".join("%s%d" % (name, k) for k in range(1, len(chs) + 1))) + NL
    return txt, len(chs)


def cert(name, pn, qn, wn, nch, modulus, doc):
    lines = ["", "set_option maxHeartbeats 0 in", "/-- %s -/" % doc,
             "theorem %s (hvu : v * u = u * v + 1) (h : ((%d : ℤ) : R) = 0) :" % (name, modulus),
             "    eval u v %s * eval u v %s - eval u v %s * eval u v %s = 1 := by" % (qn, pn, pn, qn)]
    for k in range(1, nch + 1):
        lines.append("  have c%d : %s%d.all (okW %d %sg %sg one) = true := by decide +kernel" % (k, wn, k, modulus, pn, qn))
    nest = "c1"
    for k in range(2, nch + 1):
        nest = "(all_app %s c%d)" % (nest, k)
    lines += [
        "  have call : %s.all (okW %d %sg %sg one) = true :=" % (wn, modulus, pn, qn),
        "    " + nest,
        "  have := comm_eq_of_check_pwg hvu %d h %sg %sg one %s (by decide +kernel) (by decide +kernel)" % (modulus, pn, qn, wn),
        "    (by decide +kernel) (by decide +kernel) (okW_sound %d %sg %sg one %s call)" % (modulus, pn, qn, wn),
        "  have e1 : eval u v one = 1 := by simp [one, eval, evalT]",
        "  rw [e1] at this",
        "  exact this", ""]
    return NL.join(lines)


PA, QA = data["7"]["P"], data["7"]["Q"]
PB, QB = data["7-six"]["P"], data["7-six"]["Q"]
out = [(HERE / "note12_header.part").read_text(encoding="utf-8"),
       (HERE / "note12_lemmas.part").read_text(encoding="utf-8")]
WAtxt, nA = wdef("WA", PA, QA, 2)
WBtxt, nB = wdef("WB", PB, QB, 1)
out += [gdef("PA", PA, 4), gdef("QA", QA, 4), gdef("PB", PB, 2), gdef("QB", QB, 2), WAtxt, WBtxt]
hdr = out[:]
common = lst_txt = None
body = NL + "variable {R : Type*} [Ring R] {u v : R}" + NL
tail = (HERE / "note12_tail.part").read_text(encoding="utf-8")
i = tail.index("/-- orders of the reductions of the second pair")
j = tail.index("end Note12")
tailA_defs = tail[:i].replace("theorem reduction_B : redList 7 PB = [(1, 0, 1)] ∧ (redList 7 QB).Perm [(0, 1, 1), (12, 7, 6)] := by" + NL + "  decide +kernel" + NL, "")
tailB_defs = "/-- reductions mod 7 of the second pair. -/" + NL + "theorem reduction_B : redList 7 PB = [(1, 0, 1)] ∧ (redList 7 QB).Perm [(0, 1, 1), (12, 7, 6)] := by" + NL + "  decide +kernel" + NL + NL + tail[i:j]
fileA = "".join(out) + body
fileA += cert("cert_A_343", "PA", "QA", "WA", nA, 343,
              "**Paper, Section 1 table, rows 343, 2401, 16807 (first pair):** `[Q,P] = 1` modulo `7^e`, `e = 3,4,5`.")
fileA += cert("cert_A_2401", "PA", "QA", "WA", nA, 2401, "same pair modulo `7^4`.")
fileA += cert("cert_A_16807", "PA", "QA", "WA", nA, 16807, "same pair modulo `7^5`.")
fileA += NL + tailA_defs + "end Note12" + NL + NL
for nm in ("cert_A_343", "cert_A_2401", "cert_A_16807", "reduction_A", "orders_A"):
    fileA += "#print axioms Note12." + nm + NL
fileB = "".join(out) + body
fileB += cert("cert_B_117649", "PB", "QB", "WB", nB, 117649, "**Paper, table row 117649 (second pair, orders (18,18)).**")
fileB += NL + tailB_defs + "end Note12" + NL + NL
for nm in ("cert_B_117649", "reduction_B", "orders_B", "prefix_343"):
    fileB += "#print axioms Note12." + nm + NL
(HERE.parent / "lean" / "Note12Cert.lean").write_text(fileA, encoding="utf-8")
(HERE.parent / "lean" / "Note12CertB.lean").write_text(fileB, encoding="utf-8")
print("written")
