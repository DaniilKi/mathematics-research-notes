import json, os
from pdolib import *
ctx = Ctx(3, 21)
c = fmpq(-27, 5488)

def load_P(path=None):
    path = path or os.environ.get("PFILE", "pstar.json")
    d = json.load(open(path))
    P = {}
    for j, v in d["P"].items():
        P[int(j)] = Q(fmpq_poly([fmpq(x) if "/" not in x else fmpq(*map(int, x.split("/"))) for x in v["N"]]), v["A"], v["B"])
    return P, d
