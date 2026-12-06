"""Driver: independent exact checks of the (f,d)=(4,10) closure in characteristic three.
1. symbolic identities and degree arithmetic (check_boundary_identities.py);
2. exhaustive search over F_3 in the boundary normal form (check_410_enumeration.py);
3. Groebner bases over F_3[unknowns] with CoCoA-5 (unit ideal over F_3-bar):
   (a) ordinary chart, K monic of degree 3 and 4, congruence modulo z B^3  -> unit ideal expected;
   (b) exceptional chart (J0 = 0), K proportional to S^2                     -> unit ideal expected;
   (c) control for (b) with the mark weakened to z^2 G^4                    -> NOT the unit ideal expected.
Prints PARAMETERS and a final PASS / FAIL; exits non-zero on failure.
"""
import subprocess, sys, pathlib, tempfile
here = pathlib.Path(__file__).resolve().parent
py = [sys.executable, "-X", "utf8"]
def run(cmd, timeout=900):
    return subprocess.run(cmd, cwd=here, capture_output=True, text=True, timeout=timeout)
cocoa = pathlib.Path(tempfile.gettempdir()) / "math-cocoa-proof-540" / "cocoa-5.4" / "CoCoAInterpreter.exe"
print("PARAMETERS: characteristic 3; (f,d)=(4,10); ordinary chart b=4,k=3 (v=0, sigma=1, L=1); exceptional chart b=3 (J0=0); CoCoA:", cocoa)
fails = []
def need(name, cond):
    print(("ok   " if cond else "FAIL ") + name)
    if not cond: fails.append(name)
r = run(py + ["check_boundary_identities.py"]); need("symbolic identities and degree arithmetic", r.returncode == 0 and r.stdout.strip().endswith("PASS"))
r = run(py + ["check_410_enumeration.py"]); need("F_3 enumeration (0 solutions mod zB^3, >0 mod zB^2)", r.returncode == 0 and r.stdout.strip().endswith("PASS"))
def cocoa_unit(gen, args, name):
    run(py + [gen] + args)
    src = here / args[0] if gen.startswith("gen_exc") else here / args[1]
    p = subprocess.run([str(cocoa), "--no-readline", str(src)], cwd=cocoa.parent, capture_output=True, text=True, timeout=900)
    lines = [l for l in p.stdout.splitlines() if l.startswith("UNIT")]
    return lines[-1] if lines else "NO RESULT"
res = cocoa_unit("gen_chart2_410.py", ["3", "chart2_k3.cocoa5"], "k3"); need("ordinary chart, deg K = 3: " + res, res == "UNIT true")
res = cocoa_unit("gen_chart2_410.py", ["4", "chart2_k4.cocoa5"], "k4"); need("ordinary chart, deg K = 4: " + res, res == "UNIT true")
res = cocoa_unit("gen_exceptional_410.py", ["exc_main.cocoa5"], "exc"); need("exceptional chart: " + res, res == "UNIT true")
res = cocoa_unit("gen_exceptional_410.py", ["exc_control.cocoa5", "--control"], "excc"); need("exceptional control (mark weakened): " + res, res == "UNIT false")
print("PASS" if not fails else "FAIL: " + "; ".join(fails))
sys.exit(1 if fails else 0)
