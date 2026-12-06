import sys
from check11_row_solver import prow, solvable
bad = []
for m in (1, 3, 5):
    for d in (1, 2):
        for H in range(0, 6):
            k = H // d
            ok = solvable(prow(m, d), H, k * (m - 1), (k + 1) * d)
            ok2 = solvable(prow(m, d), H, k * (m - 1), (k + 1) * d, sym=True)
            print(m, d, H, "both at once:", ok, "reflection-symmetric q_-i(z)=q_i(-z):", ok2)
            if not ok: bad.append((m, d, H))
print("RESULT: both-at-once fails at", bad)
