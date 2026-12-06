"""Note 11 extension probe: odd m (and a general zeroth row z^m + c z^l shape), row-model exact solver.
Prints least order (unrestricted width) and least width (order cap) for P = Theta^m + (a^d - a^-d) Theta."""
import sys
sys.setrecursionlimit(10000)
from check11_row_solver import prow, min_order, min_width, solvable
print("parameters: odd m in (1,3,5), d in (1,2), H in 0..5")
for m in (1, 3, 5):
    for d in (1, 2):
        for H in range(0, 6):
            k = H // d
            pr = prow(m, d)
            wbig = (k + 2) * d + 2
            rbig = k * max(m - 1, 1) + 4
            r = min_order(pr, H, wbig, rbig)
            w = min_width(pr, H, rbig, wbig)
            print("m=%d d=%d H=%d k=%d  least order %s (k(m-1)=%d)  least width %s ((k+1)d=%d)" % (m, d, H, k, r, k * (m - 1), w, (k + 1) * d))
print("RESULT: probe done")
