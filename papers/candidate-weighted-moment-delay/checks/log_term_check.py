"""Numerical sanity check (not a proof) of the log coefficient in 'Why a later measurement must survive'.

H(t) = int_0^1 W(b)/(T(b)-t) db with T = K W, K = b(1-b).  For T >= 0 on [0,1] and t -> 0^- the note claims
H(t) = -(1/a + 1/c) log|t| + O(1), a, c the zero orders of T at 0 and 1 (T has no other zero on the interval
for the profiles below, or only at interior points where the contribution is bounded).
The error is O(|t|^(1/max(a,c))) so we test that successive differences shrink at that rate.
We compute H(t) + (1/a+1/c) log|t| for t = -10^-k, k = 4..9, with mpmath at 40 digits and show it converges.
Also the expansion for large t: H(t) = -sum_j mu_j t^-j with mu_j = int T^j/K, compared at t = 50 for j <= 12.
"""
import sys
from mpmath import mp, mpf, quad, log, linspace
mp.dps = 40
profiles = {
    "W=1": (lambda b: mpf(1), 1, 1),
    "W=b": (lambda b: b, 2, 1),
    "W=b(1-b)": (lambda b: b * (1 - b), 2, 2),
    "W=1+b^2": (lambda b: 1 + b * b, 1, 1),
    "W=b^2": (lambda b: b ** 2, 3, 1),
}
ok = True
for name, (W, a, c) in profiles.items():
    T = lambda b: b * (1 - b) * W(b)
    vals = []
    for kk in range(4, 10):
        t = -mpf(10) ** (-kk)
        pts = [0, mpf(10) ** (-kk) ** 0 * 0 + mpf(10) ** (-kk / 2), mpf(1) / 2, 1 - mpf(10) ** (-kk / 2), 1]
        H = quad(lambda b: W(b) / (T(b) - t), pts)
        vals.append(H + (mpf(1) / a + mpf(1) / c) * log(-t))
    rho = mpf(10) ** (-mpf(1) / max(a, c))
    ratio = (vals[-1] - vals[-2]) / (vals[-2] - vals[-3])
    conv = rho * mpf('0.5') < ratio < rho * mpf('1.6')     # geometric convergence at the predicted rate |t|^(1/max(a,c))
    print(f"{name}: a={a}, c={c}: H(t)+(1/a+1/c)log|t| at t=-1e-4..-1e-9: " + ", ".join(mp.nstr(v, 8) for v in vals), f"successive-difference ratio {mp.nstr(ratio,4)} vs predicted rate {mp.nstr(rho,4)}", "converges" if conv else "NOT CONVERGED")
    ok = ok and conv
# moment expansion at t = 50 for W = b, 1: -sum_j mu_j t^-j
for name in ("W=1", "W=1+b^2"):
    W = profiles[name][0]
    T = lambda b: b * (1 - b) * W(b)
    t = mpf(200)
    H = quad(lambda b: W(b) / (T(b) - t), [0, 0.5, 1])
    S = 0
    for j in range(1, 40):
        mu = quad(lambda b: T(b) ** (j - 1) * W(b), [0, 0.5, 1])   # T^j/K = T^(j-1) W
        S -= mu * t ** (-j)
    good = abs(H - S) < mpf(10) ** -25
    print(f"{name}: H(200) = {mp.nstr(H, 15)}, -sum mu_j t^-j (39 terms) = {mp.nstr(S, 15)}", "ok" if good else "MISMATCH")
    ok = ok and good
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
