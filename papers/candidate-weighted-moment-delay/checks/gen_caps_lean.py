"""Generate the Lean certificate text for the weighted-moment lower bounds at caps 3 and 4 (exact, sympy).

Cap m: W = a_0 + a_1 b + ... + a_{m-2} b^{m-2} (coefficients in b, no centring), mu_k = int_0^1 K^(k-1) W^k db,
K = b(1-b).  The forms mu_1..mu_{m-1} are homogeneous of degree 1..m-1 in a_0..a_{m-2}.  They generate an
ideal containing every monomial of degree D (D = 2 for cap 3, 4 for cap 4); we solve for cofactors g_k with
a_i^D = sum_k g_k mu_k exactly over Q and print Lean `have`-blocks.  Prints PASS when every identity is verified
by sympy expansion.  Usage: python gen_caps_lean.py
"""
import itertools, sys
import sympy as sp

b = sp.symbols('b')

def run(m):
    n = m - 1                       # number of coefficients a_0..a_{m-2}
    a = sp.symbols(f'a0:{n}')
    K = b * (1 - b)
    W = sum(a[i] * b**i for i in range(n))
    mus = []
    for k in range(1, m):
        P = sp.Poly(sp.expand(K**(k-1) * W**k), b)
        mus.append(sp.expand(sum(c / (mon[0] + 1) for mon, c in zip(P.monoms(), P.coeffs()))))
    D = sum(k - 1 for k in range(1, m)) + 1   # = 1 + sum (k-1)  (regularity of degrees 1..m-1: sum(k-1)+1)
    out = {}
    for i in range(n):
        target = a[i]**D
        unknowns = []
        gsum = 0
        for k in range(1, m):
            deg = D - k
            mons = [sp.Mul(*[a[j]**e[j] for j in range(n)]) for e in itertools.product(range(deg + 1), repeat=n) if sum(e) == deg]
            cs = sp.symbols(f'c{k}_0:{len(mons)}')
            unknowns += cs
            gk = sum(c * mo for c, mo in zip(cs, mons))
            gsum += gk * mus[k - 1]
        eqs = sp.Poly(sp.expand(gsum - target), *a).coeffs()
        sol = sp.solve(eqs, unknowns, dict=True)
        assert sol, "no certificate"
        sol = sol[0]
        free = [u for u in unknowns if u not in sol]
        sub = {u: sol.get(u, 0) for u in unknowns}
        g = []
        for k in range(1, m):
            deg = D - k
            mons = [sp.Mul(*[a[j]**e[j] for j in range(n)]) for e in itertools.product(range(deg + 1), repeat=n) if sum(e) == deg]
            cs = sp.symbols(f'c{k}_0:{len(mons)}')
            g.append(sp.expand(sum(sp.sympify(c).subs(sub) * mo for c, mo in zip(cs, mons))))
        chk = sp.expand(sum(g[k] * mus[k] for k in range(m - 1)) - target)
        assert chk == 0
        out[i] = g
    return a, mus, D, out

def lean(e):
    s = str(sp.expand(e)).replace('**', '^')
    return s

if __name__ == '__main__':
    for m in (3, 4):
        a, mus, D, out = run(m)
        print(f'-- cap {m}, D={D}')
        for k, mu in enumerate(mus, 1):
            print(f'mu_{k} =', lean(mu))
        for i in range(m - 1):
            print(f'a{i}^{D} = ' + ' + '.join(f'({lean(out[i][k])}) * mu_{k+1}' for k in range(m - 1)))
    print('PASS')


def poly_rhs(poly_in_b):
    P = sp.Poly(sp.expand(poly_in_b), b)
    terms = sorted(zip([m[0] for m in P.monoms()], P.coeffs()))
    return ' + '.join(f'Polynomial.C ({lean(c)}) * X ^ {n}' for n, c in terms)

def emit(m):
    a, mus, D, out = run(m)
    n = m - 1
    args = ' '.join(str(x) for x in a)
    Wn = f'Wc{m}'
    K = b * (1 - b)
    W = sum(a[i] * b**i for i in range(n))
    L = []
    L.append(f'noncomputable def {Wn} ({args} : F) : F[X] :=\n  ' + ' + '.join(f'Polynomial.C {a[i]} * X ^ {i}' for i in range(n)))
    for k in range(1, m):
        rhs = poly_rhs(K**(k-1) * W**k)
        L.append(f'''theorem mu{m}_{k} ({args} : F) :
    mu ({Wn} {args}) {k} = {lean(mus[k-1])} := by
  have e : (K : F[X]) ^ {k-1} * ({Wn} {args}) ^ {k} =
      {rhs} := by
    simp only [K, {Wn}, map_add, map_mul, map_sub, map_neg, map_pow, map_one, map_ofNat]
    ring
  unfold mu
  rw [show ({k} : ℕ) - 1 = {k-1} from rfl, e]
  simp only [LinearMap.map_add, integ_CX]
  push_cast
  ring''')
    hyps = ' '.join(f'(h{k} : mu ({Wn} {args}) {k} = 0)' for k in range(1, m))
    body = []
    for k in range(1, m):
        body.append(f'  rw [mu{m}_{k}] at h{k}')
    for i in range(n):
        lc = ' + '.join(f'({lean(out[i][k])}) * h{k+1}' for k in range(m - 1))
        body.append(f'  have e{i} : {a[i]} ^ {D} = 0 := by linear_combination {lc}')
    concl = ' ∧ '.join(f'{a[i]} = 0' for i in range(n))
    ex = ', '.join(f'(pow_eq_zero_iff (by norm_num : ({D} : ℕ) ≠ 0)).1 e{i}' for i in range(n))
    L.append(f'''/-- Cap {m}: no nonzero `W` of degree at most {m-2} (coefficients `{args}` in `b`) has `mu_1 = ... = mu_{m-1} = 0`. -/
theorem cap{m}_exclusion ({args} : F) {hyps} :
    {concl} := by
''' + '\n'.join(body) + f'\n  exact ⟨{ex}⟩')
    return '\n\n'.join(L)

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'emit':
    pass
