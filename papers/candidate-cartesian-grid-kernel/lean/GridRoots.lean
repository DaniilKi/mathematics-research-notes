import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Grid kernel note, Section 6: the complex square grid of roots of unity

Paper statement (Section 6): on the grid mu_n x mu_n of n-th roots of unity, the polynomial
`x y (x^n - y^n)` vanishes together with its mixed derivative `(n+1)(x^n - y^n)`, it has total degree
`n + 2` (upper bound `witness_totalDegree_le`, lower bound `witness_totalDegree_ge`) and is not a sum `f(x) + g(y)` of univariate polynomials.  Hence a nonadditive element of the
measurement kernel exists in degree `n + 2` for the square grid of all n-th roots of unity.

What is modelled.  Polynomials are elements of `MvPolynomial (Fin 2) ℂ` (variables `X 0 = x`,
`X 1 = y`), the mixed derivative is `pderiv 0 (pderiv 1 F)`, "additive" means
`F = f(x) + g(y)` for univariate `f, g`.  The grid is the set of all pairs `(x, y)` with
`x^n = 1`, `y^n = 1`.

What is not modelled.  The converse (no nonadditive element of degree at most `n+1`, hence
that `n+2` is exactly the first interaction degree, and the regular-polygon classification of the
Corollary of Section 6) is a hand proof in the paper and is not part of this file.
-/

open MvPolynomial

namespace GridKernel

/-- `x y (x^n - y^n)`. -/
noncomputable def witness (n : ℕ) : MvPolynomial (Fin 2) ℂ :=
  X 0 * X 1 * (X 0 ^ n - X 1 ^ n)

theorem witness_totalDegree_le (n : ℕ) : (witness n).totalDegree ≤ n + 2 := by
  unfold witness
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (X 0 * X 1 : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 2 := by
    refine (totalDegree_mul _ _).trans ?_
    simp [totalDegree_X]
  have h2 : ((X 0 ^ n - X 1 ^ n : MvPolynomial (Fin 2) ℂ)).totalDegree ≤ n := by
    refine (totalDegree_sub _ _).trans ?_
    refine max_le ?_ ?_
    · refine (totalDegree_pow _ _).trans ?_
      simp [totalDegree_X]
    · refine (totalDegree_pow _ _).trans ?_
      simp [totalDegree_X]
  omega

/-- Explicit monomial form of the witness: `x^(n+1) y - x y^(n+1)`. -/
theorem witness_eq (n : ℕ) : witness n =
    monomial (Finsupp.single 0 (n+1) + Finsupp.single 1 1) 1
      - monomial (Finsupp.single 0 1 + Finsupp.single 1 (n+1)) 1 := by
  unfold witness
  rw [mul_sub, X_pow_eq_monomial, X_pow_eq_monomial, X, X, monomial_mul_monomial,
    monomial_mul_monomial, monomial_mul_monomial]
  have e1 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 0 n)
      = Finsupp.single 0 (n+1) + Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp <;> omega
  have e2 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 1 n)
      = Finsupp.single 0 1 + Finsupp.single 1 (n+1) := by
    ext i; fin_cases i <;> simp <;> omega
  rw [e1, e2]
  simp

/-- The monomial `x^(n+1) y` has nonzero coefficient, so the total degree is at least `n+2`
(hence exactly `n+2`, with `witness_totalDegree_le`). -/
theorem witness_totalDegree_ge (n : ℕ) (hn : 0 < n) : n + 2 ≤ (witness n).totalDegree := by
  have hne : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 (n+1))
      ≠ (Finsupp.single 0 (n+1) + Finsupp.single 1 1) := by
    intro h
    have := congrArg (fun f => f 0) h
    simp at this
    omega
  have hmem : (Finsupp.single (0 : Fin 2) (n+1) + Finsupp.single 1 1) ∈ (witness n).support := by
    rw [mem_support_iff, witness_eq, coeff_sub, coeff_monomial, coeff_monomial,
      if_pos rfl, if_neg hne]
    simp
  have h1 := le_totalDegree hmem
  have h2 : ((Finsupp.single (0 : Fin 2) (n+1) + Finsupp.single 1 1).sum fun _ e => e) = n + 2 := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_two]
  omega

/-- The mixed derivative is `(n+1) (x^n - y^n)`. -/
theorem witness_mixed (n : ℕ) :
    pderiv 0 (pderiv 1 (witness n))
      = ((n : MvPolynomial (Fin 2) ℂ) + 1) * (X 0 ^ n - X 1 ^ n) := by
  rcases n with _ | m
  · simp [witness]
  · simp only [witness, map_sub, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      Pi.single_apply, smul_eq_mul, nsmul_eq_mul]
    simp
    ring

/-- The witness vanishes on the grid of n-th roots of unity. -/
theorem witness_eval_grid (n : ℕ) (x y : ℂ) (hx : x ^ n = 1) (hy : y ^ n = 1) :
    eval ![x, y] (witness n) = 0 := by
  simp [witness, hx, hy]

/-- Its mixed derivative vanishes on the grid of n-th roots of unity. -/
theorem witness_mixed_eval_grid (n : ℕ) (x y : ℂ) (hx : x ^ n = 1) (hy : y ^ n = 1) :
    eval ![x, y] (pderiv 0 (pderiv 1 (witness n))) = 0 := by
  rw [witness_mixed]
  simp [hx, hy]

/-- Additive polynomials have zero mixed derivative. -/
theorem additive_mixed_zero (f g : Polynomial ℂ) :
    pderiv 0 (pderiv 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f
      + Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) g)) = 0 := by
  rw [map_add, map_add, Derivation.map_aeval, Derivation.map_aeval]
  simp [pderiv_X, Pi.single_apply]

/-- The witness is not a sum of a polynomial in `x` and a polynomial in `y`. -/
theorem witness_not_additive (n : ℕ) (hn : 0 < n) :
    ¬ ∃ f g : Polynomial ℂ, witness n =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f
        + Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) g := by
  rintro ⟨f, g, hfg⟩
  have h0 := additive_mixed_zero f g
  rw [← hfg, witness_mixed] at h0
  have hc : ((n : MvPolynomial (Fin 2) ℂ) + 1) ≠ 0 := by
    intro h
    have h1 := congrArg (eval (fun _ => (0 : ℂ))) h
    simp at h1
    exact Nat.cast_add_one_ne_zero n h1
  have hxy : (X 0 ^ n - X 1 ^ n : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
    intro h
    have := congrArg (eval ![1, 0]) h
    simp [zero_pow hn.ne'] at this
  exact (mul_ne_zero hc hxy) h0

end GridKernel

#print axioms GridKernel.witness_totalDegree_le
#print axioms GridKernel.witness_totalDegree_ge
#print axioms GridKernel.witness_mixed
#print axioms GridKernel.witness_eval_grid
#print axioms GridKernel.witness_mixed_eval_grid
#print axioms GridKernel.witness_not_additive
