import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Note 14 (two quadratic positions in a polynomial symplectic map): the elementary parts, Lean-checked

Trust boundary.  The main theorem of the note (a polynomial symplectic frame of `ℂ^4` whose two positions have degree
`≤ 2` is an automorphism) uses Zariski's main theorem, the slice theorem for locally nilpotent derivations, flatness and
Hartogs; none of these is in Mathlib in the needed form and they are NOT formalised.  What is checked here:

1. `midpoint_identity` (Section "Midpoint and relative constants"): for a quadratic polynomial function
   `q(x) = c + Σ b_i x_i + Σ_{i,j} A_ij x_i x_j` in `n` variables over a field of characteristic `≠ 2`,
   `q(m + h/2) - q(m - h/2) = Σ_i h_i ∂_i q(m) = dq(m) h`.  The quadratic polynomial is given by its coefficient data
   `(c, b, A)`; that every polynomial of total degree `≤ 2` has this form is the definition of the degree.
   This is the only place where the quadratic degree enters the fibre-square step.
2. `no_const_logderiv` (Section "Why a quadratic Hamiltonian acts locally nilpotently"): over a field of characteristic
   zero, if nonzero polynomials `a, b` satisfy `a' b - a b' = c a b` (i.e. the rational function `a/b` has constant
   logarithmic derivative `c`), then `c = 0`.  This is the statement "a nonzero rational function of `V` has no
   constant nonzero logarithmic derivative".
3. `example_*` (Section "Example with higher-degree momenta"): the Poisson brackets of
   `U = x + p², W = y + q², A = p + 4U³W², B = q + 2U⁴W` in `MvPolynomial (Fin 4) ℚ` (variables `x, y, p, q` =
   `X 0, X 1, X 2, X 3`, `{f,g} = Σ_i (∂_{p_i} f ∂_{x_i} g - ∂_{x_i} f ∂_{p_i} g)` so that `{p,x} = {q,y} = 1`).
   The total degrees `(2,2,10,10)` are NOT checked in Lean (they are checked with SymPy in `checks/`).
-/

open MvPolynomial

namespace Note14

/-! ## 1. midpoint identity -/

section Midpoint
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- a polynomial function of degree `≤ 2` in the variables `ι`, given by coefficients. -/
def qeval (c : K) (b : ι → K) (A : ι → ι → K) (x : ι → K) : K :=
  c + ∑ i, b i * x i + ∑ i, ∑ j, A i j * x i * x j

/-- the differential `dq(m) h`. -/
def qdiff (b : ι → K) (A : ι → ι → K) (m h : ι → K) : K :=
  ∑ i, b i * h i + ∑ i, ∑ j, A i j * (h i * m j + m i * h j)

/-- **Midpoint identity.** `q(m + h/2) - q(m - h/2) = dq(m) h` for every quadratic `q` (characteristic `≠ 2`). -/
theorem midpoint_identity (c : K) (b : ι → K) (A : ι → ι → K) (m h : ι → K) (h2 : (2 : K) ≠ 0) :
    qeval c b A (fun i => m i + h i / 2) - qeval c b A (fun i => m i - h i / 2) = qdiff b A m h := by
  unfold qeval qdiff
  have hinv : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  have e1 : ∑ i, b i * (m i + h i / 2) - ∑ i, b i * (m i - h i / 2) = ∑ i, b i * h i := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
    linear_combination (b i * h i) * hinv
  have e2 : ∑ i, ∑ j, A i j * (m i + h i / 2) * (m j + h j / 2)
      - ∑ i, ∑ j, A i j * (m i - h i / 2) * (m j - h j / 2)
      = ∑ i, ∑ j, A i j * (h i * m j + m i * h j) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _
    linear_combination (A i j * (m i * h j + h i * m j)) * hinv
  linear_combination e1 + e2

end Midpoint

/-! ## 2. no constant logarithmic derivative -/

section LogDeriv
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- **No nonzero constant logarithmic derivative.**  If `a, b ≠ 0` and `a' b - a b' = c a b` then `c = 0`;
equivalently the rational function `a/b` has `(a/b)'/(a/b) = c` only for `c = 0`. -/
theorem no_const_logderiv (a b : K[X]) (ha : a ≠ 0) (hb : b ≠ 0) (c : K)
    (h : derivative a * b - a * derivative b = Polynomial.C c * (a * b)) : c = 0 := by
  by_contra hc
  set da := a.natDegree with hda
  set db := b.natDegree with hdb
  -- the coefficient of X^(da+db) on the right is c * lc a * lc b ≠ 0
  have hR : (Polynomial.C c * (a * b)).coeff (da + db) = c * (a.leadingCoeff * b.leadingCoeff) := by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le (le_refl _) (le_refl _)]
    rfl
  have hRne : (Polynomial.C c * (a * b)).coeff (da + db) ≠ 0 := by
    rw [hR]
    exact mul_ne_zero hc (mul_ne_zero (leadingCoeff_ne_zero.mpr ha) (leadingCoeff_ne_zero.mpr hb))
  -- and the coefficient of X^(da+db) on the left vanishes
  have key : ∀ (p q : K[X]), (derivative p * q).coeff (p.natDegree + q.natDegree) = 0 := by
    intro p q
    by_cases hd0 : p.natDegree = 0
    · have : derivative p = 0 := derivative_of_natDegree_zero hd0
      simp [this]
    · apply coeff_eq_zero_of_natDegree_lt
      calc (derivative p * q).natDegree ≤ (derivative p).natDegree + q.natDegree := natDegree_mul_le
        _ ≤ (p.natDegree - 1) + q.natDegree := by
            have := natDegree_derivative_le p
            omega
        _ < p.natDegree + q.natDegree := by omega
  have hL1 : (derivative a * b).coeff (da + db) = 0 := key a b
  have hL2 : (a * derivative b).coeff (da + db) = 0 := by
    rw [mul_comm, add_comm]
    exact key b a
  have := congrArg (fun p => p.coeff (da + db)) h
  simp only [coeff_sub, hL1, hL2, sub_zero] at this
  exact hRne this.symm

end LogDeriv

/-! ## 3. the example with momenta of degree 10 -/

section Example
abbrev R4 := MvPolynomial (Fin 4) ℚ

/-- Poisson bracket with `{p_i, x_i} = 1`: positions `x = X 0, y = X 1`, momenta `p = X 2, q = X 3`. -/
noncomputable def pb (f g : R4) : R4 :=
  pderiv 2 f * pderiv 0 g - pderiv 0 f * pderiv 2 g + (pderiv 3 f * pderiv 1 g - pderiv 1 f * pderiv 3 g)

noncomputable def U : R4 := X 0 + X 2 ^ 2
noncomputable def W : R4 := X 1 + X 3 ^ 2
noncomputable def A : R4 := X 2 + 4 * U ^ 3 * W ^ 2
noncomputable def B : R4 := X 3 + 2 * U ^ 4 * W

theorem pd4 (i : Fin 4) : pderiv i (4 : R4) = 0 := by
  simpa using Derivation.map_natCast (pderiv i : Derivation ℚ R4 R4) 4

theorem pd2 (i : Fin 4) : pderiv i (2 : R4) = 0 := by
  simpa using Derivation.map_natCast (pderiv i : Derivation ℚ R4 R4) 2

theorem pb_canonical : pb (X 2) (X 0) = 1 ∧ pb (X 3) (X 1) = 1 := by
  simp [pb, pderiv_X, Pi.single_apply]

theorem example_UW : pb U W = 0 := by
  simp [pb, U, W, pderiv_X, pd4, pd2] <;> ring

theorem example_AU : pb A U = 1 := by
  simp [pb, A, U, W, pderiv_X, pd4, pd2] <;> ring

theorem example_BW : pb B W = 1 := by
  simp [pb, B, U, W, pderiv_X, pd4, pd2] <;> ring

theorem example_AW : pb A W = 0 := by
  simp [pb, A, U, W, pderiv_X, pd4, pd2] <;> ring

theorem example_BU : pb B U = 0 := by
  simp [pb, B, U, W, pderiv_X, pd4, pd2] <;> ring

theorem example_AB : pb A B = 0 := by
  simp [pb, A, B, U, W, pderiv_X, pd4, pd2] <;> ring

end Example

end Note14

#print axioms Note14.midpoint_identity
#print axioms Note14.no_const_logderiv
#print axioms Note14.example_UW
#print axioms Note14.example_AU
#print axioms Note14.example_BW
#print axioms Note14.example_AW
#print axioms Note14.example_BU
#print axioms Note14.example_AB
#print axioms Note14.pb_canonical
