import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The mate equation and the primitive-equation examples of the paper
"No unit-commutator pair of corrected orders (4,6), and of order gcd at most two,
 in the two-chart intersection algebra"  (hardening pass, 6 December 2026).

Trust boundary.  This file checks the purely commutative algebra at the end of Step 2 of
Section 6.3 (proof of Theorem C, case `n_1 in {0,1}`) and the explicit examples of Remark 5.3.
It does NOT model pseudodifferential symbols, the graded completion, the root `Lambda`, or the
derivation of equation (6.4); those remain hand proofs.

* `mate_identity`  : identity (6.5).  `D` is any map on a commutative ring satisfying the Leibniz
                     rule (for the paper: `d/dz` on `C[z, 1/z, 1/(z - z0)]`); `mu` stands for `m - 1`,
                     so `mu - p * delta` is `D^*`.
* `mate_reduce`    : the passage from (6.5) to (E): with `Omega = phi M` the left side is
                     `phi ((mu - delta) phi' M - delta phi M')`  (`mu - delta = kappa`; the constant
                     `1/e0` of the paper is a harmless rescaling of `M`).
* `mateE_zero`     : (E) has no polynomial solution for `kappa = 0`  (Step 2 (v), `n_1 = 1`).
* `mateE_neg_one`  : (E) has no polynomial solution for `kappa = -1` (Step 2 (v), `n_1 = 0`),
                     over any field of characteristic zero, for every natural `delta`.
                     Here `phi = z (e0 z + a)` with `e0 != 0`, and the right side is any nonzero constant.
* `pe_example_13`, `pe_example_114`, `pe_example_single` : the solutions of the primitive equation
                     `2 h r' - h' r = 2 h` quoted in Remark 5.3 and Section 9
                     (`h = x (x-1)^3`, `r = 2x - 2x^2`;  `h = x (x-1) (2x-1)^4`, `r = 2x(x-1)(2x-1)`,
                     which is the paper's `x (x-1) (x-1/2)^4` up to the factor 16, the equation being
                     homogeneous in `h`;  `h = x`, `r = 2x`).
-/

open Polynomial

namespace Orders46

section Leibniz
variable {A : Type*} [CommRing A]

theorem D_one (D : A → A) (hmul : ∀ a b, D (a * b) = a * D b + D a * b) : D 1 = 0 := by
  have h := hmul 1 1
  simp only [mul_one, one_mul] at h
  linear_combination -h

theorem D_pow (D : A → A) (hmul : ∀ a b, D (a * b) = a * D b + D a * b) (φ : A) (p : ℕ) :
    D (φ ^ p) * φ = p * φ ^ p * D φ := by
  induction p with
  | zero => simp [D_one D hmul]
  | succ n ih =>
    rw [pow_succ, hmul]
    push_cast
    linear_combination φ * ih

/-- Identity (6.5) of the paper, with `Omega = g phi^p` and `mu = m - 1`. -/
theorem mate_identity (D : A → A) (hmul : ∀ a b, D (a * b) = a * D b + D a * b)
    (g φ μ δ : A) (p : ℕ) :
    μ * D φ * (g * φ ^ p) - δ * φ * D (g * φ ^ p)
      = φ ^ p * ((μ - p * δ) * g * D φ - δ * D g * φ) := by
  rw [hmul]
  linear_combination (-(δ * g)) * D_pow D hmul φ p

/-- From (6.5) to (E): substitute `Omega = phi M`. -/
theorem mate_reduce (D : A → A) (hmul : ∀ a b, D (a * b) = a * D b + D a * b) (M φ μ δ : A) :
    μ * D φ * (φ * M) - δ * φ * D (φ * M) = φ * ((μ - δ) * D φ * M - δ * φ * D M) := by
  rw [hmul]; ring

end Leibniz

section Poly
variable {K : Type*} [Field K]

theorem dphi (e0 a : K) :
    derivative (X * (C e0 * X + C a) : K[X]) = C (e0 + e0) * X + C a := by
  simp only [derivative_mul, derivative_add, derivative_X, derivative_C, mul_one, mul_zero,
    add_zero, one_mul, zero_mul, zero_add]
  rw [C_add]; ring

theorem coeff_lin_mul (e a : K) (N : K[X]) (n : ℕ) :
    ((C e * X + C a) * N).coeff (n + 1) = e * N.coeff n + a * N.coeff (n + 1) := by
  have h : (C e * X + C a) * N = C e * (X * N) + C a * N := by ring
  rw [h]
  simp only [coeff_add, coeff_C_mul, coeff_X_mul]

theorem coeff_X_mul_derivative (M : K[X]) (n : ℕ) :
    (X * derivative M).coeff n = n * M.coeff n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast; ring

/-- Step 2 (v), `kappa = 0`: `-delta phi M'` is never a nonzero constant. -/
theorem mateE_zero (e0 a c : K) (hc : c ≠ 0) (δ : ℕ) (M : K[X]) :
    -(C (δ : K) * (X * (C e0 * X + C a)) * derivative M) ≠ C c := by
  intro h
  have h1 := congrArg (eval 0) h
  have h0 : (0 : K) = c := by simpa using h1
  exact hc h0.symm

/-- Step 2 (v), `kappa = -1`: `-phi' M - delta phi M'` is never a nonzero constant
(characteristic zero, `e0 != 0`, any natural `delta`). -/
theorem mateE_neg_one [CharZero K] (e0 a c : K) (he0 : e0 ≠ 0) (hc : c ≠ 0) (δ : ℕ) (M : K[X]) :
    -(derivative (X * (C e0 * X + C a)) * M)
      - C (δ : K) * (X * (C e0 * X + C a)) * derivative M ≠ C c := by
  intro h
  rw [dphi e0 a] at h
  have hφ : C (δ : K) * (X * (C e0 * X + C a)) * derivative M
      = C (δ : K) * ((C e0 * X + C a) * (X * derivative M)) := by ring
  rw [hφ] at h
  by_cases hM : M = 0
  · subst hM
    have h1 := congrArg (fun q : K[X] => q.coeff 0) h
    have h0 : (0 : K) = c := by simpa using h1
    exact hc h0.symm
  · have hμ : M.coeff M.natDegree ≠ 0 := by
      rwa [coeff_natDegree, leadingCoeff_ne_zero]
    have htop : M.coeff (M.natDegree + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
    have e1 : ((C (e0 + e0) * X + C a) * M).coeff (M.natDegree + 1)
        = (e0 + e0) * M.coeff M.natDegree + a * M.coeff (M.natDegree + 1) :=
      coeff_lin_mul _ _ _ _
    have e2 : (C (δ : K) * ((C e0 * X + C a) * (X * derivative M))).coeff (M.natDegree + 1)
        = δ * (e0 * (M.natDegree * M.coeff M.natDegree)
            + a * (((M.natDegree + 1 : ℕ) : K) * M.coeff (M.natDegree + 1))) := by
      rw [coeff_C_mul, coeff_lin_mul, coeff_X_mul_derivative, coeff_X_mul_derivative]
    have hco : -((C (e0 + e0) * X + C a) * M).coeff (M.natDegree + 1)
        - (C (δ : K) * ((C e0 * X + C a) * (X * derivative M))).coeff (M.natDegree + 1) = 0 := by
      have h1 := congrArg (fun q : K[X] => q.coeff (M.natDegree + 1)) h
      simpa only [coeff_sub, coeff_neg, coeff_C_succ] using h1
    rw [e1, e2, htop] at hco
    have key : e0 * M.coeff M.natDegree * ((2 : K) + δ * M.natDegree) = 0 := by
      linear_combination -hco
    have hnat : 2 + δ * M.natDegree ≠ 0 :=
      Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_add_right 2 _))
    have hpos : ((2 : K) + δ * M.natDegree) ≠ 0 := by
      have h2 : ((2 + δ * M.natDegree : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hnat
      push_cast at h2
      exact h2
    rcases mul_eq_zero.mp key with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact he0 h2
      · exact hμ h2
    · exact hpos h1

end Poly

section Examples
variable {S : Type*} [CommRing S]

/-- Remark 5.3 (i): `h = x (x-1)^3`, `r = 2x - 2x^2` solves `2 h r' - h' r = 2 h`. -/
theorem pe_example_13 :
    (2 : S[X]) * (X * (X - 1) ^ 3) * derivative (2 * X - 2 * X ^ 2 : S[X])
      - derivative (X * (X - 1) ^ 3 : S[X]) * (2 * X - 2 * X ^ 2) = 2 * (X * (X - 1) ^ 3) := by
  have eh : (X * (X - 1) ^ 3 : S[X]) = X * ((X - 1) * ((X - 1) * (X - 1))) := by ring
  have er : (2 * X - 2 * X ^ 2 : S[X]) = 2 * X - 2 * (X * X) := by ring
  rw [eh, er]
  simp [derivative_mul]
  ring

/-- Section 9: `h = x (x-1) (2x-1)^4` (multiplicities 1, 1, 4), `r = 2x (x-1) (2x-1)`. -/
theorem pe_example_114 :
    (2 : S[X]) * (X * (X - 1) * (2 * X - 1) ^ 4) * derivative (2 * X * (X - 1) * (2 * X - 1) : S[X])
      - derivative (X * (X - 1) * (2 * X - 1) ^ 4 : S[X]) * (2 * X * (X - 1) * (2 * X - 1))
      = 2 * (X * (X - 1) * (2 * X - 1) ^ 4) := by
  have eh : (X * (X - 1) * (2 * X - 1) ^ 4 : S[X])
      = X * (X - 1) * ((2 * X - 1) * ((2 * X - 1) * ((2 * X - 1) * (2 * X - 1)))) := by ring
  rw [eh]
  simp [derivative_mul]
  ring

/-- Remark 5.3 (ii): one simple root, `h = x`, `r = 2x`. -/
theorem pe_example_single :
    (2 : S[X]) * X * derivative (2 * X : S[X]) - derivative (X : S[X]) * (2 * X) = 2 * X := by
  simp [derivative_mul]
  ring

end Examples

#print axioms mate_identity
#print axioms mate_reduce
#print axioms mateE_zero
#print axioms mateE_neg_one
#print axioms pe_example_13
#print axioms pe_example_114
#print axioms pe_example_single

end Orders46
