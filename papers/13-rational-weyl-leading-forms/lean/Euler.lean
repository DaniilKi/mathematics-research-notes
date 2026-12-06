import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.CharZero.Defs

/-!
Paper 13, "Realizations": the Euler operator `E = xD` satisfies `[E, x^r D^s] = (r-s) x^r D^s`, and
for `r ≠ s` the operator `Q = E P⁻¹/(r-s)` satisfies `[Q, P] = 1` when `P = c x^r D^s` is a unit.

Trust boundary.  Everything is proved in an arbitrary associative ring `R` with elements `x, D`
satisfying `D x - x D = 1` (so in the first Weyl algebra and in its division ring, and in the
operator algebra of `K[X]`, instantiated at the end).  The identity of the paper is therefore
established for every ring containing a Weyl pair; the statements that the Weyl division ring
consists of such elements and `P` is invertible there are as in the paper.
-/

namespace WeylLeading

section euler
variable {R : Type*} [Ring R] {x D : R}

theorem D_mul_x_pow (hDx : D * x = x * D + 1) (n : ℕ) :
    D * x ^ (n + 1) = x ^ (n + 1) * D + (n + 1) • x ^ n := by
  induction n with
  | zero => simpa using hDx
  | succ n ih =>
    calc D * x ^ (n + 1 + 1) = (D * x ^ (n + 1)) * x := by rw [pow_succ _ (n + 1), ← mul_assoc]
      _ = (x ^ (n + 1) * D + (n + 1) • x ^ n) * x := by rw [ih]
      _ = x ^ (n + 1) * (D * x) + (n + 1) • x ^ (n + 1) := by
          rw [add_mul, mul_assoc, smul_mul_assoc, ← pow_succ]
      _ = x ^ (n + 1) * (x * D + 1) + (n + 1) • x ^ (n + 1) := by rw [hDx]
      _ = x ^ (n + 1 + 1) * D + (n + 1 + 1) • x ^ (n + 1) := by
          rw [mul_add, ← mul_assoc, ← pow_succ, mul_one]
          module

theorem D_pow_mul_x (hDx : D * x = x * D + 1) (s : ℕ) :
    D ^ (s + 1) * x = x * D ^ (s + 1) + (s + 1) • D ^ s := by
  induction s with
  | zero => simpa using hDx
  | succ s ih =>
    calc D ^ (s + 1 + 1) * x = D * (D ^ (s + 1) * x) := by rw [pow_succ' _ (s + 1), mul_assoc]
      _ = D * (x * D ^ (s + 1) + (s + 1) • D ^ s) := by rw [ih]
      _ = (D * x) * D ^ (s + 1) + (s + 1) • D ^ (s + 1) := by
          rw [mul_add, ← mul_assoc, mul_smul_comm, ← pow_succ']
      _ = (x * D + 1) * D ^ (s + 1) + (s + 1) • D ^ (s + 1) := by rw [hDx]
      _ = x * D ^ (s + 1 + 1) + (s + 1 + 1) • D ^ (s + 1) := by
          rw [add_mul, mul_assoc, ← pow_succ', one_mul]
          module

/-- `x (D x^n) = x^(n+1) D + n x^n`. -/
theorem x_D_x_pow (hDx : D * x = x * D + 1) (n : ℕ) :
    x * (D * x ^ n) = x ^ (n + 1) * D + n • x ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [D_mul_x_pow hDx n, mul_add, ← mul_assoc, mul_smul_comm, ← pow_succ' x (n + 1),
      ← pow_succ' x n]

/-- `(D^s x) D = x D^(s+1) + s D^s`. -/
theorem D_pow_x_D (hDx : D * x = x * D + 1) (s : ℕ) :
    D ^ s * x * D = x * D ^ (s + 1) + s • D ^ s := by
  cases s with
  | zero => simp
  | succ s =>
    rw [D_pow_mul_x hDx s, add_mul, smul_mul_assoc, mul_assoc x, ← pow_succ D (s + 1),
      ← pow_succ D s]

/-- **Euler commutator** (paper 13, "Realizations"): `[xD, x^r D^s] = (r - s) x^r D^s`. -/
theorem euler_commutator (hDx : D * x = x * D + 1) (r s : ℕ) :
    (x * D) * (x ^ r * D ^ s) - (x ^ r * D ^ s) * (x * D)
      = ((r : ℤ) - s) • (x ^ r * D ^ s) := by
  have h1 : x * D * (x ^ r * D ^ s) = x ^ (r + 1) * D ^ (s + 1) + r • (x ^ r * D ^ s) := by
    calc x * D * (x ^ r * D ^ s) = (x * (D * x ^ r)) * D ^ s := by simp only [mul_assoc]
      _ = (x ^ (r + 1) * D + r • x ^ r) * D ^ s := by rw [x_D_x_pow hDx r]
      _ = x ^ (r + 1) * D ^ (s + 1) + r • (x ^ r * D ^ s) := by
          rw [add_mul, smul_mul_assoc, mul_assoc (x ^ (r + 1)), ← pow_succ' D s]
  have h2 : x ^ r * D ^ s * (x * D) = x ^ (r + 1) * D ^ (s + 1) + s • (x ^ r * D ^ s) := by
    calc x ^ r * D ^ s * (x * D) = x ^ r * (D ^ s * x * D) := by simp only [mul_assoc]
      _ = x ^ r * (x * D ^ (s + 1) + s • D ^ s) := by rw [D_pow_x_D hDx s]
      _ = x ^ (r + 1) * D ^ (s + 1) + s • (x ^ r * D ^ s) := by
          rw [mul_add, ← mul_assoc, mul_smul_comm, ← pow_succ x r]
  rw [h1, h2, sub_smul, natCast_zsmul, natCast_zsmul]
  abel

end euler

section mate
variable {R : Type*} [Ring R] {k : Type*} [Field k] [Algebra k R]

/-- The mate identity: if `[E, P] = c P` with `c ≠ 0` and `P` is invertible, then
`Q = c⁻¹ E P⁻¹` satisfies `[Q, P] = 1`. -/
theorem mate_of_commutator {E P Pi : R} (c : k) (hc : c ≠ 0) (hEP : E * P - P * E = c • P)
    (hPPi : P * Pi = 1) (hPiP : Pi * P = 1) :
    (c⁻¹ • (E * Pi)) * P - P * (c⁻¹ • (E * Pi)) = 1 := by
  have e1 : E * Pi * P = E := by rw [mul_assoc, hPiP, mul_one]
  have e2 : P * E = E * P - c • P := by rw [← hEP]; abel
  have e3 : P * E * Pi = E - c • (1 : R) := by
    rw [e2, sub_mul, mul_assoc, hPPi, mul_one, smul_mul_assoc, hPPi]
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← mul_assoc P E Pi, e1, e3, sub_sub_cancel,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

variable {x D : R}

/-- **Realization** (paper 13): `P = γ x^r D^s` invertible, `r ≠ s`, `[D,x] = 1`:
`Q = (E P⁻¹)/(r - s)` with `E = xD` satisfies `[Q, P] = 1`. -/
theorem realization_mate [CharZero k] (hDx : D * x = x * D + 1) (r s : ℕ) (hrs : r ≠ s) (γ : k)
    {Pi : R} (hP : (γ • (x ^ r * D ^ s)) * Pi = 1) (hP' : Pi * (γ • (x ^ r * D ^ s)) = 1) :
    (((r : k) - s)⁻¹ • ((x * D) * Pi)) * (γ • (x ^ r * D ^ s))
      - (γ • (x ^ r * D ^ s)) * (((r : k) - s)⁻¹ • ((x * D) * Pi)) = 1 := by
  have hc : ((r : k) - s) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hrs)
  apply mate_of_commutator (E := x * D) (((r : k) - s)) hc _ hP hP'
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, euler_commutator hDx r s]
  have : ((r : ℤ) - s) • (x ^ r * D ^ s) = (((r : k) - s)) • (x ^ r * D ^ s) := by
    rw [← Int.cast_smul_eq_zsmul k]; simp
  rw [this, smul_smul, smul_smul, mul_comm]

end mate

section model
open Polynomial
variable (K : Type*) [CommRing K]

/-- The Weyl action on `K[X]`: multiplication by `X` and the derivative satisfy `D x = x D + 1`. -/
theorem derivative_mul_X :
    (derivative : K[X] →ₗ[K] K[X]) * (LinearMap.mulLeft K (X : K[X]))
      = (LinearMap.mulLeft K (X : K[X])) * (derivative : K[X] →ₗ[K] K[X]) + 1 := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply,
    LinearMap.mulLeft_apply]
  simp [derivative_mul, add_comm]

end model

end WeylLeading

open WeylLeading in
#print axioms euler_commutator
open WeylLeading in
#print axioms mate_of_commutator
open WeylLeading in
#print axioms realization_mate
open WeylLeading in
#print axioms derivative_mul_X
