/-
Derivative identity and integer arithmetic used in "The marked characteristic-three Abel problem for
gcd-four order pairs".

Trust boundary.  `deriv_M` is a statement about `Polynomial.derivative` over a commutative ring of
characteristic three (Theorem B, Step 4: `M' = p^3 - z q^3`).  The other theorems are statements about
integers: they are the arithmetic at the end of the proofs of Theorem 4.4 (slack identity), Theorem B and
Theorem D (Step 5).  The passage from polynomials to these integers (degrees) is not formalised.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.Derivative

namespace AbelChar3

open Polynomial

variable {R : Type*} [CommRing R]

/-- In characteristic three the derivative of a cube vanishes. -/
theorem derivative_cube [CharP R 3] (p : R[X]) : derivative (p ^ 3) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero R 3, C_0, zero_mul, zero_mul]

/-- Theorem B, Step 4: for `M = t^3 + z p^3 + z^2 q^3` one has `M' = p^3 - z q^3` (characteristic three). -/
theorem deriv_M [CharP R 3] (t : R) (p q : R[X]) :
    derivative (C (t ^ 3) + X * p ^ 3 + X ^ 2 * q ^ 3) = p ^ 3 - X * q ^ 3 := by
  have h3 : (C (3 : R) : R[X]) = 0 := by
    have h : ((3 : ℕ) : R) = 0 := CharP.cast_eq_zero R 3
    have h' : (3 : R) = 0 := by exact_mod_cast h
    rw [h', C_0]
  have h2 : (C (2 : R) : R[X]) = C 3 - 1 := by
    rw [← C_1, ← C_sub]
    congr 1
    norm_num
  rw [derivative_add, derivative_add, derivative_C, derivative_mul, derivative_mul, derivative_X,
    derivative_cube, derivative_cube, derivative_X_sq, h2, h3]
  ring

/-- Theorem 4.4, identity (4.1): the slack identity `2 nu + 3 c + 3 sigma + 3 deg J0 = 18 f + 24 - 9 d`. -/
theorem slack_identity (f d b k l J : ℤ) :
    2 * (3 * k + 4 * (2 * b + 6 + 3 * f - 2 * d) - 3 - 5 * b - d)
      + 3 * (l + 2 * b + (2 * b + 6 + 3 * f - 2 * d) - 1 - 2 * k
          - (2 * (2 * b + 6 + 3 * f - 2 * d) - b - 2) - J)
      + 3 * (d + f - 1 - 3 * b - l) + 3 * J = 18 * f + 24 - 9 * d := by
  ring

/-- Theorem 4.4 (`d <= 2f + 2`): nonnegative slacks are incompatible with `d >= 2f + 3`. -/
theorem no_slack_beyond_boundary (f d nu c sigma J : ℤ)
    (h : 2 * nu + 3 * c + 3 * sigma + 3 * J = 18 * f + 24 - 9 * d)
    (hnu : 0 ≤ nu) (hc : 0 ≤ c) (hs : 0 ≤ sigma) (hJ : 0 ≤ J) : d ≤ 2 * f + 2 := by
  omega

/-- Theorem 4.6: on the boundary `d = 2f + 2` the slack identity leaves `deg J0 = 0` when `3 | deg J0`. -/
theorem boundary_slack (f nu c sigma e : ℤ)
    (h : 2 * nu + 3 * c + 3 * sigma + 3 * (3 * e) = 18 * f + 24 - 9 * (2 * f + 2))
    (hnu : 0 ≤ nu) (hc : 0 ≤ c) (hs : 0 ≤ sigma) (he : 0 ≤ e) :
    e = 0 ∧ 2 * nu + 3 * c + 3 * sigma = 6 := by
  omega

/-- Theorem B, conclusion: `f + v - 1 <= k <= 2 + sigma - 4 v` with `v >= 0`, `sigma <= 1`, `f >= 4`
forces `(f, v, sigma, k) = (4, 0, 1, 3)`. -/
theorem thmB_arithmetic (f v sigma k : ℤ) (h1 : f + v - 1 ≤ k) (h2 : k ≤ 2 + sigma - 4 * v)
    (hv : 0 ≤ v) (hs : sigma ≤ 1) (hf : 4 ≤ f) : f = 4 ∧ v = 0 ∧ sigma = 1 ∧ k = 3 := by
  omega

/-- Theorem B, Step 2: `3 (2 + 2m + v) - (3l + 4b + d + 1 - 2k) = 2k - 2f - 2v + sigma + 4` with
`3m = 2f + 2 - sigma`, `b = f - v`, `l = 3v + 1 - sigma`, `d = 2f + 2`. -/
theorem thmB_step2_degree (f v sigma k m : ℤ) (hm : 3 * m = 2 * f + 2 - sigma) :
    3 * (2 + 2 * m + v) - (3 * (3 * v + 1 - sigma) + 4 * (f - v) + (2 * f + 2) + 1 - 2 * k)
      = 2 * k - 2 * f - 2 * v + sigma + 4 := by
  linarith

/-- Theorem D, Step 5: the only lattice points `(i, j)` of the triangle `r i + n j <= r n`, `i, j >= 0`
with `r + n` dividing `i - j + r` are `(0, r)` and `(n, 0)`. -/
theorem thmD_lattice (r n i j : ℤ) (hr : 0 < r) (hn : 0 < n) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (h : r * i + n * j ≤ r * n) (hd : (r + n) ∣ (i - j + r)) :
    (i = 0 ∧ j = r) ∨ (i = n ∧ j = 0) := by
  obtain ⟨c, hc⟩ := hd
  have hi' : i ≤ n := by
    by_contra hcon
    push_neg at hcon
    have h1 : r * n < r * i := mul_lt_mul_of_pos_left hcon hr
    have h2 : 0 ≤ n * j := mul_nonneg hn.le hj
    linarith
  have hj' : j ≤ r := by
    by_contra hcon
    push_neg at hcon
    have h1 : n * r < n * j := mul_lt_mul_of_pos_left hcon hn
    have h2 : 0 ≤ r * i := mul_nonneg hr.le hi
    have h3 : n * r = r * n := mul_comm n r
    linarith
  have hrn : 0 < r + n := by linarith
  have hc0 : 0 ≤ c := by
    by_contra hcon
    push_neg at hcon
    have h1 : (r + n) * c ≤ (r + n) * (-1) := mul_le_mul_of_nonneg_left (by linarith) hrn.le
    linarith
  have hc1 : c ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have h1 : (r + n) * 2 ≤ (r + n) * c := mul_le_mul_of_nonneg_left (by linarith) hrn.le
    linarith
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with h0 | h1
  · left
    rw [h0, mul_zero] at hc
    constructor <;> linarith
  · right
    rw [h1, mul_one] at hc
    constructor <;> linarith

end AbelChar3

#print axioms AbelChar3.derivative_cube
#print axioms AbelChar3.deriv_M
#print axioms AbelChar3.slack_identity
#print axioms AbelChar3.no_slack_beyond_boundary
#print axioms AbelChar3.boundary_slack
#print axioms AbelChar3.thmB_arithmetic
#print axioms AbelChar3.thmB_step2_degree
#print axioms AbelChar3.thmD_lattice
