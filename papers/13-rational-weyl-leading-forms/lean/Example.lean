import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Paper 13, example `P = x^4 D + x D` versus `x^4 D`.

The structural step (hand proof, not formalised): for `P = a(x) D` with `a` a nonzero polynomial,
a rational mate `Q` in the Weyl division ring exists only if `-1/a` is the derivative of a rational
function (expand `Q = sum q_j P^j` in pseudodifferential operators over `K(x)`; then
`[Q,P] = -sum a q_j' P^j`, so `a q_0' = -1`), and in that case `Q = g(x)` with `a g' = -1` is a mate.
What is formalised here is the arithmetic part: with `g = p/q`, the condition `a g' = -1` clears to
`a (p' q - p q') = -q^2`.  We prove it is impossible for `a = X c` with `c(0) ≠ 0` (in particular
`a = X^4 + X`, `c = X^3 + 1`: a simple pole of `1/a` with nonzero residue), and that it holds for
`a = X^4`, `g = 1/(3 X^3)`.
-/

open Polynomial

namespace WeylLeading

variable {K : Type*} [Field K] [CharZero K]

theorem exists_X_pow_mul (p : K[X]) (hp : p ≠ 0) :
    ∃ (n : ℕ) (p₁ : K[X]), p = X ^ n * p₁ ∧ p₁.eval 0 ≠ 0 := by
  obtain ⟨p₁, h1, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  refine ⟨rootMultiplicity 0 p, p₁, by simpa using h1, ?_⟩
  intro h
  exact h2 (by simpa using (dvd_iff_isRoot.mpr h))

theorem X_mul_derivative_X_pow (n : ℕ) : X * derivative (X ^ n : K[X]) = (n : K[X]) * X ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_X_pow]
    simp only [map_natCast]
    push_cast
    ring

/-- `X (p' q - p q')` for `p = X^n p₁`, `q = X^m q₁`. -/
theorem wronskian_form (n m : ℕ) (p₁ q₁ : K[X]) :
    X * (derivative (X ^ n * p₁) * (X ^ m * q₁) - (X ^ n * p₁) * derivative (X ^ m * q₁))
      = X ^ (n + m) * (((n : K[X]) - (m : K[X])) * p₁ * q₁
          + X * (derivative p₁ * q₁ - p₁ * derivative q₁)) := by
  have hn := X_mul_derivative_X_pow (K := K) n
  have hm := X_mul_derivative_X_pow (K := K) m
  simp only [derivative_mul]
  linear_combination (p₁ * X ^ m * q₁) * hn - (X ^ n * p₁ * q₁) * hm

/-- **No rational antiderivative of `1/(X c)` when `c(0) ≠ 0`.** -/
theorem no_rational_antiderivative (c : K[X]) (hc : c.eval 0 ≠ 0) (p q : K[X]) (hq : q ≠ 0) :
    X * c * (derivative p * q - p * derivative q) ≠ -(q ^ 2) := by
  intro h
  have hp : p ≠ 0 := by
    rintro rfl
    simp at h
    exact hq h
  obtain ⟨n, p₁, rfl, hp₁⟩ := exists_X_pow_mul p hp
  obtain ⟨m, q₁, rfl, hq₁⟩ := exists_X_pow_mul q hq
  set U : K[X] := ((n : K[X]) - (m : K[X])) * p₁ * q₁ + X * (derivative p₁ * q₁ - p₁ * derivative q₁) with hU
  have key : X ^ (n + m + 1) * c * U = -(X ^ (2 * m + 1) * q₁ ^ 2) := by
    have h' := congrArg (fun z => X * z) h
    have hw := wronskian_form (K := K) n m p₁ q₁
    calc X ^ (n + m + 1) * c * U = X * c * (X * (derivative (X ^ n * p₁) * (X ^ m * q₁)
        - (X ^ n * p₁) * derivative (X ^ m * q₁))) := by rw [hw]; ring
      _ = X * (X * c * (derivative (X ^ n * p₁) * (X ^ m * q₁)
        - (X ^ n * p₁) * derivative (X ^ m * q₁))) := by ring
      _ = -(X ^ (2 * m + 1) * q₁ ^ 2) := by rw [h']; ring
  have hU0 : U.eval 0 = ((n : K) - m) * (p₁.eval 0 * q₁.eval 0) := by
    simp [hU]
    ring
  have hXne : (X : K[X]) ≠ 0 := X_ne_zero
  have hq0 : q₁.eval 0 ^ 2 ≠ 0 := pow_ne_zero 2 hq₁
  rcases lt_trichotomy n m with hlt | heq | hgt
  · obtain ⟨d, hd⟩ : ∃ d, m = n + d + 1 := ⟨m - n - 1, by omega⟩
    have h1 : X ^ (n + m + 1) * (c * U) = X ^ (n + m + 1) * (-(X ^ (d + 1) * q₁ ^ 2)) := by
      have k2 := key
      rw [show 2 * m + 1 = (n + m + 1) + (d + 1) by omega] at k2
      linear_combination k2
    have h2 := mul_left_cancel₀ (pow_ne_zero _ hXne) h1
    have h3 := congrArg (eval 0) h2
    simp only [eval_mul, eval_neg, eval_pow, eval_X] at h3
    simp at h3
    rcases h3 with h3 | h3
    · exact hc h3
    · rw [hU0] at h3
      have : ((n : K) - m) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne)
      exact mul_ne_zero this (mul_ne_zero hp₁ hq₁) h3
  · subst heq
    have hUX : U = X * (derivative p₁ * q₁ - p₁ * derivative q₁) := by
      simp [hU]
    have h1 : X ^ (n + n + 1) * (c * X * (derivative p₁ * q₁ - p₁ * derivative q₁))
        = X ^ (n + n + 1) * (-(q₁ ^ 2)) := by
      have k2 := key
      rw [hUX, show 2 * n + 1 = n + n + 1 by omega] at k2
      linear_combination k2
    have h2 := mul_left_cancel₀ (pow_ne_zero _ hXne) h1
    have h3 := congrArg (eval 0) h2
    simp at h3
    exact hq₁ h3
  · obtain ⟨d, hd⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
    have h1 : X ^ (2 * m + 1) * (X ^ (d + 1) * c * U) = X ^ (2 * m + 1) * (-(q₁ ^ 2)) := by
      have k2 := key
      rw [show n + m + 1 = (2 * m + 1) + (d + 1) by omega] at k2
      linear_combination k2
    have h2 := mul_left_cancel₀ (pow_ne_zero _ hXne) h1
    have h3 := congrArg (eval 0) h2
    simp at h3
    exact hq₁ h3

/-- Example `P = x^4 D + x D`: `1/(X^4 + X)` has no rational antiderivative. -/
theorem no_antiderivative_x4_plus_x (p q : K[X]) (hq : q ≠ 0) :
    (X ^ 4 + X) * (derivative p * q - p * derivative q) ≠ -(q ^ 2) := by
  have := no_rational_antiderivative (X ^ 3 + 1 : K[X]) (by simp) p q hq
  have e : (X ^ 4 + X : K[X]) = X * (X ^ 3 + 1) := by ring
  rwa [e]

/-- Example `x^4 D`: `g = 1/(3 X^3)` (`p = 1`, `q = 3 X^3`) satisfies `a g' = -1` for `a = X^4`. -/
theorem antiderivative_x4 :
    (X ^ 4 : K[X]) * (derivative (1 : K[X]) * (C 3 * X ^ 3) - 1 * derivative (C 3 * X ^ 3))
      = -((C 3 * X ^ 3) ^ 2) := by
  simp only [derivative_one, derivative_mul, derivative_C, derivative_X_pow]
  simp only [map_natCast, C_ofNat]
  ring

end WeylLeading

open WeylLeading in
#print axioms no_rational_antiderivative
open WeylLeading in
#print axioms no_antiderivative_x4_plus_x
open WeylLeading in
#print axioms antiderivative_x4
