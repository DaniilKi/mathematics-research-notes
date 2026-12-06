import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Paper 13, "The critical homogeneous equation": a rational solution `G = n/m` (lowest terms) of
`G' - (2/d)(f'/f) G = 1` has no pole, hence is a polynomial.  Cleared of denominators the equation
is `d f (n' m - n m') - 2 f' n m = d f m^2`.  At a root `ρ` of `m` of order `k ≥ 1`, with `f` of
order `r ≥ 0` there, the leading multiplier is `d k + 2 r ≠ 0` (the paper's `-k - 2r/d`).
Trust boundary: complete for the cleared equation over a field of characteristic zero; the passage
from the paper's equation `(2-d) u f' - d f u' = 1` to `G = -d f u` is a one-line substitution
(checked by `ring`) and is not part of this file.
-/

open Polynomial

namespace WeylLeading

variable {K : Type*} [Field K] [CharZero K]

theorem w_mul_derivative_pow (ρ : K) (n : ℕ) :
    (X - C ρ) * derivative ((X - C ρ) ^ n) = (n : K[X]) * (X - C ρ) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, map_natCast]
    push_cast
    ring

/-- No finite pole. -/
theorem no_pole {d : ℕ} (hd : 1 ≤ d) {f n m : K[X]} (hf : f ≠ 0) (hm : m ≠ 0)
    (heq : C (d : K) * f * (derivative n * m - n * derivative m) - 2 * derivative f * n * m
      = C (d : K) * f * m ^ 2)
    (hcop : ∀ ρ : K, m.eval ρ = 0 → n.eval ρ ≠ 0) (ρ : K) : m.eval ρ ≠ 0 := by
  intro hmρ
  have hmroot : m.IsRoot ρ := hmρ
  obtain ⟨f₁, hfeq, hfnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf ρ
  obtain ⟨m₁, hmeq, hmnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd m hm ρ
  have hf1 : f₁.eval ρ ≠ 0 := fun h => hfnd (dvd_iff_isRoot.mpr h)
  have hm1 : m₁.eval ρ ≠ 0 := fun h => hmnd (dvd_iff_isRoot.mpr h)
  have hkpos : 0 < rootMultiplicity ρ m := (rootMultiplicity_pos hm).mpr hmroot
  have hn0 := hcop ρ hmρ
  set r := rootMultiplicity ρ f with hr
  set k := rootMultiplicity ρ m with hk
  set w : K[X] := X - C ρ with hw
  have hA := w_mul_derivative_pow ρ r
  have hB := w_mul_derivative_pow ρ k
  rw [← hw] at hA hB
  have hder_f : derivative f = derivative (w ^ r) * f₁ + w ^ r * derivative f₁ := by
    rw [hfeq, derivative_mul]
  have hder_m : derivative m = derivative (w ^ k) * m₁ + w ^ k * derivative m₁ := by
    rw [hmeq, derivative_mul]
  have key : w ^ (r + k) * (C (d : K) * f₁ * derivative n * w * m₁
      - C (d : K) * f₁ * n * ((k : K[X]) * m₁ + w * derivative m₁)
      - 2 * n * m₁ * ((r : K[X]) * f₁ + w * derivative f₁)
      - C (d : K) * w ^ (k + 1) * f₁ * m₁ ^ 2) = 0 := by
    have h1 := heq
    rw [hder_f, hder_m] at h1
    rw [hfeq, hmeq] at h1
    linear_combination w * h1 + 2 * n * (w ^ k * m₁) * f₁ * hA + C (d : K) * (w ^ r * f₁) * n * m₁ * hB
  have hwne : w ^ (r + k) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero ρ)
  have key2 := (mul_eq_zero.mp key).resolve_left hwne
  have h3 := congrArg (eval ρ) key2
  simp only [hw, eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_pow, sub_self, zero_mul,
    mul_zero, zero_pow (Nat.succ_ne_zero k), eval_natCast, eval_ofNat, eval_zero, add_zero,
    sub_zero, eval_neg] at h3
  have h4 : ((d : K) * k + 2 * r) * (f₁.eval ρ * n.eval ρ * m₁.eval ρ) = 0 := by
    linear_combination -h3
  have hdk : ((d : K) * k + 2 * r) ≠ 0 := by
    have : (0 : ℕ) < d * k + 2 * r := by
      have := Nat.mul_pos (by omega : 0 < d) hkpos
      omega
    exact_mod_cast this.ne'
  rcases mul_eq_zero.mp h4 with h5 | h5
  · exact hdk h5
  · exact mul_ne_zero (mul_ne_zero hf1 hn0) hm1 h5

/-- Over an algebraically closed field the denominator is therefore constant (`G` polynomial). -/
theorem denominator_const [IsAlgClosed K] {d : ℕ} (hd : 1 ≤ d) {f n m : K[X]} (hf : f ≠ 0)
    (hm : m ≠ 0)
    (heq : C (d : K) * f * (derivative n * m - n * derivative m) - 2 * derivative f * n * m
      = C (d : K) * f * m ^ 2)
    (hcop : ∀ ρ : K, m.eval ρ = 0 → n.eval ρ ≠ 0) : m.natDegree = 0 := by
  by_contra h
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root m (by
    intro hdeg
    exact h (natDegree_eq_of_degree_eq_some hdeg))
  exact no_pole hd hf hm heq hcop ρ hρ

end WeylLeading

open WeylLeading in
#print axioms no_pole
open WeylLeading in
#print axioms denominator_const
