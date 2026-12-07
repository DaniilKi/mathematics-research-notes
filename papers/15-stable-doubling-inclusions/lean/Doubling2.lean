import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Paper 15, "Theorem" and "Why the criterion is t^3 = u^3 and not t^9 = u^9":
the number-theoretic part of the parameter criterion for `λ_t(r) = 1 + t r^5 + r^9`.
Trust boundary: only the algebra of the parameter family is modelled (coefficient comparison of
`λ_t(a r) = λ_u(r)` and the exponent arithmetic); the geometric proof that the isomorphisms are
of this form (`h = a R`, `a^12 = 1`) is not modelled.
-/

open Polynomial

namespace Doubling

variable {K : Type*} [Field K]

/-- The moving twist `λ_t(r) = 1 + t r^5 + r^9`. -/
noncomputable def lam (t : K) : K[X] := 1 + C t * X ^ 5 + X ^ 9

/-- `λ_t(a r) = 1 + (t a^5) r^5 + a^9 r^9`. -/
theorem lam_comp (t a : K) :
    (lam t).comp (C a * X) = 1 + C (t * a ^ 5) * X ^ 5 + C (a ^ 9) * X ^ 9 := by
  simp only [lam, add_comp, one_comp, mul_comp, C_comp, pow_comp, X_comp]
  simp only [mul_pow, map_mul, map_pow]
  ring

/-- coefficients of `λ`-like polynomials -/
theorem coeff_shape (x y : K) (n : ℕ) :
    (1 + C x * X ^ 5 + C y * X ^ 9 : K[X]).coeff n
      = (if n = 0 then 1 else 0) + (if n = 5 then x else 0) + (if n = 9 then y else 0) := by
  simp [coeff_one, coeff_X_pow, coeff_C_mul, eq_comm]

theorem lam_eq (t : K) : lam t = 1 + C t * X ^ 5 + C 1 * X ^ 9 := by simp [lam]

/-- `λ_t(a r) = λ_u(r)` iff `a^9 = 1` and `u = t a^5`. -/
theorem lam_comp_eq_iff (t u a : K) :
    (lam t).comp (C a * X) = lam u ↔ a ^ 9 = 1 ∧ u = t * a ^ 5 := by
  rw [lam_comp]
  constructor
  · intro h
    rw [lam_eq u] at h
    have h5 := congrArg (fun p => p.coeff 5) h
    have h9 := congrArg (fun p => p.coeff 9) h
    simp only [coeff_shape] at h5 h9
    norm_num at h5 h9
    exact ⟨h9, h5.symm⟩
  · rintro ⟨h9, h5⟩
    rw [h9, h5]
    simp [lam]

/-- `a^12 = 1` and `a^9 = 1` give `a^3 = 1` (the gcd argument, paper 15 step 3). -/
theorem cube_of_twelve_nine (a : K) (h12 : a ^ 12 = 1) (h9 : a ^ 9 = 1) : a ^ 3 = 1 := by
  linear_combination h12 - a ^ 3 * h9

/-- **Parameter criterion with the Poisson bracket** (paper 15 Theorem, `t^3 = u^3`):
there is `a` with `a^12 = 1` and `λ_t(a r) = λ_u(r)` iff `t^3 = u^3`. -/
theorem criterion_poisson (t u : K) :
    (∃ a : K, a ^ 12 = 1 ∧ (lam t).comp (C a * X) = lam u) ↔ t ^ 3 = u ^ 3 := by
  constructor
  · rintro ⟨a, h12, h⟩
    obtain ⟨h9, hu⟩ := (lam_comp_eq_iff t u a).mp h
    have h3 := cube_of_twelve_nine a h12 h9
    rw [hu]
    linear_combination (-(t ^ 3 * (a ^ 12 + a ^ 9 + a ^ 6 + a ^ 3 + 1))) * h3
  · intro h
    by_cases ht : t = 0
    · have hu : u = 0 := by
        have : u ^ 3 = 0 := by rw [← h, ht]; ring
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      exact ⟨1, by norm_num, by simp [lam_comp_eq_iff, ht, hu]⟩
    · set q := u / t with hq
      have hq3 : q ^ 3 = 1 := by
        rw [hq, div_pow, ← h]; exact div_self (pow_ne_zero 3 ht)
      refine ⟨q ^ 2, ?_, ?_⟩
      · calc (q ^ 2) ^ 12 = (q ^ 3) ^ 8 := by ring
          _ = 1 := by rw [hq3]; ring
      · rw [lam_comp_eq_iff]
        refine ⟨?_, ?_⟩
        · calc (q ^ 2) ^ 9 = (q ^ 3) ^ 6 := by ring
            _ = 1 := by rw [hq3]; ring
        · have : (q ^ 2) ^ 5 = q := by
            calc (q ^ 2) ^ 5 = (q ^ 3) ^ 3 * q := by ring
              _ = q := by rw [hq3]; ring
          rw [this, hq]
          field_simp

/-- **Parameter criterion for the commutative covers** (paper 15, "Fixed degree nine", `t^9 = u^9`). -/
theorem criterion_cover (t u : K) :
    (∃ a : K, a ^ 9 = 1 ∧ (lam t).comp (C a * X) = lam u) ↔ t ^ 9 = u ^ 9 := by
  constructor
  · rintro ⟨a, h9, h⟩
    obtain ⟨-, hu⟩ := (lam_comp_eq_iff t u a).mp h
    rw [hu]
    linear_combination (-(t ^ 9) * (a ^ 36 + a ^ 27 + a ^ 18 + a ^ 9 + 1)) * h9
  · intro h
    by_cases ht : t = 0
    · have hu : u = 0 := by
        have : u ^ 9 = 0 := by rw [← h, ht]; ring
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      exact ⟨1, by norm_num, by simp [lam_comp_eq_iff, ht, hu]⟩
    · set q := u / t with hq
      have hq9 : q ^ 9 = 1 := by
        rw [hq, div_pow, ← h]; exact div_self (pow_ne_zero 9 ht)
      refine ⟨q ^ 2, ?_, ?_⟩
      · calc (q ^ 2) ^ 9 = (q ^ 9) ^ 2 := by ring
          _ = 1 := by rw [hq9]; ring
      · rw [lam_comp_eq_iff]
        refine ⟨?_, ?_⟩
        · calc (q ^ 2) ^ 9 = (q ^ 9) ^ 2 := by ring
            _ = 1 := by rw [hq9]; ring
        · have : (q ^ 2) ^ 5 = q := by
            calc (q ^ 2) ^ 5 = q ^ 9 * q := by ring
              _ = q := by rw [hq9]; ring
          rw [this, hq]
          field_simp

/-- The separation: `t = 1`, `u` a primitive ninth root of unity have `t^9 = u^9` and
`t^3 ≠ u^3` (over `ℂ`). -/
theorem separation :
    ∃ u : ℂ, (1 : ℂ) ^ 9 = u ^ 9 ∧ (1 : ℂ) ^ 3 ≠ u ^ 3 := by
  have hp : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (9 : ℕ))) 9 :=
    Complex.isPrimitiveRoot_exp 9 (by norm_num)
  refine ⟨Complex.exp (2 * Real.pi * Complex.I / (9 : ℕ)), ?_, ?_⟩
  · rw [hp.pow_eq_one]; norm_num
  · intro h
    have h3 : (Complex.exp (2 * Real.pi * Complex.I / (9 : ℕ))) ^ 3 = 1 := by rw [← h]; norm_num
    exact absurd (hp.pow_eq_one_iff_dvd 3 |>.mp h3) (by norm_num)

/-- `a ↦ a^5` is a bijection on cube roots of unity (`u = a^5 t` covers all `u^3 = t^3`): the
inverse is `a ↦ a^2`, since `a^10 = a` for `a^3 = 1`. -/
theorem fifth_power_on_cube_roots (a : K) (h : a ^ 3 = 1) : (a ^ 5) ^ 2 = a := by
  calc (a ^ 5) ^ 2 = (a ^ 3) ^ 3 * a := by ring
    _ = a := by rw [h]; ring

end Doubling

open Doubling in
#print axioms lam_comp_eq_iff
open Doubling in
#print axioms criterion_poisson
open Doubling in
#print axioms criterion_cover
open Doubling in
#print axioms separation
open Doubling in
#print axioms cube_of_twelve_nine
