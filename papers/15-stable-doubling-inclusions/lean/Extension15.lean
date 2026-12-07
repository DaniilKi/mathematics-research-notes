import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
Paper 15, extension (family `λ_t^{(n)}(r) = 1 + t r^5 + r^n`, `n ≡ 1 (mod 4)`, `n > 5`):
the parameter criterion of the Theorem (`∃ a, a^12 = 1 ∧ λ_t(a r) = λ_u(r)`) is
`t^3 = u^3` if `3 ∣ n` and `t = u` if `3 ∤ n`.
Trust boundary: only the parameter algebra; the Theorem itself (that Weyl equivalence is
equivalent to this existence statement) is the paper's hand proof, for these `n ≥ 9` with
squarefree `λ`.  For `n = 9` this is `Doubling.criterion_poisson`.
-/

open Polynomial

namespace Doubling

variable {K : Type*} [Field K]

noncomputable def lamn (n : ℕ) (t : K) : K[X] := 1 + C t * X ^ 5 + C 1 * X ^ n

theorem lamn_comp (n : ℕ) (t a : K) :
    (lamn n t).comp (C a * X) = 1 + C (t * a ^ 5) * X ^ 5 + C (a ^ n) * X ^ n := by
  simp only [lamn, add_comp, one_comp, mul_comp, C_comp, pow_comp, X_comp]
  simp only [mul_pow, map_mul, map_pow, map_one]
  ring

theorem coeff_shape_n (n : ℕ) (x y : K) (k : ℕ) :
    (1 + C x * X ^ 5 + C y * X ^ n : K[X]).coeff k
      = (if k = 0 then 1 else 0) + (if k = 5 then x else 0) + (if k = n then y else 0) := by
  simp [coeff_one, coeff_X_pow, coeff_C_mul, eq_comm]

theorem lamn_comp_eq_iff (n : ℕ) (hn : 5 < n) (t u a : K) :
    (lamn n t).comp (C a * X) = lamn n u ↔ a ^ n = 1 ∧ u = t * a ^ 5 := by
  rw [lamn_comp]
  have h5n : (5 : ℕ) ≠ n := by omega
  have h0n : (0 : ℕ) ≠ n := by omega
  constructor
  · intro h
    have e5 := congrArg (fun p => p.coeff 5) h
    have en := congrArg (fun p => p.coeff n) h
    simp only [lamn, coeff_shape_n] at e5 en
    simp [h5n, h0n, h5n.symm, h0n.symm] at e5 en
    exact ⟨en, e5.symm⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp [lamn]

theorem gcd_twelve (n : ℕ) (h : n % 4 = 1) : Nat.gcd 12 n = if n % 3 = 0 then 3 else 1 := by
  have h12 : n % 12 = 1 ∨ n % 12 = 5 ∨ n % 12 = 9 := by omega
  have e : Nat.gcd 12 n = Nat.gcd (n % 12) 12 := by
    exact Nat.gcd_rec 12 n
  rw [e]
  rcases h12 with h1 | h1 | h1
  · have : n % 3 ≠ 0 := by omega
    rw [h1]; simp [this]
  · have : n % 3 ≠ 0 := by omega
    rw [h1]; simp [this]
  · have : n % 3 = 0 := by omega
    rw [h1]; simp [this]

/-- The criterion for the family. -/
theorem criterion_family (n : ℕ) (hn : 5 < n) (h4 : n % 4 = 1) (t u : K) :
    (∃ a : K, a ^ 12 = 1 ∧ (lamn n t).comp (C a * X) = lamn n u) ↔
      (if n % 3 = 0 then t ^ 3 = u ^ 3 else t = u) := by
  constructor
  · rintro ⟨a, h12, h⟩
    obtain ⟨hn1, hu⟩ := (lamn_comp_eq_iff n hn t u a).mp h
    have hg := pow_gcd_eq_one.mpr ⟨h12, hn1⟩
    rw [gcd_twelve n h4] at hg
    by_cases h3 : n % 3 = 0
    · rw [if_pos h3] at hg ⊢
      rw [hu]
      linear_combination (-(t ^ 3 * (a ^ 12 + a ^ 9 + a ^ 6 + a ^ 3 + 1))) * hg
    · rw [if_neg h3] at hg ⊢
      have ha : a = 1 := by simpa using hg
      rw [hu, ha]; ring
  · intro h
    by_cases h3 : n % 3 = 0
    · rw [if_pos h3] at h
      obtain ⟨m, hm⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
      by_cases ht : t = 0
      · have hu : u = 0 := by
          have : u ^ 3 = 0 := by rw [← h, ht]; ring
          exact pow_eq_zero_iff (by norm_num) |>.mp this
        exact ⟨1, by norm_num, (lamn_comp_eq_iff n hn t u 1).mpr ⟨one_pow _, by simp [ht, hu]⟩⟩
      · set q := u / t with hq
        have hq3 : q ^ 3 = 1 := by
          rw [hq, div_pow, ← h]; exact div_self (pow_ne_zero 3 ht)
        refine ⟨q ^ 2, ?_, (lamn_comp_eq_iff n hn t u _).mpr ⟨?_, ?_⟩⟩
        · calc (q ^ 2) ^ 12 = (q ^ 3) ^ 8 := by ring
            _ = 1 := by rw [hq3]; ring
        · rw [hm]
          calc (q ^ 2) ^ (3 * m) = (q ^ 3) ^ (2 * m) := by ring
            _ = 1 := by rw [hq3]; ring
        · have : (q ^ 2) ^ 5 = q := by
            calc (q ^ 2) ^ 5 = (q ^ 3) ^ 3 * q := by ring
              _ = q := by rw [hq3]; ring
          rw [this, hq]
          field_simp
    · rw [if_neg h3] at h
      exact ⟨1, by norm_num, (lamn_comp_eq_iff n hn t u 1).mpr ⟨one_pow _, by simp [h]⟩⟩

end Doubling

open Doubling in
#print axioms lamn_comp_eq_iff
open Doubling in
#print axioms criterion_family
