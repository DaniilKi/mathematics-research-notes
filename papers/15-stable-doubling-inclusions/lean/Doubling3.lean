import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
Paper 15, step 3 ("The multiplier on the constant K3"): for a nonzero constant `K`
there is a unique constant `e` such that `D - e` is a square in `ℂ(A,B)`, where
`D = K (G^2 - g0)` and `G = B^2 - A^3 + c A` (`c = 3 T^2 / 4`, `g0 = T^6/16`).
Here we prove the statement for arbitrary constants `K ≠ 0`, `c`, `g0`
(uniqueness `e = -K g0`), in the polynomial ring and in its fraction field.
Trust boundary: only this algebraic uniqueness; not the K3 geometry.
-/

open MvPolynomial

namespace Doubling

abbrev R2 := MvPolynomial (Fin 2) ℂ

noncomputable def GG (c : ℂ) : R2 := X 1 ^ 2 - X 0 ^ 3 + C c * X 0

noncomputable def DD (K c g0 : ℂ) : R2 := C K * (GG c ^ 2 - C g0)

theorem GG_eval (c : ℂ) (a b : ℂ) :
    eval (![a, b]) (GG c) = b ^ 2 - a ^ 3 + c * a := by
  simp [GG]

theorem Cne (x : ℂ) (h : x ≠ 0) : (C x : R2) ≠ 0 :=
  fun h' => h (C_injective _ _ (by rw [h', map_zero]))

/-- `GG c` is not a constant polynomial. -/
theorem GG_not_const (c : ℂ) (k : ℂ) : GG c ≠ C k := by
  intro h
  have h0 := congrArg (eval (![0, 0])) h
  have h1 := congrArg (eval (![0, 1])) h
  rw [GG_eval] at h0 h1
  simp at h0 h1
  rw [← h0] at h1
  norm_num at h1

/-- In the polynomial ring: `D - e` is a square iff `e = -K g0`. -/
theorem square_iff_poly (K c g0 e : ℂ) (hK : K ≠ 0) :
    (∃ y : R2, y ^ 2 = DD K c g0 - C e) ↔ e = -(K * g0) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = K := IsAlgClosed.exists_pow_nat_eq K (by norm_num)
    by_contra hne
    have hc : K * g0 + e ≠ 0 := by
      intro h; apply hne; linear_combination h
    have key : (C s * GG c - y) * (C s * GG c + y) = C (K * g0 + e) := by
      have : (C s * GG c - y) * (C s * GG c + y) = C s ^ 2 * GG c ^ 2 - y ^ 2 := by ring
      rw [this, hy, DD, ← map_pow, hs]
      simp only [map_add, map_mul, map_sub]
      ring
    have hc' : (C (K * g0 + e) : R2) ≠ 0 := Cne _ hc
    have hf1 : (C s * GG c - y) ≠ 0 := by
      intro h; rw [h, zero_mul] at key; exact hc' key.symm
    have hf2 : (C s * GG c + y) ≠ 0 := by
      intro h; rw [h, mul_zero] at key; exact hc' key.symm
    have hdeg := congrArg totalDegree key
    rw [totalDegree_mul_of_isDomain hf1 hf2, totalDegree_C] at hdeg
    have h1 : totalDegree (C s * GG c - y) = 0 := by omega
    have h2 : totalDegree (C s * GG c + y) = 0 := by omega
    obtain ⟨p, hp⟩ : ∃ p : ℂ, C s * GG c - y = C p := ⟨_, (totalDegree_eq_zero_iff_eq_C).mp h1⟩
    obtain ⟨q, hq⟩ : ∃ q : ℂ, C s * GG c + y = C q := ⟨_, (totalDegree_eq_zero_iff_eq_C).mp h2⟩
    have hs0 : s ≠ 0 := by
      intro h0; apply hK; rw [← hs, h0]; ring
    apply GG_not_const c ((p + q) / (2 * s))
    have : (2 * C s : R2) * GG c = C (p + q) := by
      calc (2 * C s : R2) * GG c = (C s * GG c - y) + (C s * GG c + y) := by ring
        _ = C (p + q) := by rw [hp, hq]; simp
    have h2s : (C (2 * s) : R2) ≠ 0 := Cne _ (mul_ne_zero two_ne_zero hs0)
    apply mul_left_cancel₀ h2s
    have h4 : (2 * C s : R2) * C ((p + q) / (2 * s)) = C (p + q) := by
      rw [show (2 * C s : R2) = C (2 * s) by rw [map_mul, map_ofNat], ← map_mul]
      congr 1
      field_simp
    rw [show (C (2 * s) : R2) = 2 * C s by rw [map_mul, map_ofNat], this]
    exact h4.symm
  · intro he
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = K := IsAlgClosed.exists_pow_nat_eq K (by norm_num)
    refine ⟨C s * GG c, ?_⟩
    rw [DD, he, mul_pow, ← map_pow, hs]
    simp only [map_neg, map_mul]
    ring

/-- In the fraction field `ℂ(A,B)`: the same uniqueness (integral closedness of `ℂ[A,B]`). -/
theorem square_iff_field (K c g0 e : ℂ) (hK : K ≠ 0) :
    (∃ x : FractionRing R2, x ^ 2 = algebraMap R2 _ (DD K c g0 - C e)) ↔ e = -(K * g0) := by
  rw [← square_iff_poly K c g0 e hK]
  constructor
  · rintro ⟨x, hx⟩
    have hint : IsIntegral R2 x := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C (DD K c g0 - C e), ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
      · simp [hx]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    refine ⟨y, ?_⟩
    apply (IsFractionRing.injective R2 (FractionRing R2))
    rw [map_pow, hy, hx]
  · rintro ⟨y, hy⟩
    exact ⟨algebraMap R2 _ y, by rw [← map_pow, hy]⟩

end Doubling

open Doubling in
#print axioms square_iff_poly
open Doubling in
#print axioms square_iff_field
