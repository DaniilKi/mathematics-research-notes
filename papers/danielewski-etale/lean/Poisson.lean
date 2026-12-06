/-
  Hardening file 2: Theorem A(c) first statement and Theorem A(d).

  MODEL / TRUST BOUNDARY.
  * O(S) is modelled as a subring of  F[s,s^-1][b]  (= `Polynomial (LaurentPolynomial F)`), the ring of
    the open set {s != 0}.  An element f belongs to O(S) iff its two chart expansions
        f(s, z0) := f(s, s^2 z0)      and      f(s, z1) := f(s, 1 + s^2 z1)
    are polynomials in (s, z): every coefficient (in z) lies in the image of F[s] in F[s,s^-1].
    This is the paper's Proposition 2.1(e) (O(S) = {f in C[s,z0] : f(s,z1+s^-2) in C[s,z1]}) written
    in the two charts V_0 = S \ L_1, V_1 = S \ L_0 (b = i + s^2 z_i).  That O(S) is the intersection of the
    two chart rings inside F[s^+-1][b] is a consequence of S = V_0 u V_1 (not formalised).
  * The Poisson bracket {s,g} is s^2 * (d g / d b) (from {f,g} = s^2 (f_s g_b - f_b g_s) with f = s).
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open Polynomial LaurentPolynomial

namespace DanEtale

section Model
variable (F : Type*) [Field F]

/-- The substitution `b = i + s^2 z` as a polynomial in `z` over `F[s,s^-1]`. -/
noncomputable def chartSub (i : F) : (LaurentPolynomial F)[X] :=
  Polynomial.C (T 2 : LaurentPolynomial F) * X + Polynomial.C (LaurentPolynomial.C i)

/-- `f` is polynomial in the chart `b = i + s^2 z`. -/
def inChart (i : F) (f : (LaurentPolynomial F)[X]) : Prop :=
  ∀ m : ℕ, ∃ r : F[X], Polynomial.toLaurent r = (f.comp (chartSub F i)).coeff m

/-- Membership in `O(S)` (both charts). -/
def inOS (f : (LaurentPolynomial F)[X]) : Prop := inChart F 0 f ∧ inChart F 1 f

end Model

section Tlemma
theorem T_two_mul_T_neg_two {F : Type*} [Field F] : (T 2 : LaurentPolynomial F) * T (-2) = 1 := by
  rw [← T_add]; simp
end Tlemma

section A_c1
variable {F : Type*} [Field F] [CharZero F]

/-- `T (-2)` is not a polynomial in `s`. -/
theorem T_neg_two_not_poly : ¬ ∃ r : F[X], Polynomial.toLaurent r = (T (-2) : LaurentPolynomial F) := by
  rintro ⟨r, hr⟩
  have h1 : Polynomial.toLaurent ((X : F[X]) ^ 2 * r) = Polynomial.toLaurent (1 : F[X]) := by
    have hX : Polynomial.toLaurent ((X : F[X]) ^ 2) = (T 2 : LaurentPolynomial F) := by
      simpa using Polynomial.toLaurent_X_pow (R := F) 2
    rw [map_mul, hr, hX, T_two_mul_T_neg_two, map_one]
  have h2 := Polynomial.toLaurent_injective h1
  have h3 := congrArg (Polynomial.eval 0) h2
  simp at h3

/-- **Theorem A(c), first statement.**  There is no `g` in `O(S)` with `{s, g} = s^2 * dg/db = 1`
(characteristic 0). -/
theorem no_g_with_s_bracket_one :
    ¬ ∃ g : (LaurentPolynomial F)[X], inOS F g ∧ Polynomial.C (T 2 : LaurentPolynomial F) * derivative g = 1 := by
  rintro ⟨g, ⟨h0, h1⟩, hg⟩
  have : CharZero (LaurentPolynomial F) :=
    charZero_of_injective_algebraMap (R := F) (algebraMap F (LaurentPolynomial F)).injective
  have hd : derivative g = Polynomial.C (T (-2) : LaurentPolynomial F) := by
    have := congrArg (fun q => Polynomial.C (T (-2) : LaurentPolynomial F) * q) hg
    simp only [← mul_assoc, ← Polynomial.C_mul, mul_one] at this
    rw [mul_comm (T (-2) : LaurentPolynomial F) (T 2), T_two_mul_T_neg_two] at this
    simpa using this
  have hform : g = Polynomial.C (g.coeff 0) + Polynomial.C (T (-2) : LaurentPolynomial F) * X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · have := congrArg (fun q => q.coeff 0) hd
      simp [coeff_derivative] at this
      simp [this]
    · have h := congrArg (fun q => q.coeff (n + 1)) hd
      simp only [coeff_derivative, coeff_C] at h
      have hne : ((n + 1 : ℕ) : LaurentPolynomial F) + 1 ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (n + 1)
      have hz : g.coeff (n + 1 + 1) * (((n + 1 : ℕ) : LaurentPolynomial F) + 1) = 0 := by
        simpa using h
      have := (mul_eq_zero.mp hz).resolve_right hne
      simp [coeff_add, coeff_C_mul, coeff_X, this]
  -- evaluate the two chart conditions at z^0
  have hev : ∀ i : F, (g.comp (chartSub F i)).coeff 0 = g.eval (LaurentPolynomial.C i) := by
    intro i
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_comp]
    simp [chartSub]
  obtain ⟨r0, hr0⟩ := h0 0
  obtain ⟨r1, hr1⟩ := h1 0
  rw [hev] at hr0 hr1
  have e0 : g.eval (LaurentPolynomial.C (0 : F)) = g.coeff 0 := by
    conv_lhs => rw [hform]
    simp
  have e1 : g.eval (LaurentPolynomial.C (1 : F)) = g.coeff 0 + T (-2) := by
    conv_lhs => rw [hform]
    simp
  rw [e0] at hr0
  rw [e1] at hr1
  apply T_neg_two_not_poly (F := F)
  refine ⟨r1 - r0, ?_⟩
  rw [map_sub, hr0, hr1]
  ring

end A_c1

/-! ### Theorem A(d): the characteristic-`p` solution `f = s`, `g = (b - b^p)/s^2` -/

section A_d
variable (p : ℕ) [hp : Fact p.Prime]
include hp

/-- `g = (b - b^p) / s^2` as an element of `F_p[s,s^-1][b]`. -/
noncomputable def gP : (LaurentPolynomial (ZMod p))[X] :=
  Polynomial.C (T (-2) : LaurentPolynomial (ZMod p)) * (X - X ^ p)

instance charP_laurent : CharP (LaurentPolynomial (ZMod p)) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (LaurentPolynomial (ZMod p))).injective p

theorem gP_bracket :
    Polynomial.C (T 2 : LaurentPolynomial (ZMod p)) * derivative (gP p) = 1 := by
  have h0 : ((p : LaurentPolynomial (ZMod p))) = 0 := CharP.cast_eq_zero _ p
  unfold gP
  rw [derivative_C_mul, derivative_sub, derivative_X, derivative_X_pow, h0]
  simp only [map_zero, zero_mul, sub_zero, mul_one]
  rw [← Polynomial.C_mul, T_two_mul_T_neg_two]
  exact map_one _

theorem gP_comp (i : ZMod p) (hi : i = 0 ∨ i = 1) :
    (gP p).comp (chartSub (ZMod p) i)
      = X - Polynomial.C (T ((p : ℤ) * 2 + -2) : LaurentPolynomial (ZMod p)) * X ^ p := by
  haveI : CharP (Polynomial (LaurentPolynomial (ZMod p))) p := inferInstance
  have hip : i ^ p = i := by
    rcases hi with rfl | rfl
    · exact zero_pow hp.out.ne_zero
    · exact one_pow p
  have hq : (chartSub (ZMod p) i) ^ p
      = (Polynomial.C (T 2 : LaurentPolynomial (ZMod p)) * X) ^ p
        + Polynomial.C (LaurentPolynomial.C i) := by
    unfold chartSub
    rw [add_pow_char, ← Polynomial.C_pow, ← map_pow, hip]
  have e1 : (T (-2) : LaurentPolynomial (ZMod p)) * T 2 = 1 := by
    rw [mul_comm]; exact T_two_mul_T_neg_two
  have e2 : (T (-2) : LaurentPolynomial (ZMod p)) * (T 2) ^ p = T ((p : ℤ) * 2 + -2) := by
    rw [T_pow, ← T_add]; ring_nf
  unfold gP
  simp only [sub_comp, mul_comp, C_comp, X_comp, pow_comp, hq]
  unfold chartSub
  rw [mul_pow, ← Polynomial.C_pow]
  have : Polynomial.C (T (-2) : LaurentPolynomial (ZMod p)) * (Polynomial.C (T 2) * X + Polynomial.C (LaurentPolynomial.C i)
        - (Polynomial.C (T 2 ^ p) * X ^ p + Polynomial.C (LaurentPolynomial.C i)))
      = Polynomial.C ((T (-2) : LaurentPolynomial (ZMod p)) * T 2) * X
        - Polynomial.C ((T (-2) : LaurentPolynomial (ZMod p)) * (T 2) ^ p) * X ^ p := by
    simp only [Polynomial.C_mul]; ring
  rw [this, e1, e2]; simp

theorem gP_in_chart (i : ZMod p) (hi : i = 0 ∨ i = 1) : inChart (ZMod p) i (gP p) := by
  intro m
  rw [gP_comp p i hi]
  have hk : (T ((p : ℤ) * 2 + -2) : LaurentPolynomial (ZMod p))
      = Polynomial.toLaurent ((X : (ZMod p)[X]) ^ (2 * p - 2)) := by
    rw [Polynomial.toLaurent_X_pow]
    have := hp.out.two_le
    congr 1
    omega
  refine ⟨(if m = 1 then 1 else 0) - (if m = p then X ^ (2 * p - 2) else 0), ?_⟩
  have h2 := hp.out.two_le
  rw [coeff_sub, coeff_X, coeff_C_mul, coeff_X_pow, hk]
  have hp1 : (1 : ℕ) ≠ p := by omega
  have hp1' : p ≠ 1 := by omega
  by_cases h1 : m = 1
  · have : m ≠ p := by omega
    subst h1
    simp [hp1]
  · by_cases hm : m = p
    · subst hm
      simp [h1, hp1, hp1']
    · simp [h1, hm, Ne.symm h1]

/-- **Theorem A(d).** Over `F_p`, `f = s`, `g = (b - b^p)/s^2` lie in `O(S)` and `{f,g} = 1`. -/
theorem charp_bracket_one :
    inOS (ZMod p) (gP p) ∧
      Polynomial.C (T 2 : LaurentPolynomial (ZMod p)) * derivative (gP p) = 1 :=
  ⟨⟨gP_in_chart p 0 (Or.inl rfl), gP_in_chart p 1 (Or.inr rfl)⟩, gP_bracket p⟩

end A_d

end DanEtale

#print axioms DanEtale.T_neg_two_not_poly
#print axioms DanEtale.no_g_with_s_bracket_one
#print axioms DanEtale.charp_bracket_one
