/-
  Hardening file 3: Theorem A(c), second statement: no pair of weight-homogeneous functions
  f = s^a P(b), g = s^e Q(b) of O(S) has Poisson bracket 1 (characteristic 0).

  MODEL / TRUST BOUNDARY.
  * The weight pieces of O(S) are taken from the paper (proof of Theorem A(c)):
        s^w P(b)  lies in O(S)   iff   D^{m(w)} | P,   D = b (b - 1),
        m(w) = 0 (w >= 0),  m(w) = ceil(-w/2) (w < 0)   (`mW`).
    This description is NOT re-derived here (it is the chart computation b = i + s^2 z read weight by
    weight; the Lean file Poisson.lean models membership in O(S) through the two charts, for a
    different statement).  Only the divisibility hypotheses `D^{m} | P` are used.
  * The bracket of two homogeneous elements is the formula of Proposition 2.1(e):
        {s^a P, s^e Q} = s^{a+e+1} (a P Q' - e P' Q),
    taken as the definition `homBracket` (chain rule, {s,b} = s^2; not re-derived here).
  * The theorem says that this element of F[s,s^-1][b] is never 1.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Polynomial LaurentPolynomial

namespace DanEtale

/-- `m(w) = 0` for `w >= 0` and `ceil(-w/2)` for `w < 0`. -/
def mW (w : ℤ) : ℕ := if 0 ≤ w then 0 else ((-w).toNat + 1) / 2

section Core
variable {F : Type*} [Field F] [CharZero F]

/-- `D = b (b - 1)`. -/
noncomputable def Dsur : F[X] := X * (X - Polynomial.C 1)

theorem Dsur_natDegree : (Dsur : F[X]).natDegree = 2 := by
  unfold Dsur
  rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero 1), natDegree_X, natDegree_X_sub_C]

theorem two_le_natDegree_of_Dsur_dvd {Q : F[X]} (hQ : Q ≠ 0) (h : (Dsur : F[X]) ∣ Q) :
    2 ≤ Q.natDegree := by
  have := natDegree_le_of_dvd h hQ
  rwa [Dsur_natDegree] at this

theorem X_sq_dvd_Dsur_pow {m : ℕ} (hm : 2 ≤ m) : (X : F[X]) ^ 2 ∣ (Dsur : F[X]) ^ m := by
  unfold Dsur
  rw [mul_pow]
  exact Dvd.dvd.mul_right (pow_dvd_pow X hm) _

theorem eval_zero_of_X_sq_dvd {Q : F[X]} (h : (X : F[X]) ^ 2 ∣ Q) :
    Q.eval 0 = 0 ∧ (derivative Q).eval 0 = 0 := by
  obtain ⟨Q1, rfl⟩ := h
  simp [derivative_mul]

/-- The case `e < 0` (so `a >= 0`). -/
theorem core_neg (a e : ℤ) (he : e < 0) (hae : a + e = -1) (P Q : F[X])
    (hQ : (Dsur : F[X]) ^ (mW e) ∣ Q) (u : F) (hu : u ≠ 0)
    (h : Polynomial.C (a : F) * P * derivative Q - Polynomial.C (e : F) * derivative P * Q
        = Polynomial.C u) : False := by
  have hmW : mW e = ((-e).toNat + 1) / 2 := by simp [mW, not_le.mpr he]
  have hm1 : 1 ≤ mW e := by rw [hmW]; omega
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at h
    exact hu (by simpa using h.symm)
  have hDQ : (Dsur : F[X]) ∣ Q :=
    dvd_trans (dvd_pow_self _ (by omega)) hQ
  have hq2 : 2 ≤ Q.natDegree := two_le_natDegree_of_Dsur_dvd hQ0 hDQ
  by_cases ha0 : a = 0
  · -- a = 0, e = -1:  P' Q = u
    have he1 : e = -1 := by omega
    subst ha0; subst he1
    have h' : derivative P * Q = Polynomial.C u := by simpa using h
    have : Q ∣ Polynomial.C u := ⟨derivative P, by rw [← h']; ring⟩
    have := natDegree_le_of_dvd this (by simpa using hu)
    simp at this
    omega
  · have hapos : 0 < a := by omega
    by_cases hm2 : 2 ≤ mW e
    · -- b^2 | Q: evaluate at b = 0
      have hX : (X : F[X]) ^ 2 ∣ Q := dvd_trans (X_sq_dvd_Dsur_pow hm2) hQ
      obtain ⟨h1, h2⟩ := eval_zero_of_X_sq_dvd hX
      have := congrArg (Polynomial.eval 0) h
      simp [h1, h2] at this
      exact hu this.symm
    · have hm1' : mW e = 1 := by omega
      have he2 : e = -2 := by rw [hmW] at hm1'; omega
      have ha1 : a = 1 := by omega
      subst he2; subst ha1
      have hP0 : P ≠ 0 := by
        rintro rfl
        simp at h
        exact hu (by simpa using h.symm)
      have h' : P * derivative Q + 2 * derivative P * Q = Polynomial.C u := by
        have : (Polynomial.C ((-2 : ℤ) : F) : F[X]) = -2 := by
          simp only [Int.cast_neg, Int.cast_ofNat, map_neg]
          exact congrArg Neg.neg (map_ofNat (Polynomial.C : F →+* F[X]) 2)
        simp only [Int.cast_one, map_one, one_mul, this] at h
        linear_combination h
      have key : derivative (P ^ 2 * Q) = Polynomial.C u * P := by
        rw [derivative_mul, derivative_pow]
        simp only [Nat.cast_ofNat, pow_one, map_ofNat]
        linear_combination P * h'
      have hdeg1 : (P ^ 2 * Q).natDegree = 2 * P.natDegree + Q.natDegree := by
        rw [natDegree_mul (pow_ne_zero 2 hP0) hQ0, natDegree_pow]
      have hdeg2 : (derivative (P ^ 2 * Q)).natDegree = (P ^ 2 * Q).natDegree - 1 :=
        by rw [natDegree_derivative]
      have hdeg3 : (Polynomial.C u * P).natDegree = P.natDegree := natDegree_C_mul hu
      rw [key] at hdeg2
      omega

/-- All cases: `a + e = -1`, `D^{m a} | P`, `D^{m e} | Q`: `a P Q' - e P' Q` is never a non-zero constant. -/
theorem core (a e : ℤ) (hae : a + e = -1) (P Q : F[X])
    (hP : (Dsur : F[X]) ^ (mW a) ∣ P) (hQ : (Dsur : F[X]) ^ (mW e) ∣ Q) (u : F) (hu : u ≠ 0)
    (h : Polynomial.C (a : F) * P * derivative Q - Polynomial.C (e : F) * derivative P * Q
        = Polynomial.C u) : False := by
  rcases lt_or_ge e 0 with he | he
  · exact core_neg a e he hae P Q hQ u hu h
  · have ha : a < 0 := by omega
    refine core_neg e a ha (by omega) Q P hP (-u) (neg_ne_zero.mpr hu) ?_
    rw [map_neg]
    linear_combination (-1 : F[X]) * h

end Core

/-! ### The weight exponent: `s^{a+e+1} * (poly in b over F) = 1` forces `a + e + 1 = 0`. -/

section Hom
variable {F : Type*} [Field F] [CharZero F]

/-- Image of a polynomial in `b` over `F` in `F[s,s^-1][b]`. -/
noncomputable def emb (P : F[X]) : (LaurentPolynomial F)[X] :=
  P.map (LaurentPolynomial.C : F →+* LaurentPolynomial F)

/-- The bracket `{s^a P(b), s^e Q(b)} = s^{a+e+1} (a P Q' - e P' Q)` (Proposition 2.1(e)). -/
noncomputable def homBracket (a e : ℤ) (P Q : F[X]) : (LaurentPolynomial F)[X] :=
  Polynomial.C (T (a + e + 1) : LaurentPolynomial F) *
    emb (Polynomial.C (a : F) * P * derivative Q - Polynomial.C (e : F) * derivative P * Q)

theorem emb_coeff (R : F[X]) (j : ℕ) : (emb R).coeff j = LaurentPolynomial.C (R.coeff j) := by
  simp [emb, coeff_map]

theorem homBracket_eq_one {a e : ℤ} {P Q : F[X]} (h : homBracket a e P Q = 1) :
    a + e + 1 = 0 ∧
      Polynomial.C (a : F) * P * derivative Q - Polynomial.C (e : F) * derivative P * Q = 1 := by
  set R := Polynomial.C (a : F) * P * derivative Q - Polynomial.C (e : F) * derivative P * Q with hR
  have hj : ∀ j : ℕ, (T (a + e + 1) : LaurentPolynomial F) * LaurentPolynomial.C (R.coeff j)
      = if j = 0 then 1 else 0 := by
    intro j
    have := congrArg (fun q => q.coeff j) h
    simp only [homBracket, coeff_C_mul, emb_coeff, coeff_one] at this
    rw [← hR] at this
    simpa [eq_comm] using this
  have h0 := hj 0
  rw [mul_comm] at h0
  simp only [ite_true] at h0
  have hk : a + e + 1 = 0 := by
    by_contra hne
    have h4 : (LaurentPolynomial.C (R.coeff 0) * T (a + e + 1) : LaurentPolynomial F).coeff (a + e + 1)
        = R.coeff 0 := by
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same]
    have h6 := congrArg (fun q : LaurentPolynomial F => q.coeff (a + e + 1)) h0
    simp only [h4] at h6
    have h7 : (1 : LaurentPolynomial F).coeff (a + e + 1) = 0 := by
      rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]; simp [Ne.symm hne]
    rw [h7] at h6
    rw [h6] at h0
    simp at h0
  refine ⟨hk, ?_⟩
  ext j
  rcases Nat.eq_zero_or_pos j with rfl | hjp
  · have := hj 0
    rw [hk, T_zero, one_mul] at this
    simp only [ite_true] at this
    have h8 : (LaurentPolynomial.C (R.coeff 0) : LaurentPolynomial F) = LaurentPolynomial.C 1 := by
      rw [this]; rfl
    have h9 : R.coeff 0 = 1 := by
      have := congrArg (fun q : LaurentPolynomial F => q.coeff 0) h8
      simpa using this
    simpa using h9
  · have := hj j
    rw [hk, T_zero, one_mul] at this
    have hCj : LaurentPolynomial.C (R.coeff j) = 0 := by simpa [Nat.pos_iff_ne_zero.mp hjp] using this
    have hz : R.coeff j = 0 := by
      have := congrArg (fun q : LaurentPolynomial F => q.coeff 0) hCj
      simpa using this
    rw [Polynomial.coeff_one]
    have hj0 : j ≠ 0 := Nat.pos_iff_ne_zero.mp hjp
    simp [hz, hj0, Ne.symm hj0]

/-- **Theorem A(c), second statement.**  For integers `a, e` and polynomials `P, Q` in `b` with
`D^{m(a)} | P`, `D^{m(e)} | Q` (that is, `s^a P` and `s^e Q` in `O(S)`), the bracket
`{s^a P, s^e Q}` is never `1`. -/
theorem no_homogeneous_pair (a e : ℤ) (P Q : F[X])
    (hP : (Dsur : F[X]) ^ (mW a) ∣ P) (hQ : (Dsur : F[X]) ^ (mW e) ∣ Q) :
    homBracket a e P Q ≠ 1 := by
  intro h
  obtain ⟨hk, h1⟩ := homBracket_eq_one h
  exact core a e (by omega) P Q hP hQ 1 one_ne_zero (by simpa using h1)

end Hom

end DanEtale

#print axioms DanEtale.core
#print axioms DanEtale.no_homogeneous_pair
