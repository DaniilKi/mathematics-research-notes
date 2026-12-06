import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Grid kernel note, Sections 2 and 5: the pivot permutation on real nodes

Paper statements: Section 2 (Lagrange coefficient identity and the degree-adapted basis) and
Theorem 3 with the sentence "On real axes Section 2 gives p(h) = n-1-h".

What is modelled.  `A = Lagrange.nodal s id` is the monic nodal polynomial of a finite set `s` of
distinct real numbers (|s| = n).  For `h < n`, the remainder of `A' * X^h` modulo `A`
is `(derivative A * X^h) %ₘ A`.  Writing `M r h` for its coefficient in degree `r`, the paper's
reduction algorithm produces pivot degrees `p(h) = n-1-h` exactly when, for every `h < n`, the
`(h+1) x (h+1)` anti-minor with rows `n-1-h, ..., n-1` and columns `0, ..., h` is nonzero
(this is the "successive leading minors, rows in descending degree" statement of Section 5).
`pivot_antiminor_det_ne_zero` proves that nonvanishing for every n and every real node set.

What is not modelled.  The reduction algorithm itself (the definition of `p` by successive
elimination) is not formalised; the equivalence between "p(h)=n-1-h for all h" and "all these
anti-minors are nonzero" is the usual Gaussian-elimination fact and is argued in the paper text.
-/

open Polynomial Finset

namespace GridKernel

/-- Value of `A'` at a node is the product of differences. -/
theorem nodal_derivative_eval (s : Finset ℝ) {a : ℝ} (ha : a ∈ s) :
    (derivative (Lagrange.nodal s id)).eval a = ∏ j ∈ s.erase a, (a - j) := by
  have := Lagrange.eval_nodal_derivative_eval_node_eq (s := s) (v := id) (i := a) ha
  simpa [Lagrange.eval_nodal] using this

theorem nodal_derivative_eval_ne_zero (s : Finset ℝ) {a : ℝ} (ha : a ∈ s) :
    (derivative (Lagrange.nodal s id)).eval a ≠ 0 := by
  rw [nodal_derivative_eval s ha]
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  rcases Finset.mem_erase.mp hj with ⟨hja, _⟩
  exact sub_ne_zero.mpr (Ne.symm hja)

/-- Lagrange (barycentric) identity: `∑ q(a)/A'(a) = 0` whenever `deg q ≤ n - 2`. -/
theorem lagrange_sum_zero (s : Finset ℝ) {q : ℝ[X]}
    (hq : q.degree < ((s.card - 1 : ℕ) : WithBot ℕ)) :
    ∑ a ∈ s, q.eval a / (derivative (Lagrange.nodal s id)).eval a = 0 := by
  have hs : s.Nonempty ∨ s = ∅ := by
    rcases s.eq_empty_or_nonempty with h | h
    · exact Or.inr h
    · exact Or.inl h
  rcases hs with hs | hs
  · have hlt : q.degree < (s.card : WithBot ℕ) := by
      refine lt_of_lt_of_le hq ?_
      exact_mod_cast Nat.sub_le _ _
    have h1 := Lagrange.coeff_eq_sum (Set.injOn_id (s : Set ℝ)) hlt
    have h2 : q.coeff (s.card - 1) = 0 := coeff_eq_zero_of_degree_lt hq
    rw [h2] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [nodal_derivative_eval s ha]
    simp
  · subst hs
    simp

/-- The remainder of `A' * u` modulo `A`, evaluated at a node, is `A'(a) u(a)`. -/
theorem rem_eval_node (s : Finset ℝ) (u : ℝ[X]) {a : ℝ} (ha : a ∈ s) :
    (((derivative (Lagrange.nodal s id)) * u) %ₘ Lagrange.nodal s id).eval a
      = (derivative (Lagrange.nodal s id)).eval a * u.eval a := by
  have h := modByMonic_add_div ((derivative (Lagrange.nodal s id)) * u) (Lagrange.nodal s id)
  have h2 := congrArg (Polynomial.eval a) h
  have hA0 : (Lagrange.nodal s id).eval a = 0 :=
    Lagrange.eval_nodal_at_node (s := s) (v := id) (i := a) ha
  rw [eval_add, eval_mul, hA0, zero_mul, add_zero, eval_mul] at h2
  exact h2

/-- Key lemma (Section 2 of the paper): for `0 ≠ u`, `deg u ≤ h < n`, the remainder of `A' u`
modulo `A` has degree at least `n-1-h`; i.e. it is not of degree `< n-1-h`. -/
theorem rem_degree_ge (s : Finset ℝ) (h : ℕ) (hh : h < s.card) {u : ℝ[X]} (hu0 : u ≠ 0)
    (hud : u.degree ≤ h) :
    ¬ ((((derivative (Lagrange.nodal s id)) * u) %ₘ Lagrange.nodal s id).degree
        < ((s.card - 1 - h : ℕ) : WithBot ℕ)) := by
  intro hlt
  set A := Lagrange.nodal s id with hA
  set r := ((derivative A) * u) %ₘ A with hr
  -- degree of u * r is at most n - 2
  have hdeg : (u * r).degree < ((s.card - 1 : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_mul_le u r) ?_
    have hk : r.degree < ((s.card - 1 - h : ℕ) : WithBot ℕ) := hlt
    calc u.degree + r.degree < (h : WithBot ℕ) + ((s.card - 1 - h : ℕ) : WithBot ℕ) := by
          by_cases hr0 : r = 0
          · simp [hr0]
          · have hrb : r.degree ≠ ⊥ := degree_ne_bot.mpr hr0
            have hub : u.degree ≠ ⊥ := degree_ne_bot.mpr hu0
            exact WithBot.add_lt_add_of_le_of_lt hub hud hk
      _ = ((s.card - 1 : ℕ) : WithBot ℕ) := by
          norm_cast; omega
  have hsum := lagrange_sum_zero s hdeg
  have key : ∀ a ∈ s, (u * r).eval a / (derivative A).eval a
      = (r.eval a / (derivative A).eval a) ^ 2 := by
    intro a ha
    have hne := nodal_derivative_eval_ne_zero s ha
    have hra : r.eval a = (derivative A).eval a * u.eval a := rem_eval_node s u ha
    rw [eval_mul, hra]
    field_simp
  rw [Finset.sum_congr rfl key] at hsum
  have hz : ∀ a ∈ s, (r.eval a / (derivative A).eval a) ^ 2 = 0 := by
    intro a ha
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg _)).mp hsum a ha
  have hu_zero : ∀ a ∈ s, u.eval a = 0 := by
    intro a ha
    have hne := nodal_derivative_eval_ne_zero s ha
    have h0 := hz a ha
    have h0' : r.eval a / (derivative A).eval a = 0 := pow_eq_zero_iff (by norm_num) |>.mp h0
    have hra : r.eval a = (derivative A).eval a * u.eval a := rem_eval_node s u ha
    rw [hra, mul_div_cancel_left₀ _ hne] at h0'
    exact h0'
  have hulin : u.degree < (s.card : WithBot ℕ) :=
    lt_of_le_of_lt hud (by exact_mod_cast hh)
  exact hu0 (Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero s hulin hu_zero)

/-- Theorem 3, real nodes: all leading anti-minors of the matrix of the remainders of
`A' x^h` modulo `A` are nonzero, so that the pivot degree is `p(h) = n-1-h`. -/
theorem pivot_antiminor_det_ne_zero (s : Finset ℝ) (h : ℕ) (hh : h < s.card) :
    (Matrix.of fun (i j : Fin (h+1)) =>
      (((derivative (Lagrange.nodal s id)) * X ^ (j : ℕ)) %ₘ Lagrange.nodal s id).coeff
        (s.card - 1 - h + (i : ℕ))).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set A := Lagrange.nodal s id with hA
  -- the polynomial u = ∑ c_j X^j
  set u : ℝ[X] := ∑ j : Fin (h+1), C (c j) * X ^ (j : ℕ) with hu
  have hudeg : u.degree ≤ h := by
    refine (degree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j _ => ?_
    refine (degree_C_mul_X_pow_le _ _).trans ?_
    exact_mod_cast Nat.lt_succ_iff.mp j.2
  have hu0 : u ≠ 0 := by
    intro h0
    apply hc0
    funext j
    have : u.coeff j = c j := by
      rw [hu, finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        have : (j : ℕ) ≠ (b : ℕ) := fun e => hb (Fin.ext e.symm)
        simp [this]
      · simp
    rw [h0] at this
    simpa using this.symm
  -- linearity of the remainder
  have hlin : ((derivative A) * u) %ₘ A
      = ∑ j : Fin (h+1), C (c j) * (((derivative A) * X ^ (j : ℕ)) %ₘ A) := by
    have h1 : (derivative A) * u = ∑ j : Fin (h+1), c j • ((derivative A) * X ^ (j : ℕ)) := by
      rw [hu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_C_mul]; ring
    rw [h1]
    calc (∑ j : Fin (h+1), c j • ((derivative A) * X ^ (j : ℕ))) %ₘ A
        = modByMonicHom A (∑ j : Fin (h+1), c j • ((derivative A) * X ^ (j : ℕ))) := rfl
      _ = ∑ j : Fin (h+1), modByMonicHom A (c j • ((derivative A) * X ^ (j : ℕ))) := map_sum _ _ _
      _ = ∑ j : Fin (h+1), C (c j) * (((derivative A) * X ^ (j : ℕ)) %ₘ A) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_C_mul]; rfl
  have hAdeg : A.degree = (s.card : WithBot ℕ) := Lagrange.degree_nodal
  have hr_lt : (((derivative A) * u) %ₘ A).degree < ((s.card - 1 - h : ℕ) : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    by_cases hmn : m < s.card
    · have hi : m - (s.card - 1 - h) < h + 1 := by omega
      have hcm := congrFun hc ⟨m - (s.card - 1 - h), hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hcm
      have e : s.card - 1 - h + (m - (s.card - 1 - h)) = m := by omega
      simp only [e] at hcm
      rw [hlin, finsetSum_coeff]
      simp only [coeff_C_mul]
      simpa [mul_comm] using hcm
    · have hlt := degree_modByMonic_lt ((derivative A) * u) (Lagrange.nodal_monic (s := s) (v := id))
      refine coeff_eq_zero_of_degree_lt ?_
      refine lt_of_lt_of_le hlt ?_
      rw [hAdeg]
      exact_mod_cast (by omega : s.card ≤ m)
  exact rem_degree_ge s h hh hu0 hudeg hr_lt

end GridKernel

#print axioms GridKernel.lagrange_sum_zero
#print axioms GridKernel.rem_degree_ge
#print axioms GridKernel.pivot_antiminor_det_ne_zero
