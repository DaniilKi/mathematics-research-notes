import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Polynomial

namespace WeylLeading

variable {K : Type*} [Field K] [CharZero K]

/-- The critical equation `D f G' - 2 f' G = D f` of paper 13 (section "The critical
homogeneous equation"), for a scalar `D` (the degree `d` of the form). -/
def CritEq (D : K) (f G : K[X]) : Prop :=
  C D * f * derivative G - 2 * derivative f * G = C D * f

/-- Local analysis at a root `r` of `f` of multiplicity `m`:
`G(r) = 0` and, writing `G = (X - r) g`, `(D - 2m) g(r) = D`. -/
theorem local_root {D : K} (hD : D ≠ 0) {f G : K[X]} (hf : f ≠ 0) (hG : CritEq D f G)
    {r : K} (hr : f.IsRoot r) :
    ∃ g : K[X], G = (X - C r) * g ∧
      (D - 2 * (rootMultiplicity r f : K)) * g.eval r = D := by
  obtain ⟨f1, hfeq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf r
  have hf1 : f1.eval r ≠ 0 := by
    intro h
    exact hndvd (dvd_iff_isRoot.mpr h)
  have hmpos : 0 < rootMultiplicity r f := (rootMultiplicity_pos hf).mpr hr
  obtain ⟨m, hm⟩ : ∃ m, rootMultiplicity r f = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hmpos).symm⟩
  rw [hm] at hfeq
  set w : K[X] := X - C r with hw
  have hder : derivative f = w ^ m * (((m : K) + 1) • f1 + w * derivative f1) := by
    rw [hfeq, derivative_mul, derivative_pow]
    simp [hw, smul_eq_C_mul]
    ring
  have key : w ^ m * (C D * w * f1 * derivative G
      - 2 * (C ((m : K) + 1) * f1 + w * derivative f1) * G - C D * w * f1) = 0 := by
    have := hG
    unfold CritEq at this
    rw [hder, hfeq] at this
    simp only [smul_eq_C_mul] at this
    linear_combination this
  have hwm : w ^ m ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero r)
  have key2 := (mul_eq_zero.mp key).resolve_left hwm
  -- G(r) = 0
  have hGr : G.eval r = 0 := by
    have h := congrArg (eval r) key2
    simp only [eval_sub, eval_mul, eval_C, eval_add, eval_X, hw, sub_self, zero_mul, mul_zero,
      eval_ofNat, eval_zero, add_zero, zero_sub] at h
    have h3 : ((m : K) + 1) * (f1.eval r * G.eval r) = 0 := by linear_combination (-1/2 : K) * h
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 (Nat.cast_add_one_ne_zero m)
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · exact absurd h5 hf1
      · exact h5
  obtain ⟨g, hg⟩ : (X - C r) ∣ G := dvd_iff_isRoot.mpr hGr
  refine ⟨g, hg, ?_⟩
  have hGd : derivative G = g + w * derivative g := by
    rw [hg, derivative_mul]; simp [hw]
  have key3 : w * (C D * f1 * (g + w * derivative g)
      - 2 * (C ((m : K) + 1) * f1 + w * derivative f1) * g - C D * f1) = 0 := by
    rw [hGd, hg] at key2
    linear_combination key2
  have hw0 : w ≠ 0 := X_sub_C_ne_zero r
  have key4 := (mul_eq_zero.mp key3).resolve_left hw0
  have h := congrArg (eval r) key4
  simp only [eval_sub, eval_mul, eval_C, eval_add, eval_X, hw, sub_self, zero_mul, mul_zero,
    eval_ofNat, eval_zero, add_zero] at h
  have hcast : ((m + 1 : ℕ) : K) = (m : K) + 1 := by push_cast; ring
  rw [hm, hcast]
  have h2 : (D - 2 * ((m : K) + 1)) * g.eval r * f1.eval r = D * f1.eval r := by
    linear_combination h
  exact mul_right_cancel₀ hf1 (by linear_combination h2)

end WeylLeading


open Polynomial
open scoped Classical

namespace WeylLeading

variable {K : Type*} [Field K] [CharZero K]

/-- Top-coefficient comparison: a nonzero solution of the critical equation has degree at most 2. -/
theorem natDegree_le_two {e : ℕ} {f G : K[X]} (hfd : f.natDegree = e + 1)
    (hG : CritEq ((e : K) + 1) f G) (hG0 : G ≠ 0) : G.natDegree ≤ 2 := by
  by_contra hlt
  have hlt : 2 < G.natDegree := not_le.mp hlt
  obtain ⟨n, hn⟩ : ∃ n, G.natDegree = n + 3 := ⟨G.natDegree - 3, by omega⟩
  have hf0 : f ≠ 0 := by
    intro h; rw [h] at hfd; simp at hfd
  have hlcf : f.coeff (e + 1) ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hf0
    rwa [leadingCoeff, hfd] at this
  have hlcG : G.coeff (n + 3) ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hG0
    rwa [leadingCoeff, hn] at this
  unfold CritEq at hG
  have h := congrArg (fun p => p.coeff (e + (n + 3))) hG
  simp only [coeff_sub] at h
  -- first term
  have t1 : (C ((e : K) + 1) * f * derivative G).coeff (e + 1 + (n + 2))
      = ((e : K) + 1) * f.coeff (e + 1) * (G.coeff (n + 3) * ((n : K) + 3)) := by
    have hdeg1 : (C ((e : K) + 1) * f).natDegree ≤ e + 1 :=
      (natDegree_C_mul_le _ _).trans hfd.le
    have hdeg2 : (derivative G).natDegree ≤ n + 2 := by
      have := natDegree_derivative_le G
      omega
    rw [coeff_mul_add_eq_of_natDegree_le hdeg1 hdeg2, coeff_C_mul, coeff_derivative]
    push_cast
    ring
  have t2 : (2 * derivative f * G).coeff (e + (n + 3))
      = 2 * (f.coeff (e + 1) * ((e : K) + 1)) * G.coeff (n + 3) := by
    have hdeg1 : (2 * derivative f : K[X]).natDegree ≤ e := by
      have := natDegree_derivative_le f
      have h2 : (2 * derivative f : K[X]) = C 2 * derivative f := by rw [(map_ofNat C 2).symm]
      rw [h2]
      exact (natDegree_C_mul_le _ _).trans (by omega)
    have hdeg2 : G.natDegree ≤ n + 3 := hn.le
    rw [coeff_mul_add_eq_of_natDegree_le hdeg1 hdeg2]
    have h2 : (2 * derivative f : K[X]) = C 2 * derivative f := by rw [(map_ofNat C 2).symm]
    rw [h2, coeff_C_mul, coeff_derivative]
  have t3 : (C ((e : K) + 1) * f).coeff (e + (n + 3)) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans hfd.le) (by omega)
  have idx : e + 1 + (n + 2) = e + (n + 3) := by omega
  rw [idx] at t1
  rw [t1, t2, t3] at h
  have h' : ((e : K) + 1) * ((n : K) + 1) * (f.coeff (e + 1) * G.coeff (n + 3)) = 0 := by
    linear_combination h
  have hne : ((e : K) + 1) * ((n : K) + 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_add_one_ne_zero e) (Nat.cast_add_one_ne_zero n)
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact hne h1
  · exact mul_ne_zero hlcf hlcG h1

end WeylLeading


open Polynomial
open scoped Classical

namespace WeylLeading

variable {K : Type*} [Field K] [CharZero K]

theorem sum_counts_eq [IsAlgClosed K] {f : K[X]} {x y : K} (hxy : x ≠ y)
    (hS : f.roots.toFinset = {x, y}) :
    f.roots.count x + f.roots.count y = f.natDegree := by
  have := Multiset.toFinset_sum_count_eq f.roots
  rw [hS, Finset.sum_pair hxy] at this
  rw [this, IsAlgClosed.card_roots_eq_natDegree]

/-- Necessity (paper 13, section "The critical homogeneous equation"). -/
theorem solvable_imp [IsAlgClosed K] {f : K[X]} (hf : f ≠ 0) (hd : 1 ≤ f.natDegree)
    (hsol : ∃ G, CritEq (f.natDegree : K) f G) :
    f.roots.toFinset.card = 1 ∨
      (f.roots.toFinset.card = 2 ∧ ∀ a ∈ f.roots.toFinset, ∀ b ∈ f.roots.toFinset,
        a ≠ b → f.roots.count a ≠ f.roots.count b) := by
  obtain ⟨G, hG⟩ := hsol
  obtain ⟨e, he⟩ : ∃ e, f.natDegree = e + 1 := ⟨f.natDegree - 1, by omega⟩
  have hD : (f.natDegree : K) = (e : K) + 1 := by rw [he]; push_cast; ring
  rw [hD] at hG
  have hG0 : G ≠ 0 := by
    rintro rfl
    have h1 : C ((e : K) + 1) * f = 0 := by
      have := hG
      unfold CritEq at this
      rw [derivative_zero, mul_zero, mul_zero, sub_zero] at this
      exact this.symm
    rcases mul_eq_zero.mp h1 with h | h
    · exact Nat.cast_add_one_ne_zero e (C_eq_zero.mp h)
    · exact hf h
  have hroot : ∀ r ∈ f.roots.toFinset, f.IsRoot r := fun r hr =>
    (mem_roots hf).mp (Multiset.mem_toFinset.mp hr)
  have hsub : f.roots.toFinset ⊆ G.roots.toFinset := by
    intro r hr
    obtain ⟨g, hg, _⟩ := local_root (D := (e : K) + 1) (Nat.cast_add_one_ne_zero e) hf hG (hroot r hr)
    rw [Multiset.mem_toFinset, mem_roots hG0]
    show G.eval r = 0
    rw [hg]; simp
  have hcard2 : f.roots.toFinset.card ≤ 2 :=
    calc f.roots.toFinset.card ≤ G.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card G.roots := Multiset.toFinset_card_le _
      _ ≤ G.natDegree := card_roots' G
      _ ≤ 2 := natDegree_le_two he hG hG0
  have hcard1 : 1 ≤ f.roots.toFinset.card := by
    apply Finset.card_pos.mpr
    apply Multiset.toFinset_nonempty.mpr
    intro h
    have := IsAlgClosed.card_roots_eq_natDegree (p := f)
    rw [h] at this
    simp at this
    omega
  have hloc : ∀ c ∈ f.roots.toFinset, 2 * f.roots.count c ≠ f.natDegree := by
    intro c hc h
    obtain ⟨g, hg, hgg⟩ := local_root (D := (e : K) + 1) (Nat.cast_add_one_ne_zero e) hf hG (hroot c hc)
    rw [count_roots] at h
    have h2 : (2 * rootMultiplicity c f : ℕ) = e + 1 := by omega
    have h3 : (2 * (rootMultiplicity c f : K)) = (e : K) + 1 := by
      have := congrArg (Nat.cast : ℕ → K) h2
      push_cast at this
      exact this
    rw [h3, sub_self, zero_mul] at hgg
    exact Nat.cast_add_one_ne_zero e hgg.symm
  rcases (by omega : f.roots.toFinset.card = 1 ∨ f.roots.toFinset.card = 2) with h1 | h2
  · exact Or.inl h1
  · right
    refine ⟨h2, ?_⟩
    intro a ha b hb hab hcount
    obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp h2
    have hsum := sum_counts_eq hxy hS
    have ha0 := ha
    have hab2 : f.roots.count a + f.roots.count b = f.natDegree := by
      rw [hS] at ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hsum
      · rw [add_comm]; exact hsum
      · exact absurd rfl hab
    exact hloc a ha0 (by omega)

end WeylLeading


open Polynomial
open scoped Classical

namespace WeylLeading

variable {K : Type*} [Field K] [CharZero K]

/-- One root of multiplicity `d` (paper 13, "The critical homogeneous equation", sufficiency):
`G = -(X - a)` solves `d f G' - 2 f' G = d f` for `f = (X-a)^d`. -/
theorem crit_one_root (a : K) (n : ℕ) :
    CritEq (((n + 1 : ℕ)) : K) ((X - C a) ^ (n + 1)) (-(X - C a)) := by
  unfold CritEq
  have hder : derivative ((X - C a) ^ (n + 1)) = C ((n : K) + 1) * (X - C a) ^ n := by
    rw [derivative_pow]; simp
  rw [hder]
  simp only [derivative_neg, derivative_sub, derivative_X, derivative_C, sub_zero]
  have hC : C (((n + 1 : ℕ)) : K) = C ((n : K) + 1) := by push_cast; rfl
  rw [hC]
  ring

/-- Two roots of multiplicities `p+1 ≠ q+1` (sufficiency, with the explicit
`G = d (X-a)(X-b) / ((m1-m2)(b-a))`). -/
theorem crit_two_roots {a b : K} (hab : a ≠ b) (p q : ℕ) (hne : p ≠ q) :
    CritEq ((p + 1 + (q + 1) : ℕ) : K) ((X - C a) ^ (p + 1) * (X - C b) ^ (q + 1))
      (C (((p + 1 + (q + 1) : ℕ) : K) / (((p + 1 : ℕ) - (q + 1 : ℕ) : K) * (b - a))) *
        ((X - C a) * (X - C b))) := by
  set D : K := ((p + 1 + (q + 1) : ℕ) : K) with hD
  set κ : K := D / (((p + 1 : ℕ) - (q + 1 : ℕ) : K) * (b - a)) with hκ
  have hpq : ((p + 1 : ℕ) - (q + 1 : ℕ) : K) ≠ 0 := by
    intro h
    apply hne
    have : ((p : ℕ) : K) = (q : ℕ) := by push_cast at h; linear_combination h
    exact_mod_cast this
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hκ' : κ * (((p + 1 : ℕ) - (q + 1 : ℕ) : K) * (b - a)) = D := by
    rw [hκ]; field_simp
  have hD' : D = (p : K) + q + 2 := by rw [hD]; push_cast; ring
  unfold CritEq
  set w1 : K[X] := X - C a with hw1
  set w2 : K[X] := X - C b with hw2
  have hd1 : derivative (w1 ^ (p + 1)) = C ((p : K) + 1) * w1 ^ p := by
    rw [derivative_pow]; simp [hw1]
  have hd2 : derivative (w2 ^ (q + 1)) = C ((q : K) + 1) * w2 ^ q := by
    rw [derivative_pow]; simp [hw2]
  have hf' : derivative (w1 ^ (p + 1) * w2 ^ (q + 1)) =
      w1 ^ p * w2 ^ q * (C ((p : K) + 1) * w2 + C ((q : K) + 1) * w1) := by
    rw [derivative_mul, hd1, hd2]; ring
  have hG' : derivative (C κ * (w1 * w2)) = C κ * (w1 + w2) := by
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, hw1, hw2, derivative_sub,
      derivative_X, sub_zero, one_mul, mul_one]
    ring
  rw [hf', hG']
  have hc1 : 2 * D * κ - 2 * κ * (((p : K) + 1) + ((q : K) + 1)) = 0 := by
    rw [hD']; ring
  have hc0 : κ * (-D * (a + b) + 2 * ((p : K) + 1) * b + 2 * ((q : K) + 1) * a) - D = 0 := by
    push_cast at hκ'
    linear_combination hκ' + (-(κ * (a + b))) * hD'
  have hbr : C D * C κ * (w1 + w2) - 2 * C κ * (C ((p : K) + 1) * w2 + C ((q : K) + 1) * w1)
      - C D = 0 := by
    have e : C D * C κ * (w1 + w2) - 2 * C κ * (C ((p : K) + 1) * w2 + C ((q : K) + 1) * w1)
        - C D = X * C (2 * D * κ - 2 * κ * (((p : K) + 1) + ((q : K) + 1)))
          + C (κ * (-D * (a + b) + 2 * ((p : K) + 1) * b + 2 * ((q : K) + 1) * a) - D) := by
      simp only [hw1, hw2, map_sub, map_add, map_mul, map_neg, map_one, map_ofNat]
      ring
    rw [e, hc1, hc0]; simp
  rw [hw1, hw2] at hbr ⊢
  linear_combination ((X - C a) ^ (p + 1) * (X - C b) ^ (q + 1)) * hbr

theorem crit_scale {D : K} {f G : K[X]} {c : K} (hc : c ≠ 0) :
    CritEq D (C c * f) G ↔ CritEq D f G := by
  unfold CritEq
  rw [derivative_C_mul]
  have hC : (C c : K[X]) ≠ 0 := by simpa using hc
  constructor
  · intro h
    apply mul_left_cancel₀ hC
    linear_combination h
  · intro h
    linear_combination (C c) * h

/-- **Critical equation, both directions** (paper 13): over an algebraically closed field of
characteristic zero, for a nonzero polynomial `f` of degree `d ≥ 1`, the equation
`d f G' - 2 f' G = d f` has a polynomial solution `G` iff `f` has one distinct root, or exactly two
distinct roots of unequal multiplicity. -/
theorem crit_iff [IsAlgClosed K] {f : K[X]} (hf : f ≠ 0) (hd : 1 ≤ f.natDegree) :
    (∃ G, CritEq (f.natDegree : K) f G) ↔
      (f.roots.toFinset.card = 1 ∨
        (f.roots.toFinset.card = 2 ∧ ∀ a ∈ f.roots.toFinset, ∀ b ∈ f.roots.toFinset,
          a ≠ b → f.roots.count a ≠ f.roots.count b)) := by
  constructor
  · exact solvable_imp hf hd
  · intro h
    have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
    have hsplit : f = C f.leadingCoeff * ∏ m ∈ f.roots.toFinset,
        (X - C m) ^ f.roots.count m := by
      have := C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := f))
      rw [Finset.prod_multiset_map_count] at this
      exact this.symm
    have hsumc := Multiset.toFinset_sum_count_eq f.roots
    rw [IsAlgClosed.card_roots_eq_natDegree] at hsumc
    rcases h with h1 | ⟨h2, hne⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      rw [ha, Finset.sum_singleton] at hsumc
      rw [ha, Finset.prod_singleton] at hsplit
      obtain ⟨n, hn⟩ : ∃ n, f.roots.count a = n + 1 := ⟨f.roots.count a - 1, by omega⟩
      rw [hn] at hsumc hsplit
      have hdeg : f.natDegree = n + 1 := hsumc.symm
      rw [hdeg]
      refine ⟨-(X - C a), ?_⟩
      rw [hsplit, crit_scale hlc]
      exact crit_one_root a n
    · obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp h2
      rw [hS, Finset.sum_pair hxy] at hsumc
      rw [hS, Finset.prod_pair hxy] at hsplit
      have hx : x ∈ f.roots.toFinset := by rw [hS]; simp
      have hy : y ∈ f.roots.toFinset := by rw [hS]; simp
      have hxy' := hne x hx y hy hxy
      have hxp : 0 < f.roots.count x := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
      have hyp : 0 < f.roots.count y := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hy)
      obtain ⟨p, hp⟩ : ∃ p, f.roots.count x = p + 1 := ⟨f.roots.count x - 1, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, f.roots.count y = q + 1 := ⟨f.roots.count y - 1, by omega⟩
      rw [hp, hq] at hsumc hsplit hxy'
      have hdeg : f.natDegree = p + 1 + (q + 1) := hsumc.symm
      rw [hdeg]
      refine ⟨C (((p + 1 + (q + 1) : ℕ) : K) / (((p + 1 : ℕ) - (q + 1 : ℕ) : K) * (y - x))) *
        ((X - C x) * (X - C y)), ?_⟩
      rw [hsplit, crit_scale hlc]
      exact crit_two_roots hxy p q (by omega)

end WeylLeading

open WeylLeading in
#print axioms local_root
open WeylLeading in
#print axioms natDegree_le_two
open WeylLeading in
#print axioms solvable_imp
open WeylLeading in
#print axioms crit_one_root
open WeylLeading in
#print axioms crit_two_roots
open WeylLeading in
#print axioms crit_iff
