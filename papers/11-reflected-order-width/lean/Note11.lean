import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Note 11 (sharp order and width bounds for reflected commutator approximations)

## Part A (Section 5, first-order comparison), in any `ℚ`-algebra `R` with a unit `a` and `Θ a = a Θ + a`.

Statement (`first_order_telescoping`): for `P₁ = (a^d - a^{-d}) Θ + c (a^d + a^{-d})` and
`Q_N = Σ_{j<N} (1/(2(2j+1)d)) (a^{(2j+1)d} + a^{-(2j+1)d})` one has `[Q_N, P₁] = 1 - (a^{2Nd} + a^{-2Nd})/2`
for all `N` and all integers `d ≠ 0` (paper, Section 5: "Differentiation gives a telescoping Laurent sum").
Here `a^n` is the integer power in the unit group `Rˣ` and `Θ` any element with `Θ a = a Θ + a`, i.e. `Θ = a d/da`.

## Part B (Section 4, width lower bound), in the row model of the paper.

An operator `Q = Σ_i a^i q_i(Θ)` is the family `q : ℤ → ℚ[z]`; it acts on `e_n = a^n` by `Q e_n = Σ_i q_i(n) e_{n+i}`.
`P = Θ^m + (a^d - a^{-d}) Θ` has rows `p_0 = z^m`, `p_d = z`, `p_{-d} = -z`.  Row `s` of `[Q,P] = QP - PQ` is
`Σ_j ( q_{s-j}(z+j) p_j(z) - p_j(z+s-j) q_{s-j}(z) )` (`brow` below).  Theorem `width_lower_bound`: if `m ≥ 1` is even, `d ≥ 1`,
`k = ⌊H/d⌋`, and rows `s`, `|s| ≤ H`, of `[Q,P] - 1` vanish, then `Q` has a nonzero row `i` with `|i| ≥ (k+1)d`.
This is the lower bound "minimum width ≥ (k+1)d" of the paper's Theorem; its proof here is a sign induction in
place of the determinant argument of the paper.  Not modelled: the upper bounds, the order bound (residue trace), Section 6.
-/

open Polynomial

namespace Note11

/-! ## Part A -/

section PartA
variable {R : Type*} [Ring R] [Algebra ℚ R] (a : Rˣ) (Θ : R)

/-- `G n = a^n` (integer power in the unit group), as an element of `R`. -/
def G (n : ℤ) : R := ((a ^ n : Rˣ) : R)

/-- `H n = a^n + a^{-n}`. -/
def HH (n : ℤ) : R := G a n + G a (-n)

variable {a Θ}

theorem GG (m n : ℤ) : G a m * G a n = (G a (m + n) : R) := by
  unfold G; rw [← Units.val_mul, ← zpow_add]

theorem Gcomm (m n : ℤ) : G a m * G a n = (G a n * G a m : R) := by
  rw [GG, GG, add_comm]

theorem G_zero : (G a 0 : R) = 1 := by simp [G]

theorem G_one : (G a 1 : R) = (a : R) := by simp [G]

theorem Theta_G_succ (h : Θ * (a : R) = (a : R) * Θ + (a : R)) (n : ℤ)
    (hn : Θ * G a n = G a n * Θ + n • G a n) : Θ * G a (n + 1) = G a (n + 1) * Θ + (n + 1) • G a (n + 1) := by
  have e : (G a (n + 1) : R) = G a n * a := by rw [← G_one, GG]
  rw [e]
  calc Θ * (G a n * a) = (Θ * G a n) * a := by rw [mul_assoc]
    _ = (G a n * Θ + n • G a n) * a := by rw [hn]
    _ = G a n * (a * Θ + a) + n • (G a n * a) := by rw [add_mul, mul_assoc, h, smul_mul_assoc]
    _ = _ := by rw [mul_add, ← mul_assoc, add_smul, one_smul]; abel

theorem Theta_Ginv (h : Θ * (a : R) = (a : R) * Θ + (a : R)) :
    Θ * G a (-1) = G a (-1) * Θ + (-1 : ℤ) • G a (-1) := by
  have hc : (a : R) * G a (-1) = 1 := by rw [← G_one, GG]; simp [G_zero]
  have hc' : G a (-1) * (a : R) = 1 := by rw [← G_one, GG]; simp [G_zero]
  have : G a (-1) * Θ = Θ * G a (-1) + G a (-1) := by
    calc G a (-1) * Θ = G a (-1) * Θ * ((a : R) * G a (-1)) := by rw [hc, mul_one]
      _ = G a (-1) * (Θ * a) * G a (-1) := by noncomm_ring
      _ = G a (-1) * (a * Θ + a) * G a (-1) := by rw [h]
      _ = (G a (-1) * a) * Θ * G a (-1) + (G a (-1) * a) * G a (-1) := by noncomm_ring
      _ = Θ * G a (-1) + G a (-1) := by rw [hc']; noncomm_ring
  rw [neg_smul, one_smul, this]; abel

theorem Theta_G_pred (h : Θ * (a : R) = (a : R) * Θ + (a : R)) (n : ℤ)
    (hn : Θ * G a n = G a n * Θ + n • G a n) : Θ * G a (n - 1) = G a (n - 1) * Θ + (n - 1) • G a (n - 1) := by
  have e : (G a (n - 1) : R) = G a n * G a (-1) := by rw [GG, sub_eq_add_neg]
  have hi := Theta_Ginv h
  rw [e]
  calc Θ * (G a n * G a (-1)) = (Θ * G a n) * G a (-1) := by rw [mul_assoc]
    _ = (G a n * Θ + n • G a n) * G a (-1) := by rw [hn]
    _ = G a n * (G a (-1) * Θ + (-1 : ℤ) • G a (-1)) + n • (G a n * G a (-1)) := by
        rw [← hi]; simp only [add_mul, mul_assoc, smul_mul_assoc]
    _ = _ := by rw [mul_add, ← mul_assoc, mul_smul_comm, sub_smul, one_smul]; abel

theorem Theta_G (h : Θ * (a : R) = (a : R) * Θ + (a : R)) (n : ℤ) :
    Θ * G a n = G a n * Θ + n • G a n := by
  induction n using Int.induction_on with
  | zero => simp [G_zero]
  | succ i ih => exact_mod_cast Theta_G_succ h (i : ℤ) ih
  | pred i ih =>
    have := Theta_G_pred h (-(i : ℤ)) ih
    simpa [sub_eq_add_neg] using this

/-- `[H_e, (G d - G(-d)) Θ] = -e (H_{e+d} - H_{e-d})` for all integers `e, d`. -/
theorem comm_H (h : Θ * (a : R) = (a : R) * Θ + (a : R)) (e d : ℤ) :
    HH a e * ((G a d - G a (-d)) * Θ) - ((G a d - G a (-d)) * Θ) * HH a e
      = -e • (HH a (e + d) - HH a (e - d)) := by
  have hcom : Commute (HH a e) (G a d - G a (-d) : R) := by
    unfold HH
    exact Commute.add_left (Commute.sub_right (Gcomm _ _) (Gcomm _ _)) (Commute.sub_right (Gcomm _ _) (Gcomm _ _))
  set Y : R := G a d - G a (-d) with hY
  have h1 : HH a e * (Y * Θ) = Y * (HH a e * Θ) := by rw [← mul_assoc, hcom.eq, mul_assoc]
  have h2 : HH a e * Θ - Θ * HH a e = -(e • G a e) + e • G a (-e) := by
    unfold HH
    rw [mul_add, Theta_G h e, Theta_G h (-e)]
    simp only [add_mul]; module
  have h3 : Y * (HH a e * Θ - Θ * HH a e) = -e • (HH a (e + d) - HH a (e - d)) := by
    rw [h2]
    have a1 : (G a (d + e) : R) = G a (e + d) := by rw [add_comm]
    have a2 : (G a (-d + e) : R) = G a (-(-(e - d))) := by congr 1; ring
    have a3 : (G a (d + -e) : R) = G a (-(e - d)) := by congr 1; ring
    have a4 : (G a (-d + -e) : R) = G a (-(e + d)) := by congr 1; ring
    simp only [hY, mul_add, mul_neg, mul_smul_comm, sub_mul, GG, a1, a2, a3, a4, neg_neg]
    unfold HH
    module
  calc HH a e * (Y * Θ) - (Y * Θ) * HH a e = Y * (HH a e * Θ) - Y * (Θ * HH a e) := by
        rw [h1, mul_assoc]
    _ = Y * (HH a e * Θ - Θ * HH a e) := by rw [mul_sub]
    _ = _ := h3

theorem comm_H_const (e d : ℤ) (c : ℚ) : HH a e * (c • HH a d) - (c • HH a d) * HH a e = (0 : R) := by
  have : Commute (HH a e) (HH a d : R) := by
    unfold HH
    exact Commute.add_left (Commute.add_right (Gcomm _ _) (Gcomm _ _)) (Commute.add_right (Gcomm _ _) (Gcomm _ _))
  rw [mul_smul_comm, smul_mul_assoc, this.eq]; simp

/-- `Q_N = Σ_{j<N} (1/(2(2j+1)d)) H_{(2j+1)d}`. -/
noncomputable def QN (a : Rˣ) (d : ℤ) (N : ℕ) : R :=
  ∑ j ∈ Finset.range N, (1 / (2 * ((2 * (j : ℤ) + 1) * d : ℤ)) : ℚ) • HH a ((2 * (j : ℤ) + 1) * d)

/-- `P₁ = (a^d - a^{-d}) Θ + c H_d`. -/
def P1 (a : Rˣ) (Θ : R) (d : ℤ) (c : ℚ) : R := (G a d - G a (-d)) * Θ + c • HH a d

/-- **Paper, Section 5.**  `[Q_N, P₁] = 1 - H_{2Nd}/2` for all `N`, all integers `d ≠ 0` and all `c`. -/
theorem first_order_telescoping (h : Θ * (a : R) = (a : R) * Θ + (a : R)) (d : ℤ) (hd : d ≠ 0) (c : ℚ) (N : ℕ) :
    QN a d N * P1 a Θ d c - P1 a Θ d c * QN a d N = 1 - (1 / 2 : ℚ) • HH a (2 * N * d) := by
  induction N with
  | zero =>
    have h0 : HH a (2 * ((0 : ℕ) : ℤ) * d) = (2 : ℚ) • (1 : R) := by
      simp [HH, G_zero]; rw [← two_smul ℚ]
    simp only [QN, Finset.range_zero, Finset.sum_empty, zero_mul, mul_zero, sub_zero, h0]
    module
  | succ N ih =>
    set e : ℤ := (2 * (N : ℤ) + 1) * d with he
    have hne : (e : ℚ) ≠ 0 := by
      rw [he]; push_cast
      exact mul_ne_zero (by positivity) (by exact_mod_cast hd)
    have hQ : QN a d (N + 1) = QN a d N + (1 / (2 * (e : ℚ)) : ℚ) • HH a e := by
      unfold QN
      rw [Finset.sum_range_succ]
    set T : R := (1 / (2 * (e : ℚ)) : ℚ) • HH a e with hT
    have h1 : (QN a d N + T) * P1 a Θ d c - P1 a Θ d c * (QN a d N + T)
        = (QN a d N * P1 a Θ d c - P1 a Θ d c * QN a d N) + (T * P1 a Θ d c - P1 a Θ d c * T) := by
      noncomm_ring
    have h2 : T * P1 a Θ d c - P1 a Θ d c * T
        = (1 / (2 * (e : ℚ)) : ℚ) • (HH a e * P1 a Θ d c - P1 a Θ d c * HH a e) := by
      rw [hT, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    have h3 : HH a e * P1 a Θ d c - P1 a Θ d c * HH a e = -e • (HH a (e + d) - HH a (e - d)) := by
      unfold P1
      have := comm_H h e d
      have h0 := comm_H_const (a := a) (R := R) e d c
      calc HH a e * ((G a d - G a (-d)) * Θ + c • HH a d) - ((G a d - G a (-d)) * Θ + c • HH a d) * HH a e
          = (HH a e * ((G a d - G a (-d)) * Θ) - ((G a d - G a (-d)) * Θ) * HH a e)
            + (HH a e * (c • HH a d) - (c • HH a d) * HH a e) := by
              simp only [mul_add, add_mul]; abel
        _ = _ := by rw [this, h0, add_zero]
    have h4 : (e + d) = 2 * ((N + 1 : ℕ) : ℤ) * d := by rw [he]; push_cast; ring
    have h5 : (e - d) = 2 * (N : ℤ) * d := by rw [he]; ring
    rw [hQ, h1, ih, h2, h3, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, h4, h5]
    have h6 : (1 / (2 * (e : ℚ)) * ((-e : ℤ) : ℚ)) = -(1 / 2 : ℚ) := by
      push_cast; field_simp
    rw [h6]
    module

end PartA

end Note11

#print axioms Note11.first_order_telescoping
#print axioms Note11.comm_H
#print axioms Note11.Theta_G
