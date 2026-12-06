import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NoncommRing

/-!
# Green differential note: the compatible matrix in the diagonal gauge

Paper statement ("Reduction to a primitive"): for the columns `C = [(1, r_+), (1, r_-)]` of the
`x`-connection and any rational matrix `B` with `B' = [A, B] + d_z A`, the matrix
`H = C^{-1} B C - C^{-1} d_z C` satisfies `H' = [R, H] + d_z R` where `R = diag(r_+, r_-)`.
In particular the diagonal entries `h_pm` of `H` satisfy `h_pm' = rho_pm = d_z r_pm`, because the
commutator with a diagonal matrix has zero diagonal (`diag_deriv`).

What is modelled.  `D` (the `x`-derivative) and `Z` (the `z`-derivative) are additive maps of a ring
`𝒜` satisfying the Leibniz rule and commuting; `C` is invertible with `D C = A C - C R` (this is
`connection_diagonalised` of `GreenDifferential.lean`) and `N = Z A`.  The abstract ring statement is
proved first (`Hhat_deriv`); then the statement for 2 x 2 matrices over a field with two commuting
derivations (`diag_deriv`).

What is not modelled.  Which field `L` (the finite extension `F(G, sqrt Delta)`), the denominator
lemma, the passage from `B` to a mate.
-/

namespace GreenGauge

section abstract

variable {𝒜 : Type*} [Ring 𝒜] (D Z : 𝒜 →+ 𝒜)

theorem Hhat_deriv_defect
    (Dmul : ∀ x y, D (x * y) = D x * y + x * D y)
    (Zmul : ∀ x y, Z (x * y) = Z x * y + x * Z y)
    (hDZ : ∀ x, D (Z x) = Z (D x))
    (A B C Ci R N : 𝒜) (hCCi : C * Ci = 1) (hCiC : Ci * C = 1)
    (hC : D C = A * C - C * R) (hN : N = Z A) :
    D (Ci * B * C - Ci * Z C)
      = R * (Ci * B * C - Ci * Z C) - (Ci * B * C - Ci * Z C) * R + Z R
        + Ci * (D B - (A * B - B * A + N)) * C := by
  have D1 : D 1 = 0 := by
    have := Dmul 1 1
    simp only [one_mul, mul_one] at this
    have h2 : D 1 + D 1 = D 1 + 0 := by rw [← this, add_zero]
    exact add_left_cancel h2
  have l1 : ∀ x, C * (Ci * x) = x := fun x => by rw [← mul_assoc, hCCi, one_mul]
  have l2 : ∀ x, Ci * (C * x) = x := fun x => by rw [← mul_assoc, hCiC, one_mul]
  have hCi : D Ci = -(Ci * D C * Ci) := by
    have h := congrArg D hCiC
    rw [Dmul, D1] at h
    have h3 : D Ci = D Ci * (C * Ci) := by rw [hCCi, mul_one]
    calc D Ci = D Ci * (C * Ci) := h3
      _ = (D Ci * C) * Ci := by rw [mul_assoc]
      _ = (-(Ci * D C)) * Ci := by rw [eq_neg_of_add_eq_zero_left h]
      _ = -(Ci * D C * Ci) := by rw [neg_mul]
  have hZC : D (Z C) = N * C + A * Z C - (Z C * R + C * Z R) := by
    rw [hDZ, hC, map_sub, Zmul, Zmul, hN]
  have e1 : D (Ci * B * C) = R * (Ci * B * C) - Ci * B * C * R
      + Ci * (D B - (A * B - B * A)) * C := by
    rw [Dmul, Dmul, hCi, hC]
    simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, neg_mul, l1, l2]
    abel
  have e2 : D (Ci * Z C) = R * (Ci * Z C) - Ci * Z C * R + Ci * N * C - Z R := by
    rw [Dmul, hCi, hZC, hC]
    simp only [mul_assoc, mul_add, mul_sub, sub_mul, neg_mul, l1, l2]
    abel
  rw [map_sub, e1, e2]
  noncomm_ring

/-- `B` is compatible exactly when its diagonal-gauge transform `H` satisfies `H' = [R,H] + d_z R`. -/
theorem compat_iff
    (Dmul : ∀ x y, D (x * y) = D x * y + x * D y)
    (Zmul : ∀ x y, Z (x * y) = Z x * y + x * Z y)
    (hDZ : ∀ x, D (Z x) = Z (D x))
    (A B C Ci R N : 𝒜) (hCCi : C * Ci = 1) (hCiC : Ci * C = 1)
    (hC : D C = A * C - C * R) (hN : N = Z A) :
    D B = A * B - B * A + N ↔
      D (Ci * B * C - Ci * Z C)
        = R * (Ci * B * C - Ci * Z C) - (Ci * B * C - Ci * Z C) * R + Z R := by
  have key := Hhat_deriv_defect D Z Dmul Zmul hDZ A B C Ci R N hCCi hCiC hC hN
  constructor
  · intro hB
    rw [key, hB, sub_self]
    simp
  · intro h
    rw [h] at key
    have h0 : (0 : 𝒜) = Ci * (D B - (A * B - B * A + N)) * C :=
      add_left_cancel (by rw [add_zero]; exact key)
    have l1 : ∀ x, C * (Ci * x) = x := fun x => by rw [← mul_assoc, hCCi, one_mul]
    have e : C * (Ci * (D B - (A * B - B * A + N)) * C) * Ci = D B - (A * B - B * A + N) := by
      simp only [mul_assoc, hCCi, mul_one, l1]
    have h1 : D B - (A * B - B * A + N) = 0 := by
      rw [← e, ← h0]; simp
    exact sub_eq_zero.mp h1

end abstract


section matrix

variable {L : Type*} [Field L] (D : Derivation ℤ L L)

/-- entrywise derivation on 2 x 2 matrices -/
def mapHom : Matrix (Fin 2) (Fin 2) L →+ Matrix (Fin 2) (Fin 2) L where
  toFun M := M.map D
  map_zero' := by ext; simp
  map_add' M N := by ext; simp

theorem mapHom_mul (M N : Matrix (Fin 2) (Fin 2) L) :
    mapHom D (M * N) = mapHom D M * N + M * mapHom D N := by
  ext i j
  simp [mapHom, Matrix.mul_apply, Fin.sum_univ_two, Derivation.leibniz]
  ring

/-- Paper statement: for any compatible `B` (`B' = [A,B] + d_z A`, here with `N = d_z A` given),
the diagonal entries of `C^{-1} B C - C^{-1} d_z C` have `x`-derivative `d_z r_pm`. -/
theorem diag_deriv (E : Derivation ℤ L L) (hDE : ∀ f, D (E f) = E (D f))
    (A B C Ci N : Matrix (Fin 2) (Fin 2) L) (rp rm : L)
    (hCCi : C * Ci = 1) (hCiC : Ci * C = 1)
    (hC : mapHom D C = A * C - C * Matrix.diagonal ![rp, rm])
    (hB : mapHom D B = A * B - B * A + N) (hN : N = mapHom E A) (i : Fin 2) :
    D ((Ci * B * C - Ci * mapHom E C) i i) = E (![rp, rm] i) := by
  have hZ : ∀ M : Matrix (Fin 2) (Fin 2) L, mapHom D (mapHom E M) = mapHom E (mapHom D M) := by
    intro M; ext a b; simp [mapHom, hDE]
  have key := (compat_iff (mapHom D) (mapHom E) (mapHom_mul D) (mapHom_mul E) hZ
    A B C Ci (Matrix.diagonal ![rp, rm]) N hCCi hCiC hC hN).mp hB
  have := congrFun (congrFun key i) i
  have hd : (mapHom D (Ci * B * C - Ci * mapHom E C)) i i = D ((Ci * B * C - Ci * mapHom E C) i i) := rfl
  rw [hd] at this
  rw [this]
  set H := Ci * B * C - Ci * mapHom E C
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mapHom, Matrix.diagonal_apply] <;> ring


/-- Converse: from `h_pm` with `h_pm' = d_z r_pm` the matrix `B = C diag(h) C^{-1} + (d_z C) C^{-1}`
is compatible. -/
theorem compat_of_diag (E : Derivation ℤ L L) (hDE : ∀ f, D (E f) = E (D f))
    (A C Ci N : Matrix (Fin 2) (Fin 2) L) (rp rm hp hm : L)
    (hCCi : C * Ci = 1) (hCiC : Ci * C = 1)
    (hC : mapHom D C = A * C - C * Matrix.diagonal ![rp, rm])
    (hN : N = mapHom E A) (hhp : D hp = E rp) (hhm : D hm = E rm) :
    mapHom D (C * Matrix.diagonal ![hp, hm] * Ci + mapHom E C * Ci)
      = A * (C * Matrix.diagonal ![hp, hm] * Ci + mapHom E C * Ci)
        - (C * Matrix.diagonal ![hp, hm] * Ci + mapHom E C * Ci) * A + N := by
  have hZ : ∀ M : Matrix (Fin 2) (Fin 2) L, mapHom D (mapHom E M) = mapHom E (mapHom D M) := by
    intro M; ext a b; simp [mapHom, hDE]
  have l2 : ∀ x, Ci * (C * x) = x := fun x => by rw [← mul_assoc, hCiC, one_mul]
  refine (compat_iff (mapHom D) (mapHom E) (mapHom_mul D) (mapHom_mul E) hZ A _ C Ci
    (Matrix.diagonal ![rp, rm]) N hCCi hCiC hC hN).mpr ?_
  have hH : Ci * (C * Matrix.diagonal ![hp, hm] * Ci + mapHom E C * Ci) * C - Ci * mapHom E C
      = Matrix.diagonal ![hp, hm] := by
    simp only [mul_add, add_mul, mul_assoc, hCiC, mul_one, l2]
    abel
  rw [hH]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mapHom, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two, hhp, hhm] <;> ring

end matrix

#print axioms Hhat_deriv_defect
#print axioms compat_iff
#print axioms diag_deriv
#print axioms compat_of_diag

end GreenGauge
