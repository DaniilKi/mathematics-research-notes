import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Green differential note: the differential-algebra identities of "Reduction to a primitive"

Paper statements (section "Reduction to a primitive" and "Even if Delta = 0"):

* `disc_deriv`: `Delta' = -2 G H(G)` where `H(u) = u''' - 4 V u' - 2 V' u` and
  `Delta = G'^2 - 2 G G'' + 4 V G^2`;
* `first_integral_identity`: `(G u'' - G' u' + G'' u - 4 V G u)' = G H(u) + u H(G)`;
* `riccati`: if `s^2 = Delta`, `s' = 0`, `G != 0` then `r = (G' + s)/(2G)` satisfies `r' + r^2 = V`
  (apply it to `s` and `-s` for `r_+` and `r_-`);
* `w_log_deriv`, `w_wronskian`: with `w = G/s`, `w' = w (r_+ + r_-)` and `w (r_+ - r_-) = 1`;
* `rho_eq`, `w_rho_plus`, `w_rho_minus`: with a second derivation `E` commuting with `D` and
  `rho = E r`, one has `(w rho_+)' = w/a - rho_+` and `(w rho_-)' = w/a + rho_-` when `E V = 1/a`;
* `h_plus_deriv`, `h_minus_deriv`: if `J' = G/a` then `h_+ = J/s - w rho_+`, `h_- = -J/s + w rho_-`
  satisfy `h_+' = rho_+`, `h_-' = rho_-`;
* `connection_diagonalised`: for `C = [[1,1],[r_+,r_-]]` and `A_0 = [[0,1],[V,0]]`,
  `A_0 C - C' = C diag(r_+, r_-)`.

What is modelled.  An arbitrary field `L` of characteristic zero with a derivation `D` (the `x`
derivative) and a second derivation `E` (the `z` derivative) commuting with `D`.  The elements
`V, G, a, s` are arbitrary elements subject to the stated hypotheses, so these are the identities
valid in the finite extension `L = F(G, sqrt Delta)` of the paper for any such data.

What is not modelled.  The Ore fraction field of the Weyl-type ring, division mates, the denominator
lemma, the compatibility equation `B' = [A, B] + d_z A`, the normalised trace and the equivalence
"mate exists iff the primitive exists" are NOT formalised; they remain hand proofs in the paper.
-/

namespace GreenDifferential

variable {L : Type*} [Field L] [CharZero L] (D E : Derivation ℤ L L)

theorem D_two : D (2 : L) = 0 := by simpa using D.map_natCast 2
theorem D_four : D (4 : L) = 0 := by simpa using D.map_natCast 4

/-- `H(u) = u''' - 4 V u' - 2 V' u`. -/
def Hop (V u : L) : L := D (D (D u)) - 4 * V * D u - 2 * D V * u

/-- `Delta = G'^2 - 2 G G'' + 4 V G^2`. -/
def Disc (V G : L) : L := D G * D G - 2 * G * D (D G) + 4 * V * (G * G)

theorem disc_deriv (V G : L) : D (Disc D V G) = -2 * G * Hop D V G := by
  simp only [Disc, Hop, map_add, map_sub, Derivation.leibniz, D_two, D_four, smul_eq_mul]
  ring

theorem first_integral_identity (V G u : L) :
    D (G * D (D u) - D G * D u + D (D G) * u - 4 * V * G * u)
      = G * Hop D V u + u * Hop D V G := by
  simp only [Hop, map_add, map_sub, Derivation.leibniz, D_four, smul_eq_mul]
  ring

/-- Riccati equation for `r = (G' + s) / (2 G)`. -/
theorem riccati (V G s : L) (hG : G ≠ 0) (hs : s * s = Disc D V G) (hs' : D s = 0) :
    D ((D G + s) / (2 * G)) + ((D G + s) / (2 * G)) ^ 2 = V := by
  have h2G : (2 * G : L) ≠ 0 := mul_ne_zero two_ne_zero hG
  have hDr : D ((D G + s) / (2 * G)) * (2 * G) ^ 2
      = 2 * G * D (D G) - 2 * D G * (D G + s) := by
    rw [Derivation.leibniz_div]
    simp only [map_add, hs', add_zero, Derivation.leibniz, D_two, smul_eq_mul, zero_mul, mul_zero]
    field_simp
  have hr2 : ((D G + s) / (2 * G)) ^ 2 * (2 * G) ^ 2 = (D G + s) ^ 2 := by
    field_simp
  have key : (D ((D G + s) / (2 * G)) + ((D G + s) / (2 * G)) ^ 2) * (2 * G) ^ 2
      = V * (2 * G) ^ 2 := by
    rw [add_mul, hDr, hr2]
    unfold Disc at hs
    linear_combination hs
  exact mul_right_cancel₀ (pow_ne_zero 2 h2G) key

/-- `w = G / s` has logarithmic derivative `r_+ + r_-` (with `s' = 0`). -/
theorem w_log_deriv (G s : L) (hG : G ≠ 0) (hs : s ≠ 0) (hs' : D s = 0) :
    D (G / s) = (G / s) * (((D G + s) / (2 * G)) + ((D G + (-s)) / (2 * G))) := by
  rw [Derivation.leibniz_div_const D G s hs', smul_eq_mul]
  field_simp
  ring

/-- `w (r_+ - r_-) = 1`. -/
theorem w_wronskian (G s : L) (hG : G ≠ 0) (hs : s ≠ 0) :
    (G / s) * (((D G + s) / (2 * G)) - ((D G + (-s)) / (2 * G))) = 1 := by
  field_simp
  ring

variable {D E}

/-- Differentiating the Riccati equation in the second variable (derivations commute). -/
theorem rho_eq (hcomm : ∀ f : L, D (E f) = E (D f)) (V r : L) (hr : D r + r ^ 2 = V) :
    D (E r) + 2 * r * E r = E V := by
  have h := congrArg E hr
  simp only [map_add, pow_two, Derivation.leibniz, smul_eq_mul] at h
  rw [hcomm r]
  linear_combination h

/-- `(w rho)' = w/a - rho` for the plus branch. -/
theorem w_rho_plus (w r q ρ a : L) (hw : D w = w * (r + q)) (hwr : w * (r - q) = 1)
    (hρ : D ρ + 2 * r * ρ = 1 / a) : D (w * ρ) = w / a - ρ := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hw]
  have : D ρ = 1 / a - 2 * r * ρ := by linear_combination hρ
  rw [this]
  linear_combination (-ρ) * hwr

/-- `(w rho)' = w/a + rho` for the minus branch. -/
theorem w_rho_minus (w r q ρ a : L) (hw : D w = w * (r + q)) (hwr : w * (r - q) = 1)
    (hρ : D ρ + 2 * q * ρ = 1 / a) : D (w * ρ) = w / a + ρ := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hw]
  have : D ρ = 1 / a - 2 * q * ρ := by linear_combination hρ
  rw [this]
  linear_combination ρ * hwr

/-- If `J' = G/a`, then `h_+ = J/s - w rho_+` has derivative `rho_+`. -/
theorem h_plus_deriv (G s a J w ρ : L) (hs : s ≠ 0) (hs' : D s = 0) (hJ : D J = G / a)
    (hw : w = G / s) (hwρ : D (w * ρ) = w / a - ρ) : D (J / s - w * ρ) = ρ := by
  rw [map_sub, Derivation.leibniz_div_const D J s hs', smul_eq_mul, hJ, hwρ, hw]
  field_simp
  ring

/-- If `J' = G/a`, then `h_- = -J/s + w rho_-` has derivative `rho_-`. -/
theorem h_minus_deriv (G s a J w ρ : L) (hs : s ≠ 0) (hs' : D s = 0) (hJ : D J = G / a)
    (hw : w = G / s) (hwρ : D (w * ρ) = w / a + ρ) : D (-(J / s) + w * ρ) = ρ := by
  rw [map_add, map_neg, Derivation.leibniz_div_const D J s hs', smul_eq_mul, hJ, hwρ, hw]
  field_simp
  ring

/-- The columns `(1, r_±)` diagonalise the `x`-connection of `y'' = V y`. -/
theorem connection_diagonalised (V rp rm : L) (hp : D rp + rp ^ 2 = V) (hm : D rm + rm ^ 2 = V) :
    (!![(0 : L), 1; V, 0] * !![(1 : L), 1; rp, rm]) - (!![(1 : L), 1; rp, rm]).map D
      = !![(1 : L), 1; rp, rm] * Matrix.diagonal ![rp, rm] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, pow_two] <;>
    first | linear_combination (-1 : L) * hp | linear_combination (-1 : L) * hm | skip

end GreenDifferential

#print axioms GreenDifferential.disc_deriv
#print axioms GreenDifferential.first_integral_identity
#print axioms GreenDifferential.riccati
#print axioms GreenDifferential.w_log_deriv
#print axioms GreenDifferential.w_wronskian
#print axioms GreenDifferential.rho_eq
#print axioms GreenDifferential.w_rho_plus
#print axioms GreenDifferential.w_rho_minus
#print axioms GreenDifferential.h_plus_deriv
#print axioms GreenDifferential.h_minus_deriv
#print axioms GreenDifferential.connection_diagonalised
