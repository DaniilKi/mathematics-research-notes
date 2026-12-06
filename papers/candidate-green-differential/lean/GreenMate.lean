import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Basic

/-!
# Green differential note: explicit mate for `P_a = a D^2 + (a'/2) D` when `dx/y` is exact

Paper statements (section "Explicit classification and an all-place false positive"):
if `a = 4F/(F')^2` for a nonconstant `F`, then with `y^2 = a`, `t = y F'/2`, `l = yD` one has
`t' = 1/y`, `[l, t] = 1`, `l^2 = P_a`, and the descended mate is `Q = -(t l / 2) P_a^{-1}`,
because `[-(t l)/2, P_a] = P_a`.

What is modelled.  `L` is a field of characteristic zero with a derivation `D` (think
`L = K(x)(y)` with `y^2 = a`); operators are functions `L -> L`, composition is nesting.  Since the
ring of differential operators with coefficients in `K(x)` acts faithfully on `L`, an identity of
these operators on all `f : L` is an identity in the operator ring.  `P_a` is written `l (l f)`;
`ell_sq` proves it equals `a f'' + y y' f'` and `y y' = a'/2` is the Leibniz rule.

What is not modelled.  The Ore field of fractions: the statement that `Q = T P^{-1}` is a division
mate is proved here only abstractly (`mate_of_comm`, in any ring in which `P` is a unit).
The converse direction of the classification (a mate forces `dx/y` to be exact) uses the main
criterion and is a hand proof.
-/

namespace GreenMate

variable {L : Type*} [Field L] [CharZero L] (D : Derivation ℤ L L)

theorem D_two : D (2 : L) = 0 := by simpa using D.map_natCast 2

/-- `l = y D`. -/
def ell (y f : L) : L := y * D f

/-- `P_a` for `a = y^2`, written as `l^2`. -/
def Pa (y f : L) : L := ell D y (ell D y f)

/-- `T = -(t l)/2`. -/
def Top (y t f : L) : L := -(t * ell D y f) / 2

theorem ell_add (y f g : L) : ell D y (f + g) = ell D y f + ell D y g := by
  simp only [ell, map_add]; ring

theorem ell_neg (y f : L) : ell D y (-f) = -ell D y f := by
  simp only [ell, map_neg]; ring

theorem ell_half (y f : L) : ell D y (f / 2) = ell D y f / 2 := by
  simp only [ell]
  rw [Derivation.leibniz_div_const D f 2 (D_two D), smul_eq_mul]
  ring

/-- `P_a = a D^2 + (a'/2) D` with `a = y^2`, `a'/2 = y y'`. -/
theorem ell_sq (y f : L) :
    Pa D y f = (y * y) * D (D f) + (y * D y) * D f := by
  simp only [Pa, ell, Derivation.leibniz, smul_eq_mul]
  ring

/-- `[l, t] = 1` as soon as `y t' = 1`. -/
theorem ell_t (y t : L) (h : y * D t = 1) (f : L) :
    ell D y (t * f) - t * ell D y f = f := by
  simp only [ell, Derivation.leibniz, smul_eq_mul]
  linear_combination f * h

/-- `[T, P_a] = P_a` for `T = -(t l)/2`. -/
theorem T_comm_P (y t : L) (h : y * D t = 1) (f : L) :
    Top D y t (Pa D y f) - Pa D y (Top D y t f) = Pa D y f := by
  have e1 := ell_t D y t h (ell D y f)
  have e2 := ell_t D y t h (ell D y (ell D y f))
  unfold Top Pa
  -- l (-(t g1)/2) = -(l(t g1))/2, and l(l(-(t g1)/2)) = -(l(l(t g1)))/2
  have hneg : ∀ u : L, ell D y (-u / 2) = -(ell D y u) / 2 := by
    intro u
    rw [neg_div, ell_neg, ell_half, neg_div]
  rw [hneg, hneg]
  have step : ell D y (ell D y (t * ell D y f))
      = 2 * ell D y (ell D y f) + t * ell D y (ell D y (ell D y f)) := by
    have h1 : ell D y (t * ell D y f) = ell D y f + t * ell D y (ell D y f) := by
      linear_combination e1
    rw [h1, ell_add]
    linear_combination e2
  rw [step]
  ring

end GreenMate

/-- Generic algebra: if `[T, P] = P` and `Pi` is a two-sided inverse of `P`, then `Q = T Pi`
satisfies `[Q, P] = 1`. -/
theorem mate_of_comm {R : Type*} [Ring R] (T P Pi : R) (h1 : P * Pi = 1) (h2 : Pi * P = 1)
    (h : T * P - P * T = P) : (T * Pi) * P - P * (T * Pi) = 1 := by
  have a1 : T * Pi * P = T := by rw [mul_assoc, h2, mul_one]
  have a2 : T * P * Pi = T := by rw [mul_assoc, h1, mul_one]
  calc T * Pi * P - P * (T * Pi) = T * P * Pi - P * T * Pi := by rw [a1, a2, mul_assoc]
    _ = (T * P - P * T) * Pi := by rw [sub_mul]
    _ = 1 := by rw [h, h1]

namespace GreenMate

variable {L : Type*} [Field L] [CharZero L] (D : Derivation ℤ L L)

/-- From `a F'^2 = 4 F` with `F' != 0` and `y^2 = a`, the element `t = y F'/2` satisfies
`y t' = 1`. -/
theorem t_deriv (y F : L) (hF : D F ≠ 0) (h : y * y * (D F * D F) = 4 * F) :
    y * D (y * D F / 2) = 1 := by
  have h4 : D (4 : L) = 0 := by simpa using D.map_natCast 4
  have hd := congrArg D h
  simp only [Derivation.leibniz, h4, smul_eq_mul, map_mul] at hd
  have key : D F * (y * y * D (D F) + y * D y * D F - 2) = 0 := by
    linear_combination (1 / 2 : L) * hd
  have key2 := (mul_eq_zero.mp key).resolve_left hF
  rw [Derivation.leibniz_div_const D (y * D F) 2 (D_two D)]
  simp only [Derivation.leibniz, smul_eq_mul]
  linear_combination (1 / 2 : L) * key2

end GreenMate

#print axioms GreenMate.ell_sq
#print axioms GreenMate.ell_t
#print axioms GreenMate.T_comm_P
#print axioms mate_of_comm
#print axioms GreenMate.t_deriv
