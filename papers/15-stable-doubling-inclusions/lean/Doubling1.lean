import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
Paper 15 (stable doubling inclusions): explicit identities of the K3 construction.

Trust boundary.  What is modelled: polynomial identities in the ordered-root coordinates
`u, v, w` (roots `u+v+w, u-v-w, -u+v-w, -u-v+w` of the quartic
`z^4 - 6 A z^2 + 8 B z - 3 A^2 + 3 s`, `s = T^2 L`), with `A, B, s` given as explicit polynomials
in `u, v, w`.  The discriminant is modelled as the square of the Vandermonde product of the
four roots (the usual definition).  What is not modelled: K3 geometry, regular forms,
automorphism groups, the transfer to characteristic `p`.
-/

namespace Doubling

section identities
variable {K : Type*} [Field K] [CharZero K]

/-- the four ordered roots -/
def r1 (u v w : K) : K := u + v + w
def r2 (u v w : K) : K := u - v - w
def r3 (u v w : K) : K := -u + v - w
def r4 (u v w : K) : K := -u - v + w

/-- `A = -e_2/6`, `B = -e_3/8`, `s = (e_4 + 3 A^2)/3`, written explicitly. -/
def Ac (u v w : K) : K := (u ^ 2 + v ^ 2 + w ^ 2) / 3
def Bc (u v w : K) : K := -(u * v * w)
def sc (u v w : K) : K :=
  4 / 9 * (u ^ 4 + v ^ 4 + w ^ 4 - u ^ 2 * v ^ 2 - u ^ 2 * w ^ 2 - v ^ 2 * w ^ 2)

/-- `G = B^2 - A^3 + (3/4) s A` (with `s = T^2`, paper 15 step 3). -/
def Gc (A B s : K) : K := B ^ 2 - A ^ 3 + 3 / 4 * s * A

/-- the Vandermonde product of four elements -/
def vand (a b c d : K) : K := (a - b) * (a - c) * (a - d) * (b - c) * (b - d) * (c - d)

/-- Paper 15, "Ordered roots": the four roots are the roots of
`z^4 - 6 A z^2 + 8 B z - 3 A^2 + 3 s`, i.e. `e_1 = 0` and the coefficients are as stated. -/
theorem quartic_from_roots (u v w z : K) :
    (z - r1 u v w) * (z - r2 u v w) * (z - r3 u v w) * (z - r4 u v w)
      = z ^ 4 - 6 * Ac u v w * z ^ 2 + 8 * Bc u v w * z - 3 * Ac u v w ^ 2 + 3 * sc u v w := by
  simp only [r1, r2, r3, r4, Ac, Bc, sc]
  ring

/-- Paper 15, "Ordered roots": `e_2^2 + 12 e_4 = 36 s` (here `s = T^2 L`), with the explicit
`e_2 = -2(u^2+v^2+w^2)`, `e_4 = u^4+v^4+w^4-2u^2v^2-2u^2w^2-2v^2w^2`. -/
theorem e2_e4 (u v w : K) :
    (-2 * (u ^ 2 + v ^ 2 + w ^ 2)) ^ 2
      + 12 * (u ^ 4 + v ^ 4 + w ^ 4 - 2 * u ^ 2 * v ^ 2 - 2 * u ^ 2 * w ^ 2 - 2 * v ^ 2 * w ^ 2)
      = 36 * sc u v w := by
  simp only [sc]; ring

/-- Paper 15: `e_2^2 + 12 e_4 = 16 (u^2 + ω v^2 + ω^2 w^2)(u^2 + ω^2 v^2 + ω w^2)` for `ω^2+ω+1=0`. -/
theorem e2_e4_factor (u v w ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (-2 * (u ^ 2 + v ^ 2 + w ^ 2)) ^ 2
      + 12 * (u ^ 4 + v ^ 4 + w ^ 4 - 2 * u ^ 2 * v ^ 2 - 2 * u ^ 2 * w ^ 2 - 2 * v ^ 2 * w ^ 2)
      = 16 * ((u ^ 2 + ω * v ^ 2 + ω ^ 2 * w ^ 2) * (u ^ 2 + ω ^ 2 * v ^ 2 + ω * w ^ 2)) := by
  linear_combination (-16 * (ω ^ 2 * v ^ 2 * w ^ 2 + ω * v ^ 4 - ω * v ^ 2 * w ^ 2 + ω * w ^ 4
    + u ^ 2 * v ^ 2 + u ^ 2 * w ^ 2 - v ^ 4 + v ^ 2 * w ^ 2 - w ^ 4)) * hω

/-- **Discriminant** (paper 15, step 3 and "Why the criterion is t^3 = u^3"): the discriminant
(Vandermonde square) of the four roots is `-110592 (G^2 - s^3/16)`; for `s = T^2` (`L = 1`)
this is `-110592 (G^2 - T^6/16)`. -/
theorem discriminant_factor (u v w : K) :
    vand (r1 u v w) (r2 u v w) (r3 u v w) (r4 u v w) ^ 2
      = -110592 * (Gc (Ac u v w) (Bc u v w) (sc u v w) ^ 2 - sc u v w ^ 3 / 16) := by
  simp only [vand, r1, r2, r3, r4, Gc, Ac, Bc, sc]
  ring

/-- Root scaling symmetry (paper 15 step 3): for `ζ^4 = 1`, `(z, A, B) ↦ (ζ z, ζ^2 A, ζ^3 B)`
preserves the quartic with `s` fixed. -/
theorem quartic_scaling (z A B s ζ : K) (hζ : ζ ^ 4 = 1) :
    (ζ * z) ^ 4 - 6 * (ζ ^ 2 * A) * (ζ * z) ^ 2 + 8 * (ζ ^ 3 * B) * (ζ * z)
        - 3 * (ζ ^ 2 * A) ^ 2 + 3 * s
      = z ^ 4 - 6 * A * z ^ 2 + 8 * B * z - 3 * A ^ 2 + 3 * s := by
  linear_combination (z ^ 4 - 6 * A * z ^ 2 + 8 * B * z - 3 * A ^ 2) * hζ

/-- The scaling `(A,B) ↦ (ζ^2 A, ζ^3 B)` has Jacobian determinant `ζ^5 = ζ`. -/
theorem scaling_jacobian (ζ : K) (hζ : ζ ^ 4 = 1) :
    (ζ ^ 2) * (ζ ^ 3) = ζ := by
  linear_combination ζ * hζ

/-- `(A, B) ↦ (-A, i B)` sends `G` to `-G` when `i^2 = -1` (paper 15 step 3). -/
theorem G_neg (A B s i : K) (hi : i ^ 2 = -1) :
    Gc (-A) (i * B) s = -Gc A B s := by
  simp only [Gc]
  linear_combination B ^ 2 * hi

/-- ... and its Jacobian determinant is `-i`. -/
theorem neg_i_jacobian (i : K) : (-1) * i = -i := by ring

/-- `(A,B) ↦ (-A, iB)` is the root scaling by `ζ = -i`: `ζ^2 = -1`, `ζ^3 = i`. -/
theorem neg_i_is_scaling (i : K) (hi : i ^ 2 = -1) :
    (-i) ^ 2 = -1 ∧ (-i) ^ 3 = i ∧ (-i) ^ 4 = 1 := by
  refine ⟨by linear_combination hi, ?_, ?_⟩
  · linear_combination (-i) * hi
  · linear_combination (i ^ 2 - 1) * hi

end identities

end Doubling

open Doubling in
#print axioms quartic_from_roots
open Doubling in
#print axioms e2_e4
open Doubling in
#print axioms e2_e4_factor
open Doubling in
#print axioms discriminant_factor
open Doubling in
#print axioms quartic_scaling
open Doubling in
#print axioms G_neg
open Doubling in
#print axioms neg_i_is_scaling
