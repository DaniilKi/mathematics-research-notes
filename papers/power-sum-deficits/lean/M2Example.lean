import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Multiset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs

/-!
# The m = 2, n = 5 example of the paper (M2Example.lean)

Paper: "Deficits of consecutive power-sum fibres" (D. Kiselev, 6 Dec 2026), the example after Theorem 7:
`n = 5`, `m = 2`, `F = (x^2-1)^3`, target `(p_2,..,p_6) = (1/5, 0, -1/75, 0, 2/375)`,
with two points of depth 2 (one for the root `x = 1` of `F`, one for `x = -1`, where `x = p_1`), so that
`D = 3 + 3 = 6 = N` and `b_0 = 0`.

What is modelled.  Let `a = 1` or `a = -1`.  For any elements `r1 r2 r3` of a field `K` of characteristic zero
with elementary symmetric functions `e1 = a`, `e2 = 2/5`, `e3 = a/15` (Vieta data of the cubic
`t^3 - a t^2 + (2/5) t - a/15`, which splits over an algebraically closed field), the multiset `{0,0,r1,r2,r3}`
has `p_1 = a` and `p_2, .., p_6` equal to the target.  It has exactly two zeros (`r1 r2 r3 = a/15 <> 0`), i.e. depth 2,
and the two points (`a = 1` and `a = -1`) are different because their entries have different sums
(`m2_example_depth`, `m2_example_distinct`).
NOT modelled: that the cubic splits (algebraic closedness), that these are *all* the points of the fibre
and that each has local length 3 (Theorem 1(b) and Theorem 7); `D = 6` is therefore the paper's statement, not
a Lean statement.  The Lean content is the explicit arithmetic of the example.
-/

namespace PSD

variable {K : Type*} [Field K] [CharZero K]

/-- Power sums `p_1..p_6` of `{0,0,r1,r2,r3}` when `e1 = a`, `e2 = 2/5`, `e3 = a/15`, `a^2 = 1`. -/
theorem m2_example_powersums (a r1 r2 r3 : K) (ha : a ^ 2 = 1)
    (h1 : r1 + r2 + r3 = a) (h2 : r1 * r2 + r1 * r3 + r2 * r3 = 2 / 5)
    (h3 : r1 * r2 * r3 = a / 15) :
    (r1 ^ 1 + r2 ^ 1 + r3 ^ 1 = a) ∧ (r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = 1 / 5) ∧
    (r1 ^ 3 + r2 ^ 3 + r3 ^ 3 = 0) ∧ (r1 ^ 4 + r2 ^ 4 + r3 ^ 4 = -1 / 75) ∧
    (r1 ^ 5 + r2 ^ 5 + r3 ^ 5 = 0) ∧ (r1 ^ 6 + r2 ^ 6 + r3 ^ 6 = 2 / 375) := by
  have c1 : r1 ^ 3 = a * r1 ^ 2 - 2 / 5 * r1 + a / 15 := by
    linear_combination r1 ^ 2 * h1 - r1 * h2 + h3
  have c2 : r2 ^ 3 = a * r2 ^ 2 - 2 / 5 * r2 + a / 15 := by
    linear_combination r2 ^ 2 * h1 - r2 * h2 + h3
  have c3 : r3 ^ 3 = a * r3 ^ 2 - 2 / 5 * r3 + a / 15 := by
    linear_combination r3 ^ 2 * h1 - r3 * h2 + h3
  have q1 : r1 ^ 1 + r2 ^ 1 + r3 ^ 1 = a := by simpa using h1
  have q2 : r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = 1 / 5 := by
    linear_combination (r1 + r2 + r3 + a) * h1 - 2 * h2 + ha
  have q3 : r1 ^ 3 + r2 ^ 3 + r3 ^ 3 = 0 := by
    linear_combination ((r1 + r2 + r3) ^ 2 + (r1 + r2 + r3) * a + a ^ 2 - 6 / 5) * h1
      - 3 * (r1 + r2 + r3) * h2 + 3 * h3 + a * ha
  have q4 : r1 ^ 4 + r2 ^ 4 + r3 ^ 4 = -1 / 75 := by
    linear_combination r1 * c1 + r2 * c2 + r3 * c3 + a * q3 - 2 / 5 * q2 + a / 15 * q1
      + (1 / 15) * ha
  have q5 : r1 ^ 5 + r2 ^ 5 + r3 ^ 5 = 0 := by
    linear_combination r1 ^ 2 * c1 + r2 ^ 2 * c2 + r3 ^ 2 * c3 + a * q4 - 2 / 5 * q3 + a / 15 * q2
  have q6 : r1 ^ 6 + r2 ^ 6 + r3 ^ 6 = 2 / 375 := by
    linear_combination r1 ^ 3 * c1 + r2 ^ 3 * c2 + r3 ^ 3 * c3 + a * q5 - 2 / 5 * q4 + a / 15 * q3
  exact ⟨q1, q2, q3, q4, q5, q6⟩

/-- The three entries are non-zero, so `{0,0,r1,r2,r3}` has exactly two zeros (depth 2). -/
theorem m2_example_depth (a r1 r2 r3 : K) (ha : a ^ 2 = 1) (h3 : r1 * r2 * r3 = a / 15) :
    r1 ≠ 0 ∧ r2 ≠ 0 ∧ r3 ≠ 0 := by
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at ha; norm_num at ha
  have hp : r1 * r2 * r3 ≠ 0 := by
    rw [h3]; exact div_ne_zero ha0 (by norm_num)
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hp), right_ne_zero_of_mul (left_ne_zero_of_mul hp),
    right_ne_zero_of_mul hp⟩

/-- The two points (`a = 1` and `a = -1`) have different sums of entries, hence are different multisets. -/
theorem m2_example_distinct (s t : Multiset K) (hs : s.sum = 1) (ht : t.sum = -1) : s ≠ t := by
  intro h
  rw [h] at hs
  rw [hs] at ht
  have : (2 : K) = 0 := by linear_combination ht
  exact absurd this (by norm_num)

end PSD

#print axioms PSD.m2_example_powersums
#print axioms PSD.m2_example_depth
#print axioms PSD.m2_example_distinct
