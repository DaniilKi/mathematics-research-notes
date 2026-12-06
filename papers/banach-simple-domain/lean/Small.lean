import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.BigOperators.Fin

/-!
Remark 6.1 of the note: the subalgebra `<X,G>` (relation `[G,X] = X^2 - 4`) has Banach (indeed
finite-dimensional) images.  `X ↦ 2 + E12`, `G ↦ diag(2,-2)` satisfies the relation, `T = X^2-4`
maps to a non-zero matrix with square `0`; and the characters `X ↦ ±2`, `G ↦ c`.
Model: `2×2` matrices over `ℚ`.
-/

namespace BanachSimple

noncomputable def hM : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 1], ![0, 2]]
noncomputable def gM : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 0], ![0, -2]]

lemma rep2 : gM * hM - hM * gM = hM * hM - (4 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hM, gM, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma rep2_T_ne : hM * hM - (4 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [hM, Matrix.mul_apply, Fin.sum_univ_two] at this

lemma rep2_T_sq : (hM * hM - (4 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) * (hM * hM - (4 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hM, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma character (x c : ℚ) (hx : x = 2 ∨ x = -2) : c * x - x * c = x * x - 4 := by
  rcases hx with rfl | rfl <;> ring

end BanachSimple

#print axioms BanachSimple.rep2
#print axioms BanachSimple.rep2_T_ne
#print axioms BanachSimple.rep2_T_sq
#print axioms BanachSimple.character
