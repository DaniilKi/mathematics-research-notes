import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Grid note, Theorem 1: two concrete instances (2 x 2 and 3 x 3 grids)

Statement of the paper (Theorem 1, Section 1): on a grid `X_1 x X_2` with `n_1 = n_2 = s`, measure the value and the
mixed derivative `d_x d_y` of a real polynomial `F` of total degree at most `d` at every node.  Below `T = 2s` every
element of the kernel is additive (`f(x) + g(y)`); at `T = 2s` the space of interactions (kernel modulo additive
polynomials) has dimension `binom(m,2)(s-1)` with `m = 2` axes of size `s`, i.e. `s - 1`:
`1` for `s = 2` (`T = 4`) and `2` for `s = 3` (`T = 6`).

Model.  A polynomial of total degree at most `d` is given by its coefficient array `c i j` (`i + j <= d`),
`val d c x y = sum c_ij x^i y^j` and `mix d c x y = sum c_ij i j x^(i-1) y^(j-1)` (the mixed derivative, monomial by
monomial).  The grid is `{0,..,n-1}^2` (the paper's statement is node-independent, Theorem 2).  A polynomial is
additive iff all its coefficients `c i j` with `i, j >= 1` vanish; for the witnesses we show that
`F(x,y) - F(x,0) - F(0,y) + F(0,0) != 0` at a point, which no `f(x) + g(y)` satisfies.
For each grid we prove
* (below `T`) the mixed coefficients of every kernel element of degree `<= T - 1` vanish, i.e. the kernel is additive;
* (at `T`) the mixed coefficients of every kernel element of degree `<= T` are determined by `s - 1` of them (so the
  interaction space has dimension at most `s - 1`), and `s - 1` kernel elements with independent such coordinates exist
  (so exactly `s - 1`), each non-additive.
Hence these are Lean-checked instances of Theorem 1; the general rank formula (Theorem 2) and general `s` are not
modelled.  The coefficient data were produced by exact linear algebra (`checks/gen_gridsmall_lean.py`), Lean checks them.
-/

open Finset

namespace GridSmall

noncomputable def val (d : ℕ) (c : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑ i ∈ range (d + 1), ∑ j ∈ range (d + 1 - i), c i j * x ^ i * y ^ j

noncomputable def mix (d : ℕ) (c : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑ i ∈ range (d + 1), ∑ j ∈ range (d + 1 - i), c i j * ((i : ℝ) * j * x ^ (i - 1) * y ^ (j - 1))

/-- measurement kernel on the grid `{0,..,n-1}^2`: value and mixed derivative vanish at every node -/
def Ker (n d : ℕ) (c : ℕ → ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, a < n → b < n → val d c a b = 0 ∧ mix d c a b = 0

/-! ### 2 x 2 grid, `T = 4` -/

theorem g22_below (c : ℕ → ℕ → ℝ) (h : Ker 2 3 c) : c 1 1 = 0 ∧ c 1 2 = 0 ∧ c 2 1 = 0 := by
  have h00 := h 0 0 (by norm_num) (by norm_num)
  have h01 := h 0 1 (by norm_num) (by norm_num)
  have h10 := h 1 0 (by norm_num) (by norm_num)
  have h11 := h 1 1 (by norm_num) (by norm_num)
  norm_num [val, mix, Finset.sum_range_succ] at h00 h01 h10 h11
  obtain ⟨a00, b00⟩ := h00; obtain ⟨a01, b01⟩ := h01
  obtain ⟨a10, b10⟩ := h10; obtain ⟨a11, b11⟩ := h11
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem g22_dim_le (c : ℕ → ℕ → ℝ) (h : Ker 2 4 c) :
    c 1 1 = 0 ∧ c 1 3 = (-2/3) * c 1 2 ∧ c 2 1 = (-1) * c 1 2 ∧ c 2 2 = 0 ∧ c 3 1 = (2/3) * c 1 2 := by
  have h00 := h 0 0 (by norm_num) (by norm_num)
  have h01 := h 0 1 (by norm_num) (by norm_num)
  have h10 := h 1 0 (by norm_num) (by norm_num)
  have h11 := h 1 1 (by norm_num) (by norm_num)
  norm_num [val, mix, Finset.sum_range_succ] at h00 h01 h10 h11
  obtain ⟨a00, b00⟩ := h00; obtain ⟨a01, b01⟩ := h01
  obtain ⟨a10, b10⟩ := h10; obtain ⟨a11, b11⟩ := h11
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

noncomputable def wit22 (i j : ℕ) : ℝ :=
  if i = 1 ∧ j = 2 then (1) else
  if i = 1 ∧ j = 3 then (-2/3) else
  if i = 2 ∧ j = 1 then (-1) else
  if i = 3 ∧ j = 1 then (2/3) else
  0

theorem wit22_ker : Ker 2 4 wit22 := by
  intro a b ha hb
  interval_cases a <;> interval_cases b <;> norm_num [val, mix, wit22, Finset.sum_range_succ]

theorem wit22_nonadditive :
    val 4 wit22 2 1 - val 4 wit22 2 0 - val 4 wit22 0 1 + val 4 wit22 0 0 = 2 := by
  norm_num [val, wit22, Finset.sum_range_succ]

theorem wit22_coord : wit22 1 2 = 1 := by norm_num [wit22]

/-! ### 3 x 3 grid, `T = 6` -/

theorem g33_below (c : ℕ → ℕ → ℝ) (h : Ker 3 5 c) :
    c 1 1 = 0 ∧ c 1 2 = 0 ∧ c 1 3 = 0 ∧ c 1 4 = 0 ∧ c 2 1 = 0 ∧ c 2 2 = 0 ∧ c 2 3 = 0 ∧ c 3 1 = 0 ∧
      c 3 2 = 0 ∧ c 4 1 = 0 := by
  have h00 := h 0 0 (by norm_num) (by norm_num)
  have h01 := h 0 1 (by norm_num) (by norm_num)
  have h02 := h 0 2 (by norm_num) (by norm_num)
  have h10 := h 1 0 (by norm_num) (by norm_num)
  have h11 := h 1 1 (by norm_num) (by norm_num)
  have h12 := h 1 2 (by norm_num) (by norm_num)
  have h20 := h 2 0 (by norm_num) (by norm_num)
  have h21 := h 2 1 (by norm_num) (by norm_num)
  have h22 := h 2 2 (by norm_num) (by norm_num)
  norm_num [val, mix, Finset.sum_range_succ] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  obtain ⟨a00, b00⟩ := h00; obtain ⟨a01, b01⟩ := h01; obtain ⟨a02, b02⟩ := h02
  obtain ⟨a10, b10⟩ := h10; obtain ⟨a11, b11⟩ := h11; obtain ⟨a12, b12⟩ := h12
  obtain ⟨a20, b20⟩ := h20; obtain ⟨a21, b21⟩ := h21; obtain ⟨a22, b22⟩ := h22
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem g33_dim_le (c : ℕ → ℕ → ℝ) (h : Ker 3 6 c) :
    c 1 1 = 0 ∧ c 1 4 = (-7/8) * c 1 2 + (-9/8) * c 1 3 ∧ c 1 5 = (3/10) * c 1 2 + (3/10) * c 1 3 ∧
      c 2 1 = (-1) * c 1 2 ∧ c 2 2 = 0 ∧ c 2 3 = (5/4) * c 1 2 + (3/4) * c 1 3 ∧
      c 2 4 = (-5/16) * c 1 2 + (-3/16) * c 1 3 ∧ c 3 1 = (-1) * c 1 3 ∧
      c 3 2 = (-5/4) * c 1 2 + (-3/4) * c 1 3 ∧ c 3 3 = 0 ∧ c 4 1 = (7/8) * c 1 2 + (9/8) * c 1 3 ∧
      c 4 2 = (5/16) * c 1 2 + (3/16) * c 1 3 ∧ c 5 1 = (-3/10) * c 1 2 + (-3/10) * c 1 3 := by
  have h00 := h 0 0 (by norm_num) (by norm_num)
  have h01 := h 0 1 (by norm_num) (by norm_num)
  have h02 := h 0 2 (by norm_num) (by norm_num)
  have h10 := h 1 0 (by norm_num) (by norm_num)
  have h11 := h 1 1 (by norm_num) (by norm_num)
  have h12 := h 1 2 (by norm_num) (by norm_num)
  have h20 := h 2 0 (by norm_num) (by norm_num)
  have h21 := h 2 1 (by norm_num) (by norm_num)
  have h22 := h 2 2 (by norm_num) (by norm_num)
  norm_num [val, mix, Finset.sum_range_succ] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  obtain ⟨a00, b00⟩ := h00; obtain ⟨a01, b01⟩ := h01; obtain ⟨a02, b02⟩ := h02
  obtain ⟨a10, b10⟩ := h10; obtain ⟨a11, b11⟩ := h11; obtain ⟨a12, b12⟩ := h12
  obtain ⟨a20, b20⟩ := h20; obtain ⟨a21, b21⟩ := h21; obtain ⟨a22, b22⟩ := h22
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

noncomputable def wit33a (i j : ℕ) : ℝ :=
  if i = 1 ∧ j = 2 then (1) else
  if i = 1 ∧ j = 4 then (-7/8) else
  if i = 1 ∧ j = 5 then (3/10) else
  if i = 2 ∧ j = 1 then (-1) else
  if i = 2 ∧ j = 3 then (5/4) else
  if i = 2 ∧ j = 4 then (-5/16) else
  if i = 3 ∧ j = 2 then (-5/4) else
  if i = 4 ∧ j = 1 then (7/8) else
  if i = 4 ∧ j = 2 then (5/16) else
  if i = 5 ∧ j = 1 then (-3/10) else
  0

noncomputable def wit33b (i j : ℕ) : ℝ :=
  if i = 1 ∧ j = 3 then (1) else
  if i = 1 ∧ j = 4 then (-9/8) else
  if i = 1 ∧ j = 5 then (3/10) else
  if i = 2 ∧ j = 3 then (3/4) else
  if i = 2 ∧ j = 4 then (-3/16) else
  if i = 3 ∧ j = 1 then (-1) else
  if i = 3 ∧ j = 2 then (-3/4) else
  if i = 4 ∧ j = 1 then (9/8) else
  if i = 4 ∧ j = 2 then (3/16) else
  if i = 5 ∧ j = 1 then (-3/10) else
  0

set_option maxHeartbeats 2000000 in
theorem wit33a_ker : Ker 3 6 wit33a := by
  intro a b ha hb
  interval_cases a <;> interval_cases b <;> norm_num [val, mix, wit33a, Finset.sum_range_succ]

set_option maxHeartbeats 2000000 in
theorem wit33b_ker : Ker 3 6 wit33b := by
  intro a b ha hb
  interval_cases a <;> interval_cases b <;> norm_num [val, mix, wit33b, Finset.sum_range_succ]

theorem wit33a_nonadditive :
    val 6 wit33a 3 1 - val 6 wit33a 3 0 - val 6 wit33a 0 1 + val 6 wit33a 0 0 = -39 / 4 := by
  norm_num [val, wit33a, Finset.sum_range_succ]

theorem wit33b_nonadditive :
    val 6 wit33b 3 1 - val 6 wit33b 3 0 - val 6 wit33b 0 1 + val 6 wit33b 0 0 = -33 / 4 := by
  norm_num [val, wit33b, Finset.sum_range_succ]

/-- the two witnesses have independent mixed coordinates `(c 1 2, c 1 3) = (1,0), (0,1)`: with the upper bound
`g33_dim_le` the interaction space at `T = 6` has dimension exactly 2. -/
theorem wit33_independent : (wit33a 1 2 = 1 ∧ wit33a 1 3 = 0) ∧ (wit33b 1 2 = 0 ∧ wit33b 1 3 = 1) := by
  norm_num [wit33a, wit33b]

#print axioms g22_below
#print axioms g22_dim_le
#print axioms wit22_ker
#print axioms wit22_nonadditive
#print axioms g33_below
#print axioms g33_dim_le
#print axioms wit33a_ker
#print axioms wit33b_ker
#print axioms wit33a_nonadditive
#print axioms wit33b_nonadditive
#print axioms wit33_independent

end GridSmall
