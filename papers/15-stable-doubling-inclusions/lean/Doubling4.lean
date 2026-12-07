import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Algebra.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
Paper 15 (stable doubling inclusions), supplementary Lean file 4.

(1) Step 3: the Jacobian determinant of `(A, B, s)` with respect to the ordered-root coordinates
`(u, v, w)` is a nonzero constant (`-1/36`) times the Vandermonde product of the four roots.
Trust boundary: the partial derivatives are written out by hand (checked against SymPy in
`checks/jac_vand.py`); `Matrix.det_fin_three` expands the determinant.

(2) Step 4, "Weyl converse": the operator words `H, K, Z, A, B` of the paper are defined in an
arbitrary associative algebra over a field `k` from four elements `r, ∂, y, y⁻¹` and the element
`lam` (standing for `λ(r)`).  A homomorphism that scales `r ↦ a r`, `∂ ↦ b⁻¹ ∂`, `y ↦ b y`,
`y⁻¹ ↦ b⁻¹ y⁻¹` and sends `λ₁` to `λ₂` evaluates these words at the scaled arguments; the
theorems below compute that evaluation.  Modelled: the formal algebra of the words.  Not modelled:
that the Weyl division ring of the paper is such an algebra with these elements (this is the
definition of the cotangent chart in the companion file), the central-operator argument that
follows the transport.
-/

namespace Doubling

/-! ### (1) Jacobian of `(A,B,s)` is a constant times the Vandermonde -/

section jac
variable {K : Type*} [Field K] [CharZero K]

def vand4 (a b c d : K) : K := (a - b) * (a - c) * (a - d) * (b - c) * (b - d) * (c - d)

/-- Rows: gradients of `A = (u²+v²+w²)/3`, `B = -uvw`,
`s = (4/9)(u⁴+v⁴+w⁴-u²v²-u²w²-v²w²)` with respect to `(u,v,w)`. -/
def jacABs (u v w : K) : Matrix (Fin 3) (Fin 3) K :=
  !![2 * u / 3, 2 * v / 3, 2 * w / 3;
     -(v * w), -(u * w), -(u * v);
     4 / 9 * (4 * u ^ 3 - 2 * u * v ^ 2 - 2 * u * w ^ 2),
     4 / 9 * (4 * v ^ 3 - 2 * u ^ 2 * v - 2 * v * w ^ 2),
     4 / 9 * (4 * w ^ 3 - 2 * u ^ 2 * w - 2 * v ^ 2 * w)]

theorem jac_vandermonde (u v w : K) :
    (jacABs u v w).det
      = -(1 / 36) * vand4 (u + v + w) (u - v - w) (-u + v - w) (-u - v + w) := by
  simp [Matrix.det_fin_three, jacABs, vand4]
  ring

end jac

/-! ### (2) The operator words and the cotangent scaling -/

section words
variable (k : Type*) {R : Type*} [Field k] [Ring R] [Algebra k R]

/-- `H = r³ (∂ - 1/(2y))`, with `yi = y⁻¹`. -/
def Hw (r dd yi : R) : R := r ^ 3 * (dd - (2 : k)⁻¹ • yi)
/-- `K = H + r³/(2y)`. -/
def Kw (r dd yi : R) : R := Hw k r dd yi + (2 : k)⁻¹ • (r ^ 3 * yi)
/-- `Z = y⁻¹ (H² - λ)`. -/
def Zw (r dd yi lam : R) : R := yi * (Hw k r dd yi * Hw k r dd yi - lam)
/-- `A = Z² + 24 K`. -/
def Aw (r dd yi lam : R) : R := Zw k r dd yi lam * Zw k r dd yi lam + (24 : k) • Kw k r dd yi
/-- `B = Z³ + 24 (Z K + H Z / 2) + 216 y`. -/
def Bw (r dd y yi lam : R) : R :=
  Zw k r dd yi lam * Zw k r dd yi lam * Zw k r dd yi lam
    + (24 : k) • (Zw k r dd yi lam * Kw k r dd yi + (2 : k)⁻¹ • (Hw k r dd yi * Zw k r dd yi lam))
    + (216 : k) • y

variable {k}

theorem Hw_scale (a b : k) (r dd yi : R) :
    Hw k (a • r) (b⁻¹ • dd) (b⁻¹ • yi) = (a ^ 3 * b⁻¹) • Hw k r dd yi := by
  simp only [Hw, smul_pow, smul_mul_assoc, mul_sub, mul_smul_comm, smul_smul, smul_sub]
  module

theorem Kw_scale (a b : k) (r dd yi : R) :
    Kw k (a • r) (b⁻¹ • dd) (b⁻¹ • yi) = (a ^ 3 * b⁻¹) • Kw k r dd yi := by
  simp only [Kw, Hw_scale, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
  module

/-- **Weyl converse, operator identity** (paper 15, Theorem, step 4): for `a` with `a^12 = 1`
(so `a` is a unit) and `b = a⁻³ = a⁹`, scaling `r ↦ a r`, `∂ ↦ b⁻¹ ∂ = a³ ∂`, `y ↦ b y = a⁹ y`,
`y⁻¹ ↦ b⁻¹ y⁻¹ = a³ y⁻¹` carries `H, K, Z, A, B` to `d H, d K, b⁻¹ Z, d A, b B` with `d = a⁶`
(that is `a⁶ H`, `a⁶ K`, `a³ Z`, `a⁶ A`, `a⁹ B`), for every `λ`. -/
theorem weyl_converse (a : k) (h12 : a ^ 12 = 1) (r dd y yi lam : R) :
    Hw k (a • r) ((a ^ 3) • dd) ((a ^ 3) • yi) = (a ^ 6) • Hw k r dd yi ∧
    Kw k (a • r) ((a ^ 3) • dd) ((a ^ 3) • yi) = (a ^ 6) • Kw k r dd yi ∧
    Zw k (a • r) ((a ^ 3) • dd) ((a ^ 3) • yi) lam = (a ^ 3) • Zw k r dd yi lam ∧
    Aw k (a • r) ((a ^ 3) • dd) ((a ^ 3) • yi) lam = (a ^ 6) • Aw k r dd yi lam ∧
    Bw k (a • r) ((a ^ 3) • dd) ((a ^ 9) • y) ((a ^ 3) • yi) lam = (a ^ 9) • Bw k r dd y yi lam := by
  have hH : Hw k (a • r) ((a ^ 3) • dd) ((a ^ 3) • yi) = (a ^ 6) • Hw k r dd yi := by
    simp only [Hw, smul_pow, smul_mul_assoc, mul_sub, mul_smul_comm, smul_smul, smul_sub]
    match_scalars <;> ring
  have hK : Kw k (a • r) ((a ^ 3) • dd) ((a ^ 3) • yi) = (a ^ 6) • Kw k r dd yi := by
    simp only [Kw, hH, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    match_scalars <;> ring
  have hZ : Zw k (a • r) ((a ^ 3) • dd) ((a ^ 3) • yi) lam = (a ^ 3) • Zw k r dd yi lam := by
    simp only [Zw, hH, mul_sub, smul_mul_assoc, smul_smul, mul_smul_comm, smul_sub]
    match_scalars <;> first | ring1 | linear_combination (a ^ 3) * h12
  refine ⟨hH, hK, hZ, ?_, ?_⟩
  · simp only [Aw, hZ, hK, smul_mul_smul_comm, smul_smul, smul_add]
    match_scalars <;> ring
  · simp only [Bw, hZ, hK, hH, smul_mul_smul_comm, smul_smul, smul_add, mul_smul_comm,
      smul_mul_assoc]
    match_scalars <;> ring

variable (k) in
/-- The normalised outputs `S = r⁻²(A - 24)` and `T = r⁻¹ B / 5184` of the paper (`r⁻¹ = ri`). -/
def Sw (ri A : R) : R := (ri * ri) * (A - (24 : k) • 1)
variable (k) in
def Tw (ri B : R) : R := (5184 : k)⁻¹ • (ri * B)

/-- Paper 15, step 4: under the cotangent scaling (with `a^12 = 1`), `S₁ ↦ e S₂ + f` with
`e = d/a² = a⁶ a⁻²` and `f = 24 (d-1)/(a² r²)`, `d = a⁶`. -/
theorem S_transport (a : k) (h12 : a ^ 12 = 1) (r dd yi lam ri : R) :
    Sw k ((a⁻¹) • ri) (Aw k (a • r) ((a ^ 3) • dd) ((a ^ 3) • yi) lam)
      = (a ^ 6 * (a⁻¹) ^ 2) • Sw k ri (Aw k r dd yi lam)
        + (24 * (a ^ 6 - 1) * (a⁻¹) ^ 2) • (ri * ri) := by
  rw [(weyl_converse a h12 r dd 0 yi lam).2.2.2.1]
  simp only [Sw, smul_mul_smul_comm, smul_mul_assoc, smul_smul, mul_sub, mul_smul_comm,
    smul_sub, mul_one, smul_add]
  match_scalars <;> ring

/-- ... and `T₁ ↦ T₂ / e`: `T₁ = a⁹ a⁻¹ T₂`, and `a⁹ a⁻¹ = (a⁶ a⁻²)⁻¹` when `a^12 = 1`. -/
theorem T_transport (a : k) (h12 : a ^ 12 = 1) (r dd y yi lam ri : R) :
    Tw k ((a⁻¹) • ri) (Bw k (a • r) ((a ^ 3) • dd) ((a ^ 9) • y) ((a ^ 3) • yi) lam)
      = (a ^ 9 * a⁻¹) • Tw k ri (Bw k r dd y yi lam) ∧
    a ^ 9 * a⁻¹ = (a ^ 6 * (a⁻¹) ^ 2)⁻¹ := by
  have ha : a ≠ 0 := by
    intro h0; rw [h0] at h12; norm_num at h12
  constructor
  · rw [(weyl_converse a h12 r dd y yi lam).2.2.2.2]
    simp only [Tw, smul_mul_smul_comm, smul_mul_assoc, smul_smul, mul_smul_comm]
    match_scalars <;> ring
  · apply eq_inv_of_mul_eq_one_left
    have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
    calc a ^ 9 * a⁻¹ * (a ^ 6 * (a⁻¹) ^ 2) = a ^ 12 * (a * a⁻¹) ^ 3 := by ring
      _ = 1 := by rw [hai, h12]; norm_num

end words

/-- **Failure at a primitive ninth root of unity** (paper 15, Theorem and "Why the criterion is
`t³ = u³`"): the transport of `Z` by the same scaling is false when `a⁹ = 1`, `a³ ≠ 1`
(there `d² = a¹² = a³ ≠ 1`).  Witness: all operator letters equal to `1 ∈ ℂ`, `λ = 0`. -/
theorem weyl_converse_fails (a : ℂ) (h9 : a ^ 9 = 1) (h3 : a ^ 3 ≠ 1) :
    Zw ℂ (a • (1 : ℂ)) ((a ^ 3) • (1 : ℂ)) ((a ^ 3) • (1 : ℂ)) 0
      ≠ (a ^ 3) • Zw ℂ (1 : ℂ) 1 1 0 := by
  intro h
  simp only [Zw, Hw, smul_eq_mul] at h
  have ha : a ≠ 0 := by
    intro h0; rw [h0] at h9; norm_num at h9
  have key : a ^ 3 * (a ^ 12 - 1) = 0 := by linear_combination 4 * h
  have h12 : a ^ 12 = 1 := by
    rcases mul_eq_zero.mp key with h0 | h0
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h0) ha
    · linear_combination h0
  exact h3 (by linear_combination h12 - a ^ 3 * h9)

/-- There is such an `a` over `ℂ` (a primitive ninth root of unity). -/
theorem primitive_ninth_exists : ∃ a : ℂ, a ^ 9 = 1 ∧ a ^ 3 ≠ 1 := by
  have hp : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (9 : ℕ))) 9 :=
    Complex.isPrimitiveRoot_exp 9 (by norm_num)
  refine ⟨Complex.exp (2 * Real.pi * Complex.I / (9 : ℕ)), hp.pow_eq_one, ?_⟩
  intro h3
  exact absurd (hp.pow_eq_one_iff_dvd 3 |>.mp h3) (by norm_num)

end Doubling

open Doubling in
#print axioms jac_vandermonde
open Doubling in
#print axioms weyl_converse
open Doubling in
#print axioms S_transport
open Doubling in
#print axioms T_transport
open Doubling in
#print axioms weyl_converse_fails
open Doubling in
#print axioms primitive_ninth_exists
