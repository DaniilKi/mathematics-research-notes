/-
  Hardening file 4: Theorem F (stable existence): the explicit etale map S x A^1 -> A^3.

  PAPER STATEMENT (Section 9, Theorem 9.1).  On a chart with coordinates (x,y,z) of S x A^1 put
      gamma = g + 2 x y - x^2 z,  u = 1 + x y,  w = gamma u,  f3 = gamma x,
      f2 = (p(w) + 2 gamma)/(gamma x),   f1 = (q(w) + gamma w)/(gamma x)^2,
  with p(W) = 7/6 W^6 + 4 W^5 - 5/3 W^4 - 28/3 W^3 + 1/2 W^2 + 10/3 W,  q(W) = int_0^W t p'(t)/2 dt,
  g = -1 (first chart), g = 1 (second chart, z replaced by z').  Claims: f1, f2 are polynomials;
  det d(f1,f2,f3)/d(x,y,z) = -2; the two chart formulas agree under z = z' - 2/x^2.

  WHAT IS FORMALISED (structural proof, no expansion of the degree-27 polynomials).
  Everything is scaled by 6 to stay in Z-coefficients: F1 = 6 f1, F2 = 6 f2,
      P6(W) = 6 p(W) = W * P6t(W),  Q6(W) = 6 q(W) = W^2 * Q6t(W).
  * `stable_chart` : for g = 1 and g = -1 there are polynomials F1, F2 in Q[x,y,z] with
        (gamma x) F2 = P6(w) + 12 gamma,   (gamma x)^2 F1 = Q6(w) + 6 gamma w
    (so f2 = F2/6, f1 = F1/6 are polynomials), and
        det (Jacobian of (F1, F2, gamma x) w.r.t. (x,y,z)) = -72 = 36 * (-2),
    i.e. det d(f1,f2,f3) = -2.
  * `gamma_glue`, `stable_glue` : gamma(g=-1; x,y,z) = gamma(g=1; x,y,z') whenever x^2 z = x^2 z' - 2, and the two
    chart maps then agree at every point where x * gamma != 0 (over any Q-algebra that is a domain).
    Since F is a function of (x, y, gamma) only, this is exactly the compatibility of the two chart formulas.

  NOT MODELLED.  The variety S x A^1 itself and the fact that its two charts are A^3 glued along x != 0 by
  z = z' + tau/x^2 (tau = -2) are not formalised: only the two polynomial chart maps and their gluing identity are.
  "Det = -2 on a smooth threefold implies etale" is the standard fact and is not formalised.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open MvPolynomial

namespace DanEtale
namespace StableF

abbrev A3 := MvPolynomial (Fin 3) ℚ

noncomputable section

def x3 : A3 := X 0
def y3 : A3 := X 1
def z3 : A3 := X 2

/-- `gamma = g + 2 x y - x^2 z`. -/
def gam (g : A3) : A3 := g + 2 * x3 * y3 - x3 ^ 2 * z3
def uu : A3 := 1 + x3 * y3
def ww (g : A3) : A3 := gam g * uu
def TT (g : A3) : A3 := gam g * x3

def P6t (w : A3) : A3 := 7 * w ^ 5 + 24 * w ^ 4 - 10 * w ^ 3 - 56 * w ^ 2 + 3 * w + 20
def P6 (w : A3) : A3 := w * P6t w
def P6td (w : A3) : A3 := 35 * w ^ 4 + 96 * w ^ 3 - 30 * w ^ 2 - 112 * w + 3
def P6d (w : A3) : A3 := 42 * w ^ 5 + 120 * w ^ 4 - 40 * w ^ 3 - 168 * w ^ 2 + 6 * w + 20
def Q6t (w : A3) : A3 := 3 * w ^ 5 + 10 * w ^ 4 - 4 * w ^ 3 - 21 * w ^ 2 + w + 5
def Q6 (w : A3) : A3 := w ^ 2 * Q6t w
def Q6td (w : A3) : A3 := 15 * w ^ 4 + 40 * w ^ 3 - 12 * w ^ 2 - 42 * w + 1
def Q6d (w : A3) : A3 := 21 * w ^ 6 + 60 * w ^ 5 - 20 * w ^ 4 - 84 * w ^ 3 + 3 * w ^ 2 + 10 * w

/-! ### chain rule for the explicit polynomials -/

theorem D_ofNat (D : Derivation ℚ A3 A3) (n : ℕ) [n.AtLeastTwo] :
    D (no_index (OfNat.ofNat n : A3)) = 0 := by
  exact D.map_natCast n

theorem D_P6 (D : Derivation ℚ A3 A3) (w : A3) : D (P6 w) = P6d w * D w := by
  have h : P6 w = 7 * w ^ 6 + 24 * w ^ 5 - 10 * w ^ 4 - 56 * w ^ 3 + 3 * w ^ 2 + 20 * w := by
    unfold P6 P6t; ring
  rw [h]
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, D_ofNat, smul_eq_mul,
    nsmul_eq_mul]
  unfold P6d
  push_cast
  ring_nf

theorem D_Q6 (D : Derivation ℚ A3 A3) (w : A3) : D (Q6 w) = Q6d w * D w := by
  have h : Q6 w = 3 * w ^ 7 + 10 * w ^ 6 - 4 * w ^ 5 - 21 * w ^ 4 + w ^ 3 + 5 * w ^ 2 := by
    unfold Q6 Q6t; ring
  rw [h]
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, D_ofNat, smul_eq_mul,
    nsmul_eq_mul]
  unfold Q6d
  push_cast
  ring_nf

theorem two_Q6d (w : A3) : 2 * Q6d w = w * P6d w := by
  unfold Q6d P6d; ring

/-! ### Taylor expansions (explicit remainders) -/

theorem taylorP (g d : A3) :
    P6t (g + d) = P6t g + P6td g * d +
      (7 * d ^ 3 + 35 * d ^ 2 * g + 24 * d ^ 2 + 70 * d * g ^ 2 + 96 * d * g - 10 * d + 70 * g ^ 3
        + 144 * g ^ 2 - 30 * g - 56) * d ^ 2 := by
  unfold P6t P6td; ring

theorem taylorQ (g d : A3) :
    Q6t (g + d) = Q6t g + Q6td g * d +
      (3 * d ^ 3 + 15 * d ^ 2 * g + 10 * d ^ 2 + 30 * d * g ^ 2 + 40 * d * g - 4 * d + 30 * g ^ 3
        + 60 * g ^ 2 - 12 * g - 21) * d ^ 2 := by
  unfold Q6t Q6td; ring

/-! ### Existence of the polynomials `F1 = 6 f1`, `F2 = 6 f2` (divisibility) -/

/-- `epsilon = (g+2) y + x (2 y^2 - z - x y z)`, so that `w - g = x * epsilon`. -/
def eps (g : A3) : A3 := (g + 2) * y3 + x3 * (2 * y3 ^ 2 - z3 - x3 * y3 * z3)

theorem ww_eq (g : A3) : ww g = g + x3 * eps g := by
  unfold ww gam uu eps; ring

section Exist
variable (g : A3) (hP : P6t g = -12) (hQ : Q6t g = -6) (hQ' : Q6td g * (2 + g) = 6)

include hP in
theorem exists_F2 : ∃ F2 : A3, TT g * F2 = P6 (ww g) + 12 * gam g := by
  have hk := taylorP g (x3 * eps g)
  refine ⟨-12 * y3 + uu * P6td g * eps g + uu * (7 * (x3 * eps g) ^ 3 + 35 * (x3 * eps g) ^ 2 * g + 24 * (x3 * eps g) ^ 2
        + 70 * (x3 * eps g) * g ^ 2 + 96 * (x3 * eps g) * g - 10 * (x3 * eps g) + 70 * g ^ 3
        + 144 * g ^ 2 - 30 * g - 56) * x3 * eps g ^ 2, ?_⟩
  rw [ww_eq]
  unfold P6 TT
  have hw : g + x3 * eps g = gam g * uu := by
    rw [← ww_eq]; rfl
  rw [hw] at hk ⊢
  have hu : uu = 1 + x3 * y3 := rfl
  linear_combination (-(gam g * uu)) * hk + (-(gam g * uu)) * hP + (12 * gam g) * hu

include hQ hQ' in
theorem exists_F1 : ∃ F1 : A3, TT g * TT g * F1 = Q6 (ww g) + 6 * gam g * ww g := by
  have hk := taylorQ g (x3 * eps g)
  refine ⟨6 * y3 ^ 2 + 6 * x3 * y3 ^ 3 + uu ^ 2 * Q6td g * (2 * y3 ^ 2 - z3 - x3 * y3 * z3)
      + uu ^ 2 * (3 * (x3 * eps g) ^ 3 + 15 * (x3 * eps g) ^ 2 * g + 10 * (x3 * eps g) ^ 2 + 30 * (x3 * eps g) * g ^ 2
        + 40 * (x3 * eps g) * g - 4 * (x3 * eps g) + 30 * g ^ 3 + 60 * g ^ 2 - 12 * g - 21) * eps g ^ 2, ?_⟩
  have hw : g + x3 * eps g = gam g * uu := by
    rw [← ww_eq]; rfl
  rw [hw] at hk
  have hwu : ww g = gam g * uu := rfl
  unfold Q6 TT
  rw [hwu]
  have hu : uu = 1 + x3 * y3 := rfl
  simp only [eps] at hk ⊢
  linear_combination (-(gam g ^ 2 * uu ^ 2)) * hk + (-(gam g ^ 2 * uu ^ 2)) * hQ
    + (-(gam g ^ 2 * x3 * y3 * uu ^ 2)) * hQ' + (-(6 * gam g ^ 2 * x3 * y3 * uu) + 6 * gam g ^ 2 * (uu - x3 ^ 2 * y3 ^ 2)) * hu

end Exist

/-! ### The abstract determinant computation -/

section Det
variable {R : Type*} [CommRing R]

/-- Determinant of the 3x3 matrix with rows `a, b, c`. -/
def det3 (a0 a1 a2 b0 b1 b2 c0 c1 c2 : R) : R :=
  a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)


theorem det_abstract (x y z gm P1 Q1 F1 F2 a0 a1 a2 b0 b1 b2 : R)
    (hQ : 2 * Q1 = gm * (1 + x * y) * P1)
    (hA0 : (gm * x) * b0 = P1 * ((1 + x * y) * (2 * y - 2 * x * z) + gm * y) + 12 * (2 * y - 2 * x * z)
        - F2 * (x * (2 * y - 2 * x * z) + gm))
    (hA1 : (gm * x) * b1 = P1 * ((1 + x * y) * (2 * x) + gm * x) + 12 * (2 * x) - F2 * (x * (2 * x)))
    (hA2 : (gm * x) * b2 = P1 * ((1 + x * y) * (-x ^ 2)) + 12 * (-x ^ 2) - F2 * (x * (-x ^ 2)))
    (hB0 : (gm * x) ^ 2 * a0 = Q1 * ((1 + x * y) * (2 * y - 2 * x * z) + gm * y)
        + 6 * ((gm * (1 + x * y)) * (2 * y - 2 * x * z) + gm * ((1 + x * y) * (2 * y - 2 * x * z) + gm * y))
        - 2 * F1 * (gm * x) * (x * (2 * y - 2 * x * z) + gm))
    (hB1 : (gm * x) ^ 2 * a1 = Q1 * ((1 + x * y) * (2 * x) + gm * x)
        + 6 * ((gm * (1 + x * y)) * (2 * x) + gm * ((1 + x * y) * (2 * x) + gm * x))
        - 2 * F1 * (gm * x) * (x * (2 * x)))
    (hB2 : (gm * x) ^ 2 * a2 = Q1 * ((1 + x * y) * (-x ^ 2))
        + 6 * ((gm * (1 + x * y)) * (-x ^ 2) + gm * ((1 + x * y) * (-x ^ 2)))
        - 2 * F1 * (gm * x) * (x * (-x ^ 2))) :
    2 * ((gm * x) ^ 3 * det3 a0 a1 a2 b0 b1 b2 (x * (2 * y - 2 * x * z) + gm) (x * (2 * x)) (x * (-x ^ 2)))
      = -144 * (gm * x) ^ 3 := by
  have e : (gm * x) ^ 3 * det3 a0 a1 a2 b0 b1 b2 (x * (2 * y - 2 * x * z) + gm) (x * (2 * x)) (x * (-x ^ 2))
      = det3 ((gm * x) ^ 2 * a0) ((gm * x) ^ 2 * a1) ((gm * x) ^ 2 * a2) ((gm * x) * b0) ((gm * x) * b1) ((gm * x) * b2)
          (x * (2 * y - 2 * x * z) + gm) (x * (2 * x)) (x * (-x ^ 2)) := by
    unfold det3; ring
  rw [e, hA0, hA1, hA2, hB0, hB1, hB2]
  obtain ⟨C, hC⟩ : ∃ C : R, C = det3 ((1 + x * y) * (2 * y - 2 * x * z) + gm * y) ((1 + x * y) * (2 * x) + gm * x)
      ((1 + x * y) * (-x ^ 2))
      (P1 * ((1 + x * y) * (2 * y - 2 * x * z) + gm * y) + 12 * (2 * y - 2 * x * z) - F2 * (x * (2 * y - 2 * x * z) + gm))
      (P1 * ((1 + x * y) * (2 * x) + gm * x) + 12 * (2 * x) - F2 * (x * (2 * x)))
      (P1 * ((1 + x * y) * (-x ^ 2)) + 12 * (-x ^ 2) - F2 * (x * (-x ^ 2)))
      (x * (2 * y - 2 * x * z) + gm) (x * (2 * x)) (x * (-x ^ 2)) := ⟨_, rfl⟩
  unfold det3 at hC ⊢
  linear_combination C * hQ - (2 * Q1 - gm * (1 + x * y) * P1) * hC

end Det

/-! ### Jacobian of the chart map -/

theorem pd_x0 : pderiv (0 : Fin 3) x3 = 1 := by simp [x3, pderiv_X_self]
theorem pd_x1 : pderiv (1 : Fin 3) x3 = 0 := by simp [x3, pderiv_X_of_ne]
theorem pd_x2 : pderiv (2 : Fin 3) x3 = 0 := by simp [x3, pderiv_X_of_ne]
theorem pd_y0 : pderiv (0 : Fin 3) y3 = 0 := by simp [y3, pderiv_X_of_ne]
theorem pd_y1 : pderiv (1 : Fin 3) y3 = 1 := by simp [y3, pderiv_X_self]
theorem pd_y2 : pderiv (2 : Fin 3) y3 = 0 := by simp [y3, pderiv_X_of_ne]
theorem pd_z0 : pderiv (0 : Fin 3) z3 = 0 := by simp [z3, pderiv_X_of_ne]
theorem pd_z1 : pderiv (1 : Fin 3) z3 = 0 := by simp [z3, pderiv_X_of_ne]
theorem pd_z2 : pderiv (2 : Fin 3) z3 = 1 := by simp [z3, pderiv_X_self]

theorem D_uu (D : Derivation ℚ A3 A3) : D uu = y3 * D x3 + x3 * D y3 := by
  unfold uu
  simp only [map_add, Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul]
  ring

theorem D_gam (D : Derivation ℚ A3 A3) (g : A3) (hg : D g = 0) :
    D (gam g) = 2 * y3 * D x3 + 2 * x3 * D y3 - 2 * x3 * z3 * D x3 - x3 ^ 2 * D z3 := by
  unfold gam
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, hg, D_ofNat, smul_eq_mul,
    nsmul_eq_mul]
  push_cast
  ring

theorem D_ww (D : Derivation ℚ A3 A3) (g : A3) : D (ww g) = uu * D (gam g) + gam g * D uu := by
  unfold ww
  simp only [Derivation.leibniz, smul_eq_mul]
  try ring

theorem D_TT (D : Derivation ℚ A3 A3) (g : A3) : D (TT g) = gam g * D x3 + x3 * D (gam g) := by
  unfold TT
  simp only [Derivation.leibniz, smul_eq_mul]
  try ring

theorem two_ne_zero_A3 : (2 : A3) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.constantCoeff (σ := Fin 3) (R := ℚ)) h
  rw [map_ofNat, map_zero] at this
  norm_num at this

/-- **Theorem F, one chart** (paper Theorem 9.1, scaled by 6; see the file header). -/
theorem stable_chart_aux (g : A3) (hD : ∀ j : Fin 3, pderiv j g = 0) (hne : TT g ≠ 0)
    (hP : P6t g = -12) (hQ : Q6t g = -6) (hQ' : Q6td g * (2 + g) = 6) :
    ∃ F1 F2 : A3, TT g * F2 = P6 (ww g) + 12 * gam g ∧
      TT g * TT g * F1 = Q6 (ww g) + 6 * gam g * ww g ∧
      Matrix.det !![pderiv 0 F1, pderiv 1 F1, pderiv 2 F1;
                    pderiv 0 F2, pderiv 1 F2, pderiv 2 F2;
                    pderiv 0 (TT g), pderiv 1 (TT g), pderiv 2 (TT g)] = -72 := by
  obtain ⟨F2, hF2⟩ := exists_F2 g hP
  obtain ⟨F1, hF1⟩ := exists_F1 g hQ hQ'
  refine ⟨F1, F2, hF2, hF1, ?_⟩
  -- differentiate the defining identities
  have e2 : ∀ j : Fin 3, TT g * pderiv j F2 = P6d (ww g) * pderiv j (ww g) + 12 * pderiv j (gam g)
      - F2 * pderiv j (TT g) := by
    intro j
    have h := congrArg (pderiv j) hF2
    simp only [Derivation.leibniz, map_add, D_P6, D_ofNat, smul_eq_mul] at h
    linear_combination h
  have e1 : ∀ j : Fin 3, TT g ^ 2 * pderiv j F1 = Q6d (ww g) * pderiv j (ww g)
      + 6 * (ww g * pderiv j (gam g) + gam g * pderiv j (ww g)) - 2 * F1 * TT g * pderiv j (TT g) := by
    intro j
    have h := congrArg (pderiv j) hF1
    simp only [Derivation.leibniz, map_add, D_Q6, D_ofNat, smul_eq_mul] at h
    linear_combination h
  -- values of the partial derivatives
  have dg0 : pderiv 0 (gam g) = 2 * y3 - 2 * x3 * z3 := by
    rw [D_gam _ g (hD 0), pd_x0, pd_y0, pd_z0]; ring
  have dg1 : pderiv 1 (gam g) = 2 * x3 := by
    rw [D_gam _ g (hD 1), pd_x1, pd_y1, pd_z1]; ring
  have dg2 : pderiv 2 (gam g) = -x3 ^ 2 := by
    rw [D_gam _ g (hD 2), pd_x2, pd_y2, pd_z2]; ring
  have dw0 : pderiv 0 (ww g) = (1 + x3 * y3) * (2 * y3 - 2 * x3 * z3) + gam g * y3 := by
    rw [D_ww, D_uu, dg0, pd_x0, pd_y0]; unfold uu; ring
  have dw1 : pderiv 1 (ww g) = (1 + x3 * y3) * (2 * x3) + gam g * x3 := by
    rw [D_ww, D_uu, dg1, pd_x1, pd_y1]; unfold uu; ring
  have dw2 : pderiv 2 (ww g) = (1 + x3 * y3) * (-x3 ^ 2) := by
    rw [D_ww, D_uu, dg2, pd_x2, pd_y2]; unfold uu; ring
  have dt0 : pderiv 0 (TT g) = x3 * (2 * y3 - 2 * x3 * z3) + gam g := by
    rw [D_TT, dg0, pd_x0]; ring
  have dt1 : pderiv 1 (TT g) = x3 * (2 * x3) := by
    rw [D_TT, dg1, pd_x1]; ring
  have dt2 : pderiv 2 (TT g) = x3 * (-x3 ^ 2) := by
    rw [D_TT, dg2, pd_x2]; ring
  have hQQ : 2 * Q6d (ww g) = gam g * (1 + x3 * y3) * P6d (ww g) := two_Q6d (ww g)
  have key := det_abstract x3 y3 z3 (gam g) (P6d (ww g)) (Q6d (ww g)) F1 F2
    (pderiv 0 F1) (pderiv 1 F1) (pderiv 2 F1) (pderiv 0 F2) (pderiv 1 F2) (pderiv 2 F2) hQQ
    (by have h := e2 0; rw [dw0, dt0, dg0] at h; exact h)
    (by have h := e2 1; rw [dw1, dt1, dg1] at h; exact h)
    (by have h := e2 2; rw [dw2, dt2, dg2] at h; exact h)
    (by have h := e1 0; rw [dw0, dt0, dg0] at h; exact h)
    (by have h := e1 1; rw [dw1, dt1, dg1] at h; exact h)
    (by have h := e1 2; rw [dw2, dt2, dg2] at h; exact h)
  rw [dt0, dt1, dt2]
  have hdet : Matrix.det !![pderiv 0 F1, pderiv 1 F1, pderiv 2 F1;
        pderiv 0 F2, pderiv 1 F2, pderiv 2 F2;
        x3 * (2 * y3 - 2 * x3 * z3) + gam g, x3 * (2 * x3), x3 * (-x3 ^ 2)]
      = det3 (pderiv 0 F1) (pderiv 1 F1) (pderiv 2 F1) (pderiv 0 F2) (pderiv 1 F2) (pderiv 2 F2)
        (x3 * (2 * y3 - 2 * x3 * z3) + gam g) (x3 * (2 * x3)) (x3 * (-x3 ^ 2)) := by
    rw [Matrix.det_fin_three]
    simp [det3]
    try ring
  rw [hdet]
  have h2 : (gam g * x3) ^ 3 * (2 * det3 (pderiv 0 F1) (pderiv 1 F1) (pderiv 2 F1) (pderiv 0 F2)
      (pderiv 1 F2) (pderiv 2 F2) (x3 * (2 * y3 - 2 * x3 * z3) + gam g) (x3 * (2 * x3)) (x3 * (-x3 ^ 2))
      + 144) = 0 := by
    linear_combination key
  have hT3 : (gam g * x3) ^ 3 ≠ 0 := pow_ne_zero 3 hne
  have h3 := (mul_eq_zero.mp h2).resolve_left hT3
  have h4 : (2 : A3) * det3 (pderiv 0 F1) (pderiv 1 F1) (pderiv 2 F1) (pderiv 0 F2)
      (pderiv 1 F2) (pderiv 2 F2) (x3 * (2 * y3 - 2 * x3 * z3) + gam g) (x3 * (2 * x3)) (x3 * (-x3 ^ 2))
      = 2 * (-72) := by linear_combination h3
  exact mul_left_cancel₀ two_ne_zero_A3 h4

theorem gam_ne_zero (g : ℚ) (hg : g ≠ 0) : gam (MvPolynomial.C g) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h
  simp [gam, x3, y3, z3] at this
  exact hg this

theorem TT_ne_zero (g : ℚ) (hg : g ≠ 0) : TT (MvPolynomial.C g) ≠ 0 :=
  mul_ne_zero (gam_ne_zero g hg) (X_ne_zero 0)

/-- Chart with `g = 1`. -/
theorem stable_chart_pos :
    ∃ F1 F2 : A3, TT 1 * F2 = P6 (ww 1) + 12 * gam 1 ∧
      TT 1 * TT 1 * F1 = Q6 (ww 1) + 6 * gam 1 * ww 1 ∧
      Matrix.det !![pderiv 0 F1, pderiv 1 F1, pderiv 2 F1;
                    pderiv 0 F2, pderiv 1 F2, pderiv 2 F2;
                    pderiv 0 (TT 1), pderiv 1 (TT 1), pderiv 2 (TT 1)] = -72 := by
  have hne : TT (1 : A3) ≠ 0 := by
    have := TT_ne_zero 1 one_ne_zero
    simpa using this
  refine stable_chart_aux 1 (fun j => by simp) hne ?_ ?_ ?_
  · unfold P6t; norm_num
  · unfold Q6t; norm_num
  · unfold Q6td; norm_num

/-- Chart with `g = -1`. -/
theorem stable_chart_neg :
    ∃ F1 F2 : A3, TT (-1) * F2 = P6 (ww (-1)) + 12 * gam (-1) ∧
      TT (-1) * TT (-1) * F1 = Q6 (ww (-1)) + 6 * gam (-1) * ww (-1) ∧
      Matrix.det !![pderiv 0 F1, pderiv 1 F1, pderiv 2 F1;
                    pderiv 0 F2, pderiv 1 F2, pderiv 2 F2;
                    pderiv 0 (TT (-1)), pderiv 1 (TT (-1)), pderiv 2 (TT (-1))] = -72 := by
  have hne : TT (-1 : A3) ≠ 0 := by
    have := TT_ne_zero (-1) (by norm_num)
    simpa using this
  refine stable_chart_aux (-1) (fun j => by simp) hne ?_ ?_ ?_
  · unfold P6t; norm_num
  · unfold Q6t; norm_num
  · unfold Q6td; norm_num

/-! ### Gluing: both chart maps are the same function of `(x, y, gamma)` -/

section Glue
variable {R : Type*} [CommRing R]

def P6e (w : R) : R := w * (7 * w ^ 5 + 24 * w ^ 4 - 10 * w ^ 3 - 56 * w ^ 2 + 3 * w + 20)
def Q6e (w : R) : R := w ^ 2 * (3 * w ^ 5 + 10 * w ^ 4 - 4 * w ^ 3 - 21 * w ^ 2 + w + 5)

/-- `gamma` takes the same value on the two charts: `g = -1` at `(x,y,z)` and `g = 1` at `(x,y,z')`
whenever `x^2 z = x^2 z' - 2` (that is, `z = z' + tau/x^2` with `tau = -2`). -/
theorem gamma_glue (x y z z' : R) (h : x ^ 2 * z = x ^ 2 * z' - 2) :
    (-1 : R) + 2 * x * y - x ^ 2 * z = 1 + 2 * x * y - x ^ 2 * z' := by
  linear_combination (-1 : R) * h

variable [Algebra ℚ R]

theorem aeval_F2 (g : A3) (pt : Fin 3 → R) (F2 : A3)
    (h : TT g * F2 = P6 (ww g) + 12 * gam g) :
    (aeval pt g + 2 * pt 0 * pt 1 - pt 0 ^ 2 * pt 2) * pt 0 * aeval pt F2
      = P6e ((aeval pt g + 2 * pt 0 * pt 1 - pt 0 ^ 2 * pt 2) * (1 + pt 0 * pt 1))
        + 12 * (aeval pt g + 2 * pt 0 * pt 1 - pt 0 ^ 2 * pt 2) := by
  have h' := congrArg (aeval pt) h
  simp [TT, ww, uu, gam, P6, P6t, P6e, x3, y3, z3] at h'
  simp only [P6e]
  linear_combination h'

theorem aeval_F1 (g : A3) (pt : Fin 3 → R) (F1 : A3)
    (h : TT g * TT g * F1 = Q6 (ww g) + 6 * gam g * ww g) :
    ((aeval pt g + 2 * pt 0 * pt 1 - pt 0 ^ 2 * pt 2) * pt 0) ^ 2 * aeval pt F1
      = Q6e ((aeval pt g + 2 * pt 0 * pt 1 - pt 0 ^ 2 * pt 2) * (1 + pt 0 * pt 1))
        + 6 * (aeval pt g + 2 * pt 0 * pt 1 - pt 0 ^ 2 * pt 2)
          * ((aeval pt g + 2 * pt 0 * pt 1 - pt 0 ^ 2 * pt 2) * (1 + pt 0 * pt 1)) := by
  have h' := congrArg (aeval pt) h
  simp [TT, ww, uu, gam, Q6, Q6t, Q6e, x3, y3, z3] at h'
  simp only [Q6e]
  linear_combination h'

variable [IsDomain R]

/-- **Gluing of the two chart maps** (paper Theorem 9.1, third claim).  If `F2a` (chart `g = -1`) and `F2b`
(chart `g = 1`) satisfy their defining identities, and `x^2 z = x^2 z' - 2`, then at every point where
`x * gamma != 0` the two chart values of `f2` coincide; the same for `F1`. -/
theorem stable_glue_F2 (F2a F2b : A3) (ha : TT (-1) * F2a = P6 (ww (-1)) + 12 * gam (-1))
    (hb : TT 1 * F2b = P6 (ww 1) + 12 * gam 1) (x y z z' : R) (hz : x ^ 2 * z = x ^ 2 * z' - 2)
    (hne : (1 + 2 * x * y - x ^ 2 * z') * x ≠ 0) :
    aeval ![x, y, z] F2a = aeval ![x, y, z'] F2b := by
  have A := aeval_F2 (-1) ![x, y, z] F2a ha
  have B := aeval_F2 1 ![x, y, z'] F2b hb
  simp only [map_neg, map_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at A B
  rw [gamma_glue x y z z' hz] at A
  have hne' : (1 + 2 * x * y - x ^ 2 * z') * x ≠ 0 := hne
  exact mul_left_cancel₀ hne' (A.trans B.symm)

theorem stable_glue_F1 (F1a F1b : A3) (ha : TT (-1) * TT (-1) * F1a = Q6 (ww (-1)) + 6 * gam (-1) * ww (-1))
    (hb : TT 1 * TT 1 * F1b = Q6 (ww 1) + 6 * gam 1 * ww 1) (x y z z' : R) (hz : x ^ 2 * z = x ^ 2 * z' - 2)
    (hne : (1 + 2 * x * y - x ^ 2 * z') * x ≠ 0) :
    aeval ![x, y, z] F1a = aeval ![x, y, z'] F1b := by
  have A := aeval_F1 (-1) ![x, y, z] F1a ha
  have B := aeval_F1 1 ![x, y, z'] F1b hb
  simp only [map_neg, map_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at A B
  rw [gamma_glue x y z z' hz] at A
  have hne' : ((1 + 2 * x * y - x ^ 2 * z') * x) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  exact mul_left_cancel₀ hne' (A.trans B.symm)

end Glue

end

end StableF
end DanEtale

#print axioms DanEtale.StableF.stable_chart_pos
#print axioms DanEtale.StableF.stable_chart_neg

#print axioms DanEtale.StableF.stable_glue_F2
#print axioms DanEtale.StableF.stable_glue_F1
