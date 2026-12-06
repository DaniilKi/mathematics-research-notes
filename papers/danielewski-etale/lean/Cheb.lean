/-
  Hardening file 1 for "Etale endomorphisms and etale maps to the plane of the Danielewski surface
  s^2 c = b(b-1)" (D. Kiselev).  Chebyshev maps, automorphisms, T_3, e_2.

  MODEL / TRUST BOUNDARY.
  * Points of S are triples (s,Z,c) in a field F with Z^2 - 1 = 4 c s^2   (Z = 2b-1); this is the
    equation of the paper (equivalent to s^2 c = b(b-1), lemma `surface_iff`).
  * "Etale" is NOT modelled as a scheme-theoretic notion.  What is proved is the Jacobian
    identity that the paper's proof uses: for eta = (s',Z',c') in the (s,Z)-chart of the open set
    {s != 0}, the Jacobian determinant J of (s',Z') with respect to (s,Z) satisfies
    J * s^2 = kappa * s'^2 with kappa = delta * n * alpha (alpha^2 = A).  Since omega = ds^dZ/(2 s^2),
    this says eta^* omega = kappa omega on {s != 0}; passing to all of S (regularity) and from
    "eta^*omega nowhere vanishing" to "eta etale" are the paper's hand arguments (not modelled).
-/
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Polynomial Polynomial.Chebyshev

namespace DanEtale

/-! ### The surface -/

/-- Points of `S` in coordinates `(s, Z, c)`, `Z = 2b-1`: the equation `Z^2 - 1 = 4 c s^2`. -/
def OnS {F : Type*} [CommRing F] (p : F × F × F) : Prop :=
  p.2.1 ^ 2 - 1 = 4 * p.2.2 * p.1 ^ 2

/-- Paper §1: `s^2 c = b (b-1)` is the same surface as `Z^2 - 1 = 4 c s^2` with `Z = 2b - 1`. -/
theorem surface_iff {F : Type*} [Field F] [CharZero F] (s b c : F) :
    s ^ 2 * c = b * (b - 1) ↔ (2 * b - 1) ^ 2 - 1 = 4 * c * s ^ 2 := by
  constructor
  · intro h; linear_combination (-4 : F) * h
  · intro h; linear_combination (-1 / 4 : F) * h

/-! ### Chebyshev identities -/

/-- `U_n^2 - 2 X U_n U_{n-1} + U_{n-1}^2 = 1` (Pell-type identity). -/
theorem pell (R : Type*) [CommRing R] (n : ℕ) :
    (U R (n : ℤ)) ^ 2 - 2 * X * U R (n : ℤ) * U R ((n : ℤ) - 1) + (U R ((n : ℤ) - 1)) ^ 2 = 1 := by
  induction n with
  | zero => simp [U_zero, U_neg_one]
  | succ n ih =>
    have h1 : U R (((n + 1 : ℕ) : ℤ)) = 2 * X * U R (n : ℤ) - U R ((n : ℤ) - 1) := by
      have := U_add_one R (n : ℤ)
      push_cast
      exact this
    have h2 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    rw [h2, h1]
    linear_combination ih

/-- Paper Theorem B(a) converse / §5: `T_n^2 - 1 = (Z^2 - 1) U_{n-1}^2`. -/
theorem T_sq_sub_one (R : Type*) [CommRing R] (n : ℕ) :
    (T R (n : ℤ)) ^ 2 - 1 = (X ^ 2 - 1) * (U R ((n : ℤ) - 1)) ^ 2 := by
  have h := T_eq_U_sub_X_mul_U R (n : ℤ)
  have hp := pell R n
  rw [h]
  linear_combination hp

/-! ### Chebyshev maps land on `S` (Theorem B(a), converse part) -/

/-- The conic-preserving maps `eta(s,Z,c) = (eps*delta*s*U_{n-1}(Z)/alpha, eps*T_n(Z), alpha^2 c)`,
`alpha^2 = A`; `mu = 1/alpha` is carried as a separate parameter with `alpha * mu = 1`
(this avoids inverses in the statements). -/
noncomputable def chebMap {F : Type*} [Field F] (n : ℕ) (ε δ α μ : F) (p : F × F × F) : F × F × F :=
  (ε * δ * p.1 * ((U F ((n : ℤ) - 1)).eval p.2.1) * μ,
   ε * ((T F (n : ℤ)).eval p.2.1),
   α ^ 2 * p.2.2)

theorem chebMap_lands {F : Type*} [Field F] (n : ℕ) (ε δ α μ : F) (hε : ε ^ 2 = 1) (hδ : δ ^ 2 = 1)
    (hαμ : α * μ = 1) (p : F × F × F) (hp : OnS p) : OnS (chebMap n ε δ α μ p) := by
  obtain ⟨s, Z, c⟩ := p
  unfold OnS at hp ⊢
  simp only [chebMap] at hp ⊢
  have hT := congrArg (Polynomial.eval Z) (T_sq_sub_one F n)
  simp only [eval_sub, eval_pow, eval_mul, eval_X, eval_one] at hT
  generalize (T F (n : ℤ)).eval Z = T at hT ⊢
  generalize (U F ((n : ℤ) - 1)).eval Z = U at hT ⊢
  linear_combination (α^2*δ^2*ε^2*μ^2) * hT + (U^2*α^2*δ^2*ε^2*μ^2) * hp +
    (-T^2*α^2*δ^2*μ^2 + T^2 + α^2*δ^2*μ^2) * hε + (-T^2*α^2*μ^2 + α^2*μ^2) * hδ +
    (-T^2*α*μ - T^2 + α*μ + 1) * hαμ

/-! ### The Jacobian identity (Theorem B(a), converse: eta^* omega = kappa omega) -/

section Jac
variable {F : Type*} [Field F]

/-- Coordinates of the chart `{s != 0}`: `X 0 = s`, `X 1 = Z`. -/
noncomputable def chebS (n : ℕ) (ε δ μ : F) : MvPolynomial (Fin 2) F :=
  MvPolynomial.C (ε * δ * μ) * MvPolynomial.X 0 *
    Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) (U F ((n : ℤ) - 1))

noncomputable def chebZ (n : ℕ) (ε : F) : MvPolynomial (Fin 2) F :=
  MvPolynomial.C ε * Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) (T F (n : ℤ))

/-- Jacobian determinant of `(f, g)` with respect to `(s, Z) = (X 0, X 1)`. -/
noncomputable def jac (f g : MvPolynomial (Fin 2) F) : MvPolynomial (Fin 2) F :=
  MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 g - MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 0 g

theorem pderiv_aeval_X1 (i : Fin 2) (q : F[X]) :
    MvPolynomial.pderiv i (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) q)
      = Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) (Polynomial.derivative q)
        * MvPolynomial.pderiv i (MvPolynomial.X 1) := by
  rw [Derivation.map_aeval]; rfl

/-- Theorem B(a), converse: `J(s',Z') * s^2 = kappa * s'^2` with `kappa = delta * n * alpha`.
In the form `eta^* (ds ^ dZ / (2 s^2)) = kappa * ds ^ dZ / (2 s^2)`. -/
theorem cheb_jacobian (n : ℕ) (ε δ α μ : F) (hε : ε ^ 2 = 1) (hδ : δ ^ 2 = 1) (hαμ : α * μ = 1) :
    jac (chebS n ε δ μ) (chebZ n ε) * (MvPolynomial.X 0) ^ 2
      = MvPolynomial.C (δ * n * α) * (chebS n ε δ μ) ^ 2 := by
  classical
  set u : MvPolynomial (Fin 2) F :=
    Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) (U F ((n : ℤ) - 1)) with hu
  have d0u : MvPolynomial.pderiv 0 u = 0 := by
    rw [hu, pderiv_aeval_X1]; simp [MvPolynomial.pderiv_X_of_ne]
  have d1T : MvPolynomial.pderiv 1
      (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) (T F (n : ℤ)))
      = MvPolynomial.C (n : F) * u := by
    rw [pderiv_aeval_X1, T_derivative_eq_U, hu]
    simp
  have d0T : MvPolynomial.pderiv 0
      (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) (T F (n : ℤ))) = 0 := by
    rw [pderiv_aeval_X1]; simp [MvPolynomial.pderiv_X_of_ne]
  have key : ε * δ * μ * ε * (n : F) = δ * n * α * (ε * δ * μ) ^ 2 := by
    linear_combination (-n*α*δ^3*μ^2 + n*δ*μ) * hε + (-n*α*δ*μ^2) * hδ + (-n*δ*μ) * hαμ
  have hC := congrArg (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F) key
  simp only [map_mul, map_pow, map_natCast] at hC
  unfold jac chebS chebZ
  rw [← hu]
  simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C,
    MvPolynomial.pderiv_X_self, d0u, d1T, d0T,
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul]
  simp only [map_mul, map_pow, map_natCast] at hC ⊢
  linear_combination (MvPolynomial.X 0 ^ 2 * u ^ 2) * hC

end Jac

/-! ### Explicit maps: e_2 (degree 2) and T_3 (degree 3) -/

section Explicit
variable {F : Type*} [Field F] [CharZero F]

theorem e2_lands (s Z c : F) (h : Z ^ 2 - 1 = 4 * c * s ^ 2) :
    (2 * Z ^ 2 - 1) ^ 2 - 1 = 4 * c * (2 * s * Z) ^ 2 := by
  linear_combination (4 * Z ^ 2) * h

theorem T3_lands (s Z c : F) (h : Z ^ 2 - 1 = 4 * c * s ^ 2) :
    (4 * Z ^ 3 - 3 * Z) ^ 2 - 1 = 4 * c * (s * (4 * Z ^ 2 - 1)) ^ 2 := by
  linear_combination (4 * Z ^ 2 - 1) ^ 2 * h

/-- The curve `D_0 = {b = c = 0}` (i.e. `Z = -1, c = 0`) is omitted by `e_2` (Section 6). -/
theorem e2_omits_D0 (s Z c : F) (h : Z ^ 2 - 1 = 4 * c * s ^ 2) :
    ¬ (2 * Z ^ 2 - 1 = -1 ∧ c = 0) := by
  rintro ⟨h1, h2⟩
  have hz : Z ^ 2 = 0 := by
    have : (2 : F) * Z ^ 2 = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h two_ne_zero
    · exact h
  rw [h2, hz] at h
  norm_num at h

end Explicit

/-! ### The automorphisms alpha_{eps,lambda,h} of Section 2 -/

section Aut
variable {F : Type*} [Field F] [CharZero F]

/-- `alpha_{eps,lam,h}(s,Z,c) = (lam s, eps Z + s^2 h(s), mu^2 (c + eps Z h(s)/2 + s^2 h(s)^2/4))`
with `mu = lam^{-1}` carried as a parameter (`lam * mu = 1`). -/
noncomputable def alphaMap (ε lam mu : F) (h : F[X]) (p : F × F × F) : F × F × F :=
  (lam * p.1, ε * p.2.1 + p.1 ^ 2 * h.eval p.1,
   mu ^ 2 * (p.2.2 + ε * p.2.1 * h.eval p.1 / 2 + p.1 ^ 2 * (h.eval p.1) ^ 2 / 4))

theorem alpha_lands (ε lam mu : F) (hε : ε ^ 2 = 1) (hμ : lam * mu = 1) (h : F[X]) (p : F × F × F)
    (hp : OnS p) : OnS (alphaMap ε lam mu h p) := by
  obtain ⟨s, Z, c⟩ := p
  unfold OnS at hp ⊢
  simp only [alphaMap] at hp ⊢
  generalize h.eval s = H
  linear_combination (lam^2*mu^2) * hp + (-H^2*lam*mu*s^4 - H^2*s^4 - 2*H*Z*lam*mu*s^2*ε - 2*H*Z*s^2*ε - Z^2*lam*mu - Z^2 + lam*mu + 1) * hμ + (Z^2) * hε

/-- Inverse of `alpha_{eps,lam,h}`: the same form with `(mu, lam)` swapped and
`htilde(t) = -eps mu^2 h(mu t)`. -/
noncomputable def alphaInvPoly (ε mu : F) (h : F[X]) : F[X] :=
  Polynomial.C (-ε * mu ^ 2) * h.comp (Polynomial.C mu * Polynomial.X)

theorem alpha_left_inv (ε lam mu : F) (hε : ε ^ 2 = 1) (hμ : lam * mu = 1) (h : F[X])
    (p : F × F × F) :
    alphaMap ε mu lam (alphaInvPoly ε mu h) (alphaMap ε lam mu h p) = p := by
  obtain ⟨s, Z, c⟩ := p
  have hs : mu * (lam * s) = s := by linear_combination s * hμ
  simp only [alphaMap, alphaInvPoly, eval_mul, eval_C, eval_comp, eval_X, Prod.mk.injEq, hs]
  generalize h.eval s = H
  refine ⟨?_, ?_, ?_⟩
  · trivial
  · linear_combination (Z) * hε + (-H*lam*mu*s^2*ε - H*s^2*ε) * hμ
  · linear_combination (H^2*lam^4*mu^4*s^2/4 - H^2*lam^2*mu^2*s^2/2 - H*Z*lam^2*mu^2*ε/2) * hε + (H^2*lam^3*mu^3*s^2/4 + H^2*lam^2*mu^2*s^2/4 + c*lam*mu + c) * hμ

theorem alpha_right_inv (ε lam mu : F) (hε : ε ^ 2 = 1) (hμ : lam * mu = 1) (h : F[X])
    (p : F × F × F) :
    alphaMap ε lam mu h (alphaMap ε mu lam (alphaInvPoly ε mu h) p) = p := by
  obtain ⟨s, Z, c⟩ := p
  simp only [alphaMap, alphaInvPoly, eval_mul, eval_C, eval_comp, eval_X, Prod.mk.injEq]
  generalize h.eval (mu * s) = K
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (s) * hμ
  · linear_combination (-K*mu^2*s^2 + Z) * hε
  · linear_combination (K^2*lam^2*mu^6*s^2/4 - K^2*mu^4*s^2/2 - K*Z*lam^2*mu^4/2 + K*Z*mu^2/2) * hε + (K^2*lam*mu^5*s^2/4 + K^2*mu^4*s^2/4 - K*Z*lam*mu^3/2 - K*Z*mu^2/2 + c*lam*mu + c) * hμ

/-- Theorem C, Step 5 (corrected normalisation): the curve `D = {b = s^2 h(s)}`, i.e.
`(s, -1 + 2 s^2 h(s), s^2 h(s)^2 - h(s))`, is sent to `D_0 = {Z = -1, c = 0}` by
`alpha_{1,1,-2h}`; the paper's text has `-h` (a slip; see NOTES). -/
theorem alpha_D_to_D0 (h : F[X]) (s : F) :
    OnS (s, -1 + 2 * s ^ 2 * h.eval s, s ^ 2 * (h.eval s) ^ 2 - h.eval s) ∧
    alphaMap 1 1 1 (-2 * h) (s, -1 + 2 * s ^ 2 * h.eval s, s ^ 2 * (h.eval s) ^ 2 - h.eval s)
      = (s, -1, 0) := by
  constructor
  · unfold OnS; simp only; ring
  · simp only [alphaMap, eval_mul, eval_neg, eval_ofNat, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩

end Aut

end DanEtale

#print axioms DanEtale.surface_iff
#print axioms DanEtale.T_sq_sub_one
#print axioms DanEtale.chebMap_lands
#print axioms DanEtale.cheb_jacobian
#print axioms DanEtale.e2_lands
#print axioms DanEtale.T3_lands
#print axioms DanEtale.e2_omits_D0
#print axioms DanEtale.alpha_lands
#print axioms DanEtale.alpha_left_inv
#print axioms DanEtale.alpha_right_inv
#print axioms DanEtale.alpha_D_to_D0
