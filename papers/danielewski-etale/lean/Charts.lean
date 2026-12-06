/-
  Round-2 hardening file for "Etale endomorphisms and etale maps to the plane of the Danielewski
  surface s^2 c = b(b-1)" (D. Kiselev).   Two groups of statements.

  (A) Charts of S (paper section 2, Proposition 2.1) and Jacobian = bracket (Proposition 2.1(e), Theorem A(a)).
  (B) The set-theoretic content of the finiteness claim for e_2 (paper section 6, Theorem C):
      over an algebraically closed field of characteristic 0, e_2 : S -> S maps onto S minus D_0, and
      its fibres are exactly the orbits of the fixed-point-free involution tau(s,Z,c) = (-s,-Z,c).

  MODEL / TRUST BOUNDARY.
  * Points of S are triples in a field F.  chart_i is a bijection of F^2 onto S(F) minus L_{1-i}(F)
    (a statement about F-points: the inverse formulas z_i = (b-i)/s^2 on s != 0 and z_0 = -c, z_1 = c on s = 0).
    That chart_i is an isomorphism of varieties A^2 -> S minus L_{1-i} is the paper's remark (regularity of the
    inverse), not formalised.
  * The Poisson bracket is modelled by the Jacobian in the chart coordinates (s,z): for polynomials f,g in (s,b),
    the Jacobian of the chart pull-backs is the pull-back of s^2 (f_s g_b - f_b g_s) (`jac_chart`),
    and for the three generators of O(S): {s,b} = s^2, {s,c} = 2b-1 (= Z), {b,c} = 2 s c, in both charts.
    NOT modelled: the identification of this Jacobian with df ^ dg / omega on the scheme S, regularity of
    the bracket on all of S, and the ring O(S) itself.
  * (B) is about F-points; "finite" (integral extension, properness) is not formalised.  `e2_integrality` lists
    the algebraic identities the hand proof uses: Z^2 = b', (2sZ) Z = 2 s b', c = c', 4 c' s^2 = b'-1.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open MvPolynomial

namespace DanCharts

/-! ### (A) Charts -/

/-- `s^2 c = b (b-1)`, the equation of `S` in coordinates `(s,b,c)`. -/
def OnSb {F : Type*} [CommRing F] (p : F × F × F) : Prop :=
  p.1 ^ 2 * p.2.2 = p.2.1 * (p.2.1 - 1)

/-- Chart `V_0 = S \ L_1`: `(s, z) |-> (s, s^2 z, z (s^2 z - 1))`. -/
def chart0 {F : Type*} [CommRing F] (s z : F) : F × F × F := (s, s ^ 2 * z, z * (s ^ 2 * z - 1))

/-- Chart `V_1 = S \ L_0`: `(s, z) |-> (s, 1 + s^2 z, z (1 + s^2 z))`. -/
def chart1 {F : Type*} [CommRing F] (s z : F) : F × F × F := (s, 1 + s ^ 2 * z, z * (1 + s ^ 2 * z))

theorem chart0_lands {F : Type*} [CommRing F] (s z : F) : OnSb (chart0 s z) := by
  unfold OnSb chart0; ring

theorem chart1_lands {F : Type*} [CommRing F] (s z : F) : OnSb (chart1 s z) := by
  unfold OnSb chart1; ring

/-- `chart0` is a bijection of `F^2` onto the points of `S` not on `L_1 = {s = 0, b = 1}`. -/
theorem chart0_bij {F : Type*} [Field F] (s b c : F) (h : s ^ 2 * c = b * (b - 1))
    (hL : ¬ (s = 0 ∧ b = 1)) : ∃! z : F, chart0 s z = (s, b, c) := by
  by_cases hs : s = 0
  · subst hs
    have hb : b = 0 := by
      have h0 : b * (b - 1) = 0 := by rw [← h]; ring
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact h1
      · exact absurd ⟨rfl, by linear_combination h1⟩ hL
    subst hb
    refine ⟨-c, ?_, ?_⟩
    · unfold chart0; ext <;> simp
    · intro y hy
      have h2 := congrArg (fun p : F × F × F => p.2.2) hy
      simp only [chart0] at h2
      linear_combination (-1 : F) * h2
  · have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    refine ⟨b / s ^ 2, ?_, ?_⟩
    · unfold chart0
      ext
      · rfl
      · simp only; field_simp
      · simp only; field_simp; linear_combination (-1 : F) * h
    · intro y hy
      have h2 := congrArg (fun p : F × F × F => p.2.1) hy
      simp only [chart0] at h2
      field_simp
      linear_combination h2

/-- `chart1` is a bijection of `F^2` onto the points of `S` not on `L_0 = {s = 0, b = 0}`. -/
theorem chart1_bij {F : Type*} [Field F] (s b c : F) (h : s ^ 2 * c = b * (b - 1))
    (hL : ¬ (s = 0 ∧ b = 0)) : ∃! z : F, chart1 s z = (s, b, c) := by
  by_cases hs : s = 0
  · subst hs
    have hb : b = 1 := by
      have h0 : b * (b - 1) = 0 := by rw [← h]; ring
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd ⟨rfl, h1⟩ hL
      · linear_combination h1
    subst hb
    refine ⟨c, ?_, ?_⟩
    · unfold chart1; ext <;> simp
    · intro y hy
      have h2 := congrArg (fun p : F × F × F => p.2.2) hy
      simp only [chart1] at h2
      linear_combination h2
  · have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    refine ⟨(b - 1) / s ^ 2, ?_, ?_⟩
    · unfold chart1
      ext
      · rfl
      · simp only; field_simp; ring
      · simp only; field_simp; linear_combination (-1 : F) * h
    · intro y hy
      have h2 := congrArg (fun p : F × F × F => p.2.1) hy
      simp only [chart1] at h2
      field_simp
      linear_combination h2

/-- Transition (paper section 2): over `s != 0` the two charts describe the same point iff `z_0 = z_1 + s^-2`. -/
theorem chart_transition {F : Type*} [Field F] (s z0 z1 : F) (hs : s ≠ 0) :
    chart0 s z0 = chart1 s z1 ↔ z0 = z1 + (s ^ 2)⁻¹ := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  constructor
  · intro h
    have h2 := congrArg (fun p : F × F × F => p.2.1) h
    simp only [chart0, chart1] at h2
    field_simp
    linear_combination h2
  · intro h
    subst h
    unfold chart0 chart1
    ext
    · rfl
    · simp only; field_simp; ring
    · simp only; field_simp; ring

/-! ### Jacobian = bracket -/

section Jac
variable {R : Type*} [CommRing R]

/-- Chart pull-back: polynomials in `(s, b)` (variables `0, 1`) to polynomials in `(s, z)`, `b = i + s^2 z`. -/
noncomputable def rho (i : R) : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval ![X 0, C i + X 0 ^ 2 * X 1]

/-- Jacobian determinant of a pair in the variables `(0,1)`. -/
noncomputable def jac (F G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  pderiv 0 F * pderiv 1 G - pderiv 1 F * pderiv 0 G

theorem rho_X0 (i : R) : rho i (X 0) = X 0 := by simp [rho]
theorem rho_X1 (i : R) : rho i (X 1) = C i + X 0 ^ 2 * X 1 := by simp [rho]

theorem rho_pd1 (i : R) (f : MvPolynomial (Fin 2) R) :
    pderiv 1 (rho i f) = X 0 ^ 2 * rho i (pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [rho]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p n hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp]
    fin_cases n
    · simp [rho_X0, pderiv_X, Pi.single_apply]; ring
    · simp [rho_X1, pderiv_X, Pi.single_apply]; ring

theorem rho_pd0 (i : R) (f : MvPolynomial (Fin 2) R) :
    pderiv 0 (rho i f) = rho i (pderiv 0 f) + 2 * X 0 * X 1 * rho i (pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [rho]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p n hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp]
    fin_cases n
    · simp [rho_X0, pderiv_X, Pi.single_apply]; ring
    · simp [rho_X1, pderiv_X, Pi.single_apply]; ring

/-- Paper Proposition 2.1(e) (chain rule): in the chart `V_i`, the Jacobian of `(f,g)` in `(s,z)` is the pull-back of
`{f,g} = s^2 (f_s g_b - f_b g_s)`, the bracket with `{s,b} = s^2`. Polynomials in `(s,b)` only. -/
theorem jac_chart (i : R) (f g : MvPolynomial (Fin 2) R) :
    jac (rho i f) (rho i g) = rho i (X 0 ^ 2 * jac f g) := by
  unfold jac
  rw [rho_pd0, rho_pd0, rho_pd1, rho_pd1]
  simp only [map_mul, map_sub, map_pow, rho_X0]
  ring

theorem pd_two (j : Fin 2) : pderiv j (2 : MvPolynomial (Fin 2) R) = 0 := by
  have h := Derivation.map_natCast (pderiv j (R := R)) 2
  simpa using h

/-- The generators of `O(S)` in the chart `V_i` (`b = i + s^2 z`, `c = z (s^2 z + 2i - 1)`). -/
noncomputable def sP : MvPolynomial (Fin 2) R := X 0
noncomputable def bP (i : R) : MvPolynomial (Fin 2) R := C i + X 0 ^ 2 * X 1
noncomputable def cP (i : R) : MvPolynomial (Fin 2) R := X 1 * (X 0 ^ 2 * X 1 + 2 * C i - 1)

/-- `{s,b} = s^2` (so `omega = ds ^ db / s^2 = ds ^ dz_i`, paper Proposition 2.1(a)). -/
theorem jac_s_b (i : R) : jac (sP (R := R)) (bP i) = X 0 ^ 2 := by
  simp [jac, sP, bP, pderiv_X, Pi.single_apply]

/-- `{s,c} = 2b - 1 = Z` in both charts (generators of the Poisson structure of `O(S)`). -/
theorem jac_s_c (i : R) : jac (sP (R := R)) (cP i) = 2 * bP i - 1 := by
  simp [jac, sP, cP, bP, pderiv_X, Pi.single_apply, map_sub, map_mul, pd_two]
  try ring

/-- `{b,c} = 2 s c` in both charts. -/
theorem jac_b_c (i : R) : jac (bP i) (cP i) = 2 * sP * cP i := by
  simp [jac, sP, cP, bP, pderiv_X, Pi.single_apply, map_sub, map_mul, pd_two]
  try ring

end Jac

/-! ### (B) The map `e_2` and the involution `tau` -/

section E2
variable {F : Type*} [Field F]

/-- `Z^2 - 1 = 4 c s^2` (with `Z = 2b-1`), as in `Cheb.lean`. -/
def OnS (p : F × F × F) : Prop := p.2.1 ^ 2 - 1 = 4 * p.2.2 * p.1 ^ 2

def e2 (p : F × F × F) : F × F × F := (2 * p.1 * p.2.1, 2 * p.2.1 ^ 2 - 1, p.2.2)
def tau (p : F × F × F) : F × F × F := (-p.1, -p.2.1, p.2.2)

theorem e2_lands {p : F × F × F} (hp : OnS p) : OnS (e2 p) := by
  unfold OnS e2 at *; simp only at *
  linear_combination (4 * p.2.1 ^ 2) * hp

theorem tau_lands {p : F × F × F} (hp : OnS p) : OnS (tau p) := by
  unfold OnS tau at *; simp only at *
  linear_combination hp

theorem e2_tau (p : F × F × F) : e2 (tau p) = e2 p := by
  unfold e2 tau; ext <;> simp

/-- `tau` has no fixed point on `S` (char != 2). -/
theorem tau_free [CharZero F] {p : F × F × F} (hp : OnS p) : tau p ≠ p := by
  intro h
  have h1 : p.1 = 0 := by
    have := congrArg (fun q : F × F × F => q.1) h
    simp only [tau] at this
    have h2 : (2 : F) * p.1 = 0 := by linear_combination -this
    simpa using h2
  have h2 : p.2.1 = 0 := by
    have := congrArg (fun q : F × F × F => q.2.1) h
    simp only [tau] at this
    have h3 : (2 : F) * p.2.1 = 0 := by linear_combination -this
    simpa using h3
  unfold OnS at hp
  rw [h1, h2] at hp
  norm_num at hp

/-- `D_0 = {b = c = 0} = {Z = -1, c = 0}` is omitted by `e_2` (paper section 6). -/
theorem e2_omits_D0 [CharZero F] {p : F × F × F} (hp : OnS p) :
    ¬ ((e2 p).2.1 = -1 ∧ (e2 p).2.2 = 0) := by
  rintro ⟨h1, h2⟩
  unfold e2 at h1 h2; simp only at h1 h2
  have hZ : p.2.1 = 0 := by
    have : p.2.1 ^ 2 = 0 := by linear_combination h1 / 2
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  unfold OnS at hp
  rw [hZ, h2] at hp
  norm_num at hp

/-- The fibres of `e_2` on `S` are exactly the `tau`-orbits (so of size two, `tau` being free). -/
theorem e2_fibre [CharZero F] {p p' : F × F × F} (hp : OnS p) (hp' : OnS p') (h : e2 p = e2 p') :
    p' = p ∨ p' = tau p := by
  obtain ⟨s, Z, c⟩ := p
  obtain ⟨s', Z', c⟩ := p'
  unfold e2 at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  unfold OnS at hp hp'
  simp only at hp hp'
  subst h3
  have hZ : Z' ^ 2 = Z ^ 2 := by linear_combination (-1 / 2 : F) * h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hZ with hz | hz
  · -- Z' = Z
    subst hz
    by_cases h0 : Z' = 0
    · subst h0
      have hc : c ≠ 0 := by
        intro hc; rw [hc] at hp; norm_num at hp
      have hss : s ^ 2 = s' ^ 2 := by
        have : c * (s ^ 2 - s' ^ 2) = 0 := by linear_combination (-1 / 4 : F) * hp + (1 / 4 : F) * hp'
        rcases mul_eq_zero.mp this with h4 | h4
        · exact absurd h4 hc
        · linear_combination h4
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hss with hs | hs
      · left; rw [hs]
      · right; rw [hs]; simp [tau]
    · left
      have : s = s' := by
        have h5 : (2 * Z') * (s - s') = 0 := by linear_combination h1
        rcases mul_eq_zero.mp h5 with h6 | h6
        · exact absurd (by simpa using h6) h0
        · linear_combination h6
      rw [this]
  · -- Z' = -Z
    subst hz
    by_cases h0 : Z = 0
    · subst h0
      have hc : c ≠ 0 := by
        intro hc; rw [hc] at hp; norm_num at hp
      have hss : s ^ 2 = s' ^ 2 := by
        have : c * (s ^ 2 - s' ^ 2) = 0 := by linear_combination (-1 / 4 : F) * hp + (1 / 4 : F) * hp'
        rcases mul_eq_zero.mp this with h4 | h4
        · exact absurd h4 hc
        · linear_combination h4
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hss with hs | hs
      · left; rw [hs]; simp
      · right; rw [hs]; simp [tau]
    · right
      have : s' = -s := by
        have h5 : (2 * Z) * (s + s') = 0 := by linear_combination h1
        rcases mul_eq_zero.mp h5 with h6 | h6
        · exact absurd (by simpa using h6) h0
        · linear_combination h6
      rw [this]; simp [tau]

end E2

section E2Surj
variable {F : Type*} [Field F] [IsAlgClosed F] [CharZero F]

/-- Over an algebraically closed field of characteristic 0, `e_2` maps `S` onto `S \ D_0` (paper section 6). -/
theorem e2_surj {q : F × F × F} (hq : OnS q) (hD : ¬ (q.2.1 = -1 ∧ q.2.2 = 0)) :
    ∃ p : F × F × F, OnS p ∧ e2 p = q := by
  obtain ⟨s', Z', c'⟩ := q
  unfold OnS at hq
  simp only at hq hD
  obtain ⟨Z, hZ⟩ := IsAlgClosed.exists_eq_mul_self ((Z' + 1) / 2)
  have hZ' : Z' = 2 * Z ^ 2 - 1 := by linear_combination 2 * hZ
  by_cases h0 : Z = 0
  · subst h0
    have hZ1 : Z' = -1 := by rw [hZ']; ring
    have hc : c' ≠ 0 := fun hc => hD ⟨hZ1, hc⟩
    have hs : s' = 0 := by
      have : c' * s' ^ 2 = 0 := by rw [hZ1] at hq; linear_combination (-1 / 4 : F) * hq
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hc
      · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_eq_mul_self (-1 / (4 * c'))
    refine ⟨(u, 0, c'), ?_, ?_⟩
    · unfold OnS; simp only
      field_simp at hu
      linear_combination hu
    · unfold e2; ext <;> simp [hs, hZ1]
  · have h2 : (2 * Z) ≠ 0 := mul_ne_zero two_ne_zero h0
    refine ⟨(s' / (2 * Z), Z, c'), ?_, ?_⟩
    · unfold OnS; simp only
      have hq' : c' * s' ^ 2 = Z ^ 2 * (Z ^ 2 - 1) := by
        rw [hZ'] at hq; linear_combination (-1 / 4 : F) * hq
      field_simp
      linear_combination (-4 : F) * hq'
    · unfold e2; ext
      · simp only; field_simp
      · simp only; rw [hZ']
      · rfl

/-- The algebraic identities behind "e_2 is finite over `S \ D_0`" (paper section 6), for `p` on `S`, `q = e_2 p`,
`b' = (Z'+1)/2`:  `Z^2 = b'` (monic equation for `Z`), `s' Z = 2 s b'` (so `s = s' Z / (2 b')` over `b' != 0`),
`c = c'`, and `4 c' s^2 = b' - 1` (monic equation for `s` over `c' != 0`). -/
theorem e2_integrality {p : F × F × F} (hp : OnS p) :
    p.2.1 ^ 2 = ((e2 p).2.1 + 1) / 2 ∧ (e2 p).1 * p.2.1 = 2 * p.1 * (((e2 p).2.1 + 1) / 2) ∧
    (e2 p).2.2 = p.2.2 ∧ 4 * (e2 p).2.2 * p.1 ^ 2 = ((e2 p).2.1 + 1) / 2 - 1 := by
  unfold OnS at hp
  unfold e2
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals (try dsimp only)
  all_goals first | rfl | (linear_combination (-1 : F) * hp) | ring

end E2Surj

end DanCharts

#print axioms DanCharts.chart0_lands
#print axioms DanCharts.chart1_lands
#print axioms DanCharts.chart0_bij
#print axioms DanCharts.chart1_bij
#print axioms DanCharts.chart_transition
#print axioms DanCharts.jac_chart
#print axioms DanCharts.jac_s_b
#print axioms DanCharts.jac_s_c
#print axioms DanCharts.jac_b_c
#print axioms DanCharts.e2_lands
#print axioms DanCharts.tau_free
#print axioms DanCharts.e2_omits_D0
#print axioms DanCharts.e2_fibre
#print axioms DanCharts.e2_surj
#print axioms DanCharts.e2_integrality
#print axioms DanCharts.tau_lands
#print axioms DanCharts.e2_tau
