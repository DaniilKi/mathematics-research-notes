import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# The twisted pair of Y-degrees (2,3): the identity QP - qPQ = 1, and explicit-words form of the membership of σP, σQ in A_q

Paper: "A twisted unit pair of Y-degrees (2,3) in the two-chart quantum Weyl ring, and the sharp
degree three", Theorem 1 (2) and the relations of Section 1.

Trust boundary.  Modelled: an arbitrary associative `K`-algebra `R` over a field `K` with two
elements `u v` satisfying `v*u = q•(u*v) + 1` (the defining relation of the quantum Weyl algebra
`A_q`), `q ≠ 0, 1`, any `β ≠ 0`, any `t`.  The elements `Y`, `P`, `Q` are the paper's.  So the
identity holds in `A_q` itself and in every quotient or representation of it.
Second part (`sigma_words`, `sigma_rel`, `sigma_pair_identity`): given an inverse `ui` of `u`, put
`sv := v - (1-q) ui ui Y` (the paper's `σ(v) = v - ε u⁻² Y`); then `sv * u = q u * sv + 1`, `Y(u, sv) = (1 - ε ui) Y`,
and `P, Q` evaluated at `(u, sv)` equal explicit `K`-linear combinations of words in `u, v`; this is the
explicit-words form of the membership of `σP, σQ` in `A_q` (Theorem 1 (1)).  NOT modelled: the ring
`D_q`; that `u ↦ u, v ↦ sv` is the paper's `σ` on `D_q` (taken from Section 1 of the paper); `R_q`; the
Y-degrees; Lemma 1.
-/

namespace TwistedPair

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

/-- `θ = 1/(1-q)`. -/
noncomputable def theta (q : K) : K := (1 - q)⁻¹

/-- `Y = u v - θ`. -/
noncomputable def Y (q : K) (u v : R) : R := u * v - (theta q) • (1 : R)

/-- Paper, Theorem 1: `P = u + β (t u - q⁻¹) Y + β u Y²`. -/
noncomputable def P (q β t : K) (u v : R) : R :=
  u + β • ((t • u - q⁻¹ • (1 : R)) * Y q u v) + β • (u * (Y q u v) ^ 2)

/-- Paper, Theorem 1: `Q = v + (-θ - q t + q² u/β) Y + (-(1+q) + q² t u) Y² + q² u Y³`. -/
noncomputable def Q (q β t : K) (u v : R) : R :=
  v + (((-theta q - q * t) • (1 : R) + (q ^ 2 / β) • u) * Y q u v)
    + (((-(1 + q)) • (1 : R) + (q ^ 2 * t) • u) * (Y q u v) ^ 2)
    + (q ^ 2) • (u * (Y q u v) ^ 3)

section relations

variable {q : K} {u v : R}

lemma theta_mul (hq1 : q ≠ 1) : theta q * (1 - q) = 1 := by
  have : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  unfold theta; field_simp

lemma q_theta (hq1 : q ≠ 1) : q * theta q + 1 = theta q := by
  have h := theta_mul hq1
  linear_combination -h

/-- `Y u = q u Y` (Section 1). -/
lemma Y_u (hq1 : q ≠ 1) (h : v * u = q • (u * v) + 1) :
    Y q u v * u = q • (u * Y q u v) := by
  have ht := q_theta hq1
  unfold Y
  calc (u * v - theta q • (1 : R)) * u = u * (v * u) - theta q • u := by
        simp [sub_mul, mul_assoc]
    _ = q • (u * (u * v - theta q • (1 : R))) := by
        rw [h]
        simp only [mul_add, mul_smul_comm, mul_sub, mul_one, smul_sub, smul_add, mul_assoc]
        match_scalars <;> first | ring1 | linear_combination ht

/-- `v Y = q Y v` (Section 1, used for the identity). -/
lemma v_Y (hq1 : q ≠ 1) (h : v * u = q • (u * v) + 1) :
    v * Y q u v = q • (Y q u v * v) := by
  have ht := q_theta hq1
  unfold Y
  calc v * (u * v - theta q • (1 : R)) = (v * u) * v - theta q • v := by
        simp [mul_sub, mul_assoc]
    _ = q • ((u * v - theta q • (1 : R)) * v) := by
        rw [h]
        simp only [add_mul, smul_mul_assoc, sub_mul, one_mul, smul_sub, smul_add, mul_assoc]
        match_scalars <;> first | ring1 | linear_combination ht

lemma uv_eq : u * v = Y q u v + theta q • (1 : R) := by
  unfold Y; abel

lemma vu_eq (hq1 : q ≠ 1) (h : v * u = q • (u * v) + 1) :
    v * u = q • Y q u v + theta q • (1 : R) := by
  have ht := q_theta hq1
  rw [h, uv_eq (q := q) (u := u) (v := v) (K := K) (R := R), smul_add, smul_smul]
  calc q • Y q u v + (q * theta q) • (1 : R) + 1
      = q • Y q u v + ((q * theta q) • (1 : R) + (1 : R)) := by abel
    _ = q • Y q u v + (q * theta q + 1) • (1 : R) := by rw [add_smul, one_smul]
    _ = q • Y q u v + theta q • (1 : R) := by rw [ht]

end relations

/-- The core computation, with `Y` as an independent letter subject to the derived relations. -/
lemma core {q β t : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hβ : β ≠ 0) {u v y : R}
    (hyu : y * u = q • (u * y)) (hyv : y * v = q⁻¹ • (v * y))
    (huv : u * v = y + theta q • (1 : R)) (hvu : v * u = q • y + theta q • (1 : R)) :
    (v + (((-theta q - q * t) • (1 : R) + (q ^ 2 / β) • u) * y)
      + (((-(1 + q)) • (1 : R) + (q ^ 2 * t) • u) * y ^ 2) + (q ^ 2) • (u * y ^ 3))
    * (u + β • ((t • u - q⁻¹ • (1 : R)) * y) + β • (u * y ^ 2))
    - q • ((u + β • ((t • u - q⁻¹ • (1 : R)) * y) + β • (u * y ^ 2))
    * (v + (((-theta q - q * t) • (1 : R) + (q ^ 2 / β) • u) * y)
      + (((-(1 + q)) • (1 : R) + (q ^ 2 * t) • u) * y ^ 2) + (q ^ 2) • (u * y ^ 3))) = 1 := by
  have hyu' : ∀ z : R, y * (u * z) = q • (u * (y * z)) := fun z => by
    rw [← mul_assoc, hyu, smul_mul_assoc, mul_assoc]
  have hyv' : ∀ z : R, y * (v * z) = q⁻¹ • (v * (y * z)) := fun z => by
    rw [← mul_assoc, hyv, smul_mul_assoc, mul_assoc]
  have huv' : ∀ z : R, u * (v * z) = y * z + theta q • z := fun z => by
    rw [← mul_assoc, huv, add_mul, smul_mul_assoc, one_mul]
  have hvu' : ∀ z : R, v * (u * z) = q • (y * z) + theta q • z := fun z => by
    rw [← mul_assoc, hvu, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_add, add_mul, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add, smul_sub, smul_smul,
    hyu', hyu, hyv', hyv, huv', huv, hvu', hvu]
  have h1q : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  match_scalars <;> (try simp only [theta]) <;> (try field_simp) <;> (try ring)



/-- **Paper, Theorem 1 (2)** (and the relations of Section 1).  In any `K`-algebra `R` with
`v u = q (u v) + 1`, for every field `K`, every `q ≠ 0, 1`, every `β ≠ 0` and every `t`, the explicit
elements `P`, `Q` satisfy `Q P - q P Q = 1`. -/
theorem twisted_pair_identity {q β t : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hβ : β ≠ 0) {u v : R}
    (h : v * u = q • (u * v) + 1) :
    Q q β t u v * P q β t u v - q • (P q β t u v * Q q β t u v) = 1 := by
  have hyv : Y q u v * v = q⁻¹ • (v * Y q u v) := by
    rw [v_Y hq1 h, smul_smul, inv_mul_cancel₀ hq0, one_smul]
  exact core hq0 hq1 hβ (Y_u hq1 h) hyv (uv_eq (q := q) (u := u) (v := v) (K := K) (R := R))
    (vu_eq hq1 h)


/-- σ(v) = v - (1-q) u⁻² Y. -/
noncomputable def sv (q : K) (u ui v : R) : R := v - (1 - q) • (ui * (ui * Y q u v))

/-- The word `W_P ∈ K⟨u,v⟩` with `σ(P) = W_P` (displayed with `y = Y`). -/
noncomputable def Pword (q β t : K) (u v y : R) : R :=
  (β*(q^2*t - q*t - 1)/q) • y
    + (β*(q - 1)*(q + 1)/q) • (y * y)
    + (1 : K) • u
    + (β*t) • (u * y)
    + (β) • (u * (y * y))
    + (β*(q - 1)^2/q) • (v * y)

/-- The word `W_Q ∈ K⟨u,v⟩` with `σ(Q) = W_Q`. -/
noncomputable def Qword (q β t : K) (u v y : R) : R :=
  ((-β*q^2*t + β*q*t + β + q^4 - 2*q^3 + q^2)/(β*(q - 1))) • y
    + ((q + 1)*(q^2*t - q*t - 1)) • (y * y)
    + ((q - 1)*(q^2 + q + 1)) • (y * (y * y))
    + (q^2/β) • (u * y)
    + (q^2*t) • (u * (y * y))
    + (q^2) • (u * (y * (y * y)))
    + (1 : K) • v
    + ((q - 1)*(q^2*t - q*t - 1)) • (v * y)
    + ((q - 1)^2*(q^2 + q + 1)/q) • (v * (y * y))
    + ((q - 1)^3) • ((v * v) * y)

section letters

variable {q β t : K} {u ui y : R}

/-- σP = W_P, in the letters `u, ui = u⁻¹, y = Y` with `v = u⁻¹ (Y + θ)`. -/
lemma sigmaP_core (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hβ : β ≠ 0)
    (hu : u * ui = 1) (hu' : ui * u = 1)
    (hyu : y * u = q • (u * y)) (hyui : y * ui = q⁻¹ • (ui * y)) {v : R}
    (hv : v = ui * (y + theta q • (1 : R))) :
    u + β • ((t • u - q⁻¹ • (1 : R)) * ((1 - (1 - q) • ui) * y))
      + β • (u * ((1 - (1 - q) • ui) * y) ^ 2) = Pword q β t u v y := by
  subst hv
  have hyu' : ∀ z : R, y * (u * z) = q • (u * (y * z)) := fun z => by
    rw [← mul_assoc, hyu, smul_mul_assoc, mul_assoc]
  have hyui' : ∀ z : R, y * (ui * z) = q⁻¹ • (ui * (y * z)) := fun z => by
    rw [← mul_assoc, hyui, smul_mul_assoc, mul_assoc]
  have hc : ∀ z : R, u * (ui * z) = z := fun z => by rw [← mul_assoc, hu, one_mul]
  have hc' : ∀ z : R, ui * (u * z) = z := fun z => by rw [← mul_assoc, hu', one_mul]
  unfold Pword
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_add, add_mul, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add, smul_sub, smul_smul,
    hyu', hyu, hyui', hyui, hc, hc', hu, hu']
  have h1q : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  match_scalars <;> (try simp only [theta]) <;> (try field_simp) <;> (try ring)

/-- σQ = W_Q. -/
lemma sigmaQ_core (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hβ : β ≠ 0)
    (hu : u * ui = 1) (hu' : ui * u = 1)
    (hyu : y * u = q • (u * y)) (hyui : y * ui = q⁻¹ • (ui * y)) {v : R}
    (hv : v = ui * (y + theta q • (1 : R))) :
    (v - (1 - q) • (ui * (ui * y)))
      + (((-theta q - q * t) • (1 : R) + (q ^ 2 / β) • u) * ((1 - (1 - q) • ui) * y))
      + (((-(1 + q)) • (1 : R) + (q ^ 2 * t) • u) * ((1 - (1 - q) • ui) * y) ^ 2)
      + (q ^ 2) • (u * ((1 - (1 - q) • ui) * y) ^ 3) = Qword q β t u v y := by
  subst hv
  have hyu' : ∀ z : R, y * (u * z) = q • (u * (y * z)) := fun z => by
    rw [← mul_assoc, hyu, smul_mul_assoc, mul_assoc]
  have hyui' : ∀ z : R, y * (ui * z) = q⁻¹ • (ui * (y * z)) := fun z => by
    rw [← mul_assoc, hyui, smul_mul_assoc, mul_assoc]
  have hc : ∀ z : R, u * (ui * z) = z := fun z => by rw [← mul_assoc, hu, one_mul]
  have hc' : ∀ z : R, ui * (u * z) = z := fun z => by rw [← mul_assoc, hu', one_mul]
  unfold Qword
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_add, add_mul, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add, smul_sub, smul_smul,
    hyu', hyu, hyui', hyui, hc, hc', hu, hu']
  have h1q : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  have h1q' : (q - 1) ≠ 0 := sub_ne_zero.mpr hq1
  match_scalars <;> (try simp only [theta]) <;> (try field_simp) <;> (try ring)

end letters

section bridge

variable {q β t : K} {u ui v : R}

lemma Y_def (q : K) (u w : R) : Y q u w = u * w - theta q • (1 : R) := rfl

lemma ui_Y (hq1 : q ≠ 1) (hu : u * ui = 1) (hu' : ui * u = 1)
    (h : v * u = q • (u * v) + 1) : ui * Y q u v = q • (Y q u v * ui) := by
  have h1 := Y_u hq1 h
  have hc' : ∀ z : R, ui * (u * z) = z := fun z => by rw [← mul_assoc, hu', one_mul]
  calc ui * Y q u v = ui * (Y q u v * (u * ui)) := by rw [hu, mul_one]
    _ = ui * ((Y q u v * u) * ui) := by rw [mul_assoc (Y q u v) u ui]
    _ = q • (Y q u v * ui) := by
        rw [h1]
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, hc']

lemma Y_ui (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hu : u * ui = 1) (hu' : ui * u = 1)
    (h : v * u = q • (u * v) + 1) : Y q u v * ui = q⁻¹ • (ui * Y q u v) := by
  rw [ui_Y hq1 hu hu' h, smul_smul, inv_mul_cancel₀ hq0, one_smul]

lemma v_eq (hq1 : q ≠ 1) (hu' : ui * u = 1) :
    v = ui * (Y q u v + theta q • (1 : R)) := by
  rw [← uv_eq (q := q) (u := u) (v := v) (K := K) (R := R), ← mul_assoc, hu', one_mul]

lemma Y_sigma (hu : u * ui = 1) :
    Y q u (sv q u ui v) = (1 - (1 - q) • ui) * Y q u v := by
  have hc : ∀ z : R, u * (ui * z) = z := fun z => by rw [← mul_assoc, hu, one_mul]
  rw [Y_def]
  unfold sv
  rw [mul_sub, mul_smul_comm, hc, uv_eq (q := q) (u := u) (v := v) (K := K) (R := R)]
  simp only [sub_mul, smul_mul_assoc, one_mul]
  abel

/-- σ is a homomorphism: `σ(v) u = q u σ(v) + 1`. -/
lemma sigma_rel (hq1 : q ≠ 1) (hu : u * ui = 1) (hu' : ui * u = 1)
    (h : v * u = q • (u * v) + 1) :
    sv q u ui v * u = q • (u * sv q u ui v) + 1 := by
  have hc : ∀ z : R, u * (ui * z) = z := fun z => by rw [← mul_assoc, hu, one_mul]
  have hc' : ∀ z : R, ui * (u * z) = z := fun z => by rw [← mul_assoc, hu', one_mul]
  have h1 := Y_u hq1 h
  have e1 : (ui * (ui * Y q u v)) * u = q • (ui * Y q u v) := by
    rw [mul_assoc, mul_assoc, h1]
    simp only [mul_smul_comm, hc']
  unfold sv
  rw [sub_mul, smul_mul_assoc, e1, h, mul_sub, mul_smul_comm, hc]
  module

/-- **Paper, Theorem 1 (1), membership in `R_q`.**  σ(P) and σ(Q) equal explicit words in `u, v`. -/
theorem sigma_words (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hβ : β ≠ 0) (hu : u * ui = 1) (hu' : ui * u = 1)
    (h : v * u = q • (u * v) + 1) :
    P q β t u (sv q u ui v) = Pword q β t u v (Y q u v) ∧
    Q q β t u (sv q u ui v) = Qword q β t u v (Y q u v) := by
  have hv := v_eq (q := q) (u := u) (ui := ui) (v := v) hq1 hu'
  refine ⟨?_, ?_⟩
  · unfold P
    rw [Y_sigma hu]
    exact sigmaP_core hq0 hq1 hβ hu hu' (Y_u hq1 h) (Y_ui hq0 hq1 hu hu' h) hv
  · unfold Q
    rw [Y_sigma hu]
    have := sigmaQ_core (t := t) hq0 hq1 hβ hu hu' (Y_u hq1 h) (Y_ui hq0 hq1 hu hu' h) hv
    unfold sv
    exact this

/-- σ(P), σ(Q) again form a twisted pair (consistency: σ is a homomorphism). -/
theorem sigma_pair_identity (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hβ : β ≠ 0) (hu : u * ui = 1)
    (hu' : ui * u = 1) (h : v * u = q • (u * v) + 1) :
    Q q β t u (sv q u ui v) * P q β t u (sv q u ui v)
      - q • (P q β t u (sv q u ui v) * Q q β t u (sv q u ui v)) = 1 :=
  twisted_pair_identity hq0 hq1 hβ (sigma_rel hq1 hu hu' h)

end bridge

end TwistedPair

open TwistedPair in
#print axioms twisted_pair_identity
open TwistedPair in
#print axioms Y_u
open TwistedPair in
#print axioms v_Y
open TwistedPair in
#print axioms sigma_words
open TwistedPair in
#print axioms sigma_rel
open TwistedPair in
#print axioms sigma_pair_identity
