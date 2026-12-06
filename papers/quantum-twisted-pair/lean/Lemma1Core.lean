import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Lemma 1 (membership): the algebraic core, and the first step of Theorem 2

Paper: "A twisted unit pair of Y-degrees (2,3) in the two-chart quantum Weyl ring, and the sharp
degree three", Section 1 (Lemma 1, its proof) and Section 3 (proof of Proposition 3 / Theorem 2, first line).

What is proved here, in an arbitrary associative algebra `R` over a field `K`, `q ≠ 0, 1`,
`θ = (1-q)⁻¹`, `Y := u v - θ`:

* `relation_of_Y`: if `u` has an inverse `ui` and `y u = q u y`, then `v := ui (y + θ)` satisfies
  `v u = q u v + 1`.  This is the first sentence of the proof of Lemma 1 ("the relation holds").
* `Y_u`, `v_eq`: conversely `v u = q u v + 1` implies `Y u = q u Y` and `v = ui (Y + θ)`.
* `v_pow` / `lemma1_core` (the induction in the proof of Lemma 1): `v^n = c_n • (ui^n * G n)` with
  `c_n = q^{-n(n-1)/2}` (`cc_eq`) and `G n = ∏_{i<n} (Y + θ q^i)`, defined by
  `G (n+1) = (Y + θ q^n) * G n` (the factors commute, so this is the paper's `G_n`).
  Hence `u^i v^j = c_j u^{i-j} G_j(Y)` (`lemma1_core`).
* `pi_product`: for an algebra map `φ` to a commutative algebra, `Q P = q P Q + 1` gives
  `φ(P) φ(Q) = θ` (first line of the proofs of Proposition 3 and Theorem 2 with `φ = π`).

NOT modelled (hand proofs in the paper, unchanged): the ring `D_q = K[u^{±1}][Y;τ]` itself, the
independence of the images (injectivity), the description of their span at each level
(`G_j ∈ G_k K[Y]`, the "iff" criterion), `σ`, and `R_q`.  So this file covers the identity behind
Lemma 1, not the membership criterion.
-/

namespace Lemma1Core

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

/-- `θ = 1/(1-q)`. -/
noncomputable def theta (q : K) : K := (1 - q)⁻¹

lemma theta_mul {q : K} (hq1 : q ≠ 1) : theta q * (1 - q) = 1 := by
  have : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  unfold theta; field_simp

lemma q_theta {q : K} (hq1 : q ≠ 1) : q * theta q + 1 = theta q := by
  have h := theta_mul hq1
  linear_combination -h

/-- `Y = u v - θ`. -/
noncomputable def Y (q : K) (u v : R) : R := u * v - (theta q) • (1 : R)

/-- `Y u = q u Y` (Section 1). -/
lemma Y_u {q : K} {u v : R} (hq1 : q ≠ 1) (h : v * u = q • (u * v) + 1) :
    Y q u v * u = q • (u * Y q u v) := by
  have ht := q_theta hq1
  unfold Y
  calc (u * v - theta q • (1 : R)) * u = u * (v * u) - theta q • u := by
        simp [sub_mul, mul_assoc]
    _ = q • (u * (u * v - theta q • (1 : R))) := by
        rw [h]
        simp only [mul_add, mul_smul_comm, mul_sub, mul_one, smul_sub, smul_add, mul_assoc]
        match_scalars <;> first | ring1 | linear_combination ht

/-- `v = u⁻¹ (Y + θ)`. -/
lemma v_eq {q : K} {u ui v : R} (hui : ui * u = 1) :
    v = ui * (Y q u v + (theta q) • (1 : R)) := by
  unfold Y
  rw [sub_add_cancel, ← mul_assoc, hui, one_mul]

/-- First sentence of the proof of Lemma 1: if `y u = q u y` then `v := u⁻¹ (y + θ)` satisfies
`v u = q u v + 1`. -/
lemma relation_of_Y {q : K} (hq1 : q ≠ 1) {u ui y : R} (hu : u * ui = 1) (hui : ui * u = 1)
    (hY : y * u = q • (u * y)) :
    (ui * (y + (theta q) • (1 : R))) * u
      = q • (u * (ui * (y + (theta q) • (1 : R)))) + 1 := by
  have h1 : (ui * (y + (theta q) • (1 : R))) * u = q • y + (theta q) • (1 : R) := by
    have e : (ui * (y + (theta q) • (1 : R))) * u = ui * (y * u) + (theta q) • (ui * u) := by
      simp [mul_add, add_mul, mul_assoc]
    rw [e, hY, mul_smul_comm, ← mul_assoc, hui, one_mul]
  have h2 : u * (ui * (y + (theta q) • (1 : R))) = y + (theta q) • (1 : R) := by
    rw [← mul_assoc, hu, one_mul]
  have ht := q_theta hq1
  rw [h1, h2]
  calc q • y + (theta q) • (1 : R) = q • y + (q * theta q + 1) • (1 : R) := by rw [ht]
    _ = q • (y + (theta q) • (1 : R)) + 1 := by
        rw [add_smul, one_smul, smul_add, smul_smul]; abel

/-- `c_n = q^{-n(n-1)/2}`, as the recursion `c_{n+1} = c_n q^{-n}`. -/
noncomputable def cc (q : K) : ℕ → K
  | 0 => 1
  | n + 1 => cc q n * (q⁻¹) ^ n

lemma cc_eq (q : K) (n : ℕ) : cc q n = (q⁻¹) ^ (∑ i ∈ Finset.range n, i) := by
  induction n with
  | zero => simp [cc]
  | succ n ih => rw [Finset.sum_range_succ, pow_add, ← ih]; rfl

/-- `G_n(Y) = ∏_{i<n} (Y + θ q^i)`, built as `G_{n+1} = (Y + θ q^n) G_n`. -/
noncomputable def G (q : K) (y : R) : ℕ → R
  | 0 => 1
  | n + 1 => (y + (theta q * q ^ n) • (1 : R)) * G q y n

section core

variable {q : K} {u ui y : R}

lemma y_ui (hq0 : q ≠ 0) (hu : u * ui = 1) (hui : ui * u = 1) (hY : y * u = q • (u * y)) :
    y * ui = q⁻¹ • (ui * y) := by
  have h1 : ui * y = q • (y * ui) := by
    calc ui * y = ui * y * (u * ui) := by rw [hu, mul_one]
      _ = ui * (y * u) * ui := by simp only [mul_assoc]
      _ = ui * (q • (u * y)) * ui := by rw [hY]
      _ = q • (y * ui) := by
        rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc ui u y, hui, one_mul]
  rw [h1, smul_smul, inv_mul_cancel₀ hq0, one_smul]

lemma y_ui_pow (hq0 : q ≠ 0) (hu : u * ui = 1) (hui : ui * u = 1) (hY : y * u = q • (u * y))
    (n : ℕ) : y * ui ^ n = (q⁻¹) ^ n • (ui ^ n * y) := by
  have hyui := y_ui hq0 hu hui hY
  induction n with
  | zero => simp
  | succ n ih =>
    calc y * ui ^ (n + 1) = (y * ui) * ui ^ n := by rw [pow_succ', mul_assoc]
      _ = q⁻¹ • (ui * (y * ui ^ n)) := by rw [hyui, smul_mul_assoc, mul_assoc]
      _ = q⁻¹ • (ui * ((q⁻¹) ^ n • (ui ^ n * y))) := by rw [ih]
      _ = (q⁻¹) ^ (n + 1) • (ui ^ (n + 1) * y) := by
        rw [mul_smul_comm, smul_smul, pow_succ' (q⁻¹) n, pow_succ' ui n, mul_assoc]

/-- The induction of Lemma 1: `(u⁻¹ (y + θ))^n = c_n u⁻ⁿ G_n(y)`. -/
theorem v_pow (hq0 : q ≠ 0) (hu : u * ui = 1) (hui : ui * u = 1) (hY : y * u = q • (u * y))
    (n : ℕ) :
    (ui * (y + (theta q) • (1 : R))) ^ n = cc q n • (ui ^ n * G q y n) := by
  have hpow := y_ui_pow hq0 hu hui hY
  induction n with
  | zero => simp [cc, G]
  | succ n ih =>
    have key : (y + (theta q) • (1 : R)) * ui ^ n
        = (q⁻¹) ^ n • (ui ^ n * (y + (theta q * q ^ n) • (1 : R))) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hpow n,
        smul_add, smul_smul]
      have hqn : (q⁻¹) ^ n * q ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq0, one_pow]
      match_scalars <;> first | ring1 | (linear_combination (-(theta q)) * hqn) | (linear_combination (theta q) * hqn)
    rw [pow_succ', ih]
    calc (ui * (y + (theta q) • (1 : R))) * (cc q n • (ui ^ n * G q y n))
        = cc q n • (ui * (((y + (theta q) • (1 : R)) * ui ^ n) * G q y n)) := by
          simp only [mul_smul_comm, mul_assoc]
      _ = cc q n • (ui * (((q⁻¹) ^ n • (ui ^ n * (y + (theta q * q ^ n) • (1 : R))))
            * G q y n)) := by rw [key]
      _ = (cc q n * (q⁻¹) ^ n) • (ui ^ (n + 1) * G q y (n + 1)) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, pow_succ', G]

end core

/-- **Lemma 1, the closed formula** (paper, proof of Lemma 1): in any `K`-algebra with an inverse `ui`
of `u` and `v u = q u v + 1`, `v^n = c_n u⁻ⁿ G_n(Y)` and `u^i v^j = c_j u^i u⁻ʲ G_j(Y)` with `Y = u v - θ`. -/
theorem lemma1_core {q : K} {u ui v : R} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hu : u * ui = 1)
    (hui : ui * u = 1) (h : v * u = q • (u * v) + 1) (n i : ℕ) :
    v ^ n = cc q n • (ui ^ n * G q (Y q u v) n) ∧
    u ^ i * v ^ n = cc q n • (u ^ i * ui ^ n * G q (Y q u v) n) := by
  have hv := v_pow hq0 hu hui (Y_u hq1 h) n
  rw [← v_eq hui] at hv
  refine ⟨hv, ?_⟩
  rw [hv, mul_smul_comm, mul_assoc]

/-- First line of the proofs of Proposition 3 and Theorem 2: an algebra map to a commutative
algebra sends a twisted pair `Q P = q P Q + 1` to a pair with `φ(P) φ(Q) = θ`. -/
theorem pi_product {S : Type*} [CommRing S] [Algebra K S] (φ : R →ₐ[K] S) {q : K} (hq1 : q ≠ 1)
    {P Q : R} (h : Q * P = q • (P * Q) + 1) : φ P * φ Q = theta q • (1 : S) := by
  have h1 : φ Q * φ P = q • (φ P * φ Q) + 1 := by
    simpa [map_mul, map_add, map_smul] using congrArg φ h
  rw [mul_comm (φ Q) (φ P)] at h1
  have hX : (1 - q) • (φ P * φ Q) = 1 := by
    rw [sub_smul, one_smul]
    exact (sub_eq_iff_eq_add').mpr h1
  calc φ P * φ Q = (theta q * (1 - q)) • (φ P * φ Q) := by rw [theta_mul hq1, one_smul]
    _ = theta q • ((1 - q) • (φ P * φ Q)) := by rw [mul_smul]
    _ = theta q • (1 : S) := by rw [hX]

end Lemma1Core

#print axioms Lemma1Core.relation_of_Y
#print axioms Lemma1Core.v_pow
#print axioms Lemma1Core.lemma1_core
#print axioms Lemma1Core.cc_eq
#print axioms Lemma1Core.pi_product
