import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# The Z-argument of Theorem 2 (abstract form)

Paper: "A twisted unit pair of Y-degrees (2,3) in the two-chart quantum Weyl ring, and the sharp
degree three", proof of Theorem 2 (Proposition 3: it uses no degree hypothesis).

Trust boundary.  Modelled: an arbitrary ring `R` that is a `K`-algebra, with an element `Y` such that
 * (reg)  `Y` is left regular:  `Y * x = 0 → x = 0`;
 * (norm) `R * Y ⊆ Y * R`:  for every `x` there is `y` with `x * Y = Y * y`;
 * (sep)  `Y`-adically separated:  if `x ∈ Yⁿ R` for all `n` then `x = 0`.
These three facts hold in the paper's `D_q = K[u^±1][Y; τ]` (every element is uniquely `Σ f_j(u) Y^j`;
`Y u^{±1} = q^{±1} u^{±1} Y`), but this file does **not** prove that: `D_q` is not modelled here.
`π(P)` scalar is replaced by the hypothesis `P = c + Y P'` with a scalar `c ≠ 0`.
The conclusion `P Q = θ = Q P` (note: nothing is assumed about `Q`) is the statement used in Theorem 2 before the final step
"`P` is a unit of `A_q`, hence scalar" (units of `A_q` are scalars: not modelled).
-/

namespace ZArg

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

section
variable (Y : R)

lemma pow_reg (hreg : ∀ x : R, Y * x = 0 → x = 0) : ∀ (n : ℕ) (x : R), Y ^ n * x = 0 → x = 0 := by
  intro n
  induction n with
  | zero => intro x h; simpa using h
  | succ n ih =>
      intro x h
      apply ih
      apply hreg
      rw [← mul_assoc, ← pow_succ']
      exact h

lemma pow_norm (hnorm : ∀ x : R, ∃ y, x * Y = Y * y) :
    ∀ (n : ℕ) (x : R), ∃ y, x * Y ^ n = Y ^ n * y := by
  intro n
  induction n with
  | zero => intro x; exact ⟨x, by simp⟩
  | succ n ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      obtain ⟨z, hz⟩ := hnorm y
      refine ⟨z, ?_⟩
      calc x * Y ^ (n + 1) = (x * Y ^ n) * Y := by rw [pow_succ, mul_assoc]
        _ = Y ^ n * (y * Y) := by rw [hy, mul_assoc]
        _ = Y ^ n * (Y * z) := by rw [hz]
        _ = Y ^ (n + 1) * z := by rw [← mul_assoc, ← pow_succ]
end

/-- Core step: if `Z ∈ Y R` ... (the `Y`-adic induction), `P ∈ c + Y R` (`c ≠ 0`), `Z P = q P Z`,
`q ≠ 1`, then `Z = 0`.  (`Z ∈ Y R` is not needed separately: the induction starts at `n = 0`.) -/
theorem z_zero (q c : K) (hq : q ≠ 1) (hc : c ≠ 0) (Y P Z : R)
    (hreg : ∀ x : R, Y * x = 0 → x = 0)
    (hnorm : ∀ x : R, ∃ y, x * Y = Y * y)
    (hsep : ∀ x : R, (∀ n : ℕ, ∃ y, x = Y ^ n * y) → x = 0)
    (hP : ∃ P', P = c • (1 : R) + Y * P')
    (hrel : Z * P = q • (P * Z)) : Z = 0 := by
  obtain ⟨P', hP'⟩ := hP
  have hk : (c - q * c) ≠ 0 := by
    have : c - q * c = c * (1 - q) := by ring
    rw [this]
    exact mul_ne_zero hc (sub_ne_zero.mpr (Ne.symm hq))
  apply hsep
  intro n
  induction n with
  | zero => exact ⟨Z, by simp⟩
  | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨y1, hy1⟩ := hnorm y
      obtain ⟨P2, hP2⟩ := pow_norm Y hnorm n P'
      have l1 : (Y ^ n * y) * P = c • (Y ^ n * y) + Y ^ (n + 1) * (y1 * P') := by
        rw [hP', mul_add, mul_smul_comm, mul_one]
        congr 1
        calc Y ^ n * y * (Y * P') = Y ^ n * (y * Y) * P' := by simp only [mul_assoc]
          _ = Y ^ n * (Y * y1) * P' := by rw [hy1]
          _ = Y ^ (n + 1) * (y1 * P') := by rw [pow_succ]; simp only [mul_assoc]
      have l2 : P * (Y ^ n * y) = c • (Y ^ n * y) + Y ^ (n + 1) * (P2 * y) := by
        rw [hP', add_mul, smul_mul_assoc, one_mul]
        congr 1
        calc Y * P' * (Y ^ n * y) = Y * (P' * Y ^ n) * y := by simp only [mul_assoc]
          _ = Y * (Y ^ n * P2) * y := by rw [hP2]
          _ = Y ^ (n + 1) * (P2 * y) := by rw [pow_succ']; simp only [mul_assoc]
      have h : (c • (Y ^ n * y) + Y ^ (n + 1) * (y1 * P'))
          = q • (c • (Y ^ n * y) + Y ^ (n + 1) * (P2 * y)) := by
        rw [← l1, ← l2, ← hy]; exact hrel
      have h2 := sub_eq_zero.mpr h
      have e1 : Y ^ n * ((c - q * c) • y + Y * (y1 * P' - q • (P2 * y))) = 0 := by
        have : Y ^ n * ((c - q * c) • y + Y * (y1 * P' - q • (P2 * y)))
            = (c • (Y ^ n * y) + Y ^ (n + 1) * (y1 * P'))
              - q • (c • (Y ^ n * y) + Y ^ (n + 1) * (P2 * y)) := by
          rw [pow_succ, mul_add, mul_smul_comm, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, mul_smul_comm]
          simp only [mul_assoc, mul_smul_comm, mul_sub, mul_smul_comm]
          module
        rw [this]; exact h2
      have e2 := pow_reg Y hreg n _ e1
      refine ⟨-((c - q * c)⁻¹ • (y1 * P' - q • (P2 * y))), ?_⟩
      have e4 : (c - q * c) • y = -(Y * (y1 * P' - q • (P2 * y))) := eq_neg_of_add_eq_zero_left e2
      have e3 : y = Y * (-((c - q * c)⁻¹ • (y1 * P' - q • (P2 * y)))) := by
        calc y = (c - q * c)⁻¹ • ((c - q * c) • y) := by rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
          _ = Y * (-((c - q * c)⁻¹ • (y1 * P' - q • (P2 * y)))) := by
            rw [e4, smul_neg, mul_neg, mul_smul_comm]
      calc Z = Y ^ n * y := hy
        _ = Y ^ n * (Y * (-((c - q * c)⁻¹ • (y1 * P' - q • (P2 * y))))) := congrArg (fun t => Y ^ n * t) e3
        _ = Y ^ (n + 1) * (-((c - q * c)⁻¹ • (y1 * P' - q • (P2 * y)))) := by rw [← mul_assoc, ← pow_succ]

/-- Theorem 2, abstract form (paper, proof of Theorem 2, after Lemma 2; Proposition 3):
if `P = c + Y P'` with a scalar `c ≠ 0`, `θ (1 - q) = 1`, `q ≠ 1` and `Q P = q P Q + 1`,
then `P Q = θ` and `Q P = θ` (no hypothesis on `Q`). -/
theorem pair_core (q c θ : K) (hq : q ≠ 1) (hc : c ≠ 0)
    (hθ : θ * (1 - q) = 1) (Y P Q : R)
    (hreg : ∀ x : R, Y * x = 0 → x = 0)
    (hnorm : ∀ x : R, ∃ y, x * Y = Y * y)
    (hsep : ∀ x : R, (∀ n : ℕ, ∃ y, x = Y ^ n * y) → x = 0)
    (hP : ∃ P', P = c • (1 : R) + Y * P')
    (hrel : Q * P = q • (P * Q) + 1) : P * Q = θ • (1 : R) ∧ Q * P = θ • (1 : R) := by
  set Z := P * Q - θ • (1 : R) with hZdef
  have hzr : Z * P = q • (P * Z) := by
    have e : Z * P - q • (P * Z) = (1 - θ * (1 - q)) • P := by
      rw [hZdef, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, mul_assoc, hrel,
        mul_add, mul_smul_comm, mul_one]
      module
    rw [hθ, sub_self, zero_smul] at e
    exact sub_eq_zero.mp e
  have hZ0 : Z = 0 := z_zero q c hq hc Y P Z hreg hnorm hsep hP hzr
  have hPQ : P * Q = θ • (1 : R) := sub_eq_zero.mp hZ0
  refine ⟨hPQ, ?_⟩
  have h3 : (q * θ + 1) = θ := by linear_combination -hθ
  calc Q * P = q • (P * Q) + 1 := hrel
    _ = (q * θ) • (1 : R) + (1 : K) • (1 : R) := by rw [hPQ, smul_smul, one_smul]
    _ = (q * θ + 1) • (1 : R) := (add_smul _ _ _).symm
    _ = θ • (1 : R) := by rw [h3]

end ZArg

#print axioms ZArg.z_zero
#print axioms ZArg.pair_core
