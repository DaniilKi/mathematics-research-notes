import Banach
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.RingTheory.SimpleRing.Defs
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Extension: Euler pairs `[G,X] = X` and simple rings with no Banach image

Hardening pass extension (revised manuscript, Theorem 8 / Remark 6.4).  This is the case `p(z) = z`
of `banach_criterion`; since `p(0) = 0` no corner trick is needed.

* `euler_nilpotent` : if `[G,X] = X` in a ring `S` and `φ : S → B0` is a ring homomorphism (additive
  and multiplicative; no linearity, continuity or unit) into a complex Banach algebra, then
  `φ (X^n) = 0` for some `n > 0`.
* `no_banach_image_euler` : if moreover `S` is a simple ring and `X` is not nilpotent, then `φ = 0`.

Not modelled: nothing beyond the statement (`B0` is an arbitrary non-unital complex Banach algebra:
`NonUnitalNormedRing`, `NormedSpace ℂ`, `IsScalarTower`, `SMulCommClass`, `CompleteSpace`).
Instances of the hypotheses on `S` (the Weyl algebra, `U(sl2)/(Ω - c)`) are NOT proved here.
-/

open Polynomial

namespace BanachSimple

section Euler
variable {B0 : Type*} [NonUnitalNormedRing B0] [NormedSpace ℂ B0] [IsScalarTower ℂ B0 B0]
  [SMulCommClass ℂ B0 B0] [CompleteSpace B0]
variable {S : Type*} [Ring S]

theorem euler_nilpotent (φ : S →ₙ+* B0) (X G : S) (hXG : G * X - X * G = X) :
    ∃ n : ℕ, 0 < n ∧ φ (X ^ n) = 0 := by
  set L : B0 →L[ℂ] B0 →L[ℂ] B0 := ContinuousLinearMap.mul ℂ B0 with hL
  set ψ : S → (B0 →L[ℂ] B0) := fun x => L (φ x) with hψ
  have ψ_mul : ∀ x y, ψ (x * y) = ψ x * ψ y := by
    intro x y; ext z; simp [hψ, hL, mul_assoc]
  have ψ_sub : ∀ x y, ψ (x - y) = ψ x - ψ y := by intro x y; simp [hψ]
  have hrel : ψ G * ψ X - ψ X * ψ G = aeval (ψ X) (Polynomial.X : ℂ[X]) := by
    rw [aeval_X, ← ψ_mul, ← ψ_mul, ← ψ_sub, hXG]
  have hcop : IsCoprime (Polynomial.X : ℂ[X]) (derivative (Polynomial.X : ℂ[X])) := by
    rw [derivative_X]; exact isCoprime_one_right
  obtain ⟨n, hn, hnil⟩ := banach_criterion (Polynomial.X : ℂ[X]) hcop (ψ G) (ψ X) hrel
  rw [aeval_X] at hnil
  refine ⟨n, hn, ?_⟩
  have hpowψ : ∀ m : ℕ, ψ (X ^ (m + 1)) = (ψ X) ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ X (m + 1), ψ_mul, ih, pow_succ (ψ X) (m + 1)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : ψ (X ^ (m + 1)) = 0 := by rw [hpowψ]; exact hnil
  have h1 := congrArg (fun F : B0 →L[ℂ] B0 => F (φ 1)) h0
  simp only [hψ, hL, ContinuousLinearMap.mul_apply', ContinuousLinearMap.zero_apply] at h1
  rw [← map_mul, mul_one] at h1
  exact h1

theorem no_banach_image_euler [IsSimpleRing S] (X G : S) (hXG : G * X - X * G = X)
    (hX : ∀ n : ℕ, 0 < n → X ^ n ≠ 0) (φ : S →ₙ+* B0) : φ = 0 := by
  obtain ⟨n, hn, hφ⟩ := euler_nilpotent φ X G hXG
  have hmem : X ^ n ∈ TwoSidedIdeal.ker φ := by
    rw [TwoSidedIdeal.mem_ker]; exact hφ
  have htop : TwoSidedIdeal.ker φ = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top (TwoSidedIdeal.ker φ) with h | h
    · exfalso
      rw [h] at hmem
      exact hX n hn ((TwoSidedIdeal.mem_bot S).mp hmem)
    · exact h
  have h1 : φ 1 = 0 := by
    have : (1 : S) ∈ TwoSidedIdeal.ker φ := by rw [htop]; trivial
    simpa [TwoSidedIdeal.mem_ker] using this
  ext x
  have : φ x = φ 1 * φ x := by rw [← map_mul, one_mul]
  rw [this, h1, zero_mul]; rfl

end Euler
end BanachSimple

#print axioms BanachSimple.euler_nilpotent
#print axioms BanachSimple.no_banach_image_euler
