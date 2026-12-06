import Banach
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.RingTheory.SimpleRing.Defs
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Extension (Theorem 8' of the revised note): simple rings with a pair `[g,x] = p(x)`, `p` squarefree

Let `S` be a ring, `x g ∈ S` with `g x - x g = p(x)` where `p ∈ ℤ[z]` is non-constant and, as a complex
polynomial, coprime to its derivative (all complex roots simple).  Let `φ : S → B0` be ANY ring
homomorphism (additive, multiplicative; no linearity, continuity or unit) into a non-unital complex
Banach algebra.  Then `φ (p(x)^n) = 0` for some `n > 0` (`criterion_nilpotent`).  If `S` is a simple
ring and `p(x)` is not nilpotent, then `φ = 0` (`no_banach_image_squarefree`).

Integer coefficients are essential for ring homomorphisms (a ring homomorphism does not commute with
complex scalars); for `ℂ`-algebra homomorphisms the same proof works for `p ∈ ℂ[z]`, not formalised here.
Specialisations: `p = z` (Euler.lean), `p = z^2 - 4` (Theorem 1).
Not modelled: instances of `S` (no simple ring is constructed here).
-/

open Polynomial

namespace BanachSimple

/-- `p(x)` for an integer polynomial `p` and an element `x` of a ring. -/
noncomputable def pS {S : Type*} [Ring S] (p : ℤ[X]) (x : S) : S := p.eval₂ (Int.castRingHom S) x

section Crit
variable {S : Type*} [Ring S] {B0 : Type*} [NonUnitalNormedRing B0] [NormedSpace ℂ B0]
  [IsScalarTower ℂ B0 B0] [SMulCommClass ℂ B0 B0] [CompleteSpace B0]

theorem criterion_nilpotent (φ : S →ₙ+* B0) (x g : S) (p : ℤ[X])
    (hp : IsCoprime (p.map (Int.castRingHom ℂ)) (derivative (p.map (Int.castRingHom ℂ))))
    (hdeg : 0 < (p.map (Int.castRingHom ℂ)).degree)
    (hxg : g * x - x * g = pS p x) : ∃ n : ℕ, 0 < n ∧ φ ((pS p x) ^ n) = 0 := by
  obtain ⟨lam, hlam⟩ := Complex.exists_root hdeg
  set L : B0 →L[ℂ] B0 →L[ℂ] B0 := ContinuousLinearMap.mul ℂ B0 with hL
  set ψ : S → (B0 →L[ℂ] B0) := fun y => L (φ y) with hψ
  have ψ_mul : ∀ y z, ψ (y * z) = ψ y * ψ z := by
    intro y z; ext w; simp [hψ, hL, mul_assoc]
  have ψ_add : ∀ y z, ψ (y + z) = ψ y + ψ z := by intro y z; simp only [hψ, map_add]
  have ψ_sub : ∀ y z, ψ (y - z) = ψ y - ψ z := by intro y z; simp only [hψ, map_sub]
  have ψ_zsmul : ∀ (n : ℤ) y, ψ (n • y) = n • ψ y := by
    intro n y; simp only [hψ, map_zsmul]
  set P : B0 →L[ℂ] B0 := ψ 1 with hP
  have hP1 : ∀ y, P * ψ y = ψ y := fun y => by rw [hP, ← ψ_mul, one_mul]
  have hP2 : ∀ y, ψ y * P = ψ y := fun y => by rw [hP, ← ψ_mul, mul_one]
  have hPP : P * P = P := hP1 1
  set Q : B0 →L[ℂ] B0 := 1 - P with hQ
  have hQ1 : ∀ y, Q * ψ y = 0 := fun y => by rw [hQ, sub_mul, one_mul, hP1, sub_self]
  have hQ2 : ∀ y, ψ y * Q = 0 := fun y => by rw [hQ, mul_sub, mul_one, hP2, sub_self]
  have hQQ : Q * Q = Q := by
    rw [hQ]; simp only [mul_sub, sub_mul, one_mul, mul_one, hPP]; abel
  set h' : B0 →L[ℂ] B0 := ψ x + lam • Q with hh'
  have hpow : ∀ n : ℕ, h' ^ n = ψ (x ^ n) + lam ^ n • Q := by
    intro n
    induction n with
    | zero => simp [hQ, hP]
    | succ n ih =>
      rw [pow_succ h' n, ih, pow_succ x n, ψ_mul, hh']
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hQ1, hQ2, hQQ, smul_zero,
        add_zero, zero_add, smul_smul]
      rw [pow_succ' lam n]
  have hr0 : eval lam (p.map (Int.castRingHom ℂ)) = 0 := hlam.eq_zero
  have hpoly : ∀ q : ℤ[X], aeval h' (q.map (Int.castRingHom ℂ))
      = ψ (pS q x) + (eval lam (q.map (Int.castRingHom ℂ))) • Q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q r hq hr =>
      rw [Polynomial.map_add, map_add, hq, hr]
      simp only [pS, eval₂_add, ψ_add, eval_add, add_smul]
      abel
    | monomial n a =>
      rw [Polynomial.map_monomial, aeval_monomial, eval_monomial]
      simp only [pS, eval₂_monomial]
      rw [hpow n, ← Algebra.smul_def]
      have e1 : (Int.castRingHom S) a * x ^ n = a • x ^ n := by simp [zsmul_eq_mul]
      rw [e1, ψ_zsmul]
      simp only [eq_intCast, smul_add, smul_smul]
      rw [Int.cast_smul_eq_zsmul ℂ a]
  have hrel : ψ g * h' - h' * ψ g = aeval h' (p.map (Int.castRingHom ℂ)) := by
    rw [hpoly p, hr0, zero_smul, add_zero]
    have e : ψ (g * x - x * g) = ψ (pS p x) := by rw [hxg]
    rw [ψ_sub, ψ_mul, ψ_mul] at e
    rw [hh']
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hQ1, hQ2, smul_zero, add_zero]
    exact e
  obtain ⟨n, hn, hnil⟩ := banach_criterion (p.map (Int.castRingHom ℂ)) hp (ψ g) h' hrel
  rw [hpoly p, hr0, zero_smul, add_zero] at hnil
  refine ⟨n, hn, ?_⟩
  have hpowψ : ∀ (y : S) (m : ℕ), ψ (y ^ (m + 1)) = (ψ y) ^ (m + 1) := by
    intro y m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ y (m + 1), ψ_mul, ih, pow_succ (ψ y) (m + 1)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : ψ ((pS p x) ^ (m + 1)) = 0 := by rw [hpowψ]; exact hnil
  have h1 := congrArg (fun F : B0 →L[ℂ] B0 => F (φ 1)) h0
  simp only [hψ, hL, ContinuousLinearMap.mul_apply', ContinuousLinearMap.zero_apply] at h1
  rw [← map_mul, mul_one] at h1
  exact h1

theorem no_banach_image_squarefree [IsSimpleRing S] (x g : S) (p : ℤ[X])
    (hp : IsCoprime (p.map (Int.castRingHom ℂ)) (derivative (p.map (Int.castRingHom ℂ))))
    (hdeg : 0 < (p.map (Int.castRingHom ℂ)).degree)
    (hxg : g * x - x * g = pS p x) (hx : ∀ n : ℕ, 0 < n → (pS p x) ^ n ≠ 0)
    (φ : S →ₙ+* B0) : φ = 0 := by
  obtain ⟨n, hn, hφ⟩ := criterion_nilpotent φ x g p hp hdeg hxg
  have hmem : (pS p x) ^ n ∈ TwoSidedIdeal.ker φ := by
    rw [TwoSidedIdeal.mem_ker]; exact hφ
  have htop : TwoSidedIdeal.ker φ = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top (TwoSidedIdeal.ker φ) with h | h
    · exfalso
      rw [h] at hmem
      exact hx n hn ((TwoSidedIdeal.mem_bot S).mp hmem)
    · exact h
  have h1 : φ 1 = 0 := by
    have : (1 : S) ∈ TwoSidedIdeal.ker φ := by rw [htop]; trivial
    simpa [TwoSidedIdeal.mem_ker] using this
  ext y
  have : φ y = φ 1 * φ y := by rw [← map_mul, one_mul]
  rw [this, h1, zero_mul]; rfl

end Crit

end BanachSimple

#print axioms BanachSimple.criterion_nilpotent
#print axioms BanachSimple.no_banach_image_squarefree
