import Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Real Banach algebras: the criterion `[g,h] = p(h)` over `R`

Real copy of the Banach step of `Banach.lean` (paper: Lemma 4, Theorem 5, Corollary 6 for REAL unital
Banach algebras, `p` with real coefficients).  The Leibniz lemmas are reused from `Banach.lean`.
The one change: the spectral radius (complex only) is replaced by a Neumann series for a power:
`n! ||x^n|| <= M^n` gives `||x^n|| < 1` for some `n`, so `1 - x^n` is a unit, so `1 - x` is a unit.
Not modelled: nothing beyond the statement (real normed ring + `NormedAlgebra R` + complete;
`||1|| = 1` is NOT assumed).
-/

open Polynomial Finset

namespace BanachSimpleR
open BanachSimple

section Banach
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

def adR (h : B) : AddMonoid.End B :=
  AddMonoidHom.mk' (fun x => h * x - x * h) (by intro a b; noncomm_ring)

lemma adR_apply (h x : B) : adR h x = h * x - x * h := rfl

lemma adR_leib (h : B) : ∀ x y, adR h (x * y) = adR h x * y + x * adR h y := by
  intro x y; simp only [adR_apply]; noncomm_ring

lemma adR_norm (h : B) : ∀ (n : ℕ) (x : B), ‖(adR h ^ n) x‖ ≤ (2 * ‖h‖) ^ n * ‖x‖ := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [hs_pow, adR_apply]
    calc ‖h * (adR h ^ n) x - (adR h ^ n) x * h‖
        ≤ ‖h * (adR h ^ n) x‖ + ‖(adR h ^ n) x * h‖ := norm_sub_le _ _
      _ ≤ ‖h‖ * ‖(adR h ^ n) x‖ + ‖(adR h ^ n) x‖ * ‖h‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖h‖ * ‖(adR h ^ n) x‖ := by ring
      _ ≤ 2 * ‖h‖ * ((2 * ‖h‖) ^ n * ‖x‖) := by gcongr; exact ih x
      _ = (2 * ‖h‖) ^ (n + 1) * ‖x‖ := by ring

/-- Kleinecke-Shirokov, quantitative form: if `[h,[h,g]] = 0` and `c = [h,g]` then
`n! ‖c^n‖ ≤ (2‖h‖‖g‖)^n`. -/
lemma ks_bound (h g c : B) (hc : h * g - g * h = c) (hcc : h * c - c * h = 0) (n : ℕ)
    (hn : 0 < n) : (n.factorial : ℝ) * ‖c ^ n‖ ≤ (2 * ‖h‖ * ‖g‖) ^ n := by
  have hdg : adR h g = c := by rw [adR_apply]; exact hc
  have h2 : adR h (adR h g) = 0 := by rw [hdg, adR_apply]; exact hcc
  have top := ks_top (adR h) (adR_leib h) g h2 n
  rw [hdg] at top
  have e1 : ‖(adR h ^ n) (g ^ n)‖ = n.factorial * ‖c ^ n‖ := by
    rw [top, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul]
    simp
  have e2 := adR_norm h n (g ^ n)
  have e3 : ‖g ^ n‖ ≤ ‖g‖ ^ n := norm_pow_le' g hn
  calc (n.factorial : ℝ) * ‖c ^ n‖ = ‖(adR h ^ n) (g ^ n)‖ := e1.symm
    _ ≤ (2 * ‖h‖) ^ n * ‖g ^ n‖ := e2
    _ ≤ (2 * ‖h‖) ^ n * ‖g‖ ^ n := by gcongr
    _ = (2 * ‖h‖ * ‖g‖) ^ n := (mul_pow _ _ _).symm

variable [CompleteSpace B]

/-- real version: if `n! ‖x^n‖ ≤ M^n` for all `n>0` then `1 - x` is a unit (Neumann series for a power). -/
lemma isUnit_of_factorial_boundR (x : B) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ n : ℕ, 0 < n → (n.factorial : ℝ) * ‖x ^ n‖ ≤ M ^ n) :
    IsUnit (1 - x) := by
  have hev := (FloorSemiring.tendsto_pow_div_factorial_atTop M).eventually
    (gt_mem_nhds (zero_lt_one' ℝ))
  obtain ⟨n, hn2, hn1⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  have hnpos : 0 < n := hn1
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h1 : M ^ n < n.factorial := by
    rw [div_lt_one hfac] at hn2; exact hn2
  have h3 : ‖x ^ n‖ < 1 := by
    have := hx n hnpos
    by_contra hcon
    push_neg at hcon
    have : (n.factorial : ℝ) * 1 ≤ n.factorial * ‖x ^ n‖ := by gcongr
    linarith
  have hu : IsUnit (1 - x ^ n) := IsUnit.one_sub_of_norm_lt_one h3
  have hprod : (1 - x) * ∑ i ∈ Finset.range n, x ^ i = 1 - x ^ n := mul_neg_geom_sum x n
  have hc : Commute (1 - x) (∑ i ∈ Finset.range n, x ^ i) := by
    refine Commute.sum_right _ _ _ (fun i _ => ?_)
    exact ((Commute.one_left (x ^ i)).sub_left ((Commute.refl x).pow_right i))
  rw [← hprod] at hu
  exact (hc.isUnit_mul_iff.mp hu).1

lemma comm_pow (g x y : B) (hxy : g * x - x * g = y) (hc : x * y = y * x) (n : ℕ) :
    g * x ^ (n + 1) - x ^ (n + 1) * g = (n + 1) • (x ^ n * y) := by
  induction n with
  | zero => simpa using hxy
  | succ n ih =>
    have e : g * x ^ (n + 1 + 1) - x ^ (n + 1 + 1) * g
        = (g * x ^ (n + 1) - x ^ (n + 1) * g) * x + x ^ (n + 1) * (g * x - x * g) := by
      noncomm_ring
    have e2 : (x ^ n * y) * x = x ^ (n + 1) * y := by
      rw [mul_assoc, ← hc, ← mul_assoc, ← pow_succ]
    rw [e, ih, hxy, smul_mul_assoc, e2, ← succ_nsmul]

lemma aeval_commute (h : B) (p q : ℝ[X]) : Commute (aeval h p) (aeval h q) := by
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul, mul_comm]

lemma comm_aeval (g h T : B) (hT : g * h - h * g = T) (hhT : h * T = T * h) (q : ℝ[X]) :
    g * aeval h q - aeval h q * g = aeval h (derivative q) * T := by
  induction q using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, derivative_C, map_zero, zero_mul]
    rw [Algebra.commutes, sub_self]
  | add p q hp hq =>
    simp only [map_add, derivative_add, mul_add, add_mul]
    rw [← hp, ← hq]
    abel
  | monomial n a _ =>
    have hm : aeval h (C a * X ^ (n + 1)) = a • h ^ (n + 1) := by
      simp [Algebra.smul_def]
    have hd : derivative (C a * X ^ (n + 1) : ℝ[X]) = C (a * ((n + 1 : ℕ) : ℝ)) * X ^ n := by
      rw [derivative_C_mul_X_pow]; simp
    have hd2 : aeval h (C (a * ((n + 1 : ℕ) : ℝ)) * X ^ n) = (a * ((n + 1 : ℕ) : ℝ)) • h ^ n := by
      simp [Algebra.smul_def]
    rw [hm, hd, hd2, mul_smul_comm, smul_mul_assoc, ← smul_sub, comm_pow g h T hT hhT n,
      smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- THE CRITERION (new core of Theorem 1): `[g,h] = p(h)` with `p` coprime to `p'` forces `p(h)` nilpotent. -/
theorem banach_criterion (p : ℝ[X]) (hp : IsCoprime p (derivative p)) (g h : B)
    (hgh : g * h - h * g = aeval h p) : ∃ n : ℕ, 0 < n ∧ (aeval h p) ^ n = 0 := by
  set T := aeval h p with hTdef
  have hhT : h * T = T * h := by
    have := aeval_commute h Polynomial.X p
    rw [aeval_X] at this
    exact this
  -- Kleinecke-Shirokov bound for `T = [h, -g]`
  set M : ℝ := 2 * ‖h‖ * ‖g‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have hT1 : h * (-g) - (-g) * h = T := by rw [← hgh]; noncomm_ring
  have hT2 : h * T - T * h = 0 := by rw [hhT, sub_self]
  have hKS : ∀ n : ℕ, 0 < n → (n.factorial : ℝ) * ‖T ^ n‖ ≤ M ^ n := by
    intro n hn
    have := ks_bound h (-g) T hT1 hT2 n hn
    rwa [norm_neg] at this
  obtain ⟨a, b, hab⟩ := hp
  have hab' : aeval h a * T + aeval h b * aeval h (derivative p) = 1 := by
    have := congrArg (aeval h) hab
    simpa [map_add, map_mul] using this
  -- U = 1 - a(h) T is a unit
  have hU : IsUnit (1 - aeval h a * T) := by
    have hx : ∀ n : ℕ, 0 < n →
        (n.factorial : ℝ) * ‖(aeval h a * T) ^ n‖ ≤ (‖aeval h a‖ * M) ^ n := by
      intro n hn
      have hc : Commute (aeval h a) T := aeval_commute h a p
      rw [hc.mul_pow]
      calc (n.factorial : ℝ) * ‖aeval h a ^ n * T ^ n‖
          ≤ n.factorial * (‖aeval h a ^ n‖ * ‖T ^ n‖) := by gcongr; exact norm_mul_le _ _
        _ ≤ n.factorial * (‖aeval h a‖ ^ n * ‖T ^ n‖) := by gcongr; exact norm_pow_le' _ hn
        _ = ‖aeval h a‖ ^ n * ((n.factorial : ℝ) * ‖T ^ n‖) := by ring
        _ ≤ ‖aeval h a‖ ^ n * M ^ n := by gcongr; exact hKS n hn
        _ = (‖aeval h a‖ * M) ^ n := (mul_pow _ _ _).symm
    have := isUnit_of_factorial_boundR (aeval h a * T) (‖aeval h a‖ * M) (by positivity) hx
    simpa using this
  obtain ⟨Uu, hUu⟩ := hU
  set bh := aeval h b
  set P' := aeval h (derivative p)
  have hbP : bh * P' = 1 - aeval h a * T := by rw [← hab']; abel
  -- commutator identities
  have hgT : g * T - T * g = P' * T := comm_aeval g h T hgh hhT p
  have hTy : T * (P' * T) = (P' * T) * T := by
    have hc : Commute P' T := aeval_commute h _ p
    rw [← mul_assoc, ← hc.eq, mul_assoc]
  have key : ∀ n : ℕ, bh * (g * T ^ (n + 1) - T ^ (n + 1) * g) = (n + 1) • ((1 - aeval h a * T) * T ^ (n + 1)) := by
    intro n
    rw [comm_pow g T (P' * T) hgT hTy n, mul_smul_comm]
    congr 1
    have hc : Commute P' T := aeval_commute h _ p
    have hcomm' : T ^ n * (P' * T) = P' * T ^ (n + 1) := by
      rw [← mul_assoc, ← (hc.pow_right n).eq, mul_assoc, ← pow_succ]
    rw [hcomm', ← mul_assoc, hbP]
  -- conclude
  set K : ℝ := 2 * ‖(↑Uu⁻¹ : B)‖ * ‖bh‖ * ‖g‖ with hK
  obtain ⟨n, hn⟩ := exists_nat_gt K
  have hn1 : K < ((n + 1 : ℕ) : ℝ) := by
    have : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact lt_trans hn this
  have e1 : (n + 1) • T ^ (n + 1)
      = (↑Uu⁻¹ : B) * (bh * (g * T ^ (n + 1) - T ^ (n + 1) * g)) := by
    rw [key n, ← hUu, mul_smul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  have hnorm : ((n + 1 : ℕ) : ℝ) * ‖T ^ (n + 1)‖ ≤ K * ‖T ^ (n + 1)‖ := by
    have e2 : ‖(n + 1) • T ^ (n + 1)‖ = ((n + 1 : ℕ) : ℝ) * ‖T ^ (n + 1)‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
    rw [← e2, e1]
    calc ‖(↑Uu⁻¹ : B) * (bh * (g * T ^ (n + 1) - T ^ (n + 1) * g))‖
        ≤ ‖(↑Uu⁻¹ : B)‖ * ‖bh * (g * T ^ (n + 1) - T ^ (n + 1) * g)‖ := norm_mul_le _ _
      _ ≤ ‖(↑Uu⁻¹ : B)‖ * (‖bh‖ * ‖g * T ^ (n + 1) - T ^ (n + 1) * g‖) := by
          gcongr; exact norm_mul_le _ _
      _ ≤ ‖(↑Uu⁻¹ : B)‖ * (‖bh‖ * (‖g‖ * ‖T ^ (n + 1)‖ + ‖T ^ (n + 1)‖ * ‖g‖)) := by
          gcongr
          calc ‖g * T ^ (n + 1) - T ^ (n + 1) * g‖
              ≤ ‖g * T ^ (n + 1)‖ + ‖T ^ (n + 1) * g‖ := norm_sub_le _ _
            _ ≤ _ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = K * ‖T ^ (n + 1)‖ := by rw [hK]; ring
  have hzero : ‖T ^ (n + 1)‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖T ^ (n + 1)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    exact lt_irrefl _ (lt_of_lt_of_le (mul_lt_mul_of_pos_right hn1 hpos) hnorm)
  exact ⟨n + 1, Nat.succ_pos n, norm_eq_zero.mp hzero⟩

/-- Core of Theorem 1: `[g,h] = h^2 - 4` implies `(h^2-4)` nilpotent (any complex Banach algebra). -/
theorem banach_quadratic (g h : B) (hgh : g * h - h * g = h * h - 4) :
    ∃ n : ℕ, 0 < n ∧ (h * h - 4) ^ n = 0 := by
  have hsep : Polynomial.Separable (X ^ 2 - C (4 : ℝ)) :=
    Polynomial.separable_X_pow_sub_C (4 : ℝ) (by norm_num) (by norm_num)
  have e : aeval h (X ^ 2 - C (4 : ℝ)) = h * h - 4 := by
    simp [pow_two]
    try exact map_ofNat (algebraMap ℝ B) 4
  have := banach_criterion (X ^ 2 - C (4 : ℝ)) (by exact hsep) g h (by rw [e]; exact hgh)
  rwa [e] at this

end Banach
end BanachSimpleR

#print axioms BanachSimpleR.ks_bound
#print axioms BanachSimpleR.isUnit_of_factorial_boundR
#print axioms BanachSimpleR.banach_criterion
#print axioms BanachSimpleR.banach_quadratic
