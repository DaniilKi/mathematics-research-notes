import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Basic

/-!
# The Banach-algebra step (Kleinecke-Shirokov and the criterion `[g,h] = p(h)`)

Paper statements: Lemma 4 (Kleinecke-Shirokov, with the proof of the paper), and the core of
Theorem 1 in the simplified form of this hardening pass:

  `banach_criterion`: in a complex Banach algebra (unital; `NormedRing` + `NormedAlgebra C` +
  `CompleteSpace`), if `g h - h g = p(h)` with `p` a polynomial coprime to its derivative,
  then `p(h)` is nilpotent.
  `banach_quadratic`: the case `p = z^2 - 4`: `g h - h g = h^2 - 4` implies `(h^2-4)^n = 0`.

Not modelled: nothing beyond the statement (arbitrary complex Banach algebra with submultiplicative
norm; `‖1‖ = 1` is NOT assumed).
-/

open Polynomial Finset

namespace BanachSimple

section Leibniz
variable {R : Type*} [Ring R]

lemma hs_pow (d : AddMonoid.End R) (k : ℕ) (z : R) : (d ^ (k + 1)) z = d ((d ^ k) z) := by
  rw [pow_succ']; rfl

lemma hs2_pow (d : AddMonoid.End R) (k : ℕ) (z : R) : (d ^ (k + 1)) z = (d ^ k) (d z) := by
  rw [pow_succ]; rfl

lemma leibniz (d : AddMonoid.End R) (hd : ∀ x y, d (x * y) = d x * y + x * d y) (n : ℕ) (x y : R) :
    (d ^ n) (x * y) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((d ^ ij.1) x * (d ^ ij.2) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : ∀ ij ∈ antidiagonal n, d (n.choose ij.1 • ((d ^ ij.1) x * (d ^ ij.2) y))
        = n.choose ij.1 • ((d ^ (ij.1 + 1)) x * (d ^ ij.2) y)
          + n.choose ij.1 • ((d ^ ij.1) x * (d ^ (ij.2 + 1)) y) := by
      intro ij _
      rw [map_nsmul, hd, ← hs_pow, ← hs_pow, smul_add]
    have key := Finset.sum_antidiagonal_choose_succ_nsmul (fun i j => (d ^ i) x * (d ^ j) y) n
    beta_reduce at key
    rw [hs_pow, ih, map_sum, key, Finset.sum_congr rfl step, Finset.sum_add_distrib, add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun ij hij => ?_)
    rw [mem_antidiagonal] at hij
    rw [Nat.choose_symm_of_eq_add hij.symm]

lemma d_one (d : AddMonoid.End R) (hd : ∀ x y, d (x * y) = d x * y + x * d y) : d 1 = 0 := by
  have h := hd 1 1
  simp only [mul_one, one_mul] at h
  exact add_left_cancel (a := d 1) (by rw [add_zero]; exact h.symm)

/-- general vanishing: if `d^(N+1) g = 0` then `d^k (g^n) = 0` as soon as `N*n < k`. -/
lemma vanish_N (d : AddMonoid.End R) (hd : ∀ x y, d (x * y) = d x * y + x * d y) (g : R) (N : ℕ)
    (hN : (d ^ (N + 1)) g = 0) : ∀ n k, N * n < k → (d ^ k) (g ^ n) = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [pow_zero, hs2_pow, d_one d hd, map_zero]
  | succ n ih =>
    intro k hk
    rw [pow_succ, leibniz d hd]
    apply Finset.sum_eq_zero
    intro ij hij
    rw [mem_antidiagonal] at hij
    by_cases hj : N + 1 ≤ ij.2
    · obtain ⟨j', hj'⟩ : ∃ j', ij.2 = j' + (N + 1) := ⟨ij.2 - (N + 1), by omega⟩
      have : (d ^ ij.2) g = 0 := by
        rw [hj', pow_add]
        show (d ^ j') ((d ^ (N + 1)) g) = 0
        rw [hN, map_zero]
      rw [this, mul_zero, smul_zero]
    · have : N * n < ij.1 := by
        have : N * (n + 1) = N * n + N := by ring
        omega
      rw [ih ij.1 this, zero_mul, smul_zero]

/-- recursion for the top term: `d^(N(n+1)) (g^(n+1)) = C(N(n+1),N) • (d^(Nn)(g^n) * d^N g)`. -/
lemma top_succ (d : AddMonoid.End R) (hd : ∀ x y, d (x * y) = d x * y + x * d y) (g : R) (N : ℕ)
    (hN : (d ^ (N + 1)) g = 0) (n : ℕ) :
    (d ^ (N * (n + 1))) (g ^ (n + 1)) =
      (N * (n + 1)).choose N • ((d ^ (N * n)) (g ^ n) * (d ^ N) g) := by
  rw [pow_succ g n, leibniz d hd, Finset.sum_eq_single (N * n, N)]
  · have e : (N * (n + 1)).choose (N * n) = (N * (n + 1)).choose N :=
      Nat.choose_symm_of_eq_add (by ring)
    show (N * (n + 1)).choose (N * n) • _ = _
    rw [e]
  · intro ij hij hne
    rw [mem_antidiagonal] at hij
    by_cases hj : N + 1 ≤ ij.2
    · obtain ⟨j', hj'⟩ : ∃ j', ij.2 = j' + (N + 1) := ⟨ij.2 - (N + 1), by omega⟩
      have : (d ^ ij.2) g = 0 := by
        rw [hj', pow_add]
        show (d ^ j') ((d ^ (N + 1)) g) = 0
        rw [hN, map_zero]
      rw [this, mul_zero, smul_zero]
    · have hlt : N * n < ij.1 := by
        have : N * (n + 1) = N * n + N := by ring
        by_contra hcon
        apply hne
        have h1 : ij.1 = N * n := by omega
        have h2 : ij.2 = N := by omega
        exact Prod.ext h1 h2
      rw [vanish_N d hd g N hN n ij.1 hlt, zero_mul, smul_zero]
  · intro hn
    exact absurd (mem_antidiagonal.mpr (by simp; ring)) hn

lemma ks_top (d : AddMonoid.End R) (hd : ∀ x y, d (x * y) = d x * y + x * d y) (g : R)
    (h2 : d (d g) = 0) : ∀ n, (d ^ n) (g ^ n) = n.factorial • (d g) ^ n := by
  have hN : (d ^ (1 + 1)) g = 0 := by
    rw [hs2_pow, pow_one, h2]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have := top_succ d hd g 1 hN n
    simp only [one_mul, pow_one] at this
    rw [this, Nat.choose_one_right, ih, smul_mul_assoc, ← mul_smul, Nat.factorial_succ, pow_succ]

end Leibniz

section Banach
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

def ad (h : B) : AddMonoid.End B :=
  AddMonoidHom.mk' (fun x => h * x - x * h) (by intro a b; noncomm_ring)

lemma ad_apply (h x : B) : ad h x = h * x - x * h := rfl

lemma ad_leib (h : B) : ∀ x y, ad h (x * y) = ad h x * y + x * ad h y := by
  intro x y; simp only [ad_apply]; noncomm_ring

lemma ad_norm (h : B) : ∀ (n : ℕ) (x : B), ‖(ad h ^ n) x‖ ≤ (2 * ‖h‖) ^ n * ‖x‖ := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [hs_pow, ad_apply]
    calc ‖h * (ad h ^ n) x - (ad h ^ n) x * h‖
        ≤ ‖h * (ad h ^ n) x‖ + ‖(ad h ^ n) x * h‖ := norm_sub_le _ _
      _ ≤ ‖h‖ * ‖(ad h ^ n) x‖ + ‖(ad h ^ n) x‖ * ‖h‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖h‖ * ‖(ad h ^ n) x‖ := by ring
      _ ≤ 2 * ‖h‖ * ((2 * ‖h‖) ^ n * ‖x‖) := by gcongr; exact ih x
      _ = (2 * ‖h‖) ^ (n + 1) * ‖x‖ := by ring

/-- Kleinecke-Shirokov, quantitative form: if `[h,[h,g]] = 0` and `c = [h,g]` then
`n! ‖c^n‖ ≤ (2‖h‖‖g‖)^n`. -/
lemma ks_bound (h g c : B) (hc : h * g - g * h = c) (hcc : h * c - c * h = 0) (n : ℕ)
    (hn : 0 < n) : (n.factorial : ℝ) * ‖c ^ n‖ ≤ (2 * ‖h‖ * ‖g‖) ^ n := by
  have hdg : ad h g = c := by rw [ad_apply]; exact hc
  have h2 : ad h (ad h g) = 0 := by rw [hdg, ad_apply]; exact hcc
  have top := ks_top (ad h) (ad_leib h) g h2 n
  rw [hdg] at top
  have e1 : ‖(ad h ^ n) (g ^ n)‖ = n.factorial * ‖c ^ n‖ := by
    rw [top, ← Nat.cast_smul_eq_nsmul ℂ, norm_smul]
    simp
  have e2 := ad_norm h n (g ^ n)
  have e3 : ‖g ^ n‖ ≤ ‖g‖ ^ n := norm_pow_le' g hn
  calc (n.factorial : ℝ) * ‖c ^ n‖ = ‖(ad h ^ n) (g ^ n)‖ := e1.symm
    _ ≤ (2 * ‖h‖) ^ n * ‖g ^ n‖ := e2
    _ ≤ (2 * ‖h‖) ^ n * ‖g‖ ^ n := by gcongr
    _ = (2 * ‖h‖ * ‖g‖) ^ n := (mul_pow _ _ _).symm

variable [CompleteSpace B]

/-- if `n! ‖x^n‖ ≤ M^n` for all `n>0` then `k - x` is a unit for every `k ≠ 0`. -/
lemma isUnit_of_factorial_bound (x : B) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ n : ℕ, 0 < n → (n.factorial : ℝ) * ‖x ^ n‖ ≤ M ^ n) (k : ℂ) (hk : k ≠ 0) :
    IsUnit (algebraMap ℂ B k - x) := by
  have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hev := (FloorSemiring.tendsto_pow_div_factorial_atTop (M / ‖k‖)).eventually
    (gt_mem_nhds (zero_lt_one' ℝ))
  obtain ⟨n, hn2, hn1⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  have hnpos : 0 < n := hn1
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h1 : (M / ‖k‖) ^ n < n.factorial := by
    rw [div_lt_one hfac] at hn2; exact hn2
  have h2 : M ^ n < n.factorial * ‖k‖ ^ n := by
    rw [div_pow, div_lt_iff₀ (pow_pos hkpos n)] at h1
    linarith
  have h3 : ‖x ^ n‖ < ‖k‖ ^ n := by
    have := hx n hnpos
    by_contra hcon
    push_neg at hcon
    have : (n.factorial : ℝ) * ‖k‖ ^ n ≤ n.factorial * ‖x ^ n‖ := by gcongr
    linarith
  have h4 : ‖x ^ n‖₊ < ‖k‖₊ ^ n := by
    rw [← NNReal.coe_lt_coe]; simpa using h3
  have h5 : spectralRadius ℂ x < ‖k‖₊ := by
    by_contra hcon
    push_neg at hcon
    have a1 : ((‖k‖₊ : ENNReal)) ^ n ≤ (spectralRadius ℂ x) ^ n :=
      pow_le_pow_left₀ (by positivity) hcon n
    have a2 : (spectralRadius ℂ x) ^ n ≤ spectralRadius ℂ (x ^ n) :=
      spectrum.spectralRadius_pow_le x n (by omega)
    have a3 : spectralRadius ℂ (x ^ n) ≤ ‖x ^ n‖₊ := spectralRadius_le_nnnorm _
    have a4 : (‖x ^ n‖₊ : ENNReal) < ((‖k‖₊ ^ n : NNReal) : ENNReal) := by exact_mod_cast h4
    rw [ENNReal.coe_pow] at a4
    exact absurd (lt_of_le_of_lt (a1.trans (a2.trans a3)) a4) (lt_irrefl _)
  exact spectrum.mem_resolventSet_of_spectralRadius_lt h5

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

lemma aeval_commute (h : B) (p q : ℂ[X]) : Commute (aeval h p) (aeval h q) := by
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul, mul_comm]

lemma comm_aeval (g h T : B) (hT : g * h - h * g = T) (hhT : h * T = T * h) (q : ℂ[X]) :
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
    have hd : derivative (C a * X ^ (n + 1) : ℂ[X]) = C (a * ((n + 1 : ℕ) : ℂ)) * X ^ n := by
      rw [derivative_C_mul_X_pow]; simp
    have hd2 : aeval h (C (a * ((n + 1 : ℕ) : ℂ)) * X ^ n) = (a * ((n + 1 : ℕ) : ℂ)) • h ^ n := by
      simp [Algebra.smul_def]
    rw [hm, hd, hd2, mul_smul_comm, smul_mul_assoc, ← smul_sub, comm_pow g h T hT hhT n,
      smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

/-- THE CRITERION (new core of Theorem 1): `[g,h] = p(h)` with `p` coprime to `p'` forces `p(h)` nilpotent. -/
theorem banach_criterion (p : ℂ[X]) (hp : IsCoprime p (derivative p)) (g h : B)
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
    have := isUnit_of_factorial_bound (aeval h a * T) (‖aeval h a‖ * M) (by positivity) hx 1
      one_ne_zero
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
      rw [← Nat.cast_smul_eq_nsmul ℂ, norm_smul, Complex.norm_natCast]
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
  have hsep : Polynomial.Separable (X ^ 2 - C (4 : ℂ)) :=
    Polynomial.separable_X_pow_sub_C (4 : ℂ) (by norm_num) (by norm_num)
  have e : aeval h (X ^ 2 - C (4 : ℂ)) = h * h - 4 := by
    simp [pow_two]
    try exact map_ofNat (algebraMap ℂ B) 4
  have := banach_criterion (X ^ 2 - C (4 : ℂ)) (by exact hsep) g h (by rw [e]; exact hgh)
  rwa [e] at this

end Banach
end BanachSimple

#print axioms BanachSimple.ks_bound
#print axioms BanachSimple.isUnit_of_factorial_bound
#print axioms BanachSimple.banach_criterion
#print axioms BanachSimple.banach_quadratic
