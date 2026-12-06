import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Lemma 2 (level / Y-degree count) in "level data" form

Paper: "A twisted unit pair of Y-degrees (2,3) in the two-chart quantum Weyl ring, and the sharp
degree three", Lemma 2 (Section 3).

Trust boundary.  An element `L = Σ c_{l,j} u^l Y^j` of `D_q` is modelled by its finitely supported
coefficient family `c : ℤ × ℕ →₀ K` (level `l`, Y-exponent `j`).  We do NOT model the ring
`D_q`, its multiplication, `A_q`, or `R_q`; we model exactly the two ingredients the proof of Lemma 2
uses:
 * the level-`m` coefficient of `L` is the polynomial `level c m = Σ_j c_{m,j} Y^j`;
 * the level-`m` coefficient of `σ L` is `sigLevel s c m = Σ_{(l,j)} c_{l,j} [w^{l-m}] s_j · Y^j`
   where `σ(u^l Y^j) = u^l s_j(u^{-1}) Y^j`, `s_j = ∏_{i<j}(1 - ε q^{-i} w)`; only `deg s_j = j`
   and `[w^j] s_j ≠ 0` are used (and for the actual `s_j` they are proved below, `sigmaMult`);
 * the membership criterion of Lemma 1 (only the direction "in `A_q` ⇒ `G_k ∣ g_{-k}`"),
   taken as the hypotheses `hL`, `hσ`, with `G n` any family with `deg G_n = n`, `G_n(0) ≠ 0`
   (for the paper `G_n = ∏_{i<n}(Y + θ q^i)`, proved below to have these properties: `Gpaper`).
Conclusion: some term of `L` has `Y`-exponent `≥ 2k+1`, i.e. `Y`-degree `≥ 2k+1`.
-/

open Polynomial

namespace Lemma2

variable {K : Type*} [Field K]

/-- level-`m` coefficient of `L`: `Σ_j c_{m,j} Y^j`. -/
noncomputable def level (c : ℤ × ℕ →₀ K) (m : ℤ) : K[X] :=
  ∑ x ∈ c.support, if x.1 = m then C (c x) * X ^ x.2 else 0

/-- coefficient of `w^r` in `s_j` (zero for negative `r`). -/
noncomputable def cf (s : ℕ → K[X]) (j : ℕ) (r : ℤ) : K :=
  if 0 ≤ r then (s j).coeff r.toNat else 0

/-- level-`m` coefficient of `σ L`. -/
noncomputable def sigLevel (s : ℕ → K[X]) (c : ℤ × ℕ →₀ K) (m : ℤ) : K[X] :=
  ∑ x ∈ c.support, C (c x * cf s x.2 (x.1 - m)) * X ^ x.2

lemma level_coeff (c : ℤ × ℕ →₀ K) (m : ℤ) (j : ℕ) : (level c m).coeff j = c (m, j) := by
  classical
  unfold level
  rw [finset_sum_coeff]
  by_cases h : (m, j) ∈ c.support
  · rw [Finset.sum_eq_single_of_mem (m, j) h]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro x hx hne
      by_cases h1 : x.1 = m
      · have h2 : x.2 ≠ j := fun h2 => hne (Prod.ext h1 h2)
        simp [h1, coeff_C_mul, coeff_X_pow, Ne.symm h2]
      · simp [h1]
  · have h0 : c (m, j) = 0 := by simpa using h
    rw [h0]
    apply Finset.sum_eq_zero
    intro x hx
    by_cases h1 : x.1 = m
    · have h2 : x.2 ≠ j := fun h2 => h (by rw [← h1, ← h2]; exact hx)
      simp [h1, coeff_C_mul, coeff_X_pow, Ne.symm h2]
    · simp [h1]

section
variable (s : ℕ → K[X]) (hs : ∀ j, (s j).natDegree = j ∧ (s j).coeff j ≠ 0)
include hs

/-- coefficient formula for the level of `σ L` at the minimal value `m0 ≤ l - j`. -/
lemma sigLevel_coeff (c : ℤ × ℕ →₀ K) (m0 : ℤ)
    (hmin : ∀ x ∈ c.support, m0 ≤ x.1 - (x.2 : ℤ)) (j : ℕ) :
    (sigLevel s c m0).coeff j = c (m0 + j, j) * (s j).coeff j := by
  classical
  unfold sigLevel
  rw [finset_sum_coeff]
  -- key: terms with x.2 = j and x ≠ (m0 + j, j) vanish
  have key : ∀ x ∈ c.support, x ≠ (m0 + j, j) → x.2 = j → cf s x.2 (x.1 - m0) = 0 := by
    intro x hx hne h2
    have h3 := hmin x hx
    have h4 : x.1 ≠ m0 + j := fun h => hne (Prod.ext h h2)
    have h5 : (j : ℤ) < x.1 - m0 := by rw [h2] at h3; omega
    unfold cf
    rw [if_pos (by omega)]
    apply coeff_eq_zero_of_natDegree_lt
    rw [h2, (hs j).1]
    omega
  by_cases h : (m0 + j, j) ∈ c.support
  · rw [Finset.sum_eq_single_of_mem (m0 + j, j) h]
    · simp only [coeff_C_mul, coeff_X_pow, if_true]
      unfold cf
      rw [if_pos (by simp)]
      have : ((m0 + j) - m0 : ℤ).toNat = j := by omega
      simp [this]
    · intro x hx hne
      by_cases h2 : x.2 = j
      · rw [key x hx hne h2]; simp
      · simp only [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm h2), mul_zero]
  · have h0 : c (m0 + j, j) = 0 := by simpa using h
    rw [h0, zero_mul]
    apply Finset.sum_eq_zero
    intro x hx
    by_cases h2 : x.2 = j
    · have hne : x ≠ (m0 + j, j) := fun e => h (e ▸ hx)
      rw [key x hx hne h2]; simp
    · simp only [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm h2), mul_zero]

variable (G : ℕ → K[X]) (hG : ∀ n, (G n).natDegree = n ∧ (G n).coeff 0 ≠ 0)
include hG

/-- **Lemma 2** (level data form). -/
theorem lemma2 (c : ℤ × ℕ →₀ K) (k : ℕ) (hk : 1 ≤ k)
    (hlow : ∀ x ∈ c.support, -(k : ℤ) ≤ x.1)
    (hex : ∃ x ∈ c.support, x.1 = -(k : ℤ))
    (hL : ∀ n : ℕ, 1 ≤ n → G n ∣ level c (-(n : ℤ)))
    (hσ : ∀ n : ℕ, 1 ≤ n → G n ∣ sigLevel s c (-(n : ℤ))) :
    ∃ x ∈ c.support, 2 * k + 1 ≤ x.2 := by
  classical
  obtain ⟨x0, hx0, hx0l⟩ := hex
  -- Step 1: the level -k part is nonzero, divisible by G k, so has a term with Y-exponent >= k
  have hx0c : c x0 ≠ 0 := Finsupp.mem_support_iff.mp hx0
  have hne : level c (-(k : ℤ)) ≠ 0 := by
    intro h
    have := level_coeff c (-(k : ℤ)) x0.2
    rw [h, coeff_zero] at this
    apply hx0c
    have e : x0 = (-(k : ℤ), x0.2) := Prod.ext hx0l rfl
    rw [e]; exact this.symm
  have hdeg : k ≤ (level c (-(k : ℤ))).natDegree := by
    have := natDegree_le_of_dvd (hL k hk) hne
    rwa [(hG k).1] at this
  set j0 := (level c (-(k : ℤ))).natDegree with hj0
  have hj0c : c (-(k : ℤ), j0) ≠ 0 := by
    rw [← level_coeff]
    exact fun h => hne (leadingCoeff_eq_zero.mp h)
  have hj0s : (-(k : ℤ), j0) ∈ c.support := Finsupp.mem_support_iff.mpr hj0c
  -- Step 2: the minimal value of l - j
  set T := c.support.image (fun x : ℤ × ℕ => x.1 - (x.2 : ℤ)) with hT
  have hTne : T.Nonempty := ⟨_, Finset.mem_image_of_mem _ hj0s⟩
  set m0 := T.min' hTne with hm0
  have hmin : ∀ x ∈ c.support, m0 ≤ x.1 - (x.2 : ℤ) := fun x hx =>
    Finset.min'_le T _ (Finset.mem_image_of_mem _ hx)
  have hm0le : m0 ≤ -(k : ℤ) - j0 := hmin _ hj0s
  obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp (Finset.min'_mem T hTne)
  -- p = level of sigma L at m0
  obtain ⟨p, hp⟩ : ∃ p, p = sigLevel s c m0 := ⟨_, rfl⟩
  have hcoef : ∀ j : ℕ, p.coeff j = c (m0 + (j : ℤ), j) * (s j).coeff j := fun j => by
    rw [hp]; exact sigLevel_coeff s hs c m0 hmin j
  -- p ≠ 0
  have hyc : c y ≠ 0 := Finsupp.mem_support_iff.mp hy
  have hpne : p ≠ 0 := by
    intro h
    have := hcoef y.2
    rw [h, coeff_zero] at this
    have e : (m0 + (y.2 : ℤ), y.2) = y := Prod.ext (by simp only; omega) rfl
    rw [e] at this
    rcases mul_eq_zero.mp this.symm with h1 | h1
    · exact hyc h1
    · exact (hs y.2).2 h1
  -- X ∣ p
  have hXp : X ∣ p := by
    rw [X_dvd_iff]
    have := hcoef 0
    rw [this]
    have h0 : c (m0 + ((0 : ℕ) : ℤ), 0) = 0 := by
      by_contra hc
      have hs0 : (m0 + ((0 : ℕ) : ℤ), 0) ∈ c.support := Finsupp.mem_support_iff.mpr hc
      have := hlow _ hs0
      simp only at this
      omega
    rw [h0, zero_mul]
  -- G n ∣ p with n = -m0
  have hn : 2 * k ≤ (-m0).toNat := by omega
  have hGp : G (-m0).toNat ∣ p := by
    have := hσ (-m0).toNat (by omega)
    have e : -(((-m0).toNat : ℕ) : ℤ) = m0 := by omega
    rw [e, ← hp] at this
    exact this
  have hcop : IsCoprime (X : K[X]) (G (-m0).toNat) := by
    rw [(Polynomial.irreducible_X (R := K)).coprime_iff_not_dvd, X_dvd_iff]
    exact (hG _).2
  have hdiv : X * G (-m0).toNat ∣ p := hcop.mul_dvd hXp hGp
  have hGne : G (-m0).toNat ≠ 0 := fun h => (hG (-m0).toNat).2 (by rw [h]; simp)
  have hdeg2 := natDegree_le_of_dvd hdiv hpne
  rw [natDegree_X_mul hGne, (hG _).1] at hdeg2
  -- p has a nonzero coefficient at its degree J, which gives a support element with Y-exponent J
  set J := p.natDegree with hJ
  have hJc : p.coeff J ≠ 0 := fun h => hpne (leadingCoeff_eq_zero.mp h)
  rw [hcoef J] at hJc
  have hcJ : c (m0 + (J : ℤ), J) ≠ 0 := fun h => hJc (by rw [h, zero_mul])
  refine ⟨(m0 + (J : ℤ), J), Finsupp.mem_support_iff.mpr hcJ, ?_⟩
  simp only
  omega

end

/-- the paper's `σ` multipliers `s_j(w) = ∏_{i<j} (1 - ε q^{-i} w)`: degree `j`, coefficient `[w^j] ≠ 0`
when `ε ≠ 0`, `q ≠ 0`. -/
noncomputable def sigmaMult (q : K) (j : ℕ) : K[X] :=
  ∏ i ∈ Finset.range j, (1 - C ((1 - q) * (q ^ i)⁻¹) * X)

lemma sigmaMult_spec (q : K) (hq : q ≠ 0) (hq1 : q ≠ 1) (j : ℕ) :
    (sigmaMult q j).natDegree = j ∧ (sigmaMult q j).coeff j ≠ 0 := by
  have hfac : ∀ i ∈ Finset.range j, (1 - C ((1 - q) * (q ^ i)⁻¹) * X : K[X]).natDegree = 1 := by
    intro i _
    have ha : ((1 - q) * (q ^ i)⁻¹) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (Ne.symm hq1)) (inv_ne_zero (pow_ne_zero _ hq))
    have : (1 - C ((1 - q) * (q ^ i)⁻¹) * X : K[X]) = C (-((1 - q) * (q ^ i)⁻¹)) * X + C 1 := by
      simp [sub_eq_add_neg]; ring
    rw [this]
    exact natDegree_linear (by simpa using ha)
  have hne : ∀ i ∈ Finset.range j, (1 - C ((1 - q) * (q ^ i)⁻¹) * X : K[X]) ≠ 0 := by
    intro i hi h
    have := hfac i hi
    rw [h] at this
    simp at this
  have hdeg : (sigmaMult q j).natDegree = j := by
    unfold sigmaMult
    rw [natDegree_prod _ _ hne, Finset.sum_congr rfl hfac]
    simp
  refine ⟨hdeg, ?_⟩
  have hlc : (sigmaMult q j).leadingCoeff ≠ 0 := by
    have : sigmaMult q j ≠ 0 := by
      unfold sigmaMult
      exact Finset.prod_ne_zero_iff.mpr hne
    exact leadingCoeff_ne_zero.mpr this
  rw [leadingCoeff, hdeg] at hlc
  exact hlc

/-- the paper's `G_n = ∏_{i<n} (Y + θ q^i)` has degree `n` and `G_n(0) ≠ 0` when `θ ≠ 0`, `q ≠ 0`. -/
noncomputable def Gpaper (q : K) (n : ℕ) : K[X] :=
  ∏ i ∈ Finset.range n, (X + C ((1 - q)⁻¹ * q ^ i))

lemma Gpaper_spec (q : K) (hq : q ≠ 0) (hq1 : q ≠ 1) (n : ℕ) :
    (Gpaper q n).natDegree = n ∧ (Gpaper q n).coeff 0 ≠ 0 := by
  have hm : ∀ i ∈ Finset.range n, (X + C ((1 - q)⁻¹ * q ^ i) : K[X]).Monic :=
    fun i _ => monic_X_add_C _
  constructor
  · unfold Gpaper
    rw [natDegree_prod_of_monic _ _ hm, Finset.sum_congr rfl (fun i _ => natDegree_X_add_C ((1 - q)⁻¹ * q ^ i))]
    simp
  · unfold Gpaper
    rw [coeff_zero_eq_eval_zero, eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simp only [eval_add, eval_X, eval_C, zero_add]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr (Ne.symm hq1))) (pow_ne_zero _ hq)

/-- **Lemma 2 for the paper's `G_n` and `σ`**: instance of `lemma2`. -/
theorem lemma2_paper (q : K) (hq : q ≠ 0) (hq1 : q ≠ 1)
    (c : ℤ × ℕ →₀ K) (k : ℕ) (hk : 1 ≤ k)
    (hlow : ∀ x ∈ c.support, -(k : ℤ) ≤ x.1)
    (hex : ∃ x ∈ c.support, x.1 = -(k : ℤ))
    (hL : ∀ n : ℕ, 1 ≤ n → Gpaper q n ∣ level c (-(n : ℤ)))
    (hσ : ∀ n : ℕ, 1 ≤ n → Gpaper q n ∣ sigLevel (sigmaMult q) c (-(n : ℤ))) :
    ∃ x ∈ c.support, 2 * k + 1 ≤ x.2 :=
  lemma2 (sigmaMult q) (fun j => sigmaMult_spec q hq hq1 j) (Gpaper q)
    (fun n => Gpaper_spec q hq hq1 n) c k hk hlow hex hL hσ

end Lemma2

#print axioms Lemma2.lemma2
#print axioms Lemma2.sigmaMult_spec
#print axioms Lemma2.Gpaper_spec
#print axioms Lemma2.lemma2_paper
