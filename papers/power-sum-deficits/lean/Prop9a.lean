import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Multiset.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Power-sum deficits: Proposition 9(a)  (Prop9a.lean)

Paper: "Deficits of consecutive power-sum fibres" (D. Kiselev, 6 Dec 2026), Proposition 9(a):
for odd `m >= 3` the fibre of `pi_{3,m}` over `y = (0,2,0)` contains exactly `(m+1)/2` points of depth 1,
namely `{0, a, -a}` with `a^(m+1) = 1`, and no other point of positive depth; `D = m(m+1)/2 = L_2`.

Model.  A *point* is a `Multiset ℂ` of cardinality 3 (an unordered triple); `psum P j = (P.map (· ^ j)).sum`.
`S m` is the set of points of the fibre over `y = (p_m, p_{m+1}, p_{m+2}) = (0, 2, 0)` that contain a zero
(= the points of positive depth).

Statements formalised:
* `S_eq`      : `S m = { {0,a,-a} : a^(m+1) = 1 }`  (all positive-depth points of the fibre; this includes
                the claim that there are no points of depth 2 or 3).
* `depth_one` : every point of `S m` has depth exactly 1 (`count 0 = 1`).
* `ncard_S`   : `(S m).ncard = (m+1)/2`  (uses the number of `(m+1)`-th roots of unity in ℂ).
* `deficit`   : `m * ((m+1)/2) = C(m+1, 2) = L_2`, i.e. `D = b_1 L_1 = L_2` with `L_1 = m`, `L_2 = C(m+1,2)`.

Not modelled: scheme structure (local length `L_1 = m` of each point is Theorem 1(b), not formalised);
points of depth 0 of the fibre (they are not claimed here); the field is ℂ (the paper's `K` is any
algebraically closed field of characteristic 0; the count of roots of unity is the same).
-/

open Finset
open scoped Classical

namespace PSD9

/-- `j`-th power sum of a multiset of complex numbers. -/
def psum (P : Multiset ℂ) (j : ℕ) : ℂ := (P.map (· ^ j)).sum

/-- Points of positive depth in the fibre of `pi_{3,m}` over `(0,2,0)`. -/
def S (m : ℕ) : Set (Multiset ℂ) :=
  {P | Multiset.card P = 3 ∧ (0 : ℂ) ∈ P ∧ psum P m = 0 ∧ psum P (m + 1) = 2 ∧ psum P (m + 2) = 0}

theorem psum_zero_cons (a b : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    psum (0 ::ₘ {a, b}) j = a ^ j + b ^ j := by
  simp [psum, zero_pow (by omega : j ≠ 0)]

/-- The algebra: a pair with `a^m+b^m = 0`, `a^(m+1)+b^(m+1) = 2`, `a^(m+2)+b^(m+2) = 0` has `b = -a`, `a^(m+1) = 1`. -/
theorem key (m : ℕ) (hm : Odd m) (a b : ℂ) (h1 : a ^ m + b ^ m = 0)
    (h2 : a ^ (m + 1) + b ^ (m + 1) = 2) (h3 : a ^ (m + 2) + b ^ (m + 2) = 0) :
    b = -a ∧ a ^ (m + 1) = 1 := by
  have hm0 : m ≠ 0 := by rintro rfl; exact absurd hm (by decide)
  have hb : b ≠ 0 := by
    intro hb0
    subst hb0
    have ha : a ^ m = 0 := by simpa [zero_pow hm0] using h1
    have ha0 : a = 0 := pow_eq_zero_iff hm0 |>.mp ha
    subst ha0
    simp [zero_pow (by omega : m + 1 ≠ 0)] at h2
  have hbm : b ^ m ≠ 0 := pow_ne_zero _ hb
  have h4 : b ^ m * (b ^ 2 - a ^ 2) = 0 := by linear_combination h3 - a ^ 2 * h1
  have h5 : b ^ 2 = a ^ 2 := by
    have := (mul_eq_zero.mp h4).resolve_left hbm
    linear_combination this
  have hbb : b = -a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h5 with h | h
    · exfalso
      subst h
      have : (2 : ℂ) * b ^ m = 0 := by linear_combination h1
      have := (mul_eq_zero.mp this).resolve_left two_ne_zero
      exact hbm this
    · exact h
  subst hbb
  have hev : Even (m + 1) := hm.add_one
  rw [hev.neg_pow] at h2
  refine ⟨rfl, ?_⟩
  linear_combination h2 / 2

theorem S_eq (m : ℕ) (hm : Odd m) :
    S m = (fun a : ℂ => (0 : ℂ) ::ₘ {a, -a}) '' {a : ℂ | a ^ (m + 1) = 1} := by
  have hm0 : m ≠ 0 := by rintro rfl; exact absurd hm (by decide)
  ext P
  constructor
  · rintro ⟨hc, h0, hp1, hp2, hp3⟩
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h0
    have htc : Multiset.card t = 2 := by simpa using hc
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp htc
    rw [psum_zero_cons a b (by omega)] at hp1
    rw [psum_zero_cons a b (by omega)] at hp2
    rw [psum_zero_cons a b (by omega)] at hp3
    obtain ⟨hb, ha⟩ := key m hm a b hp1 hp2 hp3
    exact ⟨a, ha, by rw [hb]⟩
  · rintro ⟨a, ha, rfl⟩
    have ha' : a ^ (m + 1) = 1 := ha
    refine ⟨by simp, by simp, ?_, ?_, ?_⟩
    · rw [psum_zero_cons a (-a) (by omega), hm.neg_pow]; ring
    · rw [psum_zero_cons a (-a) (by omega), (hm.add_one).neg_pow]; linear_combination 2 * ha'
    · have : Odd (m + 2) := by simpa using hm.add_even even_two
      rw [psum_zero_cons a (-a) (by omega), this.neg_pow]; ring

theorem depth_one (m : ℕ) (hm : Odd m) : ∀ P ∈ S m, P.count (0 : ℂ) = 1 := by
  intro P hP
  rw [S_eq m hm] at hP
  obtain ⟨a, ha, rfl⟩ := hP
  have ha0 : a ≠ 0 := by
    intro h; subst h
    have : (0 : ℂ) ^ (m + 1) = 1 := ha
    simp at this
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha0
  simp [ha0.symm, hna.symm]

theorem ncard_S (m : ℕ) (hm : Odd m) : (S m).ncard = (m + 1) / 2 := by
  have hm1 : 0 < m + 1 := by omega
  set R : Finset ℂ := Polynomial.nthRootsFinset (m + 1) (1 : ℂ) with hR
  have hRmem : ∀ a, a ∈ R ↔ a ^ (m + 1) = 1 := fun a => Polynomial.mem_nthRootsFinset hm1 1
  have hRcard : R.card = m + 1 :=
    (Complex.isPrimitiveRoot_exp (m + 1) (by omega)).card_nthRootsFinset
  set f : ℂ → Multiset ℂ := fun a => (0 : ℂ) ::ₘ {a, -a} with hf
  have hev : Even (m + 1) := hm.add_one
  have hneg : ∀ a, a ∈ R → -a ∈ R := by
    intro a ha
    rw [hRmem] at ha ⊢
    rw [hev.neg_pow]; exact ha
  have hne : ∀ a, a ∈ R → a ≠ 0 := by
    intro a ha h; subst h
    have := (hRmem 0).mp ha
    simp at this
  have hS : S m = ↑(R.image f) := by
    rw [S_eq m hm]
    ext P
    simp [hRmem, hf]
  have hfiber : ∀ a0 ∈ R, ∀ a ∈ R, f a = f a0 ↔ a = a0 ∨ a = -a0 := by
    intro a0 ha0 a ha
    constructor
    · intro h
      have hmem : a ∈ f a0 := by rw [← h]; simp [hf]
      simp only [hf, Multiset.mem_cons, Multiset.insert_eq_cons, Multiset.mem_singleton] at hmem
      rcases hmem with h0 | h1 | h2
      · exact absurd h0 (hne a ha)
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (h | h)
      · rw [h]
      · rw [h]
        simp only [hf, neg_neg, Multiset.insert_eq_cons]
        ext x
        simp only [Multiset.count_cons, Multiset.count_singleton]
        split_ifs <;> omega
  have hsum : R.card = ∑ b ∈ R.image f, #{a ∈ R | f a = b} :=
    Finset.card_eq_sum_card_image f R
  have h2 : ∀ b ∈ R.image f, #{a ∈ R | f a = b} = 2 := by
    intro b hb
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp hb
    have : {a ∈ R | f a = f a0} = {a0, -a0} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, h⟩; exact (hfiber a0 ha0 a ha).mp h
      · intro h
        have ha : a ∈ R := by
          rcases h with rfl | rfl
          · exact ha0
          · exact hneg _ ha0
        exact ⟨ha, (hfiber a0 ha0 a ha).mpr h⟩
    rw [this, Finset.card_pair]
    intro h
    have h0 : (2 : ℂ) * a0 = 0 := by linear_combination h
    exact hne a0 ha0 ((mul_eq_zero.mp h0).resolve_left two_ne_zero)
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at hsum
  rw [hS, Set.ncard_coe_finset]
  omega

theorem deficit (m : ℕ) (hm : Odd m) : m * ((m + 1) / 2) = (m + 1).choose 2 := by
  obtain ⟨k, rfl⟩ := hm
  have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [h1, Nat.choose_two_right]
  symm
  exact Nat.div_eq_of_eq_mul_left (by norm_num) (by
    have : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
    rw [this]; ring)

/-- Proposition 9(a), assembled. -/
theorem prop9a (m : ℕ) (hm : Odd m) :
    (S m).ncard = (m + 1) / 2 ∧ (∀ P ∈ S m, P.count (0 : ℂ) = 1) ∧
      m * ((m + 1) / 2) = (m + 1).choose 2 :=
  ⟨ncard_S m hm, depth_one m hm, deficit m hm⟩

end PSD9

#print axioms PSD9.S_eq
#print axioms PSD9.ncard_S
#print axioms PSD9.prop9a
#print axioms PSD9.depth_one
#print axioms PSD9.deficit
