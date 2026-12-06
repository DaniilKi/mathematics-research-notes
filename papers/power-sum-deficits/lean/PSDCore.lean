import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Multiset.Count

/-!
# Power-sum deficits: the Vandermonde core (Core.lean)

Paper: "Deficits of consecutive power-sum fibres" (D. Kiselev, 6 Dec 2026).

Model.  A *point* is a `Multiset K` of cardinality `n` over a field `K` of characteristic `0`
(an unordered `n`-tuple).  Its `j`-th power sum is `psum P j = (P.map (· ^ j)).sum`.  Two points
lie in the same fibre of `pi_{n,m}` if `psum P j = psum Q j` for `m <= j < m+n`.  The depth of a
point is `Multiset.count 0 P`.

Statements formalised here (paper numbering):

* `core`            : the Vandermonde argument shared by Theorem 1(a), Proposition 3 and
                      Theorem 5: two distinct points in one fibre have at least `n+1`
                      distinct non-zero entries between them.
* `depth_sum_le`    : Proposition 3, first sentence: `k + l <= n - 1`.
* `depth_refined`   : Proposition 3, refinement: `l + 1 <= t` with `t` the number of distinct
                      non-zero entries of the first point.
* `zero_fibre`      : Theorem 1(a), set-theoretic part: if `psum P j = 0` for `m <= j < m+n`
                      then `P = 0, ..., 0`.  (Hence the origin is the only common zero.)
* `witness_unique`  : Theorem 5, witnesses: the point with `k` zeros and `n-k` ones is the only
                      point with a zero in its fibre.

Not modelled: scheme structure (local lengths, flatness); `K` is any field of characteristic 0
(the paper's `K` is algebraically closed, which is not needed for these statements).
-/

open Finset

namespace PSD

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- `j`-th power sum of a multiset. -/
def psum (P : Multiset K) (j : ℕ) : K := (P.map (· ^ j)).sum

/-- Power sum as a sum over any finset `U` containing all non-zero entries. -/
theorem psum_eq_sum (P : Multiset K) (U : Finset K) (hU : ∀ x ∈ P, x ≠ 0 → x ∈ U)
    {j : ℕ} (hj : 1 ≤ j) :
    psum P j = ∑ x ∈ U, (P.count x : K) * x ^ j := by
  unfold psum
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  have h1 : P.toFinset ⊆ P.toFinset ∪ U := Finset.subset_union_left
  have h2 : U ⊆ P.toFinset ∪ U := Finset.subset_union_right
  rw [Finset.sum_subset h1 (f := fun x => (P.count x : K) * x ^ j), 
      Finset.sum_subset h2 (f := fun x => (P.count x : K) * x ^ j)]
  · intro x hx hxU
    have hxP : x ∈ P.toFinset := by
      rcases Finset.mem_union.mp hx with h | h
      · exact h
      · exact absurd h hxU
    by_cases h0 : x = 0
    · subst h0; simp [zero_pow (by omega : j ≠ 0)]
    · exact absurd (hU x (Multiset.mem_toFinset.mp hxP) h0) hxU
  · intro x hx hxP
    have hxU : x ∈ U := by
      rcases Finset.mem_union.mp hx with h | h
      · exact absurd h hxP
      · exact h
    have : P.count x = 0 := Multiset.count_eq_zero.mpr (by simpa using hxP)
    simp [this]

/-- The Vandermonde argument: two distinct points of the same fibre have at least `n+1`
distinct non-zero entries between them. -/
theorem core (n m : ℕ) (hm : 1 ≤ m) (s t : Multiset K)
    (hs : Multiset.card s = n) (ht : Multiset.card t = n)
    (hmom : ∀ j, m ≤ j → j < m + n → psum s j = psum t j) (hne : s ≠ t) :
    n + 1 ≤ ((s + t).toFinset.erase 0).card := by
  by_contra hlt
  push Not at hlt
  set U : Finset K := (s + t).toFinset.erase 0 with hUdef
  have hUs : ∀ x ∈ s, x ≠ 0 → x ∈ U := by
    intro x hx hx0
    simp [hUdef, hx0, hx]
  have hUt : ∀ x ∈ t, x ≠ 0 → x ∈ U := by
    intro x hx hx0
    simp [hUdef, hx0, hx]
  set q := U.card with hq
  have hqn : q ≤ n := by omega
  let e : U ≃ Fin q := U.equivFin
  let f : Fin q → K := fun i => (e.symm i : K)
  have hf : Function.Injective f := by
    intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  -- the weights
  let v : Fin q → K := fun i => ((s.count (f i) : K) - (t.count (f i) : K)) * (f i) ^ m
  have hsum_fin : ∀ (P : Multiset K) (hP : ∀ x ∈ P, x ≠ 0 → x ∈ U) (J : ℕ), 1 ≤ J →
      psum P J = ∑ i : Fin q, (P.count (f i) : K) * (f i) ^ J := by
    intro P hP J hJ
    rw [psum_eq_sum P U hP hJ]
    have := Equiv.sum_comp e.symm (fun x : U => (P.count (x : K) : K) * (x : K) ^ J)
    rw [← Finset.sum_coe_sort U]
    exact this.symm
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro i
    have hi : (i : ℕ) < n := lt_of_lt_of_le i.2 hqn
    have h1 := hmom (m + i) (by omega) (by omega)
    rw [hsum_fin s hUs _ (by omega), hsum_fin t hUt _ (by omega)] at h1
    have h2 : ∑ j : Fin q, v j * f j ^ (i : ℕ)
        = ∑ j : Fin q, (s.count (f j) : K) * f j ^ (m + i)
          - ∑ j : Fin q, (t.count (f j) : K) * f j ^ (m + i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [v, pow_add]
      ring
    rw [h2, h1, sub_self]
  -- all multiplicities of non-zero entries agree
  have hcount : ∀ x : K, x ≠ 0 → s.count x = t.count x := by
    intro x hx
    by_cases hxU : x ∈ U
    · let i : Fin q := e ⟨x, hxU⟩
      have hfi : f i = x := by simp [f, i]
      have hvi := congrFun hv i
      simp only [v, hfi, Pi.zero_apply] at hvi
      have hxm : x ^ m ≠ 0 := pow_ne_zero m hx
      have : (s.count x : K) - (t.count x : K) = 0 := by
        rcases mul_eq_zero.mp hvi with h | h
        · exact h
        · exact absurd h hxm
      exact_mod_cast sub_eq_zero.mp this
    · have hs0 : s.count x = 0 := Multiset.count_eq_zero.mpr (fun h => hxU (hUs x h hx))
      have ht0 : t.count x = 0 := Multiset.count_eq_zero.mpr (fun h => hxU (hUt x h hx))
      rw [hs0, ht0]
  apply hne
  ext a
  by_cases ha : a = 0
  · subst ha
    have hfs : s.filter (fun x => x ≠ 0) = t.filter (fun x => x ≠ 0) := by
      ext x
      rw [Multiset.count_filter, Multiset.count_filter]
      by_cases hx : x = 0
      · simp [hx]
      · simp only [ne_eq, hx, not_false_eq_true, if_true]
        exact hcount x hx
    have h1 := Multiset.filter_add_not (fun x : K => x = 0) s
    have h2 := Multiset.filter_add_not (fun x : K => x = 0) t
    have c1 := congrArg Multiset.card h1
    have c2 := congrArg Multiset.card h2
    rw [Multiset.card_add, Multiset.filter_eq' s 0, Multiset.card_replicate] at c1
    rw [Multiset.card_add, Multiset.filter_eq' t 0, Multiset.card_replicate] at c2
    have hn : Multiset.card (s.filter (fun x => ¬ x = 0)) =
        Multiset.card (t.filter (fun x => ¬ x = 0)) := by
      have := congrArg Multiset.card hfs
      simpa using this
    omega
  · exact hcount a ha

/-- Number of distinct non-zero entries of `P`. -/
def nzcard (P : Multiset K) : ℕ := (P.toFinset.erase 0).card

theorem nzcard_le (P : Multiset K) : nzcard P ≤ Multiset.card P - P.count 0 := by
  unfold nzcard
  have h1 : (P.toFinset.erase 0).card ≤ Multiset.card (P.filter (fun x => ¬ x = 0)) := by
    have : P.toFinset.erase 0 ⊆ (P.filter (fun x => ¬ x = 0)).toFinset := by
      intro x hx
      simp only [Finset.mem_erase, Multiset.mem_toFinset] at hx
      simp [Multiset.mem_filter, hx.1, hx.2]
    exact (Finset.card_le_card this).trans (Multiset.toFinset_card_le _)
  have h2 := Multiset.filter_add_not (fun x : K => x = 0) P
  have c := congrArg Multiset.card h2
  rw [Multiset.card_add, Multiset.filter_eq' P 0, Multiset.card_replicate] at c
  omega

theorem union_le (s t : Multiset K) :
    ((s + t).toFinset.erase 0).card ≤ nzcard s + nzcard t := by
  unfold nzcard
  have : (s + t).toFinset.erase 0 ⊆ s.toFinset.erase 0 ∪ t.toFinset.erase 0 := by
    intro x hx
    simp only [Finset.mem_erase, Multiset.mem_toFinset, Multiset.mem_add] at hx
    simp only [Finset.mem_union, Finset.mem_erase, Multiset.mem_toFinset]
    rcases hx.2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.1, h⟩
  exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)

/-- Proposition 3 (refined form): two distinct points of one fibre satisfy
`n + 1 <= nzcard s + nzcard t`. -/
theorem nzcard_sum (n m : ℕ) (hm : 1 ≤ m) (s t : Multiset K)
    (hs : Multiset.card s = n) (ht : Multiset.card t = n)
    (hmom : ∀ j, m ≤ j → j < m + n → psum s j = psum t j) (hne : s ≠ t) :
    n + 1 ≤ nzcard s + nzcard t :=
  (core n m hm s t hs ht hmom hne).trans (union_le s t)

/-- Proposition 3, first sentence: distinct points of one fibre with `k` and `l` zero entries
satisfy `k + l <= n - 1` (stated as `k + l + 1 <= n`). -/
theorem depth_sum_le (n m : ℕ) (hm : 1 ≤ m) (s t : Multiset K)
    (hs : Multiset.card s = n) (ht : Multiset.card t = n)
    (hmom : ∀ j, m ≤ j → j < m + n → psum s j = psum t j) (hne : s ≠ t) :
    s.count 0 + t.count 0 + 1 ≤ n := by
  have h := nzcard_sum n m hm s t hs ht hmom hne
  have h1 := nzcard_le s
  have h2 := nzcard_le t
  have h3 : s.count 0 ≤ Multiset.card s := Multiset.count_le_card _ _
  have h4 : t.count 0 ≤ Multiset.card t := Multiset.count_le_card _ _
  omega

/-- Proposition 3, refinement: `l + 1 <= t` where `t = nzcard s`. -/
theorem depth_refined (n m : ℕ) (hm : 1 ≤ m) (s t : Multiset K)
    (hs : Multiset.card s = n) (ht : Multiset.card t = n)
    (hmom : ∀ j, m ≤ j → j < m + n → psum s j = psum t j) (hne : s ≠ t) :
    t.count 0 + 1 ≤ nzcard s := by
  have h := nzcard_sum n m hm s t hs ht hmom hne
  have h2 := nzcard_le t
  have h4 : t.count 0 ≤ Multiset.card t := Multiset.count_le_card _ _
  omega

/-- Theorem 1(a), set-theoretic part: the only point whose power sums
`p_m, ..., p_{m+n-1}` all vanish is the origin. -/
theorem zero_fibre (n m : ℕ) (hm : 1 ≤ m) (P : Multiset K) (hP : Multiset.card P = n)
    (h0 : ∀ j, m ≤ j → j < m + n → psum P j = 0) :
    P = Multiset.replicate n 0 := by
  by_contra hne
  have hz : ∀ j, m ≤ j → j < m + n → psum P j = psum (Multiset.replicate n (0 : K)) j := by
    intro j hj1 hj2
    rw [h0 j hj1 hj2]
    simp [psum, Multiset.map_replicate, Multiset.sum_replicate, zero_pow (by omega : j ≠ 0)]
  have h := nzcard_sum n m hm P _ hP (Multiset.card_replicate n 0) hz hne
  have : nzcard (Multiset.replicate n (0 : K)) = 0 := by
    simp only [nzcard, Multiset.toFinset_replicate]
    split_ifs <;> simp
  have h1 := nzcard_le P
  omega

/-- The witness point of Theorem 5: `k` zeros and `n - k` ones. -/
def witness (n k : ℕ) : Multiset K := Multiset.replicate k 0 + Multiset.replicate (n - k) 1

theorem witness_card (n k : ℕ) (hk : k ≤ n) : Multiset.card (witness (K := K) n k) = n := by
  simp [witness]; omega

theorem witness_count (n k : ℕ) : (witness (K := K) n k).count 0 = k := by
  simp [witness, Multiset.count_replicate]

theorem nzcard_witness (n k : ℕ) : nzcard (witness (K := K) n k) ≤ 1 := by
  unfold nzcard
  have : (witness (K := K) n k).toFinset.erase 0 ⊆ {1} := by
    intro x hx
    simp only [Finset.mem_erase, Multiset.mem_toFinset, witness, Multiset.mem_add,
      Multiset.mem_replicate] at hx
    simp only [Finset.mem_singleton]
    rcases hx.2 with h | h
    · exact absurd h.2 hx.1
    · exact h.2
  exact (Finset.card_le_card this).trans (by simp)

/-- Theorem 5, witnesses: if `Q` lies in the fibre of the point with `k` zeros and `n-k` ones and
has at least one zero entry, then `Q` is that point. -/
theorem witness_unique (n m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : k ≤ n) (Q : Multiset K)
    (hQ : Multiset.card Q = n)
    (hmom : ∀ j, m ≤ j → j < m + n → psum (witness (K := K) n k) j = psum Q j)
    (hQ0 : 1 ≤ Q.count 0) : Q = witness n k := by
  by_contra hne
  have h := depth_refined n m hm (witness n k) Q (witness_card n k hk) hQ hmom (Ne.symm hne)
  have := nzcard_witness (K := K) n k
  omega

end PSD

open PSD in
#print axioms core
open PSD in
#print axioms depth_sum_le
open PSD in
#print axioms depth_refined
open PSD in
#print axioms zero_fibre
open PSD in
#print axioms witness_unique
