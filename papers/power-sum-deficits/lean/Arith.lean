import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Power-sum deficits: arithmetic and combinatorial statements (Arith.lean)

Paper: "Deficits of consecutive power-sum fibres" (D. Kiselev, 6 Dec 2026).

What is modelled here (trust boundary).  Nothing about power sums or fibres appears in this
file.  The local length `L_k = C(m+k-1,k)` is *defined* as a binomial coefficient, exactly as
in the paper, and the statements below are the purely arithmetic and combinatorial facts the
paper uses about these numbers:

* `L_succ_mul`, `factorial_mul_L`          : Section 2, the product formula `L_k = prod (m+i-1)/i`.
* `L_vandermonde`                          : Section 4, the Vandermonde form of `L_k`.
* `deficit_identity`                       : Theorem 2 (as a statement on finite profiles).
* `m2_deficit_set`                         : Theorem 7, last sentence (deficit set for m = 2).
* `n6m12_*`                                : Section 5, the example n = 6, m = 12.

Not modelled: the identification of `L_k` with a local length of the power-sum fibre (Theorem 1)
and the fact that a fibre has total length `N` (Theorem 1(a)); these are inputs of Theorem 2.
-/

open Finset

namespace PSD

/-- Local length `L_k = C(m+k-1, k)` at a point with `k` zero entries (paper, Section 2). -/
def L (m k : ℕ) : ℕ := Nat.choose (m + k - 1) k

/-- The generic degree `N = C(m+n-1, n) = L_n`. -/
def N (m n : ℕ) : ℕ := Nat.choose (m + n - 1) n

theorem N_eq_L (m n : ℕ) : N m n = L m n := rfl

theorem L_zero (m : ℕ) (_hm : 1 ≤ m) : L m 0 = 1 := by
  simp [L]

theorem L_one (m : ℕ) (hm : 1 ≤ m) : L m 1 = m := by
  unfold L
  have : m + 1 - 1 = m := by omega
  rw [this, Nat.choose_one_right]

/-- `k! * L_k = m (m+1) ... (m+k-1)` : the product formula `L_k = prod_{i=1}^k (m+i-1)/i`. -/
theorem factorial_mul_L (m k : ℕ) :
    Nat.factorial k * L m k = ∏ i ∈ range k, (m + i) := by
  rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose']
  rfl

/-- `k * L_k = m * C(m+k-1, k-1)` for `k >= 1` (used for the gcd formula, Theorem 5). -/
theorem L_succ_mul (m b : ℕ) (hm : 1 ≤ m) :
    L m (b + 1) * (b + 1) = m * Nat.choose (m + b) b := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  unfold L
  have h1 : a + 1 + (b + 1) - 1 = a + 1 + b := by omega
  rw [h1, Nat.choose_succ_right_eq]
  have h2 : a + 1 + b - b = a + 1 := by omega
  rw [h2, mul_comm]

/-- Vandermonde form: `L_k = sum_{j=1}^k C(k-1,j-1) C(m,j)` (paper, Section 4). -/
theorem L_vandermonde (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    L m k = ∑ j ∈ Icc 1 k, Nat.choose (k - 1) (j - 1) * Nat.choose m j := by
  have h : L m k = Nat.choose (m + (k - 1)) k := by
    unfold L; congr 1; omega
  rw [h, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Nat.choose m i * Nat.choose (k - 1) j)]
  rw [Finset.sum_range_succ']
  have h0 : Nat.choose m 0 * Nat.choose (k - 1) (k - 0) = 0 := by
    simp [Nat.choose_eq_zero_of_lt (show k - 1 < k by omega)]
  rw [h0, add_zero]
  have : Icc 1 k = (range k).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext x; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro hx; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩; omega
  rw [this, Finset.sum_map]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i < k := mem_range.mp hi
  simp only [Function.Embedding.coeFn_mk, Nat.add_sub_cancel]
  rw [mul_comm]
  congr 1
  rw [show k - (i + 1) = k - 1 - i by omega]
  exact Nat.choose_symm (by omega)

/-! ### Theorem 2: the deficit identity -/

/-- Theorem 2 (arithmetic content).  If the fibre has `b k` points of depth `k` and total length
`N = sum_{k=0}^n b_k L_k`, with `L_0 = 1`, then the deficit `N - b_0` equals
`sum_{k=1}^n b_k L_k`. -/
theorem deficit_identity (m n : ℕ) (hm : 1 ≤ m) (b : ℕ → ℕ)
    (hN : ∑ k ∈ range (n + 1), b k * L m k = N m n) :
    N m n - b 0 = ∑ k ∈ Icc 1 n, b k * L m k := by
  have h0 : ∑ k ∈ range (n + 1), b k * L m k = b 0 + ∑ k ∈ Icc 1 n, b k * L m k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), L_zero m hm]
    simp only [mul_one]
    congr 1
  omega

/-! ### Theorem 7 (last sentence): the deficit set for m = 2 -/

theorem L_two (k : ℕ) : L 2 k = k + 1 := by
  unfold L
  have : 2 + k - 1 = k + 1 := by omega
  rw [this, Nat.choose_succ_self_right]

/-- Deficit of a partition of `n+1` for `m = 2`: the sum of the parts of size at least `2`
(a point of local multiplicity `d` has depth `d-1`, and `d = 1` means a retained point). -/
def pdeficit {r : ℕ} (p : Nat.Partition r) : ℕ := ((p.parts.filter (fun d => 2 ≤ d)).sum)

theorem filter_replicate_one (j : ℕ) :
    (Multiset.replicate j 1).filter (fun d => 2 ≤ d) = 0 := by
  rw [Multiset.filter_eq_nil]
  intro a ha
  rw [Multiset.eq_of_mem_replicate ha]; omega

/-- Theorem 7, last sentence: over all partitions of `n+1` the deficit takes exactly the values
`0, 2, 3, ..., n+1`. -/
theorem m2_deficit_set (n : ℕ) :
    {D | ∃ p : Nat.Partition (n + 1), pdeficit p = D} = {0} ∪ Set.Icc 2 (n + 1) := by
  ext D
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · rintro ⟨p, rfl⟩
    have hsum : p.parts.sum = n + 1 := p.parts_sum
    have hsplit : (p.parts.filter (fun d => 2 ≤ d)).sum +
        (p.parts.filter (fun d => ¬ 2 ≤ d)).sum = n + 1 := by
      rw [← Multiset.sum_add, Multiset.filter_add_not, hsum]
    by_cases h : p.parts.filter (fun d => 2 ≤ d) = 0
    · left; simp [pdeficit, h]
    · right
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
      have ha2 : 2 ≤ a := (Multiset.mem_filter.mp ha).2
      have hle : a ≤ (p.parts.filter (fun d => 2 ≤ d)).sum := Multiset.le_sum_of_mem ha
      unfold pdeficit
      omega
  · rintro (rfl | ⟨h2, hn⟩)
    · refine ⟨⟨Multiset.replicate (n + 1) 1, ?_, ?_⟩, ?_⟩
      · intro i hi; rw [Multiset.eq_of_mem_replicate hi]; exact one_pos
      · simp; omega
      · simp [pdeficit, filter_replicate_one]
    · refine ⟨⟨D ::ₘ Multiset.replicate (n + 1 - D) 1, ?_, ?_⟩, ?_⟩
      · intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | hi
        · omega
        · rw [Multiset.eq_of_mem_replicate hi]; exact one_pos
      · simp; omega
      · simp [pdeficit, h2, filter_replicate_one]

/-! ### Section 5: the example n = 6, m = 12 -/

theorem n6m12_N : N 12 6 = 12376 := by decide +kernel

theorem n6m12_L : (List.range 7).map (L 12) = [1, 12, 78, 364, 1365, 4368, 12376] := by
  decide +kernel

/-- `G_2 = gcd(L_1, L_2) = 6`. -/
theorem n6m12_G2 : Nat.gcd (L 12 1) (L 12 2) = 6 := by decide +kernel

/-- `gcd(L_1, ..., L_6) = 1`, so the overall gcd gives no congruence for `n = 6, m = 12`. -/
theorem n6m12_gcd_all : (List.range 6).foldr (fun k g => Nat.gcd (L 12 (k + 1)) g) 0 = 1 := by
  decide +kernel

/-- `L_3, ..., L_6` modulo `G_2 = 6` are `4, 3, 0, 4`. -/
theorem n6m12_residues : (List.range 4).map (fun i => L 12 (i + 3) % 6) = [4, 3, 0, 4] := by
  decide +kernel

/-- The residue set `{0} u {L_k mod 6 : 2 < k <= 6}` is `{0, 3, 4}`. -/
theorem n6m12_residue_set :
    insert 0 ((Finset.Icc 3 6).image (fun k => L 12 k % 6)) = ({0, 3, 4} : Finset ℕ) := by
  decide +kernel

/-- Retained counts `b_0 = N - D` for the deficits `D in {0,3,4} mod 6` are `{4, 1, 0}` mod 6. -/
theorem n6m12_retained_set :
    ((({0, 3, 4} : Finset ℕ)).image (fun d => (12376 + 6 - d % 6) % 6)) = ({4, 1, 0} : Finset ℕ) := by
  decide +kernel

end PSD

open PSD in
#print axioms factorial_mul_L
open PSD in
#print axioms L_succ_mul
open PSD in
#print axioms L_vandermonde
open PSD in
#print axioms deficit_identity
open PSD in
#print axioms m2_deficit_set
open PSD in
#print axioms n6m12_N
open PSD in
#print axioms n6m12_L
open PSD in
#print axioms n6m12_residue_set
open PSD in
#print axioms n6m12_retained_set

