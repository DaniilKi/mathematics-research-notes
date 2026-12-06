import PSDCore
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Power-sum deficits: fibre structure, Theorems 5 and 6 (Fibre.lean)

Paper: "Deficits of consecutive power-sum fibres" (D. Kiselev, 6 Dec 2026).  Imports `PSDCore`
(= `PSDCore.lean`, the Vandermonde core).

Model.  `Fibre n m y` is the set of points (multisets of cardinality `n` over `K`) with
`p_j = y j` for `m <= j < m + n`.  `Pos n m y` is the set of points of the fibre with at least one
zero entry.  `D n m y = sum_{P in Pos} L_{depth P}` is the deficit written in the form
`sum_{k>=1} b_k L_k` of Theorem 2.

Trust boundary.  The paper's deficit is `D = N - b_0` (number of points of the generic count
missing), and Theorem 2 identifies it with `sum_{k>=1} b_k L_k` using Theorem 1 (flatness: the
fibre has length `N`; local length `L_k` at a point of depth `k`).  Those two facts are *not*
formalised; here the deficit is defined by the sum, and the theorems below are about this sum.
Finiteness of `Pos` (a consequence of Theorem 1(a)) is a hypothesis where needed.

Formalised:
* `D_dvd`           : Theorem 5, "every deficit is a combination": `G_s | D` when all depths <= s.
* `D_witness`       : Theorem 5, witnesses: the fibre of `y_k` has `D = L_k`.
* `Dset_gcd`        : Theorem 5, the gcd of attained deficits is exactly `G_s = gcd(L_1..L_s)`.
* `D_residue`       : Theorem 6, upper bound on residues (uses Proposition 3).
* `residue_set`     : Theorem 6, full residue set `{0} u {L_k mod G_h : h < k <= n}`.
-/

open Finset

namespace PSD

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- `L_k = C(m+k-1, k)`, the local length of the fibre at a point of depth `k`
(same definition as in `Arith.lean`). -/
def L (m k : ℕ) : ℕ := Nat.choose (m + k - 1) k

/-- `G_s = gcd(L_1, ..., L_s)`. -/
def G (m s : ℕ) : ℕ := (Finset.Icc 1 s).gcd (L m)

def Fibre (K : Type*) [Field K] (n m : ℕ) (y : ℕ → K) : Set (Multiset K) :=
  {P | Multiset.card P = n ∧ ∀ j, m ≤ j → j < m + n → psum P j = y j}

def Pos (K : Type*) [Field K] [DecidableEq K] (n m : ℕ) (y : ℕ → K) : Set (Multiset K) :=
  {P | P ∈ Fibre K n m y ∧ 1 ≤ P.count 0}

/-- The deficit `sum_{k>=1} b_k(y) L_k`. -/
noncomputable def D (K : Type*) [Field K] [DecidableEq K] (n m : ℕ) (y : ℕ → K) : ℕ :=
  ∑ᶠ P ∈ Pos K n m y, L m (P.count 0)

theorem G_dvd_L (m s k : ℕ) (hk1 : 1 ≤ k) (hks : k ≤ s) : G m s ∣ L m k :=
  Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨hk1, hks⟩)

theorem D_eq_sum (n m : ℕ) (y : ℕ → K) (hfin : (Pos K n m y).Finite) :
    D K n m y = ∑ P ∈ hfin.toFinset, L m (P.count 0) :=
  finsum_mem_eq_finite_toFinset_sum _ hfin

/-- Theorem 5 (divisibility): if all points of the fibre have depth `<= s`, then `G_s | D`. -/
theorem D_dvd (n m s : ℕ) (y : ℕ → K) (hfin : (Pos K n m y).Finite)
    (hs : ∀ P ∈ Fibre K n m y, P.count 0 ≤ s) : G m s ∣ D K n m y := by
  rw [D_eq_sum n m y hfin]
  apply Finset.dvd_sum
  intro P hP
  have hP' : P ∈ Pos K n m y := hfin.mem_toFinset.mp hP
  exact G_dvd_L m s _ hP'.2 (hs P hP'.1)

/-- The witness fibre: target is the moment vector of the point with `k` zeros, `n-k` ones. -/
def yw (K : Type*) [Field K] (n k : ℕ) : ℕ → K := fun j => psum (witness (K := K) n k) j

theorem witness_mem_fibre (n m k : ℕ) (hk : k ≤ n) : witness (K := K) n k ∈ Fibre K n m (yw K n k) :=
  ⟨witness_card n k hk, fun _ _ _ => rfl⟩

/-- Theorem 5, witnesses: for `1 <= k <= n` the positive-depth part of the fibre over `y_k` is the
single point `witness n k`. -/
theorem Pos_witness (n m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    Pos K n m (yw K n k) = {witness n k} := by
  ext Q
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hQ, hmom⟩, hQ0⟩
    exact witness_unique n m hm k hk Q hQ (fun j h1 h2 => (hmom j h1 h2).symm) hQ0
  · rintro rfl
    exact ⟨witness_mem_fibre n m k hk, by rw [witness_count]; exact hk1⟩

/-- For `k = 0` the fibre over `y_0` has no point with a zero entry. -/
theorem Pos_witness_zero (n m : ℕ) (hm : 1 ≤ m) :
    Pos K n m (yw K n 0) = ∅ := by
  ext Q
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hQ, hmom⟩, hQ0⟩
  have := witness_unique (K := K) n m hm 0 (Nat.zero_le _) Q hQ (fun j h1 h2 => (hmom j h1 h2).symm) hQ0
  rw [this, witness_count] at hQ0
  omega

theorem D_witness (n m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    D K n m (yw K n k) = L m k := by
  unfold D
  rw [Pos_witness n m hm k hk1 hk, finsum_mem_singleton, witness_count]

theorem D_witness_zero (n m : ℕ) (hm : 1 ≤ m) : D K n m (yw K n 0) = 0 := by
  unfold D
  rw [Pos_witness_zero n m hm, finsum_mem_empty]

/-- All points of the fibre over `y_k` have depth `<= k` (or depth 0). -/
theorem witness_depth (n m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n)
    (P : Multiset K) (hP : P ∈ Fibre K n m (yw K n k)) : P.count 0 ≤ k := by
  by_cases h0 : 1 ≤ P.count 0
  · have : P ∈ Pos K n m (yw K n k) := ⟨hP, h0⟩
    rw [Pos_witness n m hm k hk1 hk] at this
    rw [Set.mem_singleton_iff.mp this, witness_count]
  · omega

/-- The set of attained deficits over targets whose fibre has only points of depth `<= s`. -/
def Dset (K : Type*) [Field K] [DecidableEq K] (n m s : ℕ) : Set ℕ :=
  {d | ∃ y : ℕ → K, (∀ P ∈ Fibre K n m y, P.count 0 ≤ s) ∧ (Pos K n m y).Finite ∧
        d = D K n m y}

/-- Theorem 5: every attained deficit is divisible by `G_s`; every `L_k`, `1 <= k <= s <= n`,
is attained; hence a number divides all attained deficits iff it divides `G_s`. -/
theorem Dset_gcd (n m s : ℕ) (hm : 1 ≤ m) (hsn : s ≤ n) :
    (∀ d ∈ Dset K n m s, G m s ∣ d) ∧
    (∀ k, 1 ≤ k → k ≤ s → L m k ∈ Dset K n m s) ∧
    (∀ g, (∀ d ∈ Dset K n m s, g ∣ d) → g ∣ G m s) := by
  have h1 : ∀ d ∈ Dset K n m s, G m s ∣ d := by
    rintro d ⟨y, hs, hfin, rfl⟩
    exact D_dvd n m s y hfin hs
  have h2 : ∀ k, 1 ≤ k → k ≤ s → L m k ∈ Dset K n m s := by
    intro k hk1 hks
    refine ⟨yw K n k, fun P hP => ?_, ?_, (D_witness n m hm k hk1 (hks.trans hsn)).symm⟩
    · exact (witness_depth n m hm k hk1 (hks.trans hsn) P hP).trans hks
    · rw [Pos_witness n m hm k hk1 (hks.trans hsn)]; exact Set.finite_singleton _
  refine ⟨h1, h2, fun g hg => ?_⟩
  apply Finset.dvd_gcd
  intro k hk
  rw [Finset.mem_Icc] at hk
  exact hg _ (h2 k hk.1 hk.2)

/-! ### Theorem 6 -/

/-- Theorem 6 (upper bound).  Let `n <= 2 (h+1)` and suppose all points of the fibre have depth
`<= c`.  Then `D mod G_h` is `0` or `L_k mod G_h` for some `h < k <= c`. -/
theorem D_residue (n m h c : ℕ) (hm : 1 ≤ m) (hh : n ≤ 2 * (h + 1)) (y : ℕ → K)
    (hfin : (Pos K n m y).Finite) (hc : ∀ P ∈ Fibre K n m y, P.count 0 ≤ c) :
    D K n m y % G m h = 0 ∨ ∃ k, h < k ∧ k ≤ c ∧ D K n m y % G m h = L m k % G m h := by
  classical
  rw [D_eq_sum n m y hfin]
  set T := hfin.toFinset with hT
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun P => P.count 0 ≤ h)
    (fun P => L m (P.count 0))
  have hsmall : G m h ∣ ∑ P ∈ T.filter (fun P => P.count 0 ≤ h), L m (P.count 0) := by
    apply Finset.dvd_sum
    intro P hP
    rw [Finset.mem_filter] at hP
    have hP' : P ∈ Pos K n m y := hfin.mem_toFinset.mp hP.1
    exact G_dvd_L m h _ hP'.2 hP.2
  obtain ⟨q, hq⟩ := hsmall
  have hbig : (T.filter (fun P => ¬ P.count 0 ≤ h)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    by_contra hab
    have ha' : a ∈ Pos K n m y := hfin.mem_toFinset.mp ha.1
    have hb' : b ∈ Pos K n m y := hfin.mem_toFinset.mp hb.1
    have := depth_sum_le n m hm a b ha'.1.1 hb'.1.1
      (fun j h1 h2 => by rw [ha'.1.2 j h1 h2, hb'.1.2 j h1 h2]) hab
    omega
  rcases Nat.lt_or_ge (T.filter (fun P => ¬ P.count 0 ≤ h)).card 1 with h0 | h1
  · left
    have : T.filter (fun P => ¬ P.count 0 ≤ h) = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [this, Finset.sum_empty, add_zero] at hsplit
    rw [← hsplit, hq]
    simp
  · right
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm hbig h1)
    have haT : a ∈ T.filter (fun P => ¬ P.count 0 ≤ h) := by rw [ha]; simp
    rw [Finset.mem_filter] at haT
    have ha' : a ∈ Pos K n m y := hfin.mem_toFinset.mp haT.1
    refine ⟨a.count 0, by omega, hc a ha'.1, ?_⟩
    rw [ha, Finset.sum_singleton] at hsplit
    rw [← hsplit, hq, Nat.mul_add_mod]

/-- Depth of a point of the fibre is at most `n`, and at most `n - 1` if the target is not zero. -/
theorem depth_le_card (n : ℕ) (P : Multiset K) (hP : Multiset.card P = n) : P.count 0 ≤ n := by
  rw [← hP]; exact Multiset.count_le_card _ _

/-- Theorem 6.  Let `n <= 2(h+1)` and `h + 1 <= n`, `m, n >= 1`.  The residues modulo
`G_h` of the attained deficits are exactly `{0} u {L_k mod G_h : h < k <= n}`. -/
theorem residue_set (n m h : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hh : n ≤ 2 * (h + 1)) :
    {r | ∃ y : ℕ → K, (Pos K n m y).Finite ∧ r = D K n m y % G m h} =
      insert 0 ((Finset.Ioc h n).image (fun k => L m k % G m h) : Set ℕ) := by
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Finset.coe_image, Finset.coe_Ioc,
    Set.mem_image, Set.mem_Ioc]
  constructor
  · rintro ⟨y, hfin, rfl⟩
    have hc : ∀ P ∈ Fibre K n m y, P.count 0 ≤ n := fun P hP => depth_le_card n P hP.1
    rcases D_residue n m h n hm hh y hfin hc with h0 | ⟨k, hk1, hk2, hk3⟩
    · left; exact h0
    · right; exact ⟨k, ⟨hk1, hk2⟩, hk3.symm⟩
  · rintro (rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩)
    · refine ⟨yw K n 0, ?_, ?_⟩
      · rw [Pos_witness_zero n m hm]; exact Set.finite_empty
      · rw [D_witness_zero n m hm]; simp
    · refine ⟨yw K n k, ?_, ?_⟩
      · rw [Pos_witness n m hm k (by omega) hk2]; exact Set.finite_singleton _
      · rw [D_witness n m hm k (by omega) hk2]

end PSD

open PSD in
#print axioms D_dvd
open PSD in
#print axioms D_witness
open PSD in
#print axioms Dset_gcd
open PSD in
#print axioms D_residue
open PSD in
#print axioms residue_set
