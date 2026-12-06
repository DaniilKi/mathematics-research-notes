import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Hilbert-series step of Theorem 1 (Hilbert.lean)

Paper: "Deficits of consecutive power-sum fibres" (D. Kiselev, 6 Dec 2026), Theorem 1(a) and (b):
the length of `K[e_1..e_n]/(p_m..p_{m+n-1})` (and of the local ring `K[u_1..u_k]/(S_m..S_{m+k-1})`)
is read off from the Hilbert series `P(t) = prod_{i=1}^k (1 - t^{m+i-1}) / (1 - t^i)`, as `P(1) = L_k`.

What is modelled (trust boundary).  Only this last numerical step: if `P` is a polynomial with
integer coefficients such that `P(t) * prod_{i<k} (1 - t^(i+1)) = prod_{i<k} (1 - t^(m+i))`
(so `P` is the Hilbert series of a graded algebra with the regular-sequence Hilbert series of the
paper), then `P(1) = C(m+k-1, k) = L_k`.  NOT modelled: that the graded algebra in question is
finite-dimensional with this Hilbert series (regular sequence, Cohen-Macaulayness: Conca-Krattenthaler-Watanabe
and the Nakayama argument of Theorem 1(b)); and that its dimension equals `P(1)`.
-/

open Polynomial Finset

namespace PSD

/-- General form: `P * prod (1 - X^(a i)) = prod (1 - X^(b i))` with positive exponents
    implies `P(1) * prod a = prod b`. -/
theorem hilbert_general (k : ℕ) (a b : ℕ → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (P : ℤ[X])
    (h : P * ∏ i ∈ range k, (1 - X ^ (a i)) = ∏ i ∈ range k, (1 - X ^ (b i))) :
    P.eval 1 * ∏ i ∈ range k, (a i : ℤ) = ∏ i ∈ range k, (b i : ℤ) := by
  have key : ∀ c : ℕ → ℕ, ∏ i ∈ range k, (1 - X ^ (c i) : ℤ[X])
      = (1 - X) ^ k * ∏ i ∈ range k, ∑ j ∈ range (c i), (X : ℤ[X]) ^ j := by
    intro c
    have hk : ((1 : ℤ[X]) - X) ^ k = ∏ i ∈ range k, ((1 : ℤ[X]) - X) := by simp
    rw [hk, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [mul_neg_geom_sum]
  rw [key a, key b] at h
  have hne : ((1 : ℤ[X]) - X) ^ k ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have := congrArg (fun p => p.eval 0) h0
    simp at this
  have h2 : P * ∏ i ∈ range k, ∑ j ∈ range (a i), (X : ℤ[X]) ^ j
      = ∏ i ∈ range k, ∑ j ∈ range (b i), (X : ℤ[X]) ^ j := by
    apply mul_left_cancel₀ hne
    rw [← h]; ring
  have h3 := congrArg (fun p => p.eval 1) h2
  simp only [eval_mul, eval_prod, eval_finsetSum, eval_pow, eval_X, one_pow, sum_const,
    card_range, nsmul_eq_mul, mul_one] at h3
  exact h3

/-- Local length / degree: `P(1) = L_k = C(m+k-1,k)`. -/
theorem hilbert_length (m k : ℕ) (hm : 1 ≤ m) (P : ℤ[X])
    (h : P * ∏ i ∈ range k, (1 - X ^ (i + 1)) = ∏ i ∈ range k, (1 - X ^ (m + i))) :
    P.eval 1 = (Nat.choose (m + k - 1) k : ℤ) := by
  have h1 := hilbert_general k (fun i => i + 1) (fun i => m + i) (fun i => by omega)
    (fun i => by omega) P h
  have hf : (∏ i ∈ range k, ((i + 1 : ℕ) : ℤ)) = (Nat.factorial k : ℤ) := by
    rw [← Nat.cast_prod, ← Finset.prod_range_add_one_eq_factorial]
  have hp : (∏ i ∈ range k, ((m + i : ℕ) : ℤ)) = (Nat.factorial k * Nat.choose (m + k - 1) k : ℕ) := by
    rw [← Nat.cast_prod]
    congr 1
    rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose']
  rw [hf, hp] at h1
  push_cast at h1
  have hk : (Nat.factorial k : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  exact mul_right_cancel₀ hk (by rw [h1]; ring)

end PSD

#print axioms PSD.hilbert_general
#print axioms PSD.hilbert_length
