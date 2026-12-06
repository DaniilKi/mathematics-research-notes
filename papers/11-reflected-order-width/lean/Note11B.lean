import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Note 11, Section 4: the width lower bound `(k+1) d`, complete proof in the row model

Model (trust boundary).  An operator `Q = Σ_i a^i q_i(Θ)` is the family `q : ℤ → ℚ[z]` of its rows; it acts on `e_n = a^n`
by `Q e_n = Σ_i q_i(n) e_{n+i}`.  `P = Θ^m + (a^d - a^{-d}) Θ` has rows `p_0 = z^m`, `p_d = z`, `p_{-d} = -z`.
Row `s` of `[Q,P] = QP - PQ` is `Σ_j ( q_{s-j}(z+j) p_j(z) - p_j(z+s-j) q_{s-j}(z) )`; `brow` writes the three terms
`j = 0, d, -d` out.  This formula is the composition rule of the row model (it is not re-derived here from an
algebra of operators; the Python solver `checks/check11_row_solver.py` uses the same formula and the paper's Section 1
defines the model the same way).  `q` is allowed to be any family (finite support is not needed for the lower bound).

Statement proved (`width_lower_bound`): if `m` is positive (even or odd), `d ≥ 1`, `H ≥ 0`, and rows `s` with `|s| ≤ H` of
`[Q,P] - 1` vanish identically, then some `i` with `|i| ≥ (⌊H/d⌋+1) d` has `q_i ≠ 0`.  This is the lower-bound half of
"the minimum width is `(k+1)d`" in the Theorem of the paper.  The proof is the single-input argument of Section 4, with the
paper's determinant argument replaced by an energy (sum-of-squares) identity.  Not modelled: the upper bounds and the order
bound.
-/

open Polynomial

namespace Note11B

/-- Row `s` of `[Q,P]` for `P = Θ^m + (a^d - a^{-d})Θ`, with `Q` given by its rows `q`. -/
noncomputable def brow (m : ℕ) (d : ℤ) (q : ℤ → ℚ[X]) (s : ℤ) : ℚ[X] :=
  (q s * X ^ m - (X + C (s : ℚ)) ^ m * q s)
  + ((q (s - d)).comp (X + C (d : ℚ)) * X - (X + C ((s - d : ℤ) : ℚ)) * q (s - d))
  + ((q (s + d)).comp (X - C (d : ℚ)) * (-X) + (X + C ((s + d : ℤ) : ℚ)) * q (s + d))

/-- value at `z = 0` of row `s`: `-( s^m q_s(0) + (s-d) q_{s-d}(0) - (s+d) q_{s+d}(0) )` (for `m ≥ 1`). -/
theorem brow_eval_zero (m : ℕ) (hm : 0 < m) (d : ℤ) (q : ℤ → ℚ[X]) (s : ℤ) :
    (brow m d q s).eval 0 =
      -( (s : ℚ) ^ m * (q s).eval 0 + ((s - d : ℤ) : ℚ) * (q (s - d)).eval 0
        - ((s + d : ℤ) : ℚ) * (q (s + d)).eval 0) := by
  have hm' : (0 : ℚ) ^ m = 0 := zero_pow (by omega)
  simp [brow, eval_comp, hm']
  ring

/-- Energy identity.  `Ef g n = ((n+1)d)^m g(n+1) + n d g(n) - (n+2) d g(n+2)`. -/
def Ef (m : ℕ) (d : ℚ) (g : ℕ → ℚ) (n : ℕ) : ℚ :=
  (((n : ℚ) + 1) * d) ^ m * g (n + 1) + (n : ℚ) * d * g n - ((n : ℚ) + 2) * d * g (n + 2)

theorem energy (m : ℕ) (d : ℚ) (g : ℕ → ℚ) (j : ℕ) :
    ∑ n ∈ Finset.range j, ((n : ℚ) + 1) * g (n + 1) * Ef m d g n
      = d ^ m * ∑ n ∈ Finset.range j, ((n : ℚ) + 1) ^ (m + 1) * g (n + 1) ^ 2
        - d * (j : ℚ) * ((j : ℚ) + 1) * g j * g (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    unfold Ef
    push_cast
    rw [mul_pow, pow_succ]
    ring

/-- the tridiagonal system with `g (K+1) = 0` has only the trivial solution. -/
theorem vanish (m : ℕ) (d : ℚ) (hd : 0 < d) (g : ℕ → ℚ) (K : ℕ) (hK : g (K + 1) = 0)
    (hE : ∀ n, n < K → Ef m d g n = 0) : ∀ n, n < K → g (n + 1) = 0 := by
  have h := energy m d g K
  have hL : ∑ n ∈ Finset.range K, ((n : ℚ) + 1) * g (n + 1) * Ef m d g n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [hE n (Finset.mem_range.mp hn), mul_zero]
  rw [hL, hK, mul_zero] at h
  have hdm : 0 < d ^ m := pow_pos hd m
  have hS : ∑ n ∈ Finset.range K, ((n : ℚ) + 1) ^ (m + 1) * g (n + 1) ^ 2 = 0 := by
    have : d ^ m * ∑ n ∈ Finset.range K, ((n : ℚ) + 1) ^ (m + 1) * g (n + 1) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hdm.ne'
    · exact h1
  have hnn : ∀ n ∈ Finset.range K, 0 ≤ ((n : ℚ) + 1) ^ (m + 1) * g (n + 1) ^ 2 := fun n _ => by positivity
  intro n hn
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hS n (Finset.mem_range.mpr hn)
  have hp : 0 < ((n : ℚ) + 1) ^ (m + 1) := by positivity
  have : g (n + 1) ^ 2 = 0 := by
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hp.ne'
    · exact h1
  exact pow_eq_zero_iff (by norm_num) |>.mp this

/-- **Paper, Theorem (minimum width `≥ (k+1)d`), Section 4.**  -/
theorem width_lower_bound (m : ℕ) (hm0 : 0 < m) (d : ℕ) (hd : 0 < d) (H : ℕ) (q : ℤ → ℚ[X])
    (hrows : ∀ s : ℤ, |s| ≤ (H : ℤ) → brow m (d : ℤ) q s = if s = 0 then 1 else 0) :
    ∃ i : ℤ, ((H / d + 1) * d : ℕ) ≤ |i| ∧ q i ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  set K := H / d with hKdef
  have hKd : K * d ≤ H := Nat.div_mul_le_self H d
  have hzero : ∀ i : ℤ, (((K + 1) * d : ℕ) : ℤ) ≤ |i| → q i = 0 := fun i hi => hcon i (by exact_mod_cast hi)
  set γ : ℤ → ℚ := fun n => (q (n * d)).eval 0 with hγ
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  -- the row equation at s = n d, evaluated at z = 0
  have key : ∀ n : ℤ, |n| ≤ K → ((n : ℚ) * d) ^ m * γ n + ((n - 1 : ℤ) : ℚ) * d * γ (n - 1)
        - ((n + 1 : ℤ) : ℚ) * d * γ (n + 1) = -(if n = 0 then 1 else 0 : ℚ) := by
    intro n hn
    have hs : |n * (d : ℤ)| ≤ (H : ℤ) := by
      rw [abs_mul, abs_of_pos (by exact_mod_cast hd : (0 : ℤ) < d)]
      calc |n| * (d : ℤ) ≤ (K : ℤ) * d := by exact mul_le_mul_of_nonneg_right hn (by positivity)
        _ ≤ H := by exact_mod_cast hKd
    have h1 := congrArg (fun p => p.eval 0) (hrows _ hs)
    simp only [brow_eval_zero m hm0] at h1
    have e1 : n * (d : ℤ) - d = (n - 1) * d := by ring
    have e2 : n * (d : ℤ) + d = (n + 1) * d := by ring
    rw [e1, e2] at h1
    have h2 : (if n * (d : ℤ) = 0 then (1 : ℚ[X]) else 0).eval 0 = (if n = 0 then 1 else 0) := by
      by_cases hn0 : n = 0
      · simp [hn0]
      · have : n * (d : ℤ) ≠ 0 := mul_ne_zero hn0 (by exact_mod_cast hd.ne')
        simp [hn0, this]
    rw [h2] at h1
    simp only [hγ]
    push_cast at h1 ⊢
    linarith
  -- positive side
  have gK : ∀ g : ℕ → ℚ, (∀ n, n < K → Ef m d g n = 0) → g (K + 1) = 0 → g 1 = 0 := by
    intro g hE hg
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0] at hg; simpa using hg
    · exact vanish m d hdq g K hg hE 0 h0
  have hbd : ∀ n : ℤ, |n| = (K + 1 : ℕ) → γ n = 0 := by
    intro n hn
    simp only [hγ]
    have : q (n * d) = 0 := by
      apply hzero
      rw [abs_mul, abs_of_pos (by exact_mod_cast hd : (0 : ℤ) < d), hn]
      push_cast; nlinarith [(by exact_mod_cast hd : (0 : ℤ) < d)]
    rw [this]; simp
  -- g n = γ n and g' n = γ (-n)
  have hpos : γ 1 = 0 := by
    apply gK (fun n => γ n)
    · intro n hn
      have := key ((n : ℤ) + 1) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hn)
      have hne : ((n : ℤ) + 1) ≠ 0 := by positivity
      simp only [if_neg hne, neg_zero] at this
      unfold Ef
      push_cast at this ⊢
      have e3 : (n : ℤ) + 1 - 1 = n := by ring
      simp only [e3, show (n : ℤ) + 1 + 1 = n + 2 by ring] at this
      push_cast at this
      linarith
    · simpa using hbd ((K : ℤ) + 1) (by rw [abs_of_nonneg (by positivity)]; push_cast; rfl)
  have hneg : γ (-1) = 0 := by
    set c : ℚ := (-1) ^ m with hc
    have hc2 : c ^ 2 = 1 := by rw [hc, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hc0 : c ≠ 0 := by rw [hc]; exact pow_ne_zero _ (by norm_num)
    have hsq : ∀ n : ℕ, ((-((n : ℚ) + 1)) * d) ^ m = c * (((n : ℚ) + 1) * d) ^ m := by
      intro n; rw [neg_mul, neg_pow]
    have h1 := gK (fun n => c ^ n * γ (-(n : ℤ))) ?_ ?_
    · simp only [pow_one, Nat.cast_one] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hc0
      · simpa using h
    · intro n hn
      have hk := key (-((n : ℤ) + 1)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hn)
      have hne : -((n : ℤ) + 1) ≠ 0 := by
        have : (0 : ℤ) < (n : ℤ) + 1 := by positivity
        omega
      simp only [if_neg hne, neg_zero] at hk
      unfold Ef
      have e1 : -((n : ℤ) + 1) - 1 = -((n : ℤ) + 2) := by ring
      have e2 : -((n : ℤ) + 1) + 1 = -(n : ℤ) := by ring
      rw [e1, e2] at hk
      push_cast at hk ⊢
      rw [hsq] at hk
      linear_combination c ^ n * hk - (((n : ℚ) + 2) * d * γ (-((n : ℤ) + 2)) * c ^ n) * hc2
    · have := hbd (-((K : ℤ) + 1)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; rfl)
      have e : (-((K + 1 : ℕ) : ℤ)) = -((K : ℤ) + 1) := by push_cast; rfl
      simp only [e, this, mul_zero]
  -- the row at s = 0
  have h0 := key 0 (by simp)
  simp only [if_true, zero_sub, zero_add, mul_zero, hm0.ne', ne_eq] at h0
  have h0' : (0 : ℚ) ^ m = 0 := zero_pow hm0.ne'
  simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one] at h0
  simp [hpos, hneg, h0'] at h0

end Note11B

#print axioms Note11B.width_lower_bound
#print axioms Note11B.energy
#print axioms Note11B.vanish
