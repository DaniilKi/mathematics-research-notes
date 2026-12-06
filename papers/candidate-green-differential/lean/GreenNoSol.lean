import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Green differential note: an elementary proof that `dx/y` has no rational primitive for squarefree
# `a` of degree at least two

Paper statement (section "Explicit classification and an all-place false positive"): `P_a = a D^2 + a' D/2`
has a division mate iff `dx/y` is exact iff `a = 4F/(F')^2` for a nonconstant `F`; for squarefree
polynomial `a`, exactly the degrees `0` and `1` admit a mate; `a = x^3 - x` has none.

The paper proves non-exactness by the genus (a nonzero regular differential on the smooth projective
curve has no primitive).  Here we give a proof that does not use curve theory.  Writing the
candidate primitive as `t = y R(x)` with `R = N/M` rational, `t' = 1/y` is the ODE
`a R' + (a'/2) R = 1`, i.e. after clearing denominators
`2 a (N' M - N M') + a' N M = 2 M^2`   (identity `(E)` below).

What is modelled.  `a, N, M` are polynomials over an algebraically closed field of characteristic zero
(`ℂ`), `a` is separable (equivalent to squarefree in characteristic zero), `N, M` coprime, `M != 0`.
`no_rational_solution` says `(E)` is impossible if `deg a >= 2`.  Changing `(N, M)` to `(gN, gM)`
multiplies both sides of `(E)` by `g^2`, so the coprimality assumption loses nothing.  A solution over
a subfield of `ℂ` is in particular a solution over `ℂ`, so non-existence over `ℂ` covers all
fields of characteristic zero embedding in `ℂ` (all countable ones, and the argument is algebraic).

What is not modelled.  The equivalence between "`P_a` has a division mate" and "`(E)` has a solution"
(the main criterion plus the specialisation argument) is a hand proof; only the elementary
non-existence and its application to `x^3 - x` is Lean-checked here.
-/

open Polynomial

namespace GreenNoSol

theorem no_rational_solution {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (a : K[X]) (hsep : IsCoprime a (derivative a)) (hd : 2 ≤ a.natDegree)
    (N M : K[X]) (hM : M ≠ 0) (hco : IsCoprime N M) :
    2 * a * (derivative N * M - N * derivative M) + derivative a * N * M ≠ 2 * M ^ 2 := by
  intro hE
  -- Step A: M has no root.
  have hroot : ∀ x0 : K, ¬ M.IsRoot x0 := by
    intro x0 hx0
    obtain ⟨q, hq, hqd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd M hM x0
    have hk1 : 0 < M.rootMultiplicity x0 := (Polynomial.rootMultiplicity_pos hM).mpr hx0
    obtain ⟨j, hj⟩ : ∃ j, M.rootMultiplicity x0 = j + 1 := ⟨M.rootMultiplicity x0 - 1, by omega⟩
    rw [hj] at hq
    have hq0 : q.eval x0 ≠ 0 := fun h => hqd (dvd_iff_isRoot.mpr h)
    have hN0 : N.eval x0 ≠ 0 := by
      obtain ⟨u, v, huv⟩ := hco
      have h1 := congrArg (Polynomial.eval x0) huv
      simp only [eval_add, eval_mul, eval_one] at h1
      rw [hx0.eq_zero, mul_zero, add_zero] at h1
      intro h0
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1
    set P : K[X] := X - C x0 with hP
    have hP0 : P ≠ 0 := X_sub_C_ne_zero x0
    have hPd : derivative P = 1 := by simp [hP]
    have hPe : P.eval x0 = 0 := by simp [hP]
    have hM' : derivative M = P ^ j * (C ((j : K) + 1) * q + P * derivative q) := by
      rw [hq, derivative_mul, derivative_pow, hPd]
      simp only [map_add, map_natCast, map_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        mul_one]
      ring
    have hE1 : P ^ j * (2 * a * (derivative N * (P * q)
          - N * (C ((j : K) + 1) * q + P * derivative q)) + derivative a * N * (P * q))
        = P ^ j * (2 * P ^ (j + 2) * q ^ 2) := by
      have h := hE
      rw [hM'] at h
      rw [hq] at h
      linear_combination h
    have hE2 := mul_left_cancel₀ (pow_ne_zero j hP0) hE1
    have hj1 : ((j : K) + 1) ≠ 0 := by
      have : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      simpa using this
    -- evaluate at x0: a(x0) = 0
    have ha0 : a.eval x0 = 0 := by
      have h := congrArg (Polynomial.eval x0) hE2
      simp only [eval_add, eval_mul, eval_sub, eval_pow, hPe, eval_C, eval_ofNat] at h
      rw [zero_pow (by omega)] at h
      have h' : a.eval x0 * (N.eval x0 * (((j : K) + 1) * q.eval x0)) = 0 := by
        linear_combination (-1 / 2 : K) * h
      rcases mul_eq_zero.mp h' with h1 | h1
      · exact h1
      · exfalso
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact hN0 h2
        · rcases mul_eq_zero.mp h2 with h3 | h3
          · exact hj1 h3
          · exact hq0 h3
    obtain ⟨a1, ha1⟩ := dvd_iff_isRoot.mpr ha0
    rw [← hP] at ha1
    have ha' : derivative a = a1 + P * derivative a1 := by
      rw [ha1, derivative_mul, hPd]; ring
    have hder0 : (derivative a).eval x0 ≠ 0 := by
      obtain ⟨u, v, huv⟩ := hsep
      have h1 := congrArg (Polynomial.eval x0) huv
      simp only [eval_add, eval_mul, eval_one, ha0, mul_zero, zero_add] at h1
      intro h0
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1
    have ha10 : a1.eval x0 ≠ 0 := by
      intro h0
      apply hder0
      rw [ha']
      simp [hPe, h0]
    have hE3 : P * (2 * a1 * (derivative N * (P * q)
          - N * (C ((j : K) + 1) * q + P * derivative q))
          + (a1 + P * derivative a1) * N * q)
        = P * (2 * P ^ (j + 1) * q ^ 2) := by
      have h := hE2
      rw [ha', ha1] at h
      linear_combination h
    have hE4 := mul_left_cancel₀ hP0 hE3
    have h := congrArg (Polynomial.eval x0) hE4
    simp only [eval_add, eval_mul, eval_sub, eval_pow, hPe, eval_C, eval_ofNat] at h
    rw [zero_pow (by omega)] at h
    have h' : a1.eval x0 * N.eval x0 * q.eval x0 * (-(2 * ((j : K) + 1)) + 1) = 0 := by
      linear_combination h
    have hc : (-(2 * ((j : K) + 1)) + 1) ≠ 0 := by
      have : ((2 * j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      intro h0
      apply this
      push_cast
      linear_combination -h0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha10 hN0) hq0) hc h'
  -- Step B: M is a nonzero constant.
  have hdeg : M.degree = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root M hne
    exact hroot x hx
  have hMC : M = C (M.coeff 0) := eq_C_of_degree_eq_zero hdeg
  set m := M.coeff 0 with hm
  have hm0 : m ≠ 0 := by
    intro h0
    apply hM
    rw [hMC, h0, map_zero]
  have hE0 : 2 * a * derivative N + derivative a * N = 2 * C m := by
    have h := hE
    rw [hMC] at h
    simp only [derivative_C, mul_zero, sub_zero] at h
    have hCm : (C m : K[X]) ≠ 0 := by simpa using hm0
    refine mul_left_cancel₀ hCm ?_
    linear_combination h
  -- Step C: degrees.
  obtain ⟨d', hd'⟩ : ∃ d', a.natDegree = d' + 2 := ⟨a.natDegree - 2, by omega⟩
  have hlc : a.coeff (d' + 2) ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr (show a ≠ 0 by
      intro h0; rw [h0] at hd'; simp at hd')
    rwa [leadingCoeff, hd'] at this
  have hN : N ≠ 0 := by
    intro h0
    rw [h0] at hE0
    simp at hE0
    exact hm0 (by simpa using hE0)
  have hlcN : N.coeff N.natDegree ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hN
    exact this
  have hrhs : ∀ n : ℕ, n ≠ 0 → (2 * C m : K[X]).coeff n = 0 := by
    intro n hn
    have : (2 * C m : K[X]) = C (2 * m) := by rw [map_mul, map_ofNat]
    rw [this, coeff_C]
    simp [hn]
  have hcoefa : (derivative a).coeff (d' + 1) = a.coeff (d' + 2) * ((d' : K) + 2) := by
    have e : d' + 1 + 1 = d' + 2 := rfl
    rw [coeff_derivative, e]; push_cast; ring
  rcases Nat.eq_zero_or_pos N.natDegree with hf | hf
  · -- N constant
    have hNC : N = C (N.coeff 0) := by
      have := eq_C_of_natDegree_eq_zero hf
      exact this
    have hn0 : N.coeff 0 ≠ 0 := by
      rw [hf] at hlcN; exact hlcN
    have hdN : derivative N = 0 := by rw [hNC]; simp
    rw [hdN, mul_zero, zero_add] at hE0
    have hc := congrArg (fun p => p.coeff (d' + 1)) hE0
    rw [hNC, coeff_mul_C, hrhs _ (by omega), hcoefa] at hc
    have hz : a.coeff (d' + 2) * ((d' : K) + 2) * N.coeff 0 = 0 := hc
    have h2 : ((d' : K) + 2) ≠ 0 := by
      have : ((d' + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa using this
    exact mul_ne_zero (mul_ne_zero hlc h2) hn0 hz
  · obtain ⟨f', hf'⟩ : ∃ f', N.natDegree = f' + 1 := ⟨N.natDegree - 1, by omega⟩
    have hcN : N.coeff (f' + 1) ≠ 0 := by rw [hf'] at hlcN; exact hlcN
    have h2a : 2 * a * derivative N = a * derivative N + a * derivative N := by ring
    rw [h2a] at hE0
    have hc := congrArg (fun p => p.coeff (d' + 2 + f')) hE0
    simp only [coeff_add] at hc
    have t1 : (a * derivative N).coeff (d' + 2 + f') = a.coeff (d' + 2) * (N.coeff (f' + 1) * ((f' : K) + 1)) := by
      rw [coeff_mul_add_eq_of_natDegree_le (df := d' + 2) (dg := f') (by omega)
        (by
          have := natDegree_derivative_le N
          omega)]
      rw [coeff_derivative]
    have t2 : (derivative a * N).coeff (d' + 2 + f') = a.coeff (d' + 2) * ((d' : K) + 2) * N.coeff (f' + 1) := by
      have e : d' + 2 + f' = (d' + 1) + (f' + 1) := by omega
      rw [e, coeff_mul_add_eq_of_natDegree_le (df := d' + 1) (dg := f' + 1)
        (by
          have := natDegree_derivative_le a
          omega) (by omega)]
      rw [hcoefa]
    rw [t1, t2, hrhs _ (by omega)] at hc
    have hz : a.coeff (d' + 2) * N.coeff (f' + 1) * (2 * ((f' : K) + 1) + ((d' : K) + 2)) = 0 := by
      linear_combination hc
    have h3 : (2 * ((f' : K) + 1) + ((d' : K) + 2)) ≠ 0 := by
      have : ((2 * (f' + 1) + (d' + 2) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa using this
    exact mul_ne_zero (mul_ne_zero hlc hcN) h3 hz

/-- `a = x^3 - x` is separable: `(-9 x) a + (3 x^2 - 2) a' = 2`. -/
theorem cubic_coprime : IsCoprime (X ^ 3 - X : ℂ[X]) (derivative (X ^ 3 - X : ℂ[X])) := by
  have h3 : (C (3 : ℂ) : ℂ[X]) = 3 := map_ofNat C 3
  have hd : derivative (X ^ 3 - X : ℂ[X]) = 3 * X ^ 2 - 1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X]
    norm_num [h3]
  rw [hd]
  have h2 : (C (1 / 2 : ℂ) : ℂ[X]) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  refine ⟨C (1 / 2 : ℂ) * (-9 * X), C (1 / 2 : ℂ) * (3 * X ^ 2 - 2), ?_⟩
  have key : (-9 * X) * (X ^ 3 - X : ℂ[X]) + (3 * X ^ 2 - 2) * (3 * X ^ 2 - 1) = 2 := by ring
  calc C (1 / 2 : ℂ) * (-9 * X) * (X ^ 3 - X : ℂ[X]) + C (1 / 2 : ℂ) * (3 * X ^ 2 - 2) * (3 * X ^ 2 - 1)
      = C (1 / 2 : ℂ) * ((-9 * X) * (X ^ 3 - X : ℂ[X]) + (3 * X ^ 2 - 2) * (3 * X ^ 2 - 1)) := by ring
    _ = C (1 / 2 : ℂ) * 2 := by rw [key]
    _ = 1 := h2

theorem cubic_degree : 2 ≤ (X ^ 3 - X : ℂ[X]).natDegree := by
  have : (X ^ 3 - X : ℂ[X]).natDegree = 3 := by compute_degree!
  omega

/-- No rational `R = N/M` solves `a R' + (a'/2) R = 1` for `a = x^3 - x`. -/
theorem cubic_no_rational_solution (N M : ℂ[X]) (hM : M ≠ 0) (hco : IsCoprime N M) :
    2 * (X ^ 3 - X : ℂ[X]) * (derivative N * M - N * derivative M)
      + derivative (X ^ 3 - X : ℂ[X]) * N * M ≠ 2 * M ^ 2 :=
  no_rational_solution _ cubic_coprime cubic_degree N M hM hco

end GreenNoSol

#print axioms GreenNoSol.no_rational_solution
#print axioms GreenNoSol.cubic_no_rational_solution
