"""Generates lean/FlatGermTrace.lean from lean/TwistedTrace.lean (body repeated) plus the Proposition 7 part. Run from lean/ :  python -X utf8 ../checks/gen_lean_flat.py"""
t=open('TwistedTrace.lean',encoding='utf-8',newline='').read().replace('\r\n','\n')
i=t.index('/-!'); j=t.index('-/',i)+2
doc='''/-!
# Proposition 7 of "Passing periods" (flat germs), polynomial-coefficient case, over A_1(Q)

Paper statement formalised here.  Let S be sigma-invariant (the paper takes S of order 5, so S^3 has order 15),
P = S^3 + B where every monomial u^a D^p of B has a >= N and p <= 15 ("P of order <= 15 and all coefficients of
P - S^3 divisible by u^N"), and Q of order <= n with n + 15 < N.  Then T(PQ - QP) = 0, hence PQ - QP != 1.

Proof formalised: T vanishes on every weight vector of nonzero weight (weight = eigenvalue of ad(uD), and
T(uD B) = T(B uD) because sigma(uD) = uD), u^a D^p has weight a - p, weights add under products, so
T(B Q) = T(Q B) = 0 for monomials with a + c > p + r, and T([S^3, Q]) = 0 by Theorem 5.

Model: the same as `TwistedTrace.lean` (the body of that file is repeated so that this file is self-contained).
NOT modelled: power-series coefficients (A_reg), Laurent coefficients; the hypothesis on P - S^3 is stated as
membership in the span of the monomials u^a D^p, a >= N, p <= 15, which is the polynomial-coefficient form of
"coefficients divisible by u^N, order <= 15"; the hypothesis that S has order 5 is not used (only sigma S = S).
-/'''
t=t[:i]+doc+t[j:]
cut=t.index('#print axioms trace_one')
body=t[:cut]
new='''/-- E = u D. -/
def Eop : W := x * d

theorem sigma_E : sigma Eop = Eop := by
  show sigma (x * d) = x * d
  rw [map_mul, sigma_x, sigma_d]
  exact neg_mul_neg x d

theorem E_mul_mon (a p : ℕ) :
    Eop * (x ^ a * d ^ p) = x ^ (a + 1) * d ^ (p + 1) + a • (x ^ a * d ^ p) := by
  show x * d * (x ^ a * d ^ p) = _
  rw [mul_assoc, d_mul_mon, mul_add, x_mul_mon, mul_smul_comm, x_mul_mon]
  cases a with
  | zero => simp
  | succ q => simp

theorem mon_mul_E (a p : ℕ) :
    (x ^ a * d ^ p) * Eop = x ^ (a + 1) * d ^ (p + 1) + p • (x ^ a * d ^ p) := by
  show (x ^ a * d ^ p) * (x * d) = _
  rw [← mul_assoc, mon_mul_x, add_mul, mon_mul_d, smul_mul_assoc, mon_mul_d]
  cases p with
  | zero => simp
  | succ q => simp

theorem E_comm_mon (a p : ℕ) :
    Eop * (x ^ a * d ^ p) - (x ^ a * d ^ p) * Eop = ((a : ℤ) - p) • (x ^ a * d ^ p) := by
  rw [E_mul_mon, mon_mul_E, add_sub_add_left_eq_sub, sub_zsmul, natCast_zsmul, natCast_zsmul]
  abel

theorem T_comm_E (B : W) : T (Eop * B) = T (B * Eop) := by
  rw [trace_twist, sigma_E]

/-- B is a weight vector of weight w for ad(uD). -/
def IsWt (w : ℤ) (B : W) : Prop := Eop * B - B * Eop = w • B

theorem T_wt_zero {w : ℤ} (hw : w ≠ 0) {B : W} (h : IsWt w B) : T B = 0 := by
  have h1 : T (Eop * B - B * Eop) = 0 := by rw [map_sub, T_comm_E, sub_self]
  unfold IsWt at h
  rw [h, map_zsmul] at h1
  simpa [hw] using h1

theorem wt_mul {w1 w2 : ℤ} {A B : W} (hA : IsWt w1 A) (hB : IsWt w2 B) :
    IsWt (w1 + w2) (A * B) := by
  unfold IsWt at hA hB ⊢
  have key : Eop * (A * B) - (A * B) * Eop
      = (Eop * A - A * Eop) * B + A * (Eop * B - B * Eop) := by
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  rw [key, hA, hB, smul_mul_assoc, mul_smul_comm, add_zsmul]

theorem wt_mon (a p : ℕ) : IsWt ((a : ℤ) - p) (x ^ a * d ^ p) := E_comm_mon a p

theorem T_monmon (a p c r : ℕ) (h : a + c ≠ p + r) :
    T ((x ^ a * d ^ p) * (x ^ c * d ^ r)) = 0 := by
  refine T_wt_zero ?_ (wt_mul (wt_mon a p) (wt_mon c r))
  intro h0
  apply h
  omega

/-- monomials u^a D^p with a >= N, p <= 15 -/
def flatSet (N : ℕ) : Set W := {B | ∃ a p : ℕ, N ≤ a ∧ p ≤ 15 ∧ B = x ^ a * d ^ p}

/-- monomials u^c D^r with r <= n (differential operators of order <= n) -/
def lowSet (n : ℕ) : Set W := {Q | ∃ c r : ℕ, r ≤ n ∧ Q = x ^ c * d ^ r}

theorem T_flat_low (N n : ℕ) (hN : n + 15 < N) {B Q : W}
    (hB : B ∈ Submodule.span ℚ (flatSet N)) (hQ : Q ∈ Submodule.span ℚ (lowSet n)) :
    T (B * Q) = 0 ∧ T (Q * B) = 0 := by
  have mono : ∀ B0 ∈ flatSet N, ∀ Q' ∈ Submodule.span ℚ (lowSet n),
      T (B0 * Q') = 0 ∧ T (Q' * B0) = 0 := by
    intro B0 hB0 Q' hQ'
    obtain ⟨a, p, ha, hp, rfl⟩ := hB0
    induction hQ' using Submodule.span_induction with
    | mem Q0 hQ0 =>
      obtain ⟨c, r, hr, rfl⟩ := hQ0
      exact ⟨T_monmon a p c r (by omega), T_monmon c r a p (by omega)⟩
    | zero => simp
    | add y z _ _ hy hz =>
      refine ⟨?_, ?_⟩
      · rw [mul_add, map_add, hy.1, hz.1, add_zero]
      · rw [add_mul, map_add, hy.2, hz.2, add_zero]
    | smul s y _ hy =>
      refine ⟨?_, ?_⟩
      · rw [mul_smul_comm, map_smul, hy.1, smul_zero]
      · rw [smul_mul_assoc, map_smul, hy.2, smul_zero]
  induction hB using Submodule.span_induction with
  | mem B0 hB0 => exact mono B0 hB0 Q hQ
  | zero => simp
  | add y z _ _ hy hz =>
    refine ⟨?_, ?_⟩
    · rw [add_mul, map_add, hy.1, hz.1, add_zero]
    · rw [mul_add, map_add, hy.2, hz.2, add_zero]
  | smul s y _ hy =>
    refine ⟨?_, ?_⟩
    · rw [smul_mul_assoc, map_smul, hy.1, smul_zero]
    · rw [mul_smul_comm, map_smul, hy.2, smul_zero]

/-- Proposition 7 (paper), polynomial coefficients: T([S^3 + B, Q]) = 0. -/
theorem prop7_poly (S B Q : W) (hS : sigma S = S) (N n : ℕ) (hN : n + 15 < N)
    (hB : B ∈ Submodule.span ℚ (flatSet N)) (hQ : Q ∈ Submodule.span ℚ (lowSet n)) :
    T ((S ^ 3 + B) * Q - Q * (S ^ 3 + B)) = 0 := by
  have hS3 : sigma (S ^ 3) = S ^ 3 := by rw [map_pow, hS]
  have h1 := T_flat_low N n hN hB hQ
  rw [add_mul, mul_add, map_sub, map_add, map_add, trace_comm (S ^ 3) hS3 Q, h1.1, h1.2]
  simp

theorem prop7_no_partner (S B Q : W) (hS : sigma S = S) (N n : ℕ) (hN : n + 15 < N)
    (hB : B ∈ Submodule.span ℚ (flatSet N)) (hQ : Q ∈ Submodule.span ℚ (lowSet n)) :
    (S ^ 3 + B) * Q - Q * (S ^ 3 + B) ≠ 1 := by
  intro h
  have h1 := prop7_poly S B Q hS N n hN hB hQ
  rw [h, trace_one] at h1
  exact one_ne_zero h1

#print axioms T_wt_zero
#print axioms T_monmon
#print axioms T_flat_low
#print axioms prop7_poly
#print axioms prop7_no_partner

end
end PassingPeriods
'''
open('FlatGermTrace.lean','w',encoding='utf-8',newline='').write((body+new).replace('\n','\r\n'))
