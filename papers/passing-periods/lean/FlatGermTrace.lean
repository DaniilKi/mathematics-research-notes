import AlgebraicAnalysis.Weyl.PBW
import AlgebraicAnalysis.Weyl.Universal

/-!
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
-/

open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.Weyl.IteratedEquivalence
  AlgebraicAnalysis.Weyl.PBW

namespace PassingPeriods

noncomputable section

abbrev W := AlgebraicAnalysis.Weyl.WeylAlg ℚ 1

/-- the variable u -/
abbrev x : W := presentedCoordinate ℚ 0
/-- the derivative D -/
abbrev d : W := presentedMomentum ℚ 0

theorem weyl_rel : d * x - x * d = 1 := by
  have h := freeWeylGenerator_commutator (k := ℚ) (Matrix.J (Fin 1) ℚ) (Sum.inl 0) (Sum.inr 0)
  have hJ : Matrix.J (Fin 1) ℚ (Sum.inl 0) (Sum.inr 0) = -1 := by
    simp [Matrix.J, Matrix.one_apply]
  rw [hJ, ringCommutator_apply, map_neg, map_one] at h
  have h' : x * d - d * x = -1 := h
  rw [← neg_sub, h', neg_neg]

section Ring
variable {R : Type*} [Ring R] {u D : R}

theorem pow_D_mul_u (hW : D * u - u * D = 1) (n : ℕ) :
    D ^ (n + 1) * u = u * D ^ (n + 1) + (n + 1) • D ^ n := by
  have h1 : D * u = u * D + 1 := by rw [← hW]; abel
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [pow_succ' D (n + 1), mul_assoc, ih, mul_add, ← mul_assoc, h1, mul_smul_comm, ← pow_succ' D n,
      add_mul, one_mul, mul_assoc, ← pow_succ' D (n + 1), succ_nsmul' (D ^ (n + 1)) (n + 1)]
    abel

theorem D_mul_pow_u (hW : D * u - u * D = 1) (m : ℕ) :
    D * u ^ (m + 1) = u ^ (m + 1) * D + (m + 1) • u ^ m := by
  have h1 : D * u = u * D + 1 := by rw [← hW]; abel
  induction m with
  | zero => simp [h1]
  | succ m ih =>
    have key : D * u ^ (m + 1 + 1) = (u * D + 1) * u ^ (m + 1) := by
      rw [← h1, pow_succ' u (m + 1), ← mul_assoc]
    have p1 : u * u ^ (m + 1) = u ^ (m + 1 + 1) := (pow_succ' u (m + 1)).symm
    have p2 : u * u ^ m = u ^ (m + 1) := (pow_succ' u m).symm
    rw [key, add_mul, mul_assoc, ih, mul_add, ← mul_assoc, p1, mul_smul_comm, p2, one_mul,
      succ_nsmul' (u ^ (m + 1)) (m + 1)]
    abel

end Ring

/-- The automorphism σ: u ↦ -u, D ↦ -D. -/
def sigma : W →ₐ[ℚ] W :=
  AlgebraicAnalysis.Weyl.Universal.freeWeylLift (Matrix.J (Fin 1) ℚ)
    (fun i => -(freeWeylGenerator (Matrix.J (Fin 1) ℚ) i))
    (fun i j => by
      have h := freeWeylGenerator_commutator (k := ℚ) (Matrix.J (Fin 1) ℚ) i j
      calc ringCommutator (-(freeWeylGenerator (Matrix.J (Fin 1) ℚ) i))
              (-(freeWeylGenerator (Matrix.J (Fin 1) ℚ) j))
          = ringCommutator (freeWeylGenerator (Matrix.J (Fin 1) ℚ) i)
              (freeWeylGenerator (Matrix.J (Fin 1) ℚ) j) :=
            congrArg₂ (· - ·) (neg_mul_neg (freeWeylGenerator (Matrix.J (Fin 1) ℚ) i)
              (freeWeylGenerator (Matrix.J (Fin 1) ℚ) j))
              (neg_mul_neg (freeWeylGenerator (Matrix.J (Fin 1) ℚ) j)
              (freeWeylGenerator (Matrix.J (Fin 1) ℚ) i))
        _ = _ := h)

theorem sigma_x : sigma x = -x :=
  AlgebraicAnalysis.Weyl.Universal.freeWeylLift_generator (Matrix.J (Fin 1) ℚ) _ _ (Sum.inl 0)

theorem sigma_d : sigma d = -d :=
  AlgebraicAnalysis.Weyl.Universal.freeWeylLift_generator (Matrix.J (Fin 1) ℚ) _ _ (Sum.inr 0)

/-- the coefficient t(a,p) = T(x^a ∂^p) -/
def t (a p : ℕ) : ℚ := if a = p then (-1 / 2 : ℚ) ^ p * (p.factorial : ℚ) else 0

abbrev basis1 : Module.Basis (PhaseVar 1 →₀ ℕ) ℚ W := presentedPBWBasis ℚ 1

theorem basis_eq (m : PhaseVar 1 →₀ ℕ) :
    basis1 m = x ^ (m (Sum.inl 0)) * d ^ (m (Sum.inr 0)) := by
  unfold basis1
  rw [presentedPBWBasis_apply]
  simp [presentedOrderedMonomial]

/-- The twisted trace: T(Σ a_j(u) D^j) = Σ (-1/2)^j a_j^{(j)}(0). -/
def T : W →ₗ[ℚ] ℚ :=
  basis1.constr ℚ (fun m => t (m (Sum.inl 0)) (m (Sum.inr 0)))

def idx (a p : ℕ) : PhaseVar 1 →₀ ℕ :=
  Finsupp.single (Sum.inl 0) a + Finsupp.single (Sum.inr 0) p

theorem T_mon (a p : ℕ) : T (x ^ a * d ^ p) = t a p := by
  have h : T (basis1 (idx a p)) = t a p := by
    unfold T
    rw [Module.Basis.constr_basis]
    simp [idx]
  rw [basis_eq] at h
  simpa [idx] using h

theorem trace_one : T 1 = 1 := by
  have := T_mon 0 0
  simpa [t] using this

theorem x_mul_mon (a p : ℕ) : x * (x ^ a * d ^ p) = x ^ (a + 1) * d ^ p := by
  rw [← mul_assoc, ← pow_succ']

theorem mon_mul_x (a p : ℕ) :
    (x ^ a * d ^ p) * x = x ^ (a + 1) * d ^ p + p • (x ^ a * d ^ (p - 1)) := by
  cases p with
  | zero => simp [pow_succ]
  | succ q =>
    have h := pow_D_mul_u weyl_rel q
    rw [mul_assoc, h, mul_add, ← mul_assoc, ← pow_succ, mul_smul_comm]
    simp

theorem d_mul_mon (a p : ℕ) :
    d * (x ^ a * d ^ p) = x ^ a * d ^ (p + 1) + a • (x ^ (a - 1) * d ^ p) := by
  cases a with
  | zero => simp [pow_succ']
  | succ q =>
    have h := D_mul_pow_u weyl_rel q
    rw [← mul_assoc, h, add_mul, mul_assoc, ← pow_succ' d p, smul_mul_assoc]
    simp

theorem mon_mul_d (a p : ℕ) : (x ^ a * d ^ p) * d = x ^ a * d ^ (p + 1) := by
  rw [mul_assoc, ← pow_succ]

theorem S1 (a p : ℕ) : 2 * t (a + 1) p + (p : ℚ) * t a (p - 1) = 0 := by
  cases p with
  | zero => simp [t]
  | succ q =>
    by_cases h : a = q
    · subst h
      simp [t, Nat.factorial_succ, pow_succ]
      ring
    · have h2 : ¬ (a + 1 = q + 1) := by omega
      simp [t, h, h2]

theorem S2 (a p : ℕ) : 2 * t a (p + 1) + (a : ℚ) * t (a - 1) p = 0 := by
  cases a with
  | zero => simp [t]
  | succ q =>
    by_cases h : q = p
    · subst h
      simp [t, Nat.factorial_succ, pow_succ]
      ring
    · have h2 : ¬ (q + 1 = p + 1) := by omega
      simp [t, h, h2]

theorem hs_x (y : W) : T (y * sigma x) = -T (y * x) := by
  rw [sigma_x]
  exact (congrArg T (mul_neg y x)).trans (map_neg T _)

theorem hs_d (y : W) : T (y * sigma d) = -T (y * d) := by
  rw [sigma_d]
  exact (congrArg T (mul_neg y d)).trans (map_neg T _)

theorem gen_x (B : W) : T (x * B) = T (B * sigma x) := by
  have key : (T ∘ₗ LinearMap.mulLeft ℚ x) = (T ∘ₗ LinearMap.mulRight ℚ (sigma x)) := by
    apply basis1.ext
    intro m
    rw [basis_eq]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [x_mul_mon, hs_x, mon_mul_x, map_add, map_nsmul, T_mon, T_mon]
    have := S1 (m (Sum.inl 0)) (m (Sum.inr 0))
    rw [nsmul_eq_mul]
    linarith
  have := LinearMap.congr_fun key B
  simpa using this

theorem gen_d (B : W) : T (d * B) = T (B * sigma d) := by
  have key : (T ∘ₗ LinearMap.mulLeft ℚ d) = (T ∘ₗ LinearMap.mulRight ℚ (sigma d)) := by
    apply basis1.ext
    intro m
    rw [basis_eq]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [d_mul_mon, hs_d, mon_mul_d, map_add, map_nsmul, T_mon, T_mon]
    have := S2 (m (Sum.inl 0)) (m (Sum.inr 0))
    rw [nsmul_eq_mul]
    linarith
  have := LinearMap.congr_fun key B
  simpa using this

theorem twist_mul (A1 A2 : W) (h1 : ∀ B : W, T (A1 * B) = T (B * sigma A1))
    (h2 : ∀ B : W, T (A2 * B) = T (B * sigma A2)) (B : W) :
    T (A1 * A2 * B) = T (B * sigma (A1 * A2)) := by
  calc T (A1 * A2 * B) = T (A1 * (A2 * B)) := by rw [mul_assoc]
    _ = T ((A2 * B) * sigma A1) := h1 _
    _ = T (A2 * (B * sigma A1)) := by rw [mul_assoc]
    _ = T ((B * sigma A1) * sigma A2) := h2 _
    _ = T (B * sigma (A1 * A2)) := by rw [map_mul sigma A1 A2, mul_assoc]

theorem twist_add (A1 A2 : W) (h1 : ∀ B : W, T (A1 * B) = T (B * sigma A1))
    (h2 : ∀ B : W, T (A2 * B) = T (B * sigma A2)) (B : W) :
    T ((A1 + A2) * B) = T (B * sigma (A1 + A2)) := by
  rw [add_mul, map_add sigma, mul_add]
  simp only [map_add]
  rw [h1, h2]

/-- Lemma 4 (paper): T(AB) = T(B σ(A)) for all A, B in the Weyl algebra. -/
theorem trace_twist (A B : W) : T (A * B) = T (B * sigma A) := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ (freeWeylRelation (Matrix.J (Fin 1) ℚ)) A
  revert B
  induction a with
  | grade0 r =>
    intro B
    rw [AlgHom.commutes, AlgHom.commutes]
    simp [Algebra.algebraMap_eq_smul_one]
  | grade1 i =>
    intro B
    cases i with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      exact gen_x B
    | inr j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      exact gen_d B
  | mul a b ha hb =>
    intro B
    rw [map_mul (RingQuot.mkAlgHom ℚ (freeWeylRelation (Matrix.J (Fin 1) ℚ))) a b]
    exact twist_mul _ _ ha hb B
  | add a b ha hb =>
    intro B
    rw [map_add (RingQuot.mkAlgHom ℚ (freeWeylRelation (Matrix.J (Fin 1) ℚ))) a b]
    exact twist_add _ _ ha hb B

/-- Theorem 5 (paper), polynomial coefficients over ℚ: for σ-invariant P, T(PQ) = T(QP). -/
theorem trace_comm (P : W) (hP : sigma P = P) (Q : W) : T (P * Q) = T (Q * P) := by
  rw [trace_twist, hP]

theorem no_partner (P : W) (hP : sigma P = P) (Q : W) (c : ℚ) (hc : c ≠ 0) :
    P * Q - Q * P ≠ algebraMap ℚ W c := by
  intro h
  have h1 : T (P * Q - Q * P) = 0 := by rw [map_sub, trace_comm P hP Q, sub_self]
  rw [h] at h1
  have h2 : T (algebraMap ℚ W c) = c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, trace_one]; simp
  rw [h2] at h1
  exact hc h1

theorem no_partner_one (P : W) (hP : sigma P = P) : ¬ ∃ Q : W, P * Q - Q * P = 1 := by
  rintro ⟨Q, hQ⟩
  exact no_partner P hP Q 1 one_ne_zero (by simpa using hQ)

/-- E = u D. -/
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
