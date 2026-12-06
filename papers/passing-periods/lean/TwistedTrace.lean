import AlgebraicAnalysis.Weyl.PBW
import AlgebraicAnalysis.Weyl.Universal

/-!
# Lemma 4 and Theorem 5 of "Passing periods" for the Weyl algebra A_1(Q)

Paper statements formalised here (polynomial-coefficient case, k = Q):

* Lemma 4:   T(1) = 1  and  T(A B) = T(B σ(A))  for all A, B in A_1(Q) = Q[u]<D>,
  where T(Σ a_j(u) D^j) = Σ (-1/2)^j a_j^{(j)}(0)  (normal order, coefficients on the left) and
  σ is the automorphism u ↦ -u, D ↦ -D.
* Theorem 5 (polynomial case): if σ(P) = P then T([P,Q]) = 0, hence [P,Q] ≠ c ≠ 0 for every Q.

Model.  `W = WeylAlg ℚ 1` is the presented Weyl algebra of the `algebraicAnalysis` package
(free algebra on x, ∂ modulo [∂,x] = 1), with its Poincaré–Birkhoff–Witt basis `x^a ∂^p`
(`presentedPBWBasis`, proved in the package).  T is defined on that basis by
T(x^a ∂^p) = (-1/2)^p p! if a = p, else 0 (this is (-1/2)^p * (u^a)^{(p)}(0)).

NOT modelled: power-series coefficients k[[u]] (the algebra A_reg of the paper), Laurent
coefficients, extension fields, and the principal-part Lemma 6.  This file proves the algebraic
core of the trace half of Theorem B for partners with polynomial coefficients over ℚ.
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

#print axioms trace_one
#print axioms trace_twist
#print axioms trace_comm
#print axioms no_partner
#print axioms no_partner_one

end
end PassingPeriods
