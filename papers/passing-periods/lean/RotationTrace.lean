import AlgebraicAnalysis.Weyl.PBW
import AlgebraicAnalysis.Weyl.Universal
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Rotation-twisted trace on the Weyl algebra
# (extension of Lemma 4 / Theorem 5 of "Passing periods": reflection -> rotation)

For a field K and ζ ∈ K, ζ ≠ 0, 1, let σ_ζ be the automorphism u ↦ ζ u, D ↦ ζ⁻¹ D of
A_1(K) = K[u]<D>  ([D,u] = 1 is preserved).  Put r = ζ/(1-ζ) and
  T(Σ a_j(u) D^j) = Σ r^j a_j^{(j)}(0),  i.e.  T(x^a ∂^p) = r^p p! [a = p].
For ζ = -1 this is the trace of Lemma 4 of the paper (r = -1/2).

Statements proved:
* `trace_one`:   T 1 = 1.
* `trace_twist`: T(A B) = T(B σ_ζ(A)) for all A, B.
* `no_partner`:  if σ_ζ(P) = P then P Q - Q P ≠ c for every Q and every c ≠ 0.
* `no_partner_root_of_unity`: over ℂ, for every m ≥ 2 and ζ = exp(2πi/m): no σ_ζ-invariant P of A_1(ℂ)
  has a partner Q in A_1(ℂ).  (P is σ_ζ-invariant iff every monomial u^a D^p of P has a - p ≡ 0 mod m.)

NOT modelled: power-series / Laurent coefficients, finite extensions of K((u)), the principal-part lemma
(so this is the polynomial-coefficient half of the rotation version of Theorem B only).
-/

open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.Weyl.IteratedEquivalence
  AlgebraicAnalysis.Weyl.PBW

namespace RotationTrace

noncomputable section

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

variable {K : Type} [Field K]

abbrev W (K : Type) [Field K] := AlgebraicAnalysis.Weyl.WeylAlg K 1

/-- the variable u -/
abbrev x : W K := presentedCoordinate K 0
/-- the derivative D -/
abbrev d : W K := presentedMomentum K 0

theorem weyl_rel : (d : W K) * x - x * d = 1 := by
  have h := freeWeylGenerator_commutator (k := K) (Matrix.J (Fin 1) K) (Sum.inl 0) (Sum.inr 0)
  have hJ : Matrix.J (Fin 1) K (Sum.inl 0) (Sum.inr 0) = -1 := by
    simp [Matrix.J]
  rw [hJ, ringCommutator_apply, map_neg, map_one] at h
  have h' : (x : W K) * d - d * x = -1 := h
  rw [← neg_sub, h', neg_neg]

/-- scaling factors on the generators: u ↦ ζ u, D ↦ ζ⁻¹ D -/
def sc (ζ : K) : PhaseVar 1 → K := fun i => Sum.elim (fun _ => ζ) (fun _ => ζ⁻¹) i

/-- The automorphism σ_ζ: u ↦ ζ u, D ↦ ζ⁻¹ D. -/
def sigma (ζ : K) (hζ : ζ ≠ 0) : W K →ₐ[K] W K :=
  AlgebraicAnalysis.Weyl.Universal.freeWeylLift (Matrix.J (Fin 1) K)
    (fun i => sc ζ i • freeWeylGenerator (Matrix.J (Fin 1) K) i)
    (fun i j => by
      have h := freeWeylGenerator_commutator (k := K) (Matrix.J (Fin 1) K) i j
      have e : ringCommutator (sc ζ i • freeWeylGenerator (Matrix.J (Fin 1) K) i)
            (sc ζ j • freeWeylGenerator (Matrix.J (Fin 1) K) j)
          = (sc ζ i * sc ζ j) • ringCommutator (freeWeylGenerator (Matrix.J (Fin 1) K) i)
              (freeWeylGenerator (Matrix.J (Fin 1) K) j) := by
        simp only [ringCommutator_apply, smul_mul_smul_comm, mul_comm (sc ζ j) (sc ζ i), smul_sub]
      rw [e, h, Algebra.smul_def, ← map_mul]
      congr 1
      rcases i with i | i <;> rcases j with j | j <;> (obtain rfl : j = i := Subsingleton.elim _ _) <;>
        simp [sc, Matrix.J, hζ]
      )

section Core
variable (ζ : K) (hζ : ζ ≠ 0)

theorem sigma_x : sigma ζ hζ x = ζ • x :=
  AlgebraicAnalysis.Weyl.Universal.freeWeylLift_generator (Matrix.J (Fin 1) K) _ _ (Sum.inl 0)

theorem sigma_d : sigma ζ hζ d = ζ⁻¹ • d :=
  AlgebraicAnalysis.Weyl.Universal.freeWeylLift_generator (Matrix.J (Fin 1) K) _ _ (Sum.inr 0)

end Core

/-- r = ζ/(1-ζ) -/
def rr (ζ : K) : K := ζ / (1 - ζ)

/-- the coefficient t(a,p) = T(x^a ∂^p) = r^p p! [a = p] -/
def t (ζ : K) (a p : ℕ) : K := if a = p then rr ζ ^ p * (p.factorial : K) else 0

abbrev basis1 (K : Type) [Field K] : Module.Basis (PhaseVar 1 →₀ ℕ) K (W K) := presentedPBWBasis K 1

theorem basis_eq (m : PhaseVar 1 →₀ ℕ) :
    basis1 K m = (x : W K) ^ (m (Sum.inl 0)) * (d : W K) ^ (m (Sum.inr 0)) := by
  unfold basis1
  rw [presentedPBWBasis_apply]
  simp [presentedOrderedMonomial]

/-- The twisted trace T(Σ a_j(u) D^j) = Σ r^j a_j^{(j)}(0). -/
def T (ζ : K) : W K →ₗ[K] K :=
  (basis1 K).constr K (fun m => t ζ (m (Sum.inl 0)) (m (Sum.inr 0)))

def idx (a p : ℕ) : PhaseVar 1 →₀ ℕ :=
  Finsupp.single (Sum.inl 0) a + Finsupp.single (Sum.inr 0) p

theorem T_mon (ζ : K) (a p : ℕ) : T ζ ((x : W K) ^ a * (d : W K) ^ p) = t ζ a p := by
  have h : T ζ (basis1 K (idx a p)) = t ζ a p := by
    unfold T
    rw [Module.Basis.constr_basis]
    simp [idx]
  rw [basis_eq] at h
  simpa [idx] using h

theorem trace_one (ζ : K) : T ζ (1 : W K) = 1 := by
  have := T_mon ζ 0 0
  simpa [t] using this

theorem x_mul_mon (a p : ℕ) : (x : W K) * (x ^ a * d ^ p) = x ^ (a + 1) * d ^ p := by
  rw [← mul_assoc, ← pow_succ']

theorem mon_mul_x (a p : ℕ) :
    ((x : W K) ^ a * d ^ p) * x = x ^ (a + 1) * d ^ p + p • (x ^ a * d ^ (p - 1)) := by
  cases p with
  | zero => simp [pow_succ]
  | succ q =>
    have h := pow_D_mul_u (weyl_rel (K := K)) q
    rw [mul_assoc, h, mul_add, ← mul_assoc, ← pow_succ, mul_smul_comm]
    simp

theorem d_mul_mon (a p : ℕ) :
    (d : W K) * (x ^ a * d ^ p) = x ^ a * d ^ (p + 1) + a • (x ^ (a - 1) * d ^ p) := by
  cases a with
  | zero => simp [pow_succ']
  | succ q =>
    have h := D_mul_pow_u (weyl_rel (K := K)) q
    rw [← mul_assoc, h, add_mul, mul_assoc, ← pow_succ' d p, smul_mul_assoc]
    simp

theorem mon_mul_d (a p : ℕ) : ((x : W K) ^ a * d ^ p) * d = x ^ a * d ^ (p + 1) := by
  rw [mul_assoc, ← pow_succ]

section Scalar
variable (ζ : K) (h1 : ζ ≠ 1)
include h1

theorem rr_rel : (1 - ζ) * rr ζ = ζ := by
  have : (1 - ζ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  unfold rr
  field_simp

/-- (1-ζ) t(a+1,p) = ζ p t(a,p-1) -/
theorem S1 (a p : ℕ) : (1 - ζ) * t ζ (a + 1) p = ζ * ((p : K) * t ζ a (p - 1)) := by
  cases p with
  | zero => simp [t]
  | succ q =>
    by_cases h : a = q
    · subst h
      have hr := rr_rel ζ h1
      simp only [t, ite_true, Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      calc (1 - ζ) * (rr ζ ^ (a + 1) * (((a : K) + 1) * (a.factorial : K)))
          = ((1 - ζ) * rr ζ) * (rr ζ ^ a * (((a : K) + 1) * (a.factorial : K))) := by ring
        _ = _ := by rw [hr]; ring
    · have h2 : ¬ (a + 1 = q + 1) := by omega
      simp [t, h, h2]

/-- (ζ-1) t(a,p+1) + ζ a t(a-1,p) = 0 -/
theorem S2 (a p : ℕ) : (ζ - 1) * t ζ a (p + 1) + ζ * ((a : K) * t ζ (a - 1) p) = 0 := by
  cases a with
  | zero => simp [t]
  | succ q =>
    by_cases h : q = p
    · subst h
      have hr := rr_rel ζ h1
      simp only [t, ite_true, Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      have hr' : (ζ - 1) * rr ζ = -ζ := by linear_combination (-1 : K) * hr
      calc (ζ - 1) * (rr ζ ^ (q + 1) * (((q : K) + 1) * (q.factorial : K)))
            + ζ * (((q : K) + 1) * (rr ζ ^ q * (q.factorial : K)))
          = ((ζ - 1) * rr ζ + ζ) * (rr ζ ^ q * (((q : K) + 1) * (q.factorial : K))) := by ring
        _ = 0 := by rw [hr']; ring
    · have h2 : ¬ (q + 1 = p + 1) := by omega
      simp [t, h, h2]

variable (hζ : ζ ≠ 0)
include hζ

theorem gen_x (B : W K) : T ζ (x * B) = T ζ (B * sigma ζ hζ x) := by
  have key : (T ζ ∘ₗ LinearMap.mulLeft K (x : W K)) =
      (T ζ ∘ₗ LinearMap.mulRight K (sigma ζ hζ x)) := by
    apply (basis1 K).ext
    intro m
    rw [basis_eq]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [x_mul_mon, sigma_x, mul_smul_comm, mon_mul_x, map_smul, map_add, map_nsmul, T_mon, T_mon,
      smul_eq_mul, nsmul_eq_mul]
    have := S1 ζ h1 (m (Sum.inl 0)) (m (Sum.inr 0))
    linear_combination this
  have := LinearMap.congr_fun key B
  simpa using this

theorem gen_d (B : W K) : T ζ (d * B) = T ζ (B * sigma ζ hζ d) := by
  have key : (T ζ ∘ₗ LinearMap.mulLeft K (d : W K)) =
      (T ζ ∘ₗ LinearMap.mulRight K (sigma ζ hζ d)) := by
    apply (basis1 K).ext
    intro m
    rw [basis_eq]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [d_mul_mon, sigma_d, mul_smul_comm, mon_mul_d, map_smul, map_add, map_nsmul, T_mon, T_mon,
      smul_eq_mul, nsmul_eq_mul]
    have := S2 ζ h1 (m (Sum.inl 0)) (m (Sum.inr 0))
    have hz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ
    -- goal: t a (p+1) + a t(a-1) p = ζ⁻¹ t a (p+1);  multiply S2 by ζ⁻¹
    have e : t ζ (m (Sum.inl 0)) (m (Sum.inr 0) + 1)
          + (m (Sum.inl 0) : K) * t ζ (m (Sum.inl 0) - 1) (m (Sum.inr 0))
          = ζ⁻¹ * t ζ (m (Sum.inl 0)) (m (Sum.inr 0) + 1) := by
      have := congrArg (fun y => ζ⁻¹ * y) this
      simp only [mul_zero] at this
      linear_combination this - (t ζ (m (Sum.inl 0)) (m (Sum.inr 0) + 1) + (m (Sum.inl 0) : K) * t ζ (m (Sum.inl 0) - 1) (m (Sum.inr 0))) * hz
    exact e
  have := LinearMap.congr_fun key B
  simpa using this

theorem twist_mul (A1 A2 : W K) (ha1 : ∀ B : W K, T ζ (A1 * B) = T ζ (B * sigma ζ hζ A1))
    (ha2 : ∀ B : W K, T ζ (A2 * B) = T ζ (B * sigma ζ hζ A2)) (B : W K) :
    T ζ (A1 * A2 * B) = T ζ (B * sigma ζ hζ (A1 * A2)) := by
  calc T ζ (A1 * A2 * B) = T ζ (A1 * (A2 * B)) := by rw [mul_assoc]
    _ = T ζ ((A2 * B) * sigma ζ hζ A1) := ha1 _
    _ = T ζ (A2 * (B * sigma ζ hζ A1)) := by rw [mul_assoc]
    _ = T ζ ((B * sigma ζ hζ A1) * sigma ζ hζ A2) := ha2 _
    _ = T ζ (B * sigma ζ hζ (A1 * A2)) := by rw [map_mul (sigma ζ hζ) A1 A2, mul_assoc]

theorem twist_add (A1 A2 : W K) (ha1 : ∀ B : W K, T ζ (A1 * B) = T ζ (B * sigma ζ hζ A1))
    (ha2 : ∀ B : W K, T ζ (A2 * B) = T ζ (B * sigma ζ hζ A2)) (B : W K) :
    T ζ ((A1 + A2) * B) = T ζ (B * sigma ζ hζ (A1 + A2)) := by
  rw [add_mul, map_add (sigma ζ hζ), mul_add]
  simp only [map_add]
  rw [ha1, ha2]

/-- Rotation version of Lemma 4: T(AB) = T(B σ_ζ(A)) for all A, B in the Weyl algebra. -/
theorem trace_twist (A B : W K) : T ζ (A * B) = T ζ (B * sigma ζ hζ A) := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective K (freeWeylRelation (Matrix.J (Fin 1) K)) A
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
      exact gen_x ζ h1 hζ B
    | inr j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      exact gen_d ζ h1 hζ B
  | mul a b ha hb =>
    intro B
    rw [map_mul (RingQuot.mkAlgHom K (freeWeylRelation (Matrix.J (Fin 1) K))) a b]
    exact twist_mul ζ h1 hζ _ _ ha hb B
  | add a b ha hb =>
    intro B
    rw [map_add (RingQuot.mkAlgHom K (freeWeylRelation (Matrix.J (Fin 1) K))) a b]
    exact twist_add ζ h1 hζ _ _ ha hb B

/-- Rotation version of Theorem 5 (polynomial coefficients): σ_ζ(P) = P gives T(PQ) = T(QP). -/
theorem trace_comm (P : W K) (hP : sigma ζ hζ P = P) (Q : W K) : T ζ (P * Q) = T ζ (Q * P) := by
  rw [trace_twist ζ h1 hζ, hP]

theorem no_partner (P : W K) (hP : sigma ζ hζ P = P) (Q : W K) (c : K) (hc : c ≠ 0) :
    P * Q - Q * P ≠ algebraMap K (W K) c := by
  intro h
  have h1' : T ζ (P * Q - Q * P) = 0 := by
    rw [map_sub, trace_comm ζ h1 hζ P hP Q, sub_self]
  rw [h] at h1'
  have h2 : T ζ (algebraMap K (W K) c) = c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, trace_one]; simp
  rw [h2] at h1'
  exact hc h1'

theorem no_partner_one (P : W K) (hP : sigma ζ hζ P = P) : ¬ ∃ Q : W K, P * Q - Q * P = 1 := by
  rintro ⟨Q, hQ⟩
  exact no_partner ζ h1 hζ P hP Q 1 one_ne_zero (by simpa using hQ)

end Scalar

/-- Over ℂ: for every m ≥ 2 and ζ = exp(2πi/m), no σ_ζ-invariant P in A_1(ℂ) has a partner. -/
theorem no_partner_root_of_unity (m : ℕ) (hm : 2 ≤ m) (P : W ℂ)
    (hP : sigma (Complex.exp (2 * Real.pi * Complex.I / m))
        (Complex.exp_ne_zero _) P = P) :
    ¬ ∃ Q : W ℂ, P * Q - Q * P = 1 := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m :=
    Complex.isPrimitiveRoot_exp m (by omega)
  have h1 : Complex.exp (2 * Real.pi * Complex.I / m) ≠ 1 := hprim.ne_one (by omega)
  exact no_partner_one _ h1 (Complex.exp_ne_zero _) P hP

#print axioms trace_one
#print axioms trace_twist
#print axioms trace_comm
#print axioms no_partner
#print axioms no_partner_one
#print axioms no_partner_root_of_unity

end
end RotationTrace
