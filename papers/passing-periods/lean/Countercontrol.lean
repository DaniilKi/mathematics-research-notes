import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Theorem 8(a), (b) of "Passing periods": the homogeneous countercontrol u^3 D^15

Paper statements formalised here.

* Theorem 8(b): with E = uD and P = u^3 D^15 one has [E,P] = -12 P, and in a division ring
  P has the partner (1/12) E P^{-1}: [P, (1/12) E P^{-1}] = 1.
* Theorem 8(a), arithmetic core: R_k = -(5 c_k/(4k)) u^{-k} satisfies R_k' + k (1/(5u)) R_k = c_k u^{-1-k}
  (over the reals, u ≠ 0), i.e. the k-th test holds for the homogeneous operator.

Trust boundary: `R` is an abstract ring with elements `u`, `D` satisfying `D*u - u*D = 1`.
The paper applies this inside the division ring of formal pseudodifferential operators with
coefficients in k(u); that ring is classical and is NOT constructed here (hypotheses: a division ring
`K` over ℚ containing `u`, `D` with the Weyl relation and `P = u^3 D^15 ≠ 0`).  Theorem 8(a) is
stated for the exponent/coefficient identity only: the formal root W and residues are not modelled.
-/

section Weyl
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

/-- Paper, Theorem 8(b), first half: with E = uD and P = u^3 D^15, [E, P] = -12 P. -/
theorem commutator_E_P (hW : D * u - u * D = 1) :
    (u * D) * (u ^ 3 * D ^ 15) - (u ^ 3 * D ^ 15) * (u * D) = -12 * (u ^ 3 * D ^ 15) := by
  have a := D_mul_pow_u hW 2
  have b := pow_D_mul_u hW 14
  have e1 : (u * D) * (u ^ 3 * D ^ 15) = u * (D * u ^ 3) * D ^ 15 := by
    simp only [mul_assoc]
  have e2 : (u ^ 3 * D ^ 15) * (u * D) = u ^ 3 * (D ^ 15 * u) * D := by
    simp only [mul_assoc]
  have a' : D * u ^ 3 = u ^ 3 * D + 3 * u ^ 2 := by
    simpa [nsmul_eq_mul] using a
  have b' : D ^ 15 * u = u * D ^ 15 + 15 * D ^ 14 := by
    simpa [nsmul_eq_mul] using b
  rw [e1, e2, a', b']
  noncomm_ring

end Weyl

section DivisionRing
variable {K : Type*} [DivisionRing K] [Algebra ℚ K] {u D : K}

/-- Paper, Theorem 8(b): [P, E P^{-1}] = 12 for P = u^3 D^15, E = uD, in any division ring. -/
theorem partner_times_twelve (hW : D * u - u * D = 1) (hP : u ^ 3 * D ^ 15 ≠ 0) :
    (u ^ 3 * D ^ 15) * ((u * D) * (u ^ 3 * D ^ 15)⁻¹) - ((u * D) * (u ^ 3 * D ^ 15)⁻¹) * (u ^ 3 * D ^ 15) = 12 := by
  have h := commutator_E_P hW
  set P := u ^ 3 * D ^ 15 with hPdef
  set E := u * D with hEdef
  have h' : P * E = E * P + 12 * P := by
    have : E * P - P * E = -12 * P := h
    have h2 : P * E = E * P - (-12 * P) := by rw [← this]; abel
    rw [h2]; noncomm_ring
  have hinv : P * P⁻¹ = 1 := mul_inv_cancel₀ hP
  have hinv' : P⁻¹ * P = 1 := inv_mul_cancel₀ hP
  calc P * (E * P⁻¹) - (E * P⁻¹) * P = (P * E) * P⁻¹ - E * (P⁻¹ * P) := by simp only [mul_assoc]
    _ = (E * P + 12 * P) * P⁻¹ - E * 1 := by rw [h', hinv']
    _ = E * (P * P⁻¹) + 12 * (P * P⁻¹) - E := by noncomm_ring
    _ = 12 := by rw [hinv, mul_one, mul_one]; abel

/-- Paper, Theorem 8(b): the partner (1/12) E P^{-1}: [P, Q] = 1 with Q = (1/12) • (E P^{-1}). -/
theorem division_ring_partner (hW : D * u - u * D = 1) (hP : u ^ 3 * D ^ 15 ≠ 0) :
    ∃ Q : K, (u ^ 3 * D ^ 15) * Q - Q * (u ^ 3 * D ^ 15) = 1 := by
  set a : K := algebraMap ℚ K (1 / 12) with ha
  have hc : ∀ x : K, x * a = a * x := fun x => (Algebra.commutes _ x).symm
  refine ⟨a * ((u * D) * (u ^ 3 * D ^ 15)⁻¹), ?_⟩
  have e1 : (u ^ 3 * D ^ 15) * (a * ((u * D) * (u ^ 3 * D ^ 15)⁻¹))
      = a * ((u ^ 3 * D ^ 15) * ((u * D) * (u ^ 3 * D ^ 15)⁻¹)) := by
    rw [← mul_assoc, hc, mul_assoc]
  have e2 : (a * ((u * D) * (u ^ 3 * D ^ 15)⁻¹)) * (u ^ 3 * D ^ 15)
      = a * (((u * D) * (u ^ 3 * D ^ 15)⁻¹) * (u ^ 3 * D ^ 15)) := by
    rw [mul_assoc]
  rw [e1, e2, ← mul_sub, partner_times_twelve hW hP]
  have h12 : (12 : K) = algebraMap ℚ K 12 := by simp
  rw [h12, ha, ← map_mul]
  norm_num

end DivisionRing

section Exactness
/-- Paper, Theorem 8(a): the k-th test for P = u^3 D^15.  With l = 1/(5u) and S_k = c u^{-1-k},
the function R = -(5c/(4k)) u^{-k} satisfies R' + k l R = S_k  (u ≠ 0, k ≥ 1). -/
theorem homogeneous_test (c : ℝ) (k : ℕ) (hk : 0 < k) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (-(5 * c) / (4 * k)) * y ^ (-(k : ℤ)))
      (c * x ^ (-(k : ℤ) - 1) - (k : ℝ) * (1 / (5 * x)) * ((-(5 * c) / (4 * k)) * x ^ (-(k : ℤ)))) x := by
  have h := (hasDerivAt_zpow (-(k : ℤ)) x (Or.inl hx)).const_mul (-(5 * c) / (4 * k))
  convert h using 1
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have e : x ^ (-(k : ℤ) - 1) = x ^ (-(k : ℤ)) * x⁻¹ := zpow_sub_one₀ hx _
  rw [e]
  push_cast
  field_simp
  ring

end Exactness

#print axioms commutator_E_P
#print axioms partner_times_twelve
#print axioms division_ring_partner
#print axioms homogeneous_test
