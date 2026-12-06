noncomputable def Wc3 (a0 a1 : F) : F[X] :=
  Polynomial.C a0 * X ^ 0 + Polynomial.C a1 * X ^ 1

theorem mu3_1 (a0 a1 : F) :
    mu (Wc3 a0 a1) 1 = a0 + a1/2 := by
  have e : (K : F[X]) ^ 0 * (Wc3 a0 a1) ^ 1 =
      Polynomial.C (a0) * X ^ 0 + Polynomial.C (a1) * X ^ 1 := by
    simp only [K, Wc3, map_add, map_mul, map_sub, map_neg, map_pow, map_one, map_ofNat]
    ring
  unfold mu
  rw [show (1 : ℕ) - 1 = 0 from rfl, e]
  simp only [LinearMap.map_add, integ_CX]
  push_cast
  ring

theorem mu3_2 (a0 a1 : F) :
    mu (Wc3 a0 a1) 2 = a0^2/6 + a0*a1/6 + a1^2/20 := by
  have e : (K : F[X]) ^ 1 * (Wc3 a0 a1) ^ 2 =
      Polynomial.C (a0^2) * X ^ 1 + Polynomial.C (-a0^2 + 2*a0*a1) * X ^ 2 + Polynomial.C (-2*a0*a1 + a1^2) * X ^ 3 + Polynomial.C (-a1^2) * X ^ 4 := by
    simp only [K, Wc3, map_add, map_mul, map_sub, map_neg, map_pow, map_one, map_ofNat]
    ring
  unfold mu
  rw [show (2 : ℕ) - 1 = 1 from rfl, e]
  simp only [LinearMap.map_add, integ_CX]
  push_cast
  ring

/-- Cap 3: no nonzero `W` of degree at most 1 (coefficients `a0 a1` in `b`) has `mu_1 = ... = mu_2 = 0`. -/
theorem cap3_exclusion (a0 a1 : F) (h1 : mu (Wc3 a0 a1) 1 = 0) (h2 : mu (Wc3 a0 a1) 2 = 0) :
    a0 = 0 ∧ a1 = 0 := by
  rw [mu3_1] at h1
  rw [mu3_2] at h2
  have e0 : a0 ^ 2 = 0 := by linear_combination (-4*a0 - 3*a1) * h1 + (30) * h2
  have e1 : a1 ^ 2 = 0 := by linear_combination (-20*a0 - 10*a1) * h1 + (120) * h2
  exact ⟨(pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).1 e0, (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).1 e1⟩

noncomputable def Wc4 (a0 a1 a2 : F) : F[X] :=
  Polynomial.C a0 * X ^ 0 + Polynomial.C a1 * X ^ 1 + Polynomial.C a2 * X ^ 2

theorem mu4_1 (a0 a1 a2 : F) :
    mu (Wc4 a0 a1 a2) 1 = a0 + a1/2 + a2/3 := by
  have e : (K : F[X]) ^ 0 * (Wc4 a0 a1 a2) ^ 1 =
      Polynomial.C (a0) * X ^ 0 + Polynomial.C (a1) * X ^ 1 + Polynomial.C (a2) * X ^ 2 := by
    simp only [K, Wc4, map_add, map_mul, map_sub, map_neg, map_pow, map_one, map_ofNat]
    ring
  unfold mu
  rw [show (1 : ℕ) - 1 = 0 from rfl, e]
  simp only [LinearMap.map_add, integ_CX]
  push_cast
  ring

theorem mu4_2 (a0 a1 a2 : F) :
    mu (Wc4 a0 a1 a2) 2 = a0^2/6 + a0*a1/6 + a0*a2/10 + a1^2/20 + a1*a2/15 + a2^2/42 := by
  have e : (K : F[X]) ^ 1 * (Wc4 a0 a1 a2) ^ 2 =
      Polynomial.C (a0^2) * X ^ 1 + Polynomial.C (-a0^2 + 2*a0*a1) * X ^ 2 + Polynomial.C (-2*a0*a1 + 2*a0*a2 + a1^2) * X ^ 3 + Polynomial.C (-2*a0*a2 - a1^2 + 2*a1*a2) * X ^ 4 + Polynomial.C (-2*a1*a2 + a2^2) * X ^ 5 + Polynomial.C (-a2^2) * X ^ 6 := by
    simp only [K, Wc4, map_add, map_mul, map_sub, map_neg, map_pow, map_one, map_ofNat]
    ring
  unfold mu
  rw [show (2 : ℕ) - 1 = 1 from rfl, e]
  simp only [LinearMap.map_add, integ_CX]
  push_cast
  ring

theorem mu4_3 (a0 a1 a2 : F) :
    mu (Wc4 a0 a1 a2) 3 = a0^3/30 + a0^2*a1/20 + a0^2*a2/35 + a0*a1^2/35 + a0*a1*a2/28 + a0*a2^2/84 + a1^3/168 + a1^2*a2/84 + a1*a2^2/120 + a2^3/495 := by
  have e : (K : F[X]) ^ 2 * (Wc4 a0 a1 a2) ^ 3 =
      Polynomial.C (a0^3) * X ^ 2 + Polynomial.C (-2*a0^3 + 3*a0^2*a1) * X ^ 3 + Polynomial.C (a0^3 - 6*a0^2*a1 + 3*a0^2*a2 + 3*a0*a1^2) * X ^ 4 + Polynomial.C (3*a0^2*a1 - 6*a0^2*a2 - 6*a0*a1^2 + 6*a0*a1*a2 + a1^3) * X ^ 5 + Polynomial.C (3*a0^2*a2 + 3*a0*a1^2 - 12*a0*a1*a2 + 3*a0*a2^2 - 2*a1^3 + 3*a1^2*a2) * X ^ 6 + Polynomial.C (6*a0*a1*a2 - 6*a0*a2^2 + a1^3 - 6*a1^2*a2 + 3*a1*a2^2) * X ^ 7 + Polynomial.C (3*a0*a2^2 + 3*a1^2*a2 - 6*a1*a2^2 + a2^3) * X ^ 8 + Polynomial.C (3*a1*a2^2 - 2*a2^3) * X ^ 9 + Polynomial.C (a2^3) * X ^ 10 := by
    simp only [K, Wc4, map_add, map_mul, map_sub, map_neg, map_pow, map_one, map_ofNat]
    ring
  unfold mu
  rw [show (3 : ℕ) - 1 = 2 from rfl, e]
  simp only [LinearMap.map_add, integ_CX]
  push_cast
  ring

/-- Cap 4: no nonzero `W` of degree at most 2 (coefficients `a0 a1 a2` in `b`) has `mu_1 = ... = mu_3 = 0`. -/
theorem cap4_exclusion (a0 a1 a2 : F) (h1 : mu (Wc4 a0 a1 a2) 1 = 0) (h2 : mu (Wc4 a0 a1 a2) 2 = 0) (h3 : mu (Wc4 a0 a1 a2) 3 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  rw [mu4_1] at h1
  rw [mu4_2] at h2
  rw [mu4_3] at h3
  have e0 : a0 ^ 4 = 0 := by linear_combination (a0^3 - 23*a0^2*a1/2 - 425*a0^2*a2/21 - 12*a0*a1^2 - 157*a0*a1*a2/6 - 521*a0*a2^2/49 - 131*a1^3/28 - 654*a1^2*a2/49 - 1769*a1*a2^2/147 - 184*a2^3/49) * h1 + (15*a1^2/2 + 5*a1*a2 + 40*a2^2/21) * h2 + (330*a1 + 4180*a2/7) * h3
  have e1 : a1 ^ 4 = 0 := by linear_combination (-15312*a0^2*a1 - 275264*a0^2*a2/21 - 15332*a0*a1^2 - 442856*a0*a1*a2/21 - 339296*a0*a2^2/49 - 38350*a1^3/7 - 585948*a1^2*a2/49 - 1331144*a1*a2^2/147 - 354016*a2^3/147) * h1 + (120*a1^2 - 240*a1*a2 + 7360*a2^2/21) * h2 + (459360*a1 + 2752640*a2/7) * h3
  have e2 : a2 ^ 4 = 0 := by linear_combination (4158*a0^2*a2 + 4158*a0*a1*a2 + 2178*a0*a2^2 + 1485*a1^2*a2 + 1980*a1*a2^2 + 759*a2^3) * h1 + (0) * h2 + (-124740*a2) * h3
  exact ⟨(pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).1 e0, (pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).1 e1, (pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).1 e2⟩
