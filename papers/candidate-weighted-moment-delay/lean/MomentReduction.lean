import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Weighted moment note: the reduction in the Theorem

Setting of the paper: `K = b(1-b)`, `T = K W` with `W` a polynomial in `b`, `z = K x`,
`E = T + T/z`, `F = T + z`, `P = E + F`, `Q = 2E + F`, `tau(H) = int_0^1 [x^{-1}] H(b,x) db`,
`mu_j = int_0^1 T^j / K db`.

What is modelled.  `F` is a field of characteristic zero (the paper uses `Q`-bar or `C`).
`b` is the polynomial variable `X`.  `x` is `LaurentPolynomial.T 1` over the coefficient ring `F[X]`.
Since `T/z = W/x` is a polynomial times `x^{-1}`, `E = C (K W) + C W * T(-1)` and
`F = C (K W) + C K * T 1`.  `integ` is the linear functional `int_0^1` on `F[X]` given on monomials by
`b^n -> 1/(n+1)`; `mu W k = integ (K^(k-1) W^k)` (this equals `int_0^1 T^k/K`).

Statements proved:
* `tau_E_F` : `tau(E^i F^j) = sum_l C(i,l+1) C(j,l) mu_{i+j-l}`  (identity (1) of the replay `moment_reduction.py`),
* `hide_iff` : `tau(P^i Q^j) = 0` for all `1 <= i+j <= N` iff `mu_1 = ... = mu_N = 0`.
* (round 2) `cap3_exclusion`, `cap4_exclusion`, `cap3_poly`, `cap4_poly`, `no_hiding_cap3`, `no_hiding_cap4`: the lower bounds of the
  note at caps 3 and 4 (no nonzero `W` of degree <= 1 resp. <= 2 hides 2 resp. 3 orders), by explicit cofactors.

What is not modelled.  The integral over `[0,1]` as a Riemann integral (only the coefficientwise
functional, which is what the integral is on polynomials); existence of profiles hiding `N` orders
(counting argument with the height theorem), nonvanishing of a later moment (log-term argument).
-/

open Polynomial LaurentPolynomial Finset

namespace MomentReduction

variable {F : Type*} [Field F] [CharZero F]

/-- `int_0^1` on polynomials: `b^n ↦ 1/(n+1)`. -/
noncomputable def integ : F[X] →ₗ[F] F :=
  Polynomial.lsum (fun n => (1 / ((n : F) + 1)) • LinearMap.id)

theorem integ_monomial (n : ℕ) (a : F) : integ (monomial n a) = a / ((n : F) + 1) := by
  simp [integ, Polynomial.lsum_apply, div_eq_mul_inv, mul_comm]

noncomputable def K : F[X] := X * (1 - X)

/-- `mu_k = int_0^1 K^(k-1) W^k = int_0^1 T^k / K`. -/
noncomputable def mu (W : F[X]) (k : ℕ) : F := integ (K ^ (k - 1) * W ^ k)

/-- The coefficient of `x^{-1}`. -/
noncomputable def coefm : F[X][T;T⁻¹] →+ F[X] where
  toFun H := H.coeff (-1)
  map_zero' := by simp
  map_add' _ _ := by simp

theorem coefm_C_mul_T (r : F[X]) (n : ℤ) :
    coefm (LaurentPolynomial.C r * T n) = if n = -1 then r else 0 := by
  rw [← single_eq_C_mul_T]
  show ((AddMonoidAlgebra.single n r : F[X][T;T⁻¹])).coeff (-1) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

noncomputable def tau (H : F[X][T;T⁻¹]) : F := integ (coefm H)

noncomputable def EE (W : F[X]) : F[X][T;T⁻¹] := LaurentPolynomial.C (K * W) + LaurentPolynomial.C W * T (-1)
noncomputable def FF (W : F[X]) : F[X][T;T⁻¹] := LaurentPolynomial.C (K * W) + LaurentPolynomial.C K * T 1
noncomputable def PP (W : F[X]) : F[X][T;T⁻¹] := EE W + FF W
noncomputable def QQ (W : F[X]) : F[X][T;T⁻¹] := 2 * EE W + FF W

/-- additive version of `tau` (the integral of the coefficient of `x^{-1}`) -/
noncomputable def tauHom : F[X][T;T⁻¹] →+ F :=
  integ.toAddMonoidHom.comp coefm

theorem tauHom_apply (H : F[X][T;T⁻¹]) : tauHom H = tau H := rfl

theorem tau_C_mul_T (r : F[X]) (n : ℤ) :
    tau (LaurentPolynomial.C r * T n) = if n = -1 then integ r else 0 := by
  unfold tau
  rw [coefm_C_mul_T]
  split_ifs <;> simp

theorem term_eq (W : F[X]) (a b p q : ℕ) :
    (LaurentPolynomial.C W * T (-1)) ^ a * LaurentPolynomial.C (K * W) ^ p
      * ((LaurentPolynomial.C K * T 1) ^ b * LaurentPolynomial.C (K * W) ^ q)
    = LaurentPolynomial.C (W ^ a * K ^ b * (K * W) ^ (p + q)) * T ((b : ℤ) - a) := by
  have h1 : (T (-1 : ℤ) : F[X][T;T⁻¹]) ^ a = T (-(a : ℤ)) := by
    rw [T_pow]; congr 1; ring
  have h2 : (T (1 : ℤ) : F[X][T;T⁻¹]) ^ b = T (b : ℤ) := by
    rw [T_pow]; congr 1; ring
  have h3 : (T ((b : ℤ) - a) : F[X][T;T⁻¹]) = T (-(a : ℤ)) * T (b : ℤ) := by
    rw [← T_add]; congr 1; ring
  rw [h3, mul_pow, mul_pow, h1, h2, pow_add]
  simp only [map_mul, map_pow]
  ring

/-- Identity (1) of the replay `moment_reduction.py`: `tau(E^i F^j) = sum_l C(i,l+1) C(j,l) mu_{i+j-l}`. -/
theorem tau_E_F (W : F[X]) (i j : ℕ) :
    tau (EE W ^ i * FF W ^ j) =
      ∑ l ∈ range (j + 1), ((i.choose (l + 1) * j.choose l : ℕ) : F) * mu W (i + j - l) := by
  have hE : EE W = (LaurentPolynomial.C W * T (-1)) + LaurentPolynomial.C (K * W) := add_comm _ _
  have hF : FF W = (LaurentPolynomial.C K * T 1) + LaurentPolynomial.C (K * W) := add_comm _ _
  have key : ∀ a b : ℕ,
      tauHom ((LaurentPolynomial.C W * T (-1)) ^ a * LaurentPolynomial.C (K * W) ^ (i - a)
          * (i.choose a : F[X][T;T⁻¹])
        * ((LaurentPolynomial.C K * T 1) ^ b * LaurentPolynomial.C (K * W) ^ (j - b)
          * (j.choose b : F[X][T;T⁻¹])))
      = ((i.choose a * j.choose b : ℕ) : F) *
          (if (b : ℤ) - a = -1 then integ (W ^ a * K ^ b * (K * W) ^ (i - a + (j - b))) else 0) := by
    intro a b
    have h1 : (LaurentPolynomial.C W * T (-1)) ^ a * LaurentPolynomial.C (K * W) ^ (i - a)
          * (i.choose a : F[X][T;T⁻¹])
        * ((LaurentPolynomial.C K * T 1) ^ b * LaurentPolynomial.C (K * W) ^ (j - b)
          * (j.choose b : F[X][T;T⁻¹]))
        = ((i.choose a * j.choose b : ℕ) : F[X][T;T⁻¹]) *
          (LaurentPolynomial.C (W ^ a * K ^ b * (K * W) ^ (i - a + (j - b))) * T ((b : ℤ) - a)) := by
      rw [← term_eq]; push_cast; ring
    rw [h1, ← nsmul_eq_mul, map_nsmul, tauHom_apply, tau_C_mul_T, nsmul_eq_mul]
  rw [hE, hF, add_pow, add_pow, Finset.sum_mul_sum]
  show tauHom _ = _
  rw [map_sum]
  simp only [map_sum]
  simp only [key]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  have hiff : ∀ a : ℕ, ((b : ℤ) - a = -1) ↔ a = b + 1 := by intro a; omega
  simp only [hiff, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  have hb' : b < j + 1 := Finset.mem_range.mp hb
  split_ifs with h
  · have hb1 : b + 1 ≤ i := by have := Finset.mem_range.mp h; omega
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ j by omega)
    have e1 : b + 1 + c - (b + 1) + (b + d - b) = c + d := by omega
    have e2 : b + 1 + c + (b + d) - b = b + 1 + c + d := by omega
    have e3 : b + 1 + c + d - 1 = b + c + d := by omega
    rw [e1, e2]
    unfold mu
    rw [e3]
    congr 2
    ring
  · have : i < b + 1 := by have := Finset.mem_range.not.mp h; omega
    simp [Nat.choose_eq_zero_of_lt this]

theorem tau_EF_zero (W : F[X]) (n : ℕ) (h : ∀ k, 1 ≤ k → k ≤ n → mu W k = 0)
    (i j : ℕ) (hij : i + j = n) (hn : 1 ≤ n) : tau (EE W ^ i * FF W ^ j) = 0 := by
  rw [tau_E_F]
  apply Finset.sum_eq_zero
  intro l hl
  have hl' : l < j + 1 := Finset.mem_range.mp hl
  by_cases hc : i.choose (l + 1) = 0
  · simp [hc]
  · have : l + 1 ≤ i := by
      by_contra hh
      exact hc (Nat.choose_eq_zero_of_lt (by omega))
    rw [h (i + j - l) (by omega) (by omega)]
    simp

theorem tau_EF_lead (W : F[X]) (n : ℕ) (h : ∀ k, 1 ≤ k → k < n → mu W k = 0)
    (i j : ℕ) (hij : i + j = n) (hn : 1 ≤ n) : tau (EE W ^ i * FF W ^ j) = (i : F) * mu W n := by
  rw [tau_E_F, Finset.sum_eq_single 0]
  · simp [hij]
  · intro l hl hl0
    have hl' : l < j + 1 := Finset.mem_range.mp hl
    by_cases hc : i.choose (l + 1) = 0
    · simp [hc]
    · have : l + 1 ≤ i := by
        by_contra hh
        exact hc (Nat.choose_eq_zero_of_lt (by omega))
      rw [h (i + j - l) (by omega) (by omega)]
      simp
  · intro h0
    exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- the additive span of the monomials `E^a F^b` with `a + b = n` -/
noncomputable def V (W : F[X]) (n : ℕ) : AddSubmonoid F[X][T;T⁻¹] :=
  AddSubmonoid.closure {x | ∃ a b : ℕ, a + b = n ∧ x = EE W ^ a * FF W ^ b}

theorem lin_mem (W : F[X]) (p q n : ℕ) {x : F[X][T;T⁻¹]} (hx : x ∈ V W n) :
    ((p : F[X][T;T⁻¹]) * EE W + (q : F[X][T;T⁻¹]) * FF W) * x ∈ V W (n + 1) := by
  unfold V at hx ⊢
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, hab, rfl⟩ := hx
    have g1 : EE W ^ (a + 1) * FF W ^ b ∈ AddSubmonoid.closure
        {x | ∃ a b : ℕ, a + b = n + 1 ∧ x = EE W ^ a * FF W ^ b} :=
      AddSubmonoid.subset_closure ⟨a + 1, b, by omega, rfl⟩
    have g2 : EE W ^ a * FF W ^ (b + 1) ∈ AddSubmonoid.closure
        {x | ∃ a b : ℕ, a + b = n + 1 ∧ x = EE W ^ a * FF W ^ b} :=
      AddSubmonoid.subset_closure ⟨a, b + 1, by omega, rfl⟩
    have : ((p : F[X][T;T⁻¹]) * EE W + (q : F[X][T;T⁻¹]) * FF W) * (EE W ^ a * FF W ^ b)
        = p • (EE W ^ (a + 1) * FF W ^ b) + q • (EE W ^ a * FF W ^ (b + 1)) := by
      simp only [nsmul_eq_mul]; ring
    rw [this]
    exact add_mem (AddSubmonoid.nsmul_mem _ g1 _) (AddSubmonoid.nsmul_mem _ g2 _)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy

theorem PP_mem (W : F[X]) {n : ℕ} {x : F[X][T;T⁻¹]} (hx : x ∈ V W n) : PP W * x ∈ V W (n + 1) := by
  have := lin_mem W 1 1 n hx
  simpa [PP] using this

theorem QQ_mem (W : F[X]) {n : ℕ} {x : F[X][T;T⁻¹]} (hx : x ∈ V W n) : QQ W * x ∈ V W (n + 1) := by
  have := lin_mem W 2 1 n hx
  simpa [QQ] using this

theorem one_mem (W : F[X]) : (1 : F[X][T;T⁻¹]) ∈ V W 0 :=
  AddSubmonoid.subset_closure ⟨0, 0, rfl, by simp⟩

theorem QQ_pow_mem (W : F[X]) (j : ℕ) : QQ W ^ j ∈ V W j := by
  induction j with
  | zero => simpa using one_mem W
  | succ j ih => rw [pow_succ']; exact QQ_mem W ih

theorem PP_pow_mul_mem (W : F[X]) (i : ℕ) : ∀ (n : ℕ) (x : F[X][T;T⁻¹]), x ∈ V W n →
    PP W ^ i * x ∈ V W (i + n) := by
  induction i with
  | zero => intro n x hx; simpa using hx
  | succ i ih =>
    intro n x hx
    have := ih (n + 1) (PP W * x) (PP_mem W hx)
    rw [pow_succ, mul_assoc]
    have e : i + (n + 1) = i + 1 + n := by omega
    rwa [e] at this

theorem PQ_mem (W : F[X]) (i j : ℕ) : PP W ^ i * QQ W ^ j ∈ V W (i + j) :=
  PP_pow_mul_mem W i j (QQ W ^ j) (QQ_pow_mem W j)

theorem V_tau_zero (W : F[X]) (n : ℕ) (hn : 1 ≤ n) (h : ∀ k, 1 ≤ k → k ≤ n → mu W k = 0)
    {x : F[X][T;T⁻¹]} (hx : x ∈ V W n) : tau x = 0 := by
  have : V W n ≤ AddMonoidHom.mker (tauHom : F[X][T;T⁻¹] →+ F) := by
    unfold V
    rw [AddSubmonoid.closure_le]
    rintro x ⟨a, b, hab, rfl⟩
    exact tau_EF_zero W n h a b hab hn
  have h2 := this hx
  simpa [AddMonoidHom.mem_mker, tauHom_apply] using h2

/-- `P,Q` hide through order `N` -/
def Hide (W : F[X]) (N : ℕ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i + j → i + j ≤ N → tau (PP W ^ i * QQ W ^ j) = 0

/-- Paper statement (Theorem, "Proof of the reduction"): hiding through order `N` is the same as
`mu_1 = ... = mu_N = 0`. -/
theorem hide_iff (W : F[X]) (N : ℕ) :
    Hide W N ↔ ∀ k, 1 ≤ k → k ≤ N → mu W k = 0 := by
  constructor
  · intro H k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk1 hkN
      have hlow : ∀ m, 1 ≤ m → m < k → mu W m = 0 := fun m hm hmk => ih m hmk hm (by omega)
      have h0 := H k 0 (by omega) (by omega)
      have hP : tau (PP W ^ k) =
          ((∑ a ∈ range (k + 1), k.choose a * a : ℕ) : F) * mu W k := by
        have e : PP W ^ k = ∑ a ∈ range (k + 1),
            EE W ^ a * FF W ^ (k - a) * (k.choose a : F[X][T;T⁻¹]) := add_pow _ _ _
        rw [e]
        show tauHom _ = _
        rw [map_sum, Nat.cast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a ha
        have ha' : a < k + 1 := Finset.mem_range.mp ha
        have e2 : EE W ^ a * FF W ^ (k - a) * (k.choose a : F[X][T;T⁻¹])
            = k.choose a • (EE W ^ a * FF W ^ (k - a)) := by
          rw [nsmul_eq_mul]; ring
        rw [e2, map_nsmul, tauHom_apply, tau_EF_lead W k hlow a (k - a) (by omega) hk1]
        simp only [nsmul_eq_mul]
        push_cast
        ring
      have hpos : 0 < ∑ a ∈ range (k + 1), k.choose a * a := by
        have := Finset.single_le_sum (f := fun a => k.choose a * a)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
        simp only [Nat.choose_self, one_mul] at this
        exact lt_of_lt_of_le (by omega) this
      have hc : ((∑ a ∈ range (k + 1), k.choose a * a : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      rw [pow_zero, mul_one, hP] at h0
      exact (mul_eq_zero.mp h0).resolve_left hc
  · intro h i j hij hN
    exact V_tau_zero W (i + j) hij (fun k hk1 hk2 => h k hk1 (by omega)) (PQ_mem W i j)


/-! ### Explicit examples of the note (centered coordinate `X = 2b-1`)

`W1 = 2b-1` hides one order and `mu_2 = 1/30`; `W2 = 3 (X + c (X^2 - 1/3))` with `20 c^2 + 63 = 0` hides two
orders, and `mu_3 = 12 c/275 != 0`.  (`W2` is the note's `W` multiplied by 3, to keep integer coefficients;
`mu_k (3W) = 3^k mu_k (W)`.)  The mean-zero property is `mu_1 = 0`. -/

theorem integ_CX (a : F) (n : ℕ) : integ (Polynomial.C a * X ^ n) = a / ((n : F) + 1) := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, integ_monomial]

noncomputable def W1 : F[X] := Polynomial.C 2 * X ^ 1 + Polynomial.C (-1) * X ^ 0

theorem mu_W1_one : mu (W1 : F[X]) 1 = 0 := by
  unfold mu
  rw [Nat.sub_self, pow_zero, one_mul, pow_one]
  unfold W1
  simp only [LinearMap.map_add, integ_CX]
  push_cast
  ring

theorem mu_W1_two : mu (W1 : F[X]) 2 = 1 / 30 := by
  have e : (K : F[X]) * (W1 : F[X]) ^ 2 =
      Polynomial.C 1 * X ^ 1 + Polynomial.C (-5) * X ^ 2 + Polynomial.C 8 * X ^ 3 + Polynomial.C (-4) * X ^ 4 := by
    simp only [K, W1, map_add, map_mul, map_sub, map_neg, map_pow, map_one, map_ofNat]
    ring
  unfold mu
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, e]
  simp only [LinearMap.map_add, integ_CX]
  push_cast
  ring

noncomputable def W2 (c : F) : F[X] := Polynomial.C (12 * c) * X ^ 2 + Polynomial.C (6 - 12 * c) * X ^ 1 + Polynomial.C (2 * c - 3) * X ^ 0

theorem mu_W2_one (c : F) : mu (W2 c) 1 = 0 := by
  unfold mu
  rw [Nat.sub_self, pow_zero, one_mul, pow_one]
  unfold W2
  simp only [LinearMap.map_add, integ_CX]
  push_cast
  ring

theorem mu_W2_two (c : F) (h : 20 * c ^ 2 + 63 = 0) : mu (W2 c) 2 = 0 := by
  have e : (K : F[X]) * (W2 c) ^ 2 =
      Polynomial.C (4 * c ^ 2 - 12 * c + 9) * X ^ 1 + Polynomial.C (-52 * c ^ 2 + 108 * c - 45) * X ^ 2
      + Polynomial.C (240 * c ^ 2 - 312 * c + 72) * X ^ 3 + Polynomial.C (-480 * c ^ 2 + 360 * c - 36) * X ^ 4
      + Polynomial.C (432 * c ^ 2 - 144 * c) * X ^ 5 + Polynomial.C (-144 * c ^ 2) * X ^ 6 := by
    simp only [K, W2, map_add, map_mul, map_sub, map_neg, map_pow, map_one, map_ofNat]
    ring
  unfold mu
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, e]
  simp only [LinearMap.map_add, integ_CX]
  push_cast
  linear_combination (1 / 210 : F) * h

theorem mu_W2_three (c : F) (h : 20 * c ^ 2 + 63 = 0) : mu (W2 c) 3 = 12 * c / 275 := by
  have e : (K : F[X]) ^ 2 * (W2 c) ^ 3 =
      Polynomial.C (8 * c ^ 3 - 36 * c ^ 2 + 54 * c - 27) * X ^ 2
      + Polynomial.C (-160 * c ^ 3 + 576 * c ^ 2 - 648 * c + 216) * X ^ 3
      + Polynomial.C (1304 * c ^ 3 - 3636 * c ^ 2 + 2970 * c - 675) * X ^ 4
      + Polynomial.C (-5616 * c ^ 3 + 11736 * c ^ 2 - 6804 * c + 1026) * X ^ 5
      + Polynomial.C (13968 * c ^ 3 - 21168 * c ^ 2 + 8316 * c - 756) * X ^ 6
      + Polynomial.C (-20736 * c ^ 3 + 21600 * c ^ 2 - 5184 * c + 216) * X ^ 7
      + Polynomial.C (18144 * c ^ 3 - 11664 * c ^ 2 + 1296 * c) * X ^ 8
      + Polynomial.C (-8640 * c ^ 3 + 2592 * c ^ 2) * X ^ 9 + Polynomial.C (1728 * c ^ 3) * X ^ 10 := by
    simp only [K, W2, map_add, map_mul, map_sub, map_neg, map_pow, map_one, map_ofNat]
    ring
  unfold mu
  rw [show (3 : ℕ) - 1 = 2 from rfl, e]
  simp only [LinearMap.map_add, integ_CX]
  push_cast
  linear_combination (-4 * c / 5775 : F) * h

theorem mu_W2_three_ne (c : F) (h : 20 * c ^ 2 + 63 = 0) : mu (W2 c) 3 ≠ 0 := by
  rw [mu_W2_three c h]
  have hc : c ≠ 0 := by
    rintro rfl
    norm_num at h
  intro h0
  have : (12 : F) * c = 0 := by
    have h275 : (275 : F) ≠ 0 := by norm_num
    have := (div_eq_zero_iff.mp h0).resolve_right h275
    exact this
  have h12 : (12 : F) ≠ 0 := by norm_num
  exact hc ((mul_eq_zero.mp this).resolve_left h12)

/-! ### Lower bounds at caps 3 and 4 (weighted-moment note, "How much degree is necessary?")

Cap `m` means `deg W <= m - 2`.  For `W = a_0 + a_1 b + ... + a_{m-2} b^{m-2}` (coefficients in `b`, not centred)
the forms `mu_1, ..., mu_{m-1}` are homogeneous of degrees `1, ..., m-1` in the `a_i`; for `m = 3, 4` the monomials of
degree `2, 4` (the "first zero graded piece" of the note's table) are explicit combinations of them with
rational cofactors (found by exact linear algebra, `checks/gen_caps_lean.py`; Lean only multiplies out).
Consequently a nonzero `W` of degree at most `m-2` cannot satisfy `mu_1 = ... = mu_{m-1} = 0`, and by `hide_iff`
cannot hide `m-1` orders.  This is the cap-3 and cap-4 case of the finite certificate of the note, over any field of
characteristic zero.  Caps 5 to 8 are not formalised. -/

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

/-- A polynomial of degree at most 1 is `Wc3 a0 a1` with its coefficients. -/
theorem eq_Wc3 (W : F[X]) (hW : W.natDegree ≤ 1) : W = Wc3 (W.coeff 0) (W.coeff 1) := by
  have h := Polynomial.eq_X_add_C_of_natDegree_le_one hW
  unfold Wc3
  rw [pow_zero, pow_one, mul_one]
  rw [add_comm]
  exact h

theorem eq_Wc4 (W : F[X]) (hW : W.natDegree ≤ 2) : W = Wc4 (W.coeff 0) (W.coeff 1) (W.coeff 2) := by
  have h := Polynomial.as_sum_range' W 3 (by omega)
  unfold Wc4
  conv_lhs => rw [h]
  simp [Finset.sum_range_succ, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_eq_monomial]

/-- Cap 3: a polynomial `W` of degree at most 1 with `mu_1 = mu_2 = 0` is zero. -/
theorem cap3_poly (W : F[X]) (hW : W.natDegree ≤ 1) (h1 : mu W 1 = 0) (h2 : mu W 2 = 0) : W = 0 := by
  rw [eq_Wc3 W hW] at h1 h2 ⊢
  obtain ⟨e0, e1⟩ := cap3_exclusion _ _ h1 h2
  rw [e0, e1]
  simp [Wc3]

/-- Cap 4: a polynomial `W` of degree at most 2 with `mu_1 = mu_2 = mu_3 = 0` is zero. -/
theorem cap4_poly (W : F[X]) (hW : W.natDegree ≤ 2) (h1 : mu W 1 = 0) (h2 : mu W 2 = 0) (h3 : mu W 3 = 0) :
    W = 0 := by
  rw [eq_Wc4 W hW] at h1 h2 h3 ⊢
  obtain ⟨e0, e1, e2⟩ := cap4_exclusion _ _ _ h1 h2 h3
  rw [e0, e1, e2]
  simp [Wc4]

/-- Paper (note, "How much degree is necessary?", cap 3): no nonzero `W` of degree at most 1 hides two orders. -/
theorem no_hiding_cap3 (W : F[X]) (hW : W.natDegree ≤ 1) (H : Hide W 2) : W = 0 :=
  have h := (hide_iff W 2).1 H
  cap3_poly W hW (h 1 le_rfl (by norm_num)) (h 2 (by norm_num) le_rfl)

/-- Paper (cap 4): no nonzero `W` of degree at most 2 hides three orders. -/
theorem no_hiding_cap4 (W : F[X]) (hW : W.natDegree ≤ 2) (H : Hide W 3) : W = 0 :=
  have h := (hide_iff W 3).1 H
  cap4_poly W hW (h 1 le_rfl (by norm_num)) (h 2 (by norm_num) (by norm_num)) (h 3 (by norm_num) le_rfl)

#print axioms mu_W1_one
#print axioms mu_W1_two
#print axioms mu_W2_one
#print axioms mu_W2_two
#print axioms mu_W2_three
#print axioms mu_W2_three_ne
#print axioms tau_EF_lead
#print axioms cap3_exclusion
#print axioms cap4_exclusion
#print axioms cap3_poly
#print axioms cap4_poly
#print axioms no_hiding_cap3
#print axioms no_hiding_cap4

#print axioms tau_E_F
#print axioms hide_iff

end MomentReduction
