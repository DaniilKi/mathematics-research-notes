import WeylNF
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Note 10 (finite projections of commutators in the first Weyl algebra): explicit Lean-checked statements

Trust boundary.  All statements are made in an arbitrary ring `R` that is a `ℚ`-algebra and contains elements
`x D` with `D * x = x * D + 1`.  The first Weyl algebra over `ℚ` (with `D = d/dx`) is such a ring, so every
identity below holds there.  The grading `weight (x^a D^b) = a - b` of the paper is used in the window
statements only through the exponents of the normal-ordered terms (`WeylNF.Tm`).  A window statement reads
"`[Q,P] = 1 + E` with `E` a sum of terms `x^a D^b` of weights outside the window"; reading this as "the weight-window
components of the commutator equal 1" uses the usual fact that the monomials `x^a D^b` are a basis of the Weyl algebra.
The identities themselves do not need that fact.
Not modelled: the supertrace `lambda`, Theorems 1 and 2 (the dual/encoding argument), the global obstruction (Section 5),
the lower bound `2h+3` in Section 7 (only the upper bound is checked, for h = 0, 1, 2).
-/

open WeylNF

namespace Note10

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- split a normal form by a predicate. -/
theorem eval_split {S : Type*} [CommRing S] {R : Type*} [Ring R] [Algebra S R] {u v : R}
    (N : List (Tm S)) (p : Tm S → Bool) :
    eval u v N = eval u v (N.filter p) + eval u v (N.filter (fun t => !p t)) := by
  induction N with
  | nil => simp
  | cons t N ih =>
    by_cases hp : p t = true
    · simp [List.filter_cons, hp, eval_cons, ih]; abel
    · simp [List.filter_cons, hp, eval_cons, ih]; abel

theorem window_principle {x D : R} (hvu : D * x = x * D + 1) (P Q M : List (Tm ℚ)) (p : Tm ℚ → Bool)
    (h : ∀ t ∈ normalize (comm Q P ++ neg M), p t = true → t.2.2 = 0) :
    eval x D Q * eval x D P - eval x D P * eval x D Q =
      eval x D M + eval x D ((normalize (comm Q P ++ neg M)).filter (fun t => !p t)) := by
  set N := normalize (comm Q P ++ neg M) with hN
  have h1 : eval x D N = eval x D Q * eval x D P - eval x D P * eval x D Q - eval x D M := by
    rw [hN, eval_normalize, eval_append, eval_comm hvu, eval_neg]
    abel
  have h2 : eval x D (N.filter p) = 0 :=
    eval_eq_zero_of_all _ (fun t ht => evalT_zero_of_coeff_zero t (h t (List.mem_of_mem_filter ht)
      (by simpa using (List.mem_filter.mp ht).2)))
  have h3 := eval_split (u := x) (v := D) N p
  rw [h1, h2, zero_add] at h3
  rw [← h3]; abel

/-! ## Section 1: the commutator with a disappearing error -/

def Q1 : List (Tm ℚ) := [(0, 2, (-3/2 : ℚ)), (1, 3, (-1 : ℚ)), (3, 0, (-2/3 : ℚ))]
def P1 : List (Tm ℚ) := [(2, 0, (1 : ℚ)), (0, 3, (1 : ℚ))]
def M1 : List (Tm ℚ) := [(0, 0, (1 : ℚ)), (0, 5, (3 : ℚ))]

theorem sec1_list {x D : R} (hvu : D * x = x * D + 1) :
    eval x D Q1 * eval x D P1 - eval x D P1 * eval x D Q1 = eval x D M1 :=
  comm_eq_of_check hvu P1 Q1 M1 (by decide +kernel)

/-- **Paper, Section 1.**  For `P = x^2 + D^3` and `Q = -3D^2/2 - x D^3 - 2x^3/3`, `[Q,P] = 1 + 3 D^5`. -/
theorem sec1_unit_commutator {x D : R} (hvu : D * x = x * D + 1) :
    ((-3/2 : ℚ) • D ^ 2 - x * D ^ 3 - (2/3 : ℚ) • x ^ 3) * (x ^ 2 + D ^ 3)
      - (x ^ 2 + D ^ 3) * ((-3/2 : ℚ) • D ^ 2 - x * D ^ 3 - (2/3 : ℚ) • x ^ 3)
      = 1 + (3 : ℚ) • D ^ 5 := by
  have eQ : eval x D Q1 = (-3/2 : ℚ) • D ^ 2 - x * D ^ 3 - (2/3 : ℚ) • x ^ 3 := by
    simp [Q1, eval, evalT]; module
  have eP : eval x D P1 = x ^ 2 + D ^ 3 := by simp [P1, eval, evalT]
  have eM : eval x D M1 = 1 + (3 : ℚ) • D ^ 5 := by simp [M1, eval, evalT]
  rw [← eQ, ← eP, ← eM]
  exact sec1_list hvu

/-! ## Section 7: upper bound of the exact order proposition for P = x^2 + x^3 -/

def PP : List (Tm ℚ) := [(2, 0, (1 : ℚ)), (3, 0, (1 : ℚ))]
def one : List (Tm ℚ) := [(0, 0, (1 : ℚ))]

def inWin (h u : ℕ) (t : Tm ℚ) : Bool :=
  decide (-(h : ℤ) ≤ (t.1 : ℤ) - (t.2.1 : ℤ)) && decide ((t.1 : ℤ) - (t.2.1 : ℤ) ≤ (u : ℤ))

/-- weight window `[-h,u]`: `[Q,P] = 1 + E` where every term of `E` has weight outside the window. -/
def WindowMatch (Q : List (Tm ℚ)) (h u : ℕ) (x D : R) : Prop :=
  ∃ E : List (Tm ℚ), (∀ t ∈ E, inWin h u t = false) ∧
    eval x D Q * eval x D PP - eval x D PP * eval x D Q = 1 + eval x D E

theorem window_of_check {x D : R} (hvu : D * x = x * D + 1) (Q : List (Tm ℚ)) (h u : ℕ)
    (hc : ∀ t ∈ normalize (comm Q PP ++ neg one), inWin h u t = true → t.2.2 = 0) :
    WindowMatch Q h u x D := by
  refine ⟨(normalize (comm Q PP ++ neg one)).filter (fun t => !inWin h u t), ?_, ?_⟩
  · intro t ht
    have := (List.mem_filter.mp ht).2
    simpa using this
  · have := window_principle hvu PP Q one (inWin h u) hc
    simpa [one, eval, evalT] using this

/-- order 3 witness, window `[0,1]` (h = 0, u = 1). -/
def W01 : List (Tm ℚ) := [(0, 3, (2/3 : ℚ)), (0, 2, (-3/2 : ℚ)), (1, 3, (-1 : ℚ)), (0, 1, (3 : ℚ)), (1, 2, (9/2 : ℚ)), (2, 3, (3/2 : ℚ))]

def W11 : List (Tm ℚ) := [(0, 4, (-2/3 : ℚ)), (1, 5, (-4/15 : ℚ)), (0, 3, (8/3 : ℚ)), (1, 4, (2 : ℚ)), (2, 5, (2/5 : ℚ)), (0, 2, (-15/2 : ℚ)), (1, 3, (-11 : ℚ)), (2, 4, (-9/2 : ℚ)), (3, 5, (-3/5 : ℚ)), (0, 1, (15 : ℚ)), (1, 2, (81/2 : ℚ)), (2, 3, (63/2 : ℚ)), (3, 4, (9 : ℚ)), (4, 5, (9/10 : ℚ))]

def W21 : List (Tm ℚ) := [(0, 5, (8/15 : ℚ)), (1, 6, (16/45 : ℚ)), (2, 7, (16/315 : ℚ)), (0, 4, (-8/3 : ℚ)), (1, 5, (-8/3 : ℚ)), (2, 6, (-4/5 : ℚ)), (3, 7, (-8/105 : ℚ)), (0, 3, (32/3 : ℚ)), (1, 4, (16 : ℚ)), (2, 5, (8 : ℚ)), (3, 6, (8/5 : ℚ)), (4, 7, (4/35 : ℚ)), (0, 2, (-63/2 : ℚ)), (1, 3, (-75 : ℚ)), (2, 4, (-117/2 : ℚ)), (3, 5, (-99/5 : ℚ)), (4, 6, (-3 : ℚ)), (5, 7, (-6/35 : ℚ)), (0, 1, (63 : ℚ)), (1, 2, (513/2 : ℚ)), (2, 3, (639/2 : ℚ)), (3, 4, (171 : ℚ)), (4, 5, (441/10 : ℚ)), (5, 6, (27/5 : ℚ)), (6, 7, (9/35 : ℚ))]

theorem sec7_h0 {x D : R} (hvu : D * x = x * D + 1) : WindowMatch W01 0 1 x D :=
  window_of_check hvu _ 0 1 (by decide +kernel)
theorem sec7_h1 {x D : R} (hvu : D * x = x * D + 1) : WindowMatch W11 1 1 x D :=
  window_of_check hvu _ 1 1 (by decide +kernel)
theorem sec7_h2 {x D : R} (hvu : D * x = x * D + 1) : WindowMatch W21 2 1 x D :=
  window_of_check hvu _ 2 1 (by decide +kernel)

/-! ## Section 6: the Pinczon-Ushirobira intertwining position. -/

section PU
variable {x D : R} (c : ℚ)

/-- `U = x^2 + c`. -/
def U (x : R) (c : ℚ) : R := x * x + c • (1 : R)

theorem hDU (hvu : D * x = x * D + 1) : D * U x c = U x c * D + 2 * x := by
  have h2 : D * (x * x) = (x * x) * D + 2 * x := by
    calc D * (x * x) = (D * x) * x := by rw [mul_assoc]
      _ = (x * D + 1) * x := by rw [hvu]
      _ = x * (D * x) + x := by noncomm_ring
      _ = x * (x * D + 1) + x := by rw [hvu]
      _ = (x * x) * D + 2 * x := by noncomm_ring
  unfold U
  rw [mul_add, h2, add_mul, mul_smul_comm, smul_mul_assoc]
  simp only [mul_one, one_mul]
  abel

theorem hxU : x * U x c = U x c * x := by
  unfold U
  simp [mul_add, add_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]

/-- **Paper, Section 6.**  `P = D^2 - 2x - U^2` equals `(D+U)(D-U)`. -/
theorem pu_P (hvu : D * x = x * D + 1) :
    (D + U x c) * (D - U x c) = D * D - 2 * x - U x c * U x c := by
  have := hDU c hvu
  calc (D + U x c) * (D - U x c) = D * D - D * U x c + U x c * D - U x c * U x c := by noncomm_ring
    _ = _ := by rw [this]; noncomm_ring

/-- `gamma(P) = (D-U) C = D^2 + 2x - U^2`, where `gamma(x) = -x`, `gamma(D) = -D`, `gamma(U) = U`. -/
theorem pu_gammaP (hvu : D * x = x * D + 1) :
    (D - U x c) * (D + U x c) = D * D + 2 * x - U x c * U x c := by
  have := hDU c hvu
  calc (D - U x c) * (D + U x c) = D * D + D * U x c - U x c * D - U x c * U x c := by noncomm_ring
    _ = _ := by rw [this]; noncomm_ring

/-- the intertwining relation `P C = C gamma(P)` with `C = D + U`. -/
theorem pu_intertwine (hvu : D * x = x * D + 1) :
    (D * D - 2 * x - U x c * U x c) * (D + U x c) = (D + U x c) * (D * D + 2 * x - U x c * U x c) := by
  rw [← pu_P c hvu, ← pu_gammaP c hvu, mul_assoc]

/-- `[D, P] = -2 - 4 x U`; hence for `Q = -D/2` the commutator is `1 + 2 x U = 1 + 2x^3 + 2cx`
(the weight-zero part is exactly the unit). -/
theorem pu_diag_D (hvu : D * x = x * D + 1) :
    D * (D * D - 2 * x - U x c * U x c) - (D * D - 2 * x - U x c * U x c) * D = -2 - 4 * (x * U x c) := by
  have h1 := hDU c hvu
  have hUU : D * (U x c * U x c) = (U x c * U x c) * D + 4 * (x * U x c) := by
    calc D * (U x c * U x c) = (D * U x c) * U x c := by rw [mul_assoc]
      _ = (U x c * D + 2 * x) * U x c := by rw [h1]
      _ = U x c * (D * U x c) + 2 * (x * U x c) := by noncomm_ring
      _ = U x c * (U x c * D + 2 * x) + 2 * (x * U x c) := by rw [h1]
      _ = (U x c * U x c) * D + 2 * (U x c * x) + 2 * (x * U x c) := by noncomm_ring
      _ = (U x c * U x c) * D + 4 * (x * U x c) := by rw [← hxU c]; noncomm_ring
  have hDx : D * x - x * D = 1 := by rw [hvu]; abel
  calc D * (D * D - 2 * x - U x c * U x c) - (D * D - 2 * x - U x c * U x c) * D
      = -2 * (D * x - x * D) - (D * (U x c * U x c) - (U x c * U x c) * D) := by noncomm_ring
    _ = -2 - 4 * (x * U x c) := by rw [hDx, hUU]; noncomm_ring

theorem pu_unit_diagonal (hvu : D * x = x * D + 1) :
    ((-1/2 : ℚ) • D) * (D * D - 2 * x - U x c * U x c)
      - (D * D - 2 * x - U x c * U x c) * ((-1/2 : ℚ) • D) = 1 + (2 : ℚ) • (x * U x c) := by
  have h := pu_diag_D c hvu
  have h4 : ∀ z : R, (4 : R) * z = (4 : ℚ) • z := fun z => by rw [Algebra.smul_def, map_ofNat]
  have h2 : (2 : R) = (2 : ℚ) • (1 : R) := by rw [two_smul, one_add_one_eq_two]
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h, h4, h2]
  module

end PU

end Note10

#print axioms Note10.sec1_unit_commutator
#print axioms Note10.sec7_h0
#print axioms Note10.sec7_h1
#print axioms Note10.sec7_h2
#print axioms Note10.pu_P
#print axioms Note10.pu_gammaP
#print axioms Note10.pu_intertwine
#print axioms Note10.pu_unit_diagonal
