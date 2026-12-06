import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Abel

/-!
# Normal-ordered calculus in any ring with `v*u = u*v + 1`

Trust boundary. A *term* `(i, j, c)` stands for `c • (u^i * v^j)`.  `eval u v L` is the sum of its terms in
an arbitrary ring `R` that is an algebra over a commutative ring `S` and in which `v*u = u*v + 1`.
Hence every identity proved below holds in the first Weyl algebra over `S` (with `u = x`, `v = D = d/dx`,
or `u`, `v` of the notes) and in every other ring with that relation (for instance its reductions
modulo `n`, where `(n : R) = 0`).  The product `mul` is a *program* (repeated application of
`v^b * u = u * v^b + b * v^(b-1)`), and `eval_mul` proves that it computes the ring product in every
such `R`.  No fact about the Weyl algebra beyond the relation `v*u = u*v + 1` is used or assumed.
-/

namespace WeylNF

abbrev Tm (S : Type*) := ℕ × ℕ × S

section Defs
variable {S : Type*} [CommRing S]

/-- one step of right multiplication by `u` on a single term `c u^a v^b`. -/
def rmulT : Tm S → List (Tm S)
  | (a, 0, c) => [(a + 1, 0, c)]
  | (a, b + 1, c) => [(a + 1, b + 1, c), (a, b, ((b + 1 : ℕ) : S) * c)]

def rmulU (L : List (Tm S)) : List (Tm S) := L.flatMap rmulT

def insertT (t : Tm S) : List (Tm S) → List (Tm S)
  | [] => [t]
  | s :: L => if s.1 = t.1 ∧ s.2.1 = t.2.1 then (s.1, s.2.1, s.2.2 + t.2.2) :: L else s :: insertT t L

def normalize (L : List (Tm S)) : List (Tm S) := L.foldr insertT []

/-- one step of right multiplication by `u`, with collection of like terms (keeps lists short). -/
def rmulN (L : List (Tm S)) : List (Tm S) := normalize (rmulU L)


/-- product of two terms `c u^a v^b * c' u^a' v^b'`. -/
def mulTT : Tm S → Tm S → List (Tm S)
  | (a, b, c), (a', b', c') =>
      ((rmulN^[a'] [((0 : ℕ), b, (1 : S))]).map fun t => (a + t.1, t.2.1 + b', (c * c') * t.2.2))

def mul (A B : List (Tm S)) : List (Tm S) := A.flatMap fun t => B.flatMap (mulTT t)

def neg (A : List (Tm S)) : List (Tm S) := A.map fun t => (t.1, t.2.1, -t.2.2)

/-- product with normalisation after each left factor term (keeps the recursion depth of the kernel small). -/
def normMul (A B : List (Tm S)) : List (Tm S) :=
  A.foldr (fun t acc => normalize (B.flatMap (mulTT t) ++ acc)) []

/-- the commutator `[A,B] = A B - B A` of two lists. -/
def comm (A B : List (Tm S)) : List (Tm S) := normMul A B ++ neg (normMul B A)

end Defs

section Sound
variable {S R : Type*} [CommRing S] [Ring R] [Algebra S R] (u v : R)

def evalT (t : Tm S) : R := t.2.2 • (u ^ t.1 * v ^ t.2.1)

def eval (L : List (Tm S)) : R := (L.map (evalT u v)).sum

variable {u v}

@[simp] theorem eval_nil : eval (S := S) u v ([] : List (Tm S)) = 0 := by simp [eval]
@[simp] theorem eval_cons (t : Tm S) (L : List (Tm S)) : eval u v (t :: L) = evalT u v t + eval u v L := by
  simp [eval]
theorem eval_append (L M : List (Tm S)) : eval u v (L ++ M) = eval u v L + eval u v M := by
  simp [eval]
theorem eval_flatMap {α : Type*} (L : List α) (f : α → List (Tm S)) :
    eval u v (L.flatMap f) = (L.map fun a => eval u v (f a)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, eval_append, ih]

theorem eval_insertT (t : Tm S) (L : List (Tm S)) :
    eval u v (insertT t L) = evalT u v t + eval u v L := by
  induction L with
  | nil => simp [insertT]
  | cons s L ih =>
    unfold insertT
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      simp only [eval_cons, evalT]
      rw [h1, h2, add_smul]
      abel
    · simp only [eval_cons, ih]
      abel

theorem eval_normalize (L : List (Tm S)) : eval u v (normalize L) = eval u v L := by
  induction L with
  | nil => simp [normalize]
  | cons t L ih =>
    have h : normalize (t :: L) = insertT t (normalize L) := by simp [normalize]
    rw [h, eval_insertT, ih, eval_cons]

theorem v_pow_succ_mul_u (hvu : v * u = u * v + 1) (b : ℕ) :
    v ^ (b + 1) * u = u * v ^ (b + 1) + (b + 1) • v ^ b := by
  induction b with
  | zero => simpa using hvu
  | succ b ih =>
    calc v ^ (b + 1 + 1) * u = v * (v ^ (b + 1) * u) := by rw [pow_succ', mul_assoc]
      _ = v * (u * v ^ (b + 1) + (b + 1) • v ^ b) := by rw [ih]
      _ = (v * u) * v ^ (b + 1) + (b + 1) • v ^ (b + 1) := by
          rw [mul_add, ← mul_assoc, mul_smul_comm, ← pow_succ']
      _ = u * v ^ (b + 1 + 1) + (b + 1 + 1) • v ^ (b + 1) := by
          rw [hvu, add_mul, one_mul, mul_assoc, ← pow_succ', add_smul (b + 1) 1, one_smul]
          abel

theorem evalT_mul_u (hvu : v * u = u * v + 1) (t : Tm S) :
    evalT u v t * u = eval u v (rmulT t) := by
  obtain ⟨a, b, c⟩ := t
  cases b with
  | zero => simp [rmulT, evalT, pow_succ]
  | succ b =>
    simp only [rmulT, evalT, eval_cons, eval_nil, add_zero]
    rw [smul_mul_assoc, mul_assoc, v_pow_succ_mul_u hvu b, mul_add, mul_smul_comm, smul_add, ← mul_assoc,
      ← pow_succ]
    congr 1
    rw [mul_comm ((↑(b + 1) : ℕ) : S) c, mul_smul, Nat.cast_smul_eq_nsmul]

theorem eval_rmulU (hvu : v * u = u * v + 1) (L : List (Tm S)) :
    eval u v (rmulU L) = eval u v L * u := by
  induction L with
  | nil => simp [rmulU]
  | cons t L ih =>
    have h1 : rmulU (t :: L) = rmulT t ++ rmulU L := by simp [rmulU]
    rw [h1, eval_append, ih, ← evalT_mul_u hvu, eval_cons, add_mul]

theorem eval_iter (hvu : v * u = u * v + 1) (k b : ℕ) :
    eval u v (rmulN^[k] [((0 : ℕ), b, (1 : S))]) = v ^ b * u ^ k := by
  induction k with
  | zero => simp [eval, evalT]
  | succ k ih => rw [Function.iterate_succ_apply', rmulN, eval_normalize, eval_rmulU hvu, ih, pow_succ, mul_assoc]

theorem eval_shift (a b' : ℕ) (c : S) (L : List (Tm S)) :
    eval u v (L.map fun t => (a + t.1, t.2.1 + b', c * t.2.2)) = c • (u ^ a * eval u v L * v ^ b') := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, eval_cons, ih, evalT]
    rw [mul_add, add_mul, smul_add]
    congr 1
    simp [pow_add, mul_smul_comm, smul_mul_assoc, mul_smul, mul_assoc]

theorem eval_mulTT (hvu : v * u = u * v + 1) (t s : Tm S) :
    eval u v (mulTT t s) = evalT u v t * evalT u v s := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := s
  unfold mulTT
  rw [eval_shift, eval_iter hvu]
  simp [evalT, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  rw [mul_comm c c']

theorem eval_flat_t (hvu : v * u = u * v + 1) (t : Tm S) (B : List (Tm S)) :
    eval u v (B.flatMap (mulTT t)) = evalT u v t * eval u v B := by
  induction B with
  | nil => simp
  | cons s B ih => rw [List.flatMap_cons, eval_append, ih, eval_mulTT hvu, eval_cons, mul_add]

theorem eval_mul (hvu : v * u = u * v + 1) (A B : List (Tm S)) :
    eval u v (mul A B) = eval u v A * eval u v B := by
  induction A with
  | nil => simp [mul]
  | cons t A ih =>
    have h : mul (t :: A) B = B.flatMap (mulTT t) ++ mul A B := by simp [mul]
    rw [h, eval_append, ih, eval_flat_t hvu, eval_cons, add_mul]

theorem eval_neg (A : List (Tm S)) : eval u v (neg A) = - eval u v A := by
  induction A with
  | nil => simp [neg]
  | cons t A ih =>
    have h : neg (t :: A) = (t.1, t.2.1, -t.2.2) :: neg A := by simp [neg]
    rw [h, eval_cons, ih, eval_cons]
    simp only [evalT, neg_smul]
    abel

theorem eval_normMul (hvu : v * u = u * v + 1) (A B : List (Tm S)) :
    eval u v (normMul A B) = eval u v A * eval u v B := by
  induction A with
  | nil => simp [normMul]
  | cons t A ih =>
    have h : normMul (t :: A) B = normalize (B.flatMap (mulTT t) ++ normMul A B) := by simp [normMul]
    rw [h, eval_normalize, eval_append, ih, eval_flat_t hvu, eval_cons, add_mul]

theorem eval_comm (hvu : v * u = u * v + 1) (A B : List (Tm S)) :
    eval u v (comm A B) = eval u v A * eval u v B - eval u v B * eval u v A := by
  rw [comm, eval_append, eval_neg, eval_normMul hvu, eval_normMul hvu, sub_eq_add_neg]

theorem eval_eq_zero_of_all (L : List (Tm S)) (h : ∀ t ∈ L, evalT u v t = 0) : eval u v L = 0 := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [eval_cons, h t (by simp), ih (fun s hs => h s (by simp [hs])), add_zero]

theorem evalT_zero_of_coeff_zero (t : Tm S) (h : t.2.2 = 0) : evalT u v t = 0 := by
  simp [evalT, h]

/-- Certificate principle, exact coefficients: if every coefficient of the normal form of
`Q*P - P*Q - M` is zero, then `Q P - P Q = M` in every ring with `v u = u v + 1`. -/
theorem comm_eq_of_check (hvu : v * u = u * v + 1) (P Q M : List (Tm S))
    (h : ∀ t ∈ normalize (comm Q P ++ neg M), t.2.2 = 0) :
    eval u v Q * eval u v P - eval u v P * eval u v Q = eval u v M := by
  have h1 : eval u v (normalize (comm Q P ++ neg M)) = 0 :=
    eval_eq_zero_of_all _ (fun t ht => evalT_zero_of_coeff_zero t (h t ht))
  rw [eval_normalize, eval_append, eval_comm hvu, eval_neg] at h1
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h1)

end Sound

section ZSec
variable {R : Type*} [Ring R] {u v : R}

theorem evalT_zero_of_dvd (n : ℤ) (hn : (n : R) = 0) (t : Tm ℤ) (h : n ∣ t.2.2) :
    evalT u v t = 0 := by
  obtain ⟨k, hk⟩ := h
  simp only [evalT, hk]
  rw [mul_smul, zsmul_eq_mul, hn, zero_mul]

/-- Certificate principle modulo `n`: if every coefficient of the normal form of `Q*P - P*Q - M`
is divisible by `n` and `(n : R) = 0`, then `Q P - P Q = M` in `R`. -/
theorem comm_eq_of_check_mod (hvu : v * u = u * v + 1) (n : ℤ) (hn : (n : R) = 0) (P Q M : List (Tm ℤ))
    (h : ∀ t ∈ normalize (comm Q P ++ neg M), n ∣ t.2.2) :
    eval u v Q * eval u v P - eval u v P * eval u v Q = eval u v M := by
  have h1 : eval u v (normalize (comm Q P ++ neg M)) = 0 :=
    eval_eq_zero_of_all _ (fun t ht => evalT_zero_of_dvd n hn t (h t ht))
  rw [eval_normalize, eval_append, eval_comm hvu, eval_neg] at h1
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h1)

end ZSec

end WeylNF

#print axioms WeylNF.eval_mul
#print axioms WeylNF.comm_eq_of_check_mod
#print axioms WeylNF.comm_eq_of_check
