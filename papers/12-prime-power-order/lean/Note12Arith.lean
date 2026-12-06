import WeylNF
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Note 12: the reduction `M_p = (u, v - u^(2p-2) v^p)` and the arithmetic of the monomial chain (Appendix A)

Trust boundary.  Part 1 (`vp_central`, `reduction_unit`): in EVERY ring `R` with elements `u v`, `v u = u v + 1` and
`(p : R) = 0` (for instance the first Weyl algebra over `ZMod p`), `v^p` commutes with `u` and
`[v - u^n v^p, u] = 1` for every `n` (the paper's `n = 2p-2`).  This is Section 2's opening reduction ("`z = v^p` is central
modulo `p`", and `M_p` has unit commutator modulo `p`).

Part 2 (`chain_*`): the three "sign and characteristic" claims at the end of Appendix A.  Monomials `c u^e` over `ZMod p`
(`e : ℤ`) are modelled by pairs `(c, e)`; the derivative is `(c e, e-1)` and division by `(a, b)` is `(c/a, e-b)`.  The
chain `Φ_1 = 1/f'`, `Φ_{i+1} = Φ_i'/f'` for `f = u^(2p-2)` is computed for every odd prime `p`; we prove
`Φ_2 = h = (3/4) u^(5-4p)`, `h' = (15/4) u^(4-4p)`, `K' = (15/8) u^(4-4p)` (with `K = h/2`), `Φ_4 = (105/16) u^(9-8p)`, and
`h' ≠ 0 ↔ p ≥ 7`, `Φ_4 ≠ 0 ↔ p ≥ 11` (for odd primes).  Not modelled: the use of these numbers inside the lower-bound proofs.
-/

open WeylNF

namespace Note12Arith

section Reduction
variable {R : Type*} [Ring R] {u v : R}

/-- `v^p` is central modulo `p`: `v^p u = u v^p` when `(p : R) = 0`. -/
theorem vp_central (hvu : v * u = u * v + 1) (p : ℕ) (hp0 : 0 < p) (hp : (p : R) = 0) :
    v ^ p * u = u * v ^ p := by
  obtain ⟨b, rfl⟩ : ∃ b, p = b + 1 := ⟨p - 1, by omega⟩
  have := v_pow_succ_mul_u hvu b
  rw [this, nsmul_eq_mul]
  have h2 : ((b + 1 : ℕ) : R) = 0 := hp
  rw [h2, zero_mul, add_zero]

/-- **Paper, Section 2 (reduction).**  `[v - u^n v^p, u] = 1` modulo `p`, for every `n`. -/
theorem reduction_unit (hvu : v * u = u * v + 1) (p : ℕ) (hp0 : 0 < p) (hp : (p : R) = 0) (n : ℕ) :
    (v - u ^ n * v ^ p) * u - u * (v - u ^ n * v ^ p) = 1 := by
  have h1 := vp_central hvu p hp0 hp
  have h2 : u ^ n * u = u * u ^ n := by rw [← pow_succ, ← pow_succ']
  calc (v - u ^ n * v ^ p) * u - u * (v - u ^ n * v ^ p)
      = (v * u - u * v) - (u ^ n * (v ^ p * u) - u * (u ^ n * v ^ p)) := by noncomm_ring
    _ = 1 := by
      rw [h1, ← mul_assoc, h2, mul_assoc]
      have : v * u - u * v = 1 := by rw [hvu]; abel
      rw [this]; abel

end Reduction

section Chain
variable (p : ℕ) [Fact p.Prime]

abbrev F := ZMod p

def dpair (x : F p × ℤ) : F p × ℤ := (x.1 * (x.2 : F p), x.2 - 1)
def divpair (x y : F p × ℤ) : F p × ℤ := (x.1 / y.1, x.2 - y.2)

/-- `f = u^(2p-2)`, `f'`, `f''`. -/
def f0 : F p × ℤ := (1, 2 * (p : ℤ) - 2)
def f1 : F p × ℤ := dpair p (f0 p)
def f2 : F p × ℤ := dpair p (f1 p)
/-- `Φ_1 = 1/f'`, `Φ_{i+1} = Φ_i'/f'`. -/
def Phi1 : F p × ℤ := (1 / (f1 p).1, -(f1 p).2)
def Phi2 : F p × ℤ := divpair p (dpair p (Phi1 p)) (f1 p)
def Phi3 : F p × ℤ := divpair p (dpair p (Phi2 p)) (f1 p)
def Phi4 : F p × ℤ := divpair p (dpair p (Phi3 p)) (f1 p)

variable {p}

theorem cast_p : ((p : ℕ) : F p) = 0 := ZMod.natCast_self p

theorem two_ne (hp2 : p ≠ 2) : (2 : F p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : F p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp this
  exact hp2 this

theorem ne4 (hp2 : p ≠ 2) : (4 : F p) ≠ 0 := by
  have h2 := two_ne hp2
  have : (4 : F p) = 2 * 2 := by norm_num
  rw [this]; exact mul_ne_zero h2 h2

theorem ne8 (hp2 : p ≠ 2) : (8 : F p) ≠ 0 := by
  have h2 := two_ne hp2
  have : (8 : F p) = 2 * 2 * 2 := by norm_num
  rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h2

theorem ne16 (hp2 : p ≠ 2) : (16 : F p) ≠ 0 := by
  have h2 := two_ne hp2
  have : (16 : F p) = 2 * 2 * 2 * 2 := by norm_num
  rw [this]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2

theorem chain_f (hp2 : p ≠ 2) :
    f1 p = (-2, 2 * (p : ℤ) - 3) ∧ f2 p = (6, 2 * (p : ℤ) - 4) := by
  have h2 := two_ne hp2
  have hc := cast_p (p := p)
  refine ⟨?_, ?_⟩
  · simp only [f1, f0, dpair]
    ext
    · push_cast; rw [hc]; ring
    · ring
  · simp only [f2, f1, f0, dpair]
    ext
    · push_cast; rw [hc]; ring
    · ring

theorem chain_h (hp2 : p ≠ 2) : Phi2 p = (3 / 4, 5 - 4 * (p : ℤ)) := by
  have h2 := two_ne hp2
  have h4 := ne4 hp2
  have h8 := ne8 hp2
  have h16 := ne16 hp2
  have hc := cast_p (p := p)
  obtain ⟨e1, -⟩ := chain_f (p := p) hp2
  simp only [Phi2, Phi1, divpair, dpair, e1]
  ext
  · push_cast; rw [hc]; field_simp; ring
  · ring

theorem chain_h_prime (hp2 : p ≠ 2) : dpair p (Phi2 p) = (15 / 4, 4 - 4 * (p : ℤ)) := by
  have hc := cast_p (p := p)
  rw [chain_h hp2]
  simp only [dpair]
  ext
  · push_cast; rw [hc]; ring
  · ring

/-- `K = h/2`, so `K' = (15/8) u^(4-4p)`. -/
theorem chain_K_prime (hp2 : p ≠ 2) :
    dpair p ((3 / 8 : F p), 5 - 4 * (p : ℤ)) = (15 / 8, 4 - 4 * (p : ℤ)) := by
  have hc := cast_p (p := p)
  simp only [dpair]
  ext
  · push_cast; rw [hc]; ring
  · ring

theorem chain_Phi4 (hp2 : p ≠ 2) : Phi4 p = (105 / 16, 9 - 8 * (p : ℤ)) := by
  have h2 := two_ne hp2
  have h4 := ne4 hp2
  have h8 := ne8 hp2
  have h16 := ne16 hp2
  have hc := cast_p (p := p)
  obtain ⟨e1, -⟩ := chain_f (p := p) hp2
  have e3 : Phi3 p = (-15 / 8, 7 - 6 * (p : ℤ)) := by
    simp only [Phi3, divpair, chain_h_prime hp2, e1]
    ext
    · field_simp; ring
    · ring
  simp only [Phi4, divpair, dpair, e3, e1]
  ext
  · push_cast; rw [hc]; field_simp; ring
  · ring

theorem prime_dvd_15 : p ∣ 15 ↔ p = 3 ∨ p = 5 := by
  have hp := Fact.out (p := p.Prime)
  constructor
  · intro h
    have : p ∣ 3 * 5 := by simpa using h
    rcases (Nat.Prime.dvd_mul hp).mp this with h3 | h5
    · left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3
    · right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5
  · rintro (rfl | rfl) <;> norm_num

theorem prime_dvd_105 : p ∣ 105 ↔ p = 3 ∨ p = 5 ∨ p = 7 := by
  have hp := Fact.out (p := p.Prime)
  constructor
  · intro h
    have : p ∣ 3 * 5 * 7 := by simpa using h
    rcases (Nat.Prime.dvd_mul hp).mp this with h15 | h7
    · rcases (Nat.Prime.dvd_mul hp).mp h15 with h3 | h5
      · left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5
    · right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- `h' = (15/4) u^(4-4p)` is nonzero exactly for primes `p ≥ 7` (odd primes). -/
theorem h_prime_ne_zero_iff (hp2 : p ≠ 2) : (dpair p (Phi2 p)).1 ≠ 0 ↔ 7 ≤ p := by
  have h2 := two_ne hp2
  rw [chain_h_prime hp2]
  have hp := Fact.out (p := p.Prime)
  have h4 : (4 : F p) ≠ 0 := by
    have : (4 : F p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  simp only [ne_eq, div_eq_zero_iff, h4, or_false]
  have : (15 : F p) = 0 ↔ p ∣ 15 := by
    rw [← ZMod.natCast_eq_zero_iff]; norm_cast
  rw [this, prime_dvd_15]
  have := hp.two_le
  have hn2 : p ≠ 4 := by rintro rfl; norm_num at hp
  have hn3 : p ≠ 6 := by rintro rfl; norm_num at hp
  omega

/-- `Φ_4 = (105/16) u^(9-8p)` is nonzero exactly for primes `p ≥ 11`. -/
theorem Phi4_ne_zero_iff (hp2 : p ≠ 2) : (Phi4 p).1 ≠ 0 ↔ 11 ≤ p := by
  have h2 := two_ne hp2
  rw [chain_Phi4 hp2]
  have hp := Fact.out (p := p.Prime)
  have h16 : (16 : F p) ≠ 0 := by
    have : (16 : F p) = 2 * 2 * 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2
  simp only [ne_eq, div_eq_zero_iff, h16, or_false]
  have : (105 : F p) = 0 ↔ p ∣ 105 := by
    rw [← ZMod.natCast_eq_zero_iff]; norm_cast
  rw [this, prime_dvd_105]
  have h := hp.two_le
  have hn : p ≠ 9 := by rintro rfl; norm_num at hp
  have hn2 : p ≠ 4 := by rintro rfl; norm_num at hp
  have hn3 : p ≠ 6 := by rintro rfl; norm_num at hp
  have hn4 : p ≠ 8 := by rintro rfl; norm_num at hp
  have hn5 : p ≠ 10 := by rintro rfl; norm_num at hp
  omega

end Chain

end Note12Arith

#print axioms Note12Arith.vp_central
#print axioms Note12Arith.reduction_unit
#print axioms Note12Arith.chain_h
#print axioms Note12Arith.chain_h_prime
#print axioms Note12Arith.chain_K_prime
#print axioms Note12Arith.chain_Phi4
#print axioms Note12Arith.h_prime_ne_zero_iff
#print axioms Note12Arith.Phi4_ne_zero_iff
#print axioms Note12Arith.chain_f
