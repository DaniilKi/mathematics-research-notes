import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

/-!
# Power-sum deficits: the gcd formula of Theorem 5 (Gcd2.lean = GcdFormula.lean in namespace PSD.Gcd, so that it can be imported next to Fibre.lean)

Paper: "Deficits of consecutive power-sum fibres" (D. Kiselev, 6 Dec 2026).

Statement formalised (`gcd_formula`): for all `m >= 1` and `s >= 1`,

  `gcd(L_1, ..., L_s) = m / gcd(m, lcm(1, ..., s))`,   where `L_k = C(m+k-1, k)`.

This is the arithmetic part of Theorem 5.  Nothing about power sums appears here.  The proof
differs from the paper's (which goes through `C(m,j)` and p-adic valuations): divisibility follows
from `k L_k = m C(m+k-1,k-1)`, and the converse uses, for each prime `p`, the index `k = p^b`
with `b = min(v_p(m), floor(log_p s))` and Lucas' theorem to see that `C(m+p^b-1, p^b-1)` is a
unit modulo `p`.
-/

open Finset

namespace PSD.Gcd

def L (m k : ℕ) : ℕ := Nat.choose (m + k - 1) k

def G (m s : ℕ) : ℕ := (Finset.Icc 1 s).gcd (L m)

theorem L_succ_mul (m b : ℕ) (hm : 1 ≤ m) :
    L m (b + 1) * (b + 1) = m * Nat.choose (m + b) b := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  unfold L
  have h1 : a + 1 + (b + 1) - 1 = a + 1 + b := by omega
  rw [h1, Nat.choose_succ_right_eq]
  have h2 : a + 1 + b - b = a + 1 := by omega
  rw [h2, mul_comm]

/-- Lucas: `C(M, p^b - 1)` is `1` modulo `p` whenever `p^b | M + 1`. -/
theorem lucas_unit (p : ℕ) [hp : Fact p.Prime] :
    ∀ (b M : ℕ), p ^ b ∣ M + 1 → Nat.choose M (p ^ b - 1) ≡ 1 [MOD p] := by
  intro b
  induction b with
  | zero => intro M _; simp [Nat.ModEq]
  | succ b ih =>
    intro M hM
    have hp1 : 1 < p := hp.out.one_lt
    have hpb : 1 ≤ p ^ b := Nat.one_le_pow _ _ (by omega)
    have hpM : p ∣ M + 1 := (dvd_pow_self p (Nat.succ_ne_zero b)).trans hM
    set q := M / p with hq
    set r := M % p with hr
    have hMqr : M = p * q + r := (Nat.div_add_mod M p).symm
    have hrlt : r < p := Nat.mod_lt _ (by omega)
    have hdvd : p ∣ r + 1 := by
      have : M + 1 = p * q + (r + 1) := by omega
      rw [this] at hpM
      exact (Nat.dvd_add_right (dvd_mul_right p q)).mp hpM
    have hr1 : r + 1 = p := by
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    -- k = p^(b+1) - 1 = (p - 1) + p * (p^b - 1)
    have hk : p ^ (b + 1) - 1 = (p - 1) + p * (p ^ b - 1) := by
      obtain ⟨a, ha⟩ : ∃ a, p ^ b = a + 1 := ⟨p ^ b - 1, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, p = v + 1 := ⟨p - 1, by omega⟩
      rw [pow_succ, ha, hv]
      simp
      ring_nf
      omega
    have hkmod : (p ^ (b + 1) - 1) % p = p - 1 := by
      rw [hk, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
    have hkdiv : (p ^ (b + 1) - 1) / p = p ^ b - 1 := by
      rw [hk, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : p - 1 < p)]
      simp
    have hq1 : p ^ b ∣ q + 1 := by
      obtain ⟨c, hc⟩ := hM
      refine ⟨c, ?_⟩
      have h3 : p * (q + 1) = p * (p ^ b * c) := by
        rw [← mul_assoc, ← pow_succ']
        calc p * (q + 1) = M + 1 := by rw [mul_add, mul_one]; linarith [hMqr, hr1]
          _ = _ := hc
      exact Nat.eq_of_mul_eq_mul_left (by omega) h3
    have hl := (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := M) (k := p ^ (b + 1) - 1)
      (p := p))
    rw [hkmod, hkdiv, ← hr, ← hq] at hl
    have hr' : r = p - 1 := by omega
    rw [hr', Nat.choose_self, one_mul] at hl
    exact hl.trans (ih q hq1)

/-- Some element of a finite set of positive integers is divisible by a prime power dividing the
lcm of the set. -/
theorem prime_pow_dvd_lcm (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    ∀ S : Finset ℕ, (∀ x ∈ S, x ≠ 0) → p ^ e ∣ S.lcm id → ∃ x ∈ S, p ^ e ∣ x := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ h
    rw [Finset.lcm_empty] at h
    have := Nat.le_of_dvd one_pos h
    have h2 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    have := hp.one_lt
    simp at h2
    omega
  | insert a S ha ih =>
    intro hS h
    rw [Finset.lcm_insert] at h
    simp only [id] at h
    change p ^ e ∣ Nat.lcm a (S.lcm id) at h
    have hS' : ∀ x ∈ S, x ≠ 0 := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have ha0 : a ≠ 0 := hS a (Finset.mem_insert_self a S)
    have hl0 : S.lcm id ≠ 0 := by
      intro h0
      have := (Finset.lcm_eq_zero_iff).mp h0
      obtain ⟨x, hx, hx0⟩ := this
      exact hS' x hx hx0
    have hfac := Nat.factorization_lcm ha0 hl0
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha0 hl0), hfac] at h
    simp only [Finsupp.sup_apply] at h
    rcases le_sup_iff.mp h with h1 | h1
    · exact ⟨a, Finset.mem_insert_self a S, (hp.pow_dvd_iff_le_factorization ha0).mpr h1⟩
    · have := (hp.pow_dvd_iff_le_factorization hl0).mpr h1
      obtain ⟨x, hx, hdx⟩ := ih hS' this
      exact ⟨x, Finset.mem_insert_of_mem hx, hdx⟩

theorem gcd_formula (m s : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) :
    G m s = m / Nat.gcd m ((Finset.Icc 1 s).lcm id) := by
  set ℓ := (Finset.Icc 1 s).lcm id with hℓ
  have hpos : ∀ x ∈ Finset.Icc 1 s, x ≠ 0 := fun x hx => by
    have := (Finset.mem_Icc.mp hx).1; omega
  have hℓ0 : ℓ ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hx0⟩ := (Finset.lcm_eq_zero_iff).mp h0
    exact hpos x hx hx0
  have hkdvd : ∀ k, 1 ≤ k → k ≤ s → k ∣ ℓ := fun k h1 h2 =>
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  set d := Nat.gcd m ℓ with hd
  set g := m / d with hg
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hmdg : m = d * g := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m ℓ)).symm
  have hcop : Nat.Coprime g (ℓ / d) :=
    Nat.coprime_div_gcd_div_gcd (m := m) (n := ℓ) hdpos
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · rw [h0] at hmdg; omega
    · exact h0
  apply Nat.dvd_antisymm
  · -- G m s ∣ g : prime power by prime power
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hpe
    have : Fact p.Prime := ⟨hp⟩
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he; simp
    set a := m.factorization p with ha
    set b := min a (Nat.log p s) with hb
    have hps : p ^ b ≤ s := by
      calc p ^ b ≤ p ^ Nat.log p s := Nat.pow_le_pow_right hp.pos (min_le_right _ _)
        _ ≤ s := Nat.pow_log_le_self p (by omega)
    have hpm : p ^ b ∣ m :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (min_le_left _ _)
    have hpl : p ^ b ∣ ℓ := hkdvd _ (Nat.one_le_pow _ _ hp.pos) hps
    have hpd : p ^ b ∣ d := Nat.dvd_gcd hpm hpl
    -- p^(b+1) does not divide d
    have hnd : ¬ p ^ (b + 1) ∣ d := by
      intro h
      rcases le_total a (Nat.log p s) with hle | hle
      · have hb' : b = a := min_eq_left hle
        have : p ^ (b + 1) ∣ m := h.trans (Nat.gcd_dvd_left m ℓ)
        rw [hp.pow_dvd_iff_le_factorization (by omega)] at this
        omega
      · have hb' : b = Nat.log p s := min_eq_right hle
        have h1 : p ^ (b + 1) ∣ ℓ := h.trans (Nat.gcd_dvd_right m ℓ)
        obtain ⟨x, hx, hdx⟩ := prime_pow_dvd_lcm p (b + 1) hp (by omega)
          (Finset.Icc 1 s) hpos h1
        have hx1 := Finset.mem_Icc.mp hx
        have := Nat.le_of_dvd (by omega) hdx
        have h2 : s < p ^ (b + 1) := by
          rw [hb']; exact Nat.lt_pow_succ_log_self hp.one_lt s
        omega
    obtain ⟨d', hd'⟩ := hpd
    have hpd' : ¬ p ∣ d' := by
      intro h
      apply hnd
      rw [hd', pow_succ]
      exact Nat.mul_dvd_mul_left _ h
    -- p^e ∣ L m (p^b)
    have hLk : p ^ e ∣ L m (p ^ b) :=
      hpe.trans (Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, hps⟩))
    have hpb1 : 1 ≤ p ^ b := Nat.one_le_pow _ _ hp.pos
    obtain ⟨b', hb'⟩ : ∃ b', p ^ b = b' + 1 := ⟨p ^ b - 1, by omega⟩
    have hmain := L_succ_mul m b' hm
    rw [← hb'] at hmain
    have hcpos : b' = p ^ b - 1 := by omega
    -- unit
    have hunit : ¬ p ∣ Nat.choose (m + b') b' := by
      have hM : p ^ b ∣ (m + b') + 1 := by
        have : (m + b') + 1 = m + p ^ b := by omega
        rw [this]; exact dvd_add hpm dvd_rfl
      have := lucas_unit p b (m + b') hM
      rw [← hcpos] at this
      intro hdvd
      have h0 : Nat.choose (m + b') b' ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).mpr hdvd
      have h01 := h0.symm.trans this
      have : 0 % p = 1 % p := h01
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at this
      omega
    have hpow : p ^ (e + b) ∣ m * Nat.choose (m + b') b' := by
      rw [← hmain, pow_add]
      exact Nat.mul_dvd_mul hLk dvd_rfl
    have hpowm : p ^ (e + b) ∣ m :=
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hunit)).dvd_of_dvd_mul_right hpow
    -- m = d * g = p^b * d' * g
    have : p ^ b * p ^ e ∣ p ^ b * (d' * g) := by
      rw [← mul_assoc, ← hd', ← hmdg, mul_comm, ← pow_add]
      exact hpowm
    have h3 : p ^ e ∣ d' * g := Nat.dvd_of_mul_dvd_mul_left (by positivity) this
    have hcp : Nat.Coprime (p ^ e) d' :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd')
    exact hcp.dvd_of_dvd_mul_left h3
  · -- g ∣ G m s
    apply Finset.dvd_gcd
    intro k hk
    obtain ⟨hk1, hks⟩ := Finset.mem_Icc.mp hk
    obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
    have h1 := L_succ_mul m b hm
    obtain ⟨u, hu⟩ := hkdvd _ hk1 hks
    -- ℓ * L = u * (k * L) = u * m * C
    have h2 : ℓ * L m (b + 1) = u * (m * Nat.choose (m + b) b) := by
      rw [hu, ← h1]; ring
    have h3 : d * g ∣ d * (ℓ / d) * L m (b + 1) := by
      rw [← hmdg]
      have : d * (ℓ / d) = ℓ := Nat.mul_div_cancel' (Nat.gcd_dvd_right m ℓ)
      rw [this, h2]
      exact Dvd.dvd.mul_left (dvd_mul_right _ _) u
    have h4 : g ∣ (ℓ / d) * L m (b + 1) := by
      rw [mul_assoc] at h3
      exact Nat.dvd_of_mul_dvd_mul_left hdpos h3
    exact hcop.dvd_of_dvd_mul_left h4

end PSD.Gcd

open PSD.Gcd in
#print axioms lucas_unit
open PSD.Gcd in
#print axioms prime_pow_dvd_lcm
open PSD.Gcd in
#print axioms gcd_formula
