import Fibre
import Gcd2

/-!
# Theorem 5 in one statement (Thm5.lean)

Paper: "Deficits of consecutive power-sum fibres" (D. Kiselev, 6 Dec 2026), Theorem 5.

Combines `PSD.Dset_gcd` (Fibre.lean: the attained deficits over fibres with all depths `<= s` are
divisible by `G_s = gcd(L_1..L_s)`, every `L_k` with `1 <= k <= s <= n` is attained, so a number
divides all attained deficits iff it divides `G_s`) with `PSD.Gcd.gcd_formula` (Gcd2.lean:
`G_s = m / gcd(m, lcm(1..s))`).

Trust boundary (as in Fibre.lean): `D` is defined as `sum_{P in Pos} L_{depth P}` (the form of
Theorem 2); Theorem 1 (flatness, local length `L_k`) is NOT formalised; finiteness of the set of
points of positive depth is a hypothesis built into `Dset`.
-/

namespace PSD

theorem G_eq_Gcd_G (m s : ℕ) : G m s = PSD.Gcd.G m s := rfl

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem theorem5 (n m s : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) (hsn : s ≤ n) :
    (∀ d ∈ Dset K n m s, m / Nat.gcd m ((Finset.Icc 1 s).lcm id) ∣ d) ∧
    (∀ k, 1 ≤ k → k ≤ s → L m k ∈ Dset K n m s) ∧
    (∀ g, (∀ d ∈ Dset K n m s, g ∣ d) → g ∣ m / Nat.gcd m ((Finset.Icc 1 s).lcm id)) := by
  have hg : G m s = m / Nat.gcd m ((Finset.Icc 1 s).lcm id) := by
    rw [G_eq_Gcd_G]; exact PSD.Gcd.gcd_formula m s hm hs
  obtain ⟨h1, h2, h3⟩ := Dset_gcd (K := K) n m s hm hsn
  refine ⟨fun d hd => hg ▸ h1 d hd, h2, fun g hg' => hg ▸ h3 g hg'⟩

end PSD

#print axioms PSD.theorem5
