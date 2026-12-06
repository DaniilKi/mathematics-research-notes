/-
Polynomial identities used in "The marked characteristic-three Abel problem for gcd-four order pairs".

Every theorem is an identity in an arbitrary commutative ring `R` (of characteristic three where stated).
In the paper the letters are polynomials in `z` over a perfect field of characteristic three; here `z` and
all other letters are arbitrary elements of `R`, which is stronger.

Trust boundary.  Lean checks the algebraic identities only.  Not formalised: the definition of a marked
solution, degrees, divisibility, the splitting of a polynomial into exponent classes modulo three (the
theorems below display the three classes as explicit summands `X0 + z * X1 + z^2 * X2` whose entries are
written in the cubes `a^3, h^3, ...`; reading them as "the class-zero / class-one / class-two part" is
done by inspection in the paper), and all degree arguments.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Defs

namespace AbelChar3

variable {R : Type*} [CommRing R]

/-- `3 = 0` in a ring of characteristic three. -/
theorem three_eq_zero [CharP R 3] : (3 : R) = 0 := by
  have h := CharP.cast_eq_zero R 3
  exact_mod_cast h

/-- Lemma 2.3(1): `T = D V^2 - z^2 B^4 S` with `V = z B^2 D + E`, `S = D^3 + z^5 F^3`
(valid in every commutative ring). -/
theorem lemma_2_3_1 (z B D E F : R) :
    D * (z * B ^ 2 * D + E) ^ 2 - z ^ 2 * B ^ 4 * (D ^ 3 + z ^ 5 * F ^ 3)
      = D * E ^ 2 + 2 * z * B ^ 2 * D ^ 2 * E - z ^ 7 * B ^ 4 * F ^ 3 := by
  ring

/-- Lemma 3.1 (second Wronskian), free-derivative form: with `D', B', E'` standing for the derivatives,
the derivative of `2 D^2 (B E)` is `2 D W1`, `W1 = D (BE)' - D' (BE)`, in characteristic three. -/
theorem second_wronskian [CharP R 3] (B B' D D' E E' : R) :
    2 * (2 * D * D' * (B * E) + D ^ 2 * (B' * E + B * E'))
      = 2 * D * (D * (B' * E + B * E') - D' * (B * E)) := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination (2 * D * D' * B * E) * h3

/-- Lemma 3.2 (the polynomial `Y`), free-derivative form.  `X = Y V + z B K^3 D^2 E^2`, `V = z B^2 D + E`;
primed letters stand for derivatives and `X'` is written out by the Leibniz rule.  Given
`B Y = K E (K^2 D E - s)`, one has `z E X' - (E + z E') X = E (z V Y' - E Y + s z^2 K W1)`. -/
theorem Y_identity [CharP R 3] (z s B B' D D' E E' K K' Y Y' : R)
    (hY : B * Y = K * E * (K ^ 2 * D * E - s)) :
    z * E * (Y' * (z * B ^ 2 * D + E)
        + Y * (B ^ 2 * D + 2 * z * B * B' * D + z * B ^ 2 * D' + E')
        + (B * K ^ 3 * D ^ 2 * E ^ 2 + z * B' * K ^ 3 * D ^ 2 * E ^ 2
            + 3 * z * B * K ^ 2 * K' * D ^ 2 * E ^ 2 + 2 * z * B * K ^ 3 * D * D' * E ^ 2
            + 2 * z * B * K ^ 3 * D ^ 2 * E * E'))
      - (E + z * E') * (Y * (z * B ^ 2 * D + E) + z * B * K ^ 3 * D ^ 2 * E ^ 2)
      = E * (z * (z * B ^ 2 * D + E) * Y' - E * Y
          + s * z ^ 2 * K * (D * (B' * E + B * E') - D' * (B * E))) := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination (-(z ^ 2 * (D * (B' * E + B * E') - D' * (B * E)))) * hY
    + (z ^ 2 * B * B' * D * E * Y + z ^ 2 * K ^ 3 * B * D * D' * E ^ 3
        + z ^ 2 * B * K ^ 2 * K' * D ^ 2 * E ^ 3) * h3

/-- Proposition 3.3, Laurent form: given `z V Y' = E Y - s z^2 K W1` and `B Y = K E (K^2 D E - s)`,
`z B^3 (z V Y') - V (K E)^3 = -(s z K E^2 B^2 + s z^3 K B^3 W1 + (K E)^3 E)` (any commutative ring). -/
theorem laurent_form (z s B D E K Y Y' W1 : R)
    (hY : B * Y = K * E * (K ^ 2 * D * E - s))
    (hY' : z * (z * B ^ 2 * D + E) * Y' = E * Y - s * z ^ 2 * K * W1) :
    z * B ^ 3 * (z * (z * B ^ 2 * D + E) * Y') - (z * B ^ 2 * D + E) * (K * E) ^ 3
      = -(s * z * K * E ^ 2 * B ^ 2 + s * z ^ 3 * K * B ^ 3 * W1 + (K * E) ^ 3 * E) := by
  linear_combination (z * B ^ 3) * hY' + (z * B ^ 2 * E) * hY

/-- Lemma 4.2(4) (class-two projection).  With `LD = A0 + z A1`, `LP = J0 + z J1`, `Bc = B^3`,
`Fc = (z^2 L B^2 F)^3`:  `L^3 B^2 T = X0 + z X1 + z^2 X2` with `X2 = (A0 J1 - A1 J0)(J1 - B^3 A0)`. -/
theorem class_two_projection [CharP R 3] (z A0 A1 J0 J1 Bc Fc : R) :
    (A0 + z * A1) * (J0 + z * J1) ^ 2 + 2 * z * Bc * (A0 + z * A1) ^ 2 * (J0 + z * J1) - z * Fc
      = (A0 * J0 ^ 2 + z ^ 3 * (A1 * (J1 ^ 2 + 2 * Bc * (2 * A0 * J1 + A1 * J0))))
        + z * (2 * A0 * J0 * J1 + A1 * J0 ^ 2 + 2 * Bc * (A0 ^ 2 * J0 + z ^ 3 * (A1 ^ 2 * J1)) - Fc)
        + z ^ 2 * ((A0 * J1 - A1 * J0) * (J1 - Bc * A0)) := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination (z ^ 2 * (A1 * J0 * J1 + Bc * A0 ^ 2 * J1 + Bc * A0 * A1 * J0)) * h3

/-- Lemma 4.2(2): `A0 (LP) - J0 (LD) = z (A0 J1 - A1 J0)`. -/
theorem determinant_identity (z A0 A1 J0 J1 : R) :
    A0 * (J0 + z * J1) - J0 * (A0 + z * A1) = z * (A0 * J1 - A1 * J0) := by
  ring

/-- Theorem B, Step 1 (splitting into classes; any commutative ring):
`(LD)(LBE)^2 + 2 z B^3 (LD)^2 (LBE)` with `LD = a^3 + z h^3`, `LBE = t^3 (1 + z j^3)`. -/
theorem thmB_step1_split (z a h t j B : R) :
    (a ^ 3 + z * h ^ 3) * (t ^ 3 * (1 + z * j ^ 3)) ^ 2
        + 2 * z * B ^ 3 * (a ^ 3 + z * h ^ 3) ^ 2 * (t ^ 3 * (1 + z * j ^ 3))
      = (t ^ 6 * a ^ 3 + z ^ 3 * (t ^ 3 * h ^ 3 * (t ^ 3 * j ^ 6 + 2 * B ^ 3 * (2 * a ^ 3 * j ^ 3 + h ^ 3))))
        + z * (t ^ 6 * (2 * a ^ 3 * j ^ 3 + h ^ 3) + 2 * B ^ 3 * t ^ 3 * (a ^ 6 + z ^ 3 * (h ^ 6 * j ^ 3)))
        + z ^ 2 * (t ^ 6 * (a ^ 3 * j ^ 6 + 2 * h ^ 3 * j ^ 3)
            + 2 * B ^ 3 * t ^ 3 * (a ^ 6 * j ^ 3 + 2 * a ^ 3 * h ^ 3)) := by
  ring

/-- Theorem B, Step 1 (the class-zero part is a cube, characteristic three):
its cube root is `t^2 a + z t h (t j^2 + B (a j - h))`; in the paper `a j - h = L R`. -/
theorem thmB_step1_cube [CharP R 3] (z a h t j B : R) :
    t ^ 6 * a ^ 3 + z ^ 3 * (t ^ 3 * h ^ 3 * (t ^ 3 * j ^ 6 + 2 * B ^ 3 * (2 * a ^ 3 * j ^ 3 + h ^ 3)))
      = (t ^ 2 * a + z * t * h * (t * j ^ 2 + B * (a * j - h))) ^ 3 := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination
    (z ^ 3 * t ^ 3 * h ^ 3 * (B ^ 3 * a ^ 3 * j ^ 3 + B ^ 3 * h ^ 3 + B ^ 3 * a * j * h * (a * j - h)
        - t * j ^ 2 * B * (a * j - h) * (t * j ^ 2 + B * (a * j - h)))
      - (t ^ 2 * a) ^ 2 * (z * t * h * (t * j ^ 2 + B * (a * j - h)))
      - (t ^ 2 * a) * (z * t * h * (t * j ^ 2 + B * (a * j - h))) ^ 2) * h3

/-- Theorem B, Step 3: `G W = 1 + z j c` with `W = C - z j S`, `c = j^2 - G S`, given `G C = 1 + z j^3`. -/
theorem thmB_step3_GW (z j G C S : R) (hGC : G * C = 1 + z * j ^ 3) :
    G * (C - z * j * S) = 1 + z * j * (j ^ 2 - G * S) := by
  linear_combination hGC

/-- Theorem B, Step 3: `C Theta = W^3 - z^2 S^3` with `Theta = C^2 - z^2 G S^3` (characteristic three). -/
theorem thmB_step3_CTheta [CharP R 3] (z j G C S : R) (hGC : G * C = 1 + z * j ^ 3) :
    C * (C ^ 2 - z ^ 2 * G * S ^ 3) = (C - z * j * S) ^ 3 - z ^ 2 * S ^ 3 := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination (-(z ^ 2 * S ^ 3)) * hGC + (C ^ 2 * z * j * S - C * z ^ 2 * j ^ 2 * S ^ 2) * h3

/-- Theorem B, Step 4: `M = L B V = t^3 + z p^3 + z^2 q^3` with `p = B a + t j`, `q = B h`. -/
theorem thmB_step4_M (z a h t j B : R) :
    z * B ^ 3 * (a ^ 3 + z * h ^ 3) + t ^ 3 * (1 + z * j ^ 3)
        - (t ^ 3 + z * (B * a + t * j) ^ 3 + z ^ 2 * (B * h) ^ 3)
      = -(3 * z * (B * a * t * j * (B * a + t * j))) := by
  ring

/-- Theorem B, Step 4: `M + z M' = t^3 - z p^3` where `M' = p^3 - z q^3` (characteristic three). -/
theorem thmB_step4_Upsilon [CharP R 3] (z t p q : R) :
    (t ^ 3 + z * p ^ 3 + z ^ 2 * q ^ 3) + z * (p ^ 3 - z * q ^ 3) = t ^ 3 - z * p ^ 3 := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination (z * p ^ 3) * h3

/-- Theorem B, Step 4: `q^3 M - M'^2 = (t q - p^2)^3` (characteristic three). -/
theorem thmB_step4_cube [CharP R 3] (z t p q : R) :
    q ^ 3 * (t ^ 3 + z * p ^ 3 + z ^ 2 * q ^ 3) - (p ^ 3 - z * q ^ 3) ^ 2 = (t * q - p ^ 2) ^ 3 := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination (z * p ^ 3 * q ^ 3 + t ^ 2 * q ^ 2 * p ^ 2 - t * q * p ^ 4) * h3

/-- Theorem B, Step 4: `V / t^3 = -C Upsilon / t^3 - G Theta`, with `x = a / t`
(characteristic three, given `G C = 1 + z j^3`). -/
theorem thmB_step4_V [CharP R 3] (z j x B G C S : R) (hGC : G * C = 1 + z * j ^ 3) :
    C * (1 + z * (B * x) ^ 3) + z ^ 2 * G ^ 2 * S ^ 3
      = -(C * (1 - z * (B * x + j) ^ 3)) - G * (C ^ 2 - z ^ 2 * G * S ^ 3) := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination C * hGC + (C - C * z * (B ^ 2 * x ^ 2 * j + B * x * j ^ 2)) * h3

/-- Theorem B, Step 4: `D = a^3 B C - z L^2 R^3` from `L D = a^3 + z h^3`, `h = a j - L R`,
`L B C = 1 + z j^3` (characteristic three); stated multiplied by `L`. -/
theorem thmB_step4_D [CharP R 3] (z a j L Rr B C : R) (hGC : L * B * C = 1 + z * j ^ 3) :
    a ^ 3 + z * (a * j - L * Rr) ^ 3 = L * (a ^ 3 * B * C - z * L ^ 2 * Rr ^ 3) := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination (-(a ^ 3)) * hGC + (z * (a * j * (L * Rr) ^ 2 - (a * j) ^ 2 * (L * Rr))) * h3

/-- Theorem C, ordinary case: the three exponent classes of `D * (B E)` for `D = a^3 + z h^3`,
`B E = t^3 (1 + z j^3)`; the class-zero part is `(a t)^3`. -/
theorem thmC_projection (z a h t j : R) :
    (a ^ 3 + z * h ^ 3) * (t ^ 3 * (1 + z * j ^ 3))
      = (a * t) ^ 3 + z * (t ^ 3 * (a ^ 3 * j ^ 3 + h ^ 3)) + z ^ 2 * (t ^ 3 * h ^ 3 * j ^ 3) := by
  ring

/-- Theorem C, exceptional case, model with the root of `G1` at `1`: `S = H + r z (z - 1)` with `r = beta + 2` is `beta z^2 + z + c`. -/
theorem thmC_exc_S [CharP R 3] (z beta c : R) :
    (z ^ 2 + beta * z + c) + (beta + 2) * z * (z - 1) = beta * z ^ 2 + z + c := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination (z ^ 2 - z) * h3

/-- Theorem C, exceptional case: the first three coefficients of `H S`. -/
theorem thmC_exc_HS (z beta c : R) :
    (z ^ 2 + beta * z + c) * (beta * z ^ 2 + z + c)
      = c ^ 2 + (c * (beta + 1)) * z + (c * (beta + 1) + beta) * z ^ 2
        + (beta ^ 2 + 1) * z ^ 3 + beta * z ^ 4 := by
  ring

/-- Theorem C, exceptional case: the eliminant `C0 C2 - C1 (C0 + C1) = -c^2 (beta - 1)^2`. -/
theorem thmC_exc_eliminant [CharP R 3] (beta c : R) :
    c ^ 2 * (c * (beta + 1) + beta) - (c * (beta + 1)) * (c ^ 2 + c * (beta + 1))
      = -(c ^ 2 * (beta - 1) ^ 2) := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination (-(c ^ 2 * beta)) * h3

/-- Theorem C, exceptional case, general root `rho` of `G1`: with `rho r = 2 rho + beta`,
`rho (H1 + r z (z - rho)) = beta z^2 + rho^2 z + rho delta` (characteristic three). -/
theorem thmC_exc_S_general [CharP R 3] (z beta delta rho r : R) (hr : rho * r = 2 * rho + beta) :
    rho * ((z ^ 2 + beta * z + delta) + r * z * (z - rho))
      = beta * z ^ 2 + rho ^ 2 * z + rho * delta := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination (z ^ 2 - rho * z) * hr + (rho * z ^ 2 - rho ^ 2 * z) * h3

/-- Theorem C, exceptional case, general root: the coefficients of `H1 * (rho Sigma)`. -/
theorem thmC_exc_HS_general (z beta delta rho : R) :
    (z ^ 2 + beta * z + delta) * (beta * z ^ 2 + rho ^ 2 * z + rho * delta)
      = rho * delta ^ 2 + (rho * delta * (rho + beta)) * z
        + (delta * beta + beta * rho ^ 2 + rho * delta) * z ^ 2
        + (rho ^ 2 + beta ^ 2) * z ^ 3 + beta * z ^ 4 := by
  ring

/-- Theorem C, exceptional case, general root: the eliminant
`rho C0 C2 - C1 (C0 + rho C1) = -rho delta^2 (beta - rho)^2`, written for the coefficients
`rho C0, rho C1, rho C2` of `H1 * (rho Sigma)` (so both sides carry the factor `rho^2`). -/
theorem thmC_exc_eliminant_general [CharP R 3] (beta delta rho : R) :
    rho * (rho * delta ^ 2) * (delta * beta + beta * rho ^ 2 + rho * delta)
        - (rho * delta * (rho + beta)) * (rho * delta ^ 2 + rho * (rho * delta * (rho + beta)))
      = -(rho ^ 3 * delta ^ 2 * (beta - rho) ^ 2) := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination (-(rho ^ 4 * delta ^ 2 * beta)) * h3

/-- Proposition 7.3, case `b = 1`: `(kappa + lam)^2 - kappa lam = (kappa - lam)^2` (characteristic three). -/
theorem prop73_contact [CharP R 3] (kappa lam : R) :
    (kappa + lam) ^ 2 - kappa * lam = (kappa - lam) ^ 2 := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination (kappa * lam) * h3

/-- Proposition 7.3, case `b = 1`: the expansion of `(z - kappa)(z - lam)(1 + y z)` up to `z^2`. -/
theorem prop73_expansion (z kappa lam y : R) :
    (z - kappa) * (z - lam) * (1 + y * z)
      = kappa * lam + (kappa * lam * y - (kappa + lam)) * z + (1 - (kappa + lam) * y) * z ^ 2
        + y * z ^ 3 := by
  ring

end AbelChar3

#print axioms AbelChar3.lemma_2_3_1
#print axioms AbelChar3.second_wronskian
#print axioms AbelChar3.Y_identity
#print axioms AbelChar3.laurent_form
#print axioms AbelChar3.class_two_projection
#print axioms AbelChar3.determinant_identity
#print axioms AbelChar3.thmB_step1_split
#print axioms AbelChar3.thmB_step1_cube
#print axioms AbelChar3.thmB_step3_GW
#print axioms AbelChar3.thmB_step3_CTheta
#print axioms AbelChar3.thmB_step4_M
#print axioms AbelChar3.thmB_step4_Upsilon
#print axioms AbelChar3.thmB_step4_cube
#print axioms AbelChar3.thmB_step4_V
#print axioms AbelChar3.thmB_step4_D
#print axioms AbelChar3.thmC_projection
#print axioms AbelChar3.thmC_exc_S
#print axioms AbelChar3.thmC_exc_HS
#print axioms AbelChar3.thmC_exc_eliminant
#print axioms AbelChar3.thmC_exc_S_general
#print axioms AbelChar3.thmC_exc_HS_general
#print axioms AbelChar3.thmC_exc_eliminant_general
#print axioms AbelChar3.prop73_contact
#print axioms AbelChar3.prop73_expansion
