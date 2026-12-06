import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Explicit operator identities of the paper
"No unit-commutator pair of corrected orders (4,6), and of order gcd at most two,
 in the two-chart intersection algebra"  (hardening pass, 6 December 2026).

Trust boundary.  Nothing here models the Weyl algebra, its localisation, the ring `R_sigma`
or pseudodifferential symbols.  Each statement is an identity in an ARBITRARY ring `R`
containing elements that satisfy the stated commutation relations; the Weyl algebra
(resp. its localisation at `u`, resp. the symbol ring) is one such ring, so the identities hold there.
What is checked is exactly the explicit algebra the paper does by hand:

* `vu2`, `v2u2`, `B_normal`, `C_normal`  : Section 2.1 (normal forms of the generators `B`, `C`);
* `sigma_rel`, `sigma_B`, `sigma_C`      : Section 2.1 and Lemma 3.4(a) (`w` is an inverse of `u`,
                                           `sigma v = v + w^2`);
* `K_y_comm`                             : Section 1.1, `[K, y] = 1` in the form `[K, X^-2] = -2`
                                           (`y = -X^-2/2`; `f` is any element commuting with `X^-1`,
                                           for the paper `f = sqrt 2 X + (3/2) X^2`);
* `phi_rel`                              : Lemma 3.1, `[xi^2 x, xi^-1] = 1`;
* `euler_D`, `comm_sq`, `simple_root_pair` : Remark 10.1 (the pair at a simple root), in the
                                           denominator-free form `D2 = 2 x xi^2 + xi`, `P = D2^2`,
                                           `Q2 = D2^3 - (x xi) P^-1`, `[Q2, P] = 2`.
  Relation to the paper's normalisation: with `D = x xi^2 + xi/2 = D2/2` and `P' = D^2 = P/4`,
  the element `(x xi) P'^-1` equals `4 (x xi) P^-1`, so `[(x xi) P'^-1, P'] = [(x xi) P^-1, P] = -2`
  (the content of `simple_root_pair`, since `D2^3` commutes with `P`), and the paper's
  `Q = D^3 - (1/2) (x xi) P'^-1` has `[Q, P'] = 1`.  This division by 2 and 4 is not formalised.
-/

namespace Orders46

variable {R : Type*} [Ring R]

/-- `v (u x) = u (v x) + x`: the rewriting rule that moves `v` to the right. -/
theorem vux (u v : R) (h : v * u = u * v + 1) (x : R) : v * (u * x) = u * (v * x) + x := by
  rw [← mul_assoc, h, add_mul, one_mul, mul_assoc]

/-- Section 2.1: `v u^2 = u^2 v + 2u`. -/
theorem vu2 (u v : R) (h : v * u = u * v + 1) : v * u ^ 2 = u ^ 2 * v + 2 * u := by
  have h' := vux u v h
  simp only [pow_two, mul_assoc, h, h', mul_add, add_mul, mul_one, one_mul]
  noncomm_ring

/-- Section 2.1: `v^2 u^2 = u^2 v^2 + 4uv + 2`. -/
theorem v2u2 (u v : R) (h : v * u = u * v + 1) :
    v ^ 2 * u ^ 2 = u ^ 2 * v ^ 2 + 4 * u * v + 2 := by
  have h' := vux u v h
  have e2 : (2 : R) = 1 + 1 := by norm_num
  have e4 : (4 : R) = 1 + 1 + 1 + 1 := by norm_num
  simp only [e2, e4, pow_two, mul_assoc, h, h', mul_add, add_mul, mul_one, one_mul]
  abel

/-- Section 2.1: `B = y K^2 = -v u^2 = -u^2 v - 2u` (with `K = u`, `y = -v`). -/
theorem B_normal (u v : R) (h : v * u = u * v + 1) : (-v) * u ^ 2 = -(u ^ 2 * v) - 2 * u := by
  rw [neg_mul, vu2 u v h]; noncomm_ring

/-- Section 2.1: `C = y^2 K^2 + 2 y K + y = u^2 v^2 + (2u - 1) v` (with `K = u`, `y = -v`). -/
theorem C_normal (u v : R) (h : v * u = u * v + 1) :
    (-v) ^ 2 * u ^ 2 + 2 * ((-v) * u) + (-v) = u ^ 2 * v ^ 2 + (2 * u - 1) * v := by
  have h' := vux u v h
  have e2 : (2 : R) = 1 + 1 := by norm_num
  simp only [e2, pow_two, neg_mul, mul_neg, neg_neg, mul_assoc, h, h', mul_add, add_mul,
    sub_mul, mul_one, one_mul]
  abel

/-- `v w = w v - w^2` for an inverse `w` of `u`. -/
theorem vw (u v w : R) (h : v * u = u * v + 1) (hw1 : u * w = 1) (hw2 : w * u = 1) :
    v * w = w * v - w * w := by
  have e : w * (v * u) * w = w * (u * v + 1) * w := by rw [h]
  have l : w * (v * u) * w = w * v := by
    calc w * (v * u) * w = w * v * (u * w) := by noncomm_ring
      _ = w * v := by rw [hw1, mul_one]
  have r : w * (u * v + 1) * w = v * w + w * w := by
    calc w * (u * v + 1) * w = (w * u) * (v * w) + w * w := by noncomm_ring
      _ = v * w + w * w := by rw [hw2, one_mul]
  rw [l, r] at e
  rw [e]; abel

theorem vwx (u v w : R) (h : v * u = u * v + 1) (hw1 : u * w = 1) (hw2 : w * u = 1) (x : R) :
    v * (w * x) = w * (v * x) - w * (w * x) := by
  rw [← mul_assoc, vw u v w h hw1 hw2, sub_mul, mul_assoc, mul_assoc]

theorem uwx (u w : R) (hw1 : u * w = 1) (x : R) : u * (w * x) = x := by
  rw [← mul_assoc, hw1, one_mul]

theorem wux (u w : R) (hw2 : w * u = 1) (x : R) : w * (u * x) = x := by
  rw [← mul_assoc, hw2, one_mul]

/-- Section 2.1: `[v + u^-2, u] = 1`, so `sigma` respects the defining relation. -/
theorem sigma_rel (u v w : R) (h : v * u = u * v + 1) (hw1 : u * w = 1) (hw2 : w * u = 1) :
    (v + w ^ 2) * u - u * (v + w ^ 2) = 1 := by
  have a1 := uwx u w hw1
  simp only [pow_two, mul_assoc, h, hw1, hw2, a1, mul_add, add_mul, mul_one, one_mul]
  abel

/-- Lemma 3.4(a): `sigma(B) = B - 1`. -/
theorem sigma_B (u v w : R) (hw1 : u * w = 1) :
    -(u ^ 2 * (v + w ^ 2)) - 2 * u = (-(u ^ 2 * v) - 2 * u) - 1 := by
  have a1 := uwx u w hw1
  simp only [pow_two, mul_assoc, hw1, a1, mul_add, mul_one]
  abel

/-- Lemma 3.4(a): `sigma(C) = u^2 v^2 + (2u + 1) v`. -/
theorem sigma_C (u v w : R) (h : v * u = u * v + 1) (hw1 : u * w = 1) (hw2 : w * u = 1) :
    u ^ 2 * (v + w ^ 2) ^ 2 + (2 * u - 1) * (v + w ^ 2) = u ^ 2 * v ^ 2 + (2 * u + 1) * v := by
  have a1 := uwx u w hw1
  have a2 := wux u w hw2
  have a3 := vw u v w h hw1 hw2
  have a4 := vwx u v w h hw1 hw2
  simp only [pow_two, mul_assoc, hw1, hw2, a1, a2, a3, a4, mul_add, add_mul, mul_sub, sub_mul,
    mul_one, one_mul]
  noncomm_ring

/-- Section 1.1: `[K, X^-2] = -2` for `K = X^3 D + f`, where `D X = X D + 1`, `Xi = X^-1` and `f`
commutes with `Xi`.  With `y = -(1/2) X^-2` this is `[K, y] = 1`. -/
theorem K_y_comm (X Xi D f : R) (h : D * X = X * D + 1) (h1 : X * Xi = 1) (h2 : Xi * X = 1)
    (hf : f * Xi = Xi * f) :
    (X ^ 3 * D + f) * Xi ^ 2 - Xi ^ 2 * (X ^ 3 * D + f) = -2 := by
  have a1 := uwx X Xi h1
  have a2 := wux X Xi h2
  have a3 := vw X D Xi h h1 h2
  have a4 := vwx X D Xi h h1 h2
  have a5 : ∀ x : R, f * (Xi * x) = Xi * (f * x) := by
    intro x; rw [← mul_assoc, hf, mul_assoc]
  have e3 : X ^ 3 = X * (X * X) := by noncomm_ring
  have e2 : (2 : R) = 1 + 1 := by norm_num
  simp only [e2, e3, pow_two, mul_assoc, h1, h2, a1, a2, a3, a4, a5, hf, mul_add, add_mul, mul_sub,
    sub_mul, mul_one, one_mul]
  abel

/-- Lemma 3.1: `[xi^2 x, xi^-1] = 1` (`xii` is an inverse of `xi`, `xi x = x xi + 1`). -/
theorem phi_rel (x xi xii : R) (hx : xi * x = x * xi + 1) (h1 : xi * xii = 1) (h2 : xii * xi = 1) :
    xi ^ 2 * x * xii - xii * (xi ^ 2 * x) = 1 := by
  have a : xi ^ 2 * x * xii = xi * x + 1 := by
    calc xi ^ 2 * x * xii = xi * ((xi * x) * xii) := by noncomm_ring
      _ = xi * ((x * xi + 1) * xii) := by rw [hx]
      _ = xi * (x * (xi * xii) + xii) := by noncomm_ring
      _ = xi * x + 1 := by rw [h1, mul_one, mul_add, h1]
  have b : xii * (xi ^ 2 * x) = xi * x := by
    calc xii * (xi ^ 2 * x) = (xii * xi) * (xi * x) := by noncomm_ring
      _ = xi * x := by rw [h2, one_mul]
  rw [a, b]; abel

/-- Remark 10.1: the Euler operator `theta = x xi` satisfies `[theta, D2] = -D2`
for `D2 = 2 x xi^2 + xi` (twice the operator `(sqrt x xi)^2 = x xi^2 + xi/2`). -/
theorem euler_D (x xi : R) (hx : xi * x = x * xi + 1) :
    (x * xi) * (2 * x * xi ^ 2 + xi) - (2 * x * xi ^ 2 + xi) * (x * xi)
      = -(2 * x * xi ^ 2 + xi) := by
  have h' := vux x xi hx
  simp only [pow_two, two_mul, mul_assoc, hx, h', mul_add, add_mul, mul_one, one_mul]
  abel

/-- If `[theta, D] = -D` then `[theta, D^2] = -2 D^2`. -/
theorem comm_sq (θ D : R) (e : θ * D - D * θ = -D) : θ * D ^ 2 - D ^ 2 * θ = -(2 * D ^ 2) := by
  have e' : θ * D = D * θ - D := by
    have e2 := e
    rw [sub_eq_iff_eq_add] at e2
    rw [e2]; abel
  have k : θ * D ^ 2 = D ^ 2 * θ - 2 * D ^ 2 := by
    calc θ * D ^ 2 = (θ * D) * D := by noncomm_ring
      _ = (D * θ - D) * D := by rw [e']
      _ = D * (θ * D) - D * D := by noncomm_ring
      _ = D * (D * θ - D) - D * D := by rw [e']
      _ = D ^ 2 * θ - 2 * D ^ 2 := by noncomm_ring
  rw [k]; abel

/-- Abstract form of the pair of Remark 10.1: if `[theta, P] = -2P`, `P` is invertible and `D3`
commutes with `P`, then `Q = D3 - theta P^-1` has `[Q, P] = 2`. -/
theorem pair_of_euler (θ P Pinv D3 : R) (e : θ * P - P * θ = -(2 * P)) (h1 : P * Pinv = 1)
    (h2 : Pinv * P = 1) (hc : D3 * P = P * D3) :
    (D3 - θ * Pinv) * P - P * (D3 - θ * Pinv) = 2 := by
  have e' : P * θ = θ * P + 2 * P := by
    have e2 := e
    rw [sub_eq_iff_eq_add] at e2
    rw [e2]; abel
  calc (D3 - θ * Pinv) * P - P * (D3 - θ * Pinv)
      = (D3 * P - P * D3) - θ * (Pinv * P) + (P * θ) * Pinv := by noncomm_ring
    _ = (P * D3 - P * D3) - θ * 1 + (θ * P + 2 * P) * Pinv := by rw [hc, h2, e']
    _ = 2 := by
      simp only [sub_self, mul_one, add_mul, mul_assoc, h1]
      abel

/-- Remark 10.1 (denominator-free form): in any ring with `xi x = x xi + 1` in which
`P = (2 x xi^2 + xi)^2` has an inverse `Pinv`, the element `Q2 = (2 x xi^2 + xi)^3 - (x xi) Pinv`
satisfies `[Q2, P] = 2`.  (`P = 4 x^2 xi^4 + ...`; in symbols with coefficients in `C(x)` the
inverse exists, in symbols with coefficients in `C[[x]]` it does not.) -/
theorem simple_root_pair (x xi Pinv : R) (hx : xi * x = x * xi + 1)
    (h1 : (2 * x * xi ^ 2 + xi) ^ 2 * Pinv = 1) (h2 : Pinv * (2 * x * xi ^ 2 + xi) ^ 2 = 1) :
    ((2 * x * xi ^ 2 + xi) ^ 3 - (x * xi) * Pinv) * (2 * x * xi ^ 2 + xi) ^ 2
      - (2 * x * xi ^ 2 + xi) ^ 2 * ((2 * x * xi ^ 2 + xi) ^ 3 - (x * xi) * Pinv) = 2 := by
  have e := comm_sq (x * xi) (2 * x * xi ^ 2 + xi) (euler_D x xi hx)
  have hc : (2 * x * xi ^ 2 + xi) ^ 3 * (2 * x * xi ^ 2 + xi) ^ 2
      = (2 * x * xi ^ 2 + xi) ^ 2 * (2 * x * xi ^ 2 + xi) ^ 3 := by
    rw [← pow_add, ← pow_add]
  exact pair_of_euler (x * xi) ((2 * x * xi ^ 2 + xi) ^ 2) Pinv ((2 * x * xi ^ 2 + xi) ^ 3) e h1 h2 hc

#print axioms vu2
#print axioms v2u2
#print axioms B_normal
#print axioms C_normal
#print axioms sigma_rel
#print axioms sigma_B
#print axioms sigma_C
#print axioms K_y_comm
#print axioms phi_rel
#print axioms euler_D
#print axioms simple_root_pair

end Orders46
