import WeylNF
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Note 12 (sharp order jumps in prime-power lifts of a Weyl pair): the integral certificates, checked in Lean

Trust boundary.  A pair `(P, Q)` is a list of integer terms `(i, j, c)` meaning `c * u^i * v^j`.  The theorems state: in
EVERY ring `R` with elements `u v` satisfying `v * u = u * v + 1` and `(n : R) = 0`, the elements
`P = eval u v PA` and `Q = eval u v QA` satisfy `Q * P - P * Q = 1`.  In particular this holds in the first Weyl algebra over
`ZMod n`, which is the algebra of the paper (normal form `u^i v^j`, `v u - u v = 1`, `u` on the left).
The reductions of the lists modulo `7` (the prescribed pair `M_7 = (u, v - u^12 v^7)`) and the maximal `v`-exponents of
the reductions modulo `7^e` ("orders" of the paper's table) are decided on the lists.
The checks are done by the Lean kernel (`decide +kernel`), no `native_decide`.
Not modelled here: the lower bounds (hand proofs), membership of the pairs in the integral two-chart subalgebra,
and the first-chart position degrees of the table (these are statements about the lists and are replayed in Python).
-/

open WeylNF

namespace Note12

def redList (n : ℤ) (L : List (Tm ℤ)) : List (Tm ℤ) :=
  L.filterMap fun t => if t.2.2 % n = 0 then none else some (t.1, t.2.1, t.2.2 % n)

def order (L : List (Tm ℤ)) : ℕ := (L.map fun t => t.2.1).foldl max 0

def one : List (Tm ℤ) := [(0, 0, (1 : ℤ))]

def wt (t : Tm ℤ) : ℤ := (t.1 : ℤ) - (t.2.1 : ℤ)

/-- the part of the product `A * B` made of the pairs `(t, s)` with `wt t + wt s = w`, normalised. -/
def pw (A B : List (Tm ℤ)) (w : ℤ) : List (Tm ℤ) :=
  normalize (A.flatMap fun t => (B.filter fun s => decide (wt t + wt s = w)).flatMap (mulTT t))

section
variable {R : Type*} [Ring R] {u v : R}

theorem sum_inner (hvu : v * u = u * v + 1) (t : Tm ℤ) (B : List (Tm ℤ)) (W : Finset ℤ)
    (hB : ∀ s ∈ B, wt t + wt s ∈ W) :
    ∑ w ∈ W, eval u v ((B.filter fun s => decide (wt t + wt s = w)).flatMap (mulTT t)) = evalT u v t * eval u v B := by
  induction B with
  | nil => simp
  | cons s B ih =>
    have ih' := ih (fun s' hs' => hB s' (List.mem_cons_of_mem _ hs'))
    have hs : wt t + wt s ∈ W := hB s List.mem_cons_self
    have h1 : ∀ w : ℤ, eval u v (((s :: B).filter fun s => decide (wt t + wt s = w)).flatMap (mulTT t))
        = (if wt t + wt s = w then evalT u v t * evalT u v s else 0)
          + eval u v ((B.filter fun s => decide (wt t + wt s = w)).flatMap (mulTT t)) := by
      intro w
      by_cases hw : wt t + wt s = w
      · simp [List.filter_cons, hw, List.flatMap_cons, eval_append, eval_mulTT hvu]
      · simp [List.filter_cons, hw]
    simp only [h1]
    rw [Finset.sum_add_distrib, ih', Finset.sum_ite_eq, if_pos hs, eval_cons, mul_add]

theorem sum_pw (hvu : v * u = u * v + 1) (A B : List (Tm ℤ)) (W : Finset ℤ)
    (hAB : ∀ t ∈ A, ∀ s ∈ B, wt t + wt s ∈ W) :
    ∑ w ∈ W, eval u v (pw A B w) = eval u v A * eval u v B := by
  have e : ∀ (A' : List (Tm ℤ)) (w : ℤ), eval u v (pw A' B w) =
      (A'.map fun t => eval u v ((B.filter fun s => decide (wt t + wt s = w)).flatMap (mulTT t))).sum := by
    intro A' w
    unfold pw
    rw [eval_normalize, eval_flatMap]
  simp only [e]
  induction A with
  | nil => simp
  | cons t A ih =>
    have ih' := ih (fun t' ht' => hAB t' (List.mem_cons_of_mem _ ht'))
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, ih', sum_inner hvu t B W (hAB t List.mem_cons_self), eval_cons, add_mul]

end

theorem sum_filter_wt0 {R : Type*} [Ring R] {u v : R} (Wl : List ℤ) (h0 : (0 : ℤ) ∈ Wl) (M : List (Tm ℤ))
    (hM : ∀ t ∈ M, wt t = 0) :
    ∑ w ∈ Wl.toFinset, eval u v (M.filter fun t => decide (wt t = w)) = eval u v M := by
  induction M with
  | nil => simp
  | cons t M ih =>
    have hM' : ∀ s ∈ M, wt s = 0 := fun s hs => hM s (List.mem_cons_of_mem _ hs)
    have hw0 : wt t = 0 := hM t List.mem_cons_self
    have : ∀ w : ℤ, eval u v ((t :: M).filter fun t => decide (wt t = w))
        = (if w = 0 then evalT u v t else 0) + eval u v (M.filter fun t => decide (wt t = w)) := by
      intro w
      by_cases hw : w = 0
      · simp [hw, hw0, eval_cons]
      · simp [hw, Ne.symm hw, hw0]
    simp only [this]
    rw [Finset.sum_add_distrib, ih hM', Finset.sum_ite_eq', if_pos (List.mem_toFinset.mpr h0), eval_cons]

/-- grouped version: the left factor is given as a list of groups of terms; each group is normalised separately
(keeps the kernel recursion depth small). -/
def pwg (As : List (List (Tm ℤ))) (B : List (Tm ℤ)) (w : ℤ) : List (Tm ℤ) :=
  normalize (As.flatMap fun A => pw A B w)

theorem eval_flatten {R : Type*} [Ring R] {u v : R} (As : List (List (Tm ℤ))) :
    eval u v As.flatten = (As.map fun A => eval u v A).sum := by
  induction As with
  | nil => simp
  | cons A As ih => rw [List.flatten_cons, eval_append, ih, List.map_cons, List.sum_cons]

theorem sum_pwg {R : Type*} [Ring R] {u v : R} (hvu : v * u = u * v + 1) (As : List (List (Tm ℤ))) (B : List (Tm ℤ))
    (W : Finset ℤ) (hAB : ∀ t ∈ As.flatten, ∀ s ∈ B, wt t + wt s ∈ W) :
    ∑ w ∈ W, eval u v (pwg As B w) = eval u v As.flatten * eval u v B := by
  have e : ∀ w : ℤ, eval u v (pwg As B w) = (As.map fun A => eval u v (pw A B w)).sum := by
    intro w
    unfold pwg
    rw [eval_normalize, eval_flatMap]
  have key : ∀ As : List (List (Tm ℤ)), (∀ t ∈ As.flatten, ∀ s ∈ B, wt t + wt s ∈ W) →
      ∑ w ∈ W, (As.map fun A => eval u v (pw A B w)).sum = eval u v As.flatten * eval u v B := by
    intro As
    induction As with
    | nil => intro _; simp
    | cons A As ih =>
      intro hAB
      have ih' := ih (fun t ht s hs => hAB t (by rw [List.flatten_cons]; exact List.mem_append_right _ ht) s hs)
      have hA := sum_pw hvu A B W
        (fun t ht s hs => hAB t (by rw [List.flatten_cons]; exact List.mem_append_left _ ht) s hs)
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, ih', hA, List.flatten_cons, eval_append, add_mul]
  simp only [e]
  exact key As hAB

theorem comm_eq_of_check_pwg {R : Type*} [Ring R] {u v : R} (hvu : v * u = u * v + 1) (n : ℤ) (hn : (n : R) = 0)
    (Pg Qg : List (List (Tm ℤ))) (M : List (Tm ℤ)) (Wl : List ℤ) (h0 : (0 : ℤ) ∈ Wl)
    (hQP : ∀ t ∈ Qg.flatten, ∀ s ∈ Pg.flatten, wt t + wt s ∈ Wl)
    (hPQ : ∀ t ∈ Pg.flatten, ∀ s ∈ Qg.flatten, wt t + wt s ∈ Wl)
    (hM : ∀ t ∈ M, wt t = 0)
    (h : ∀ w ∈ Wl, ∀ t ∈ normalize (pwg Qg Pg.flatten w ++ neg (pwg Pg Qg.flatten w) ++
          neg (M.filter fun t => decide (wt t = w))), n ∣ t.2.2) :
    eval u v Qg.flatten * eval u v Pg.flatten - eval u v Pg.flatten * eval u v Qg.flatten = eval u v M := by
  have h1 : ∀ w ∈ Wl, eval u v (pwg Qg Pg.flatten w) - eval u v (pwg Pg Qg.flatten w)
      - eval u v (M.filter fun t => decide (wt t = w)) = (0 : R) := by
    intro w hw
    have := eval_eq_zero_of_all _ (fun t ht => evalT_zero_of_dvd (u := u) (v := v) n hn t (h w hw t ht))
    rw [eval_normalize, eval_append, eval_append, eval_neg, eval_neg] at this
    simpa [sub_eq_add_neg, add_assoc] using this
  have h2 : ∑ w ∈ Wl.toFinset, (eval u v (pwg Qg Pg.flatten w) - eval u v (pwg Pg Qg.flatten w)
      - eval u v (M.filter fun t => decide (wt t = w))) = 0 :=
    Finset.sum_eq_zero (fun w hw => h1 w (List.mem_toFinset.mp hw))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_pwg hvu Qg Pg.flatten Wl.toFinset (fun t ht s hs => List.mem_toFinset.mpr (hQP t ht s hs)),
    sum_pwg hvu Pg Qg.flatten Wl.toFinset (fun t ht s hs => List.mem_toFinset.mpr (hPQ t ht s hs)),
    sum_filter_wt0 (u := u) (v := v) Wl h0 M hM] at h2
  exact sub_eq_zero.mp h2

/-- Boolean form of the per-weight check (used to split the kernel computation into chunks of weights). -/
def okW (n : ℤ) (Pg Qg : List (List (Tm ℤ))) (M : List (Tm ℤ)) (w : ℤ) : Bool :=
  (normalize (pwg Qg Pg.flatten w ++ neg (pwg Pg Qg.flatten w) ++
    neg (M.filter fun t => decide (wt t = w)))).all fun t => decide (n ∣ t.2.2)

theorem okW_sound (n : ℤ) (Pg Qg : List (List (Tm ℤ))) (M : List (Tm ℤ)) (Ws : List ℤ)
    (h : Ws.all (okW n Pg Qg M) = true) :
    ∀ w ∈ Ws, ∀ t ∈ normalize (pwg Qg Pg.flatten w ++ neg (pwg Pg Qg.flatten w) ++
          neg (M.filter fun t => decide (wt t = w))), n ∣ t.2.2 := by
  intro w hw t ht
  have h1 := (List.all_eq_true.mp h) w hw
  unfold okW at h1
  exact of_decide_eq_true ((List.all_eq_true.mp h1) t ht)

theorem all_app {α : Type*} {f : α → Bool} {l1 l2 : List α} (h1 : l1.all f = true) (h2 : l2.all f = true) :
    (l1 ++ l2).all f = true := by
  rw [List.all_append, h1, h2]; rfl

def PAg : List (List (Tm ℤ)) := [
  [(1, 0, (1 : ℤ)), (13, 6, (8911 : ℤ)), (19, 6, (147 : ℤ)), (20, 7, (1127 : ℤ))],
  [(21, 8, (1617 : ℤ)), (22, 9, (9996 : ℤ)), (23, 10, (16219 : ℤ)), (24, 11, (8036 : ℤ))],
  [(25, 12, (1274 : ℤ)), (28, 9, (8232 : ℤ)), (29, 10, (1715 : ℤ)), (30, 11, (2058 : ℤ))],
  [(31, 12, (6174 : ℤ)), (32, 13, (2401 : ℤ)), (33, 14, (14749 : ℤ)), (34, 9, (12005 : ℤ))],
  [(34, 15, (3087 : ℤ)), (35, 10, (9604 : ℤ)), (35, 16, (9947 : ℤ)), (36, 11, (7203 : ℤ))],
  [(36, 17, (9261 : ℤ)), (37, 12, (7203 : ℤ)), (37, 18, (343 : ℤ)), (38, 13, (12005 : ℤ))],
  [(39, 14, (14406 : ℤ)), (40, 15, (2401 : ℤ)), (42, 17, (9604 : ℤ)), (43, 18, (14406 : ℤ))],
  [(45, 14, (9604 : ℤ))]]
def PA : List (Tm ℤ) := PAg.flatten
def QAg : List (List (Tm ℤ)) := [
  [(0, 1, (1 : ℤ)), (12, 7, (5060 : ℤ)), (18, 7, (1666 : ℤ)), (19, 8, (10486 : ℤ))],
  [(20, 9, (1687 : ℤ)), (21, 10, (6797 : ℤ)), (22, 11, (9842 : ℤ)), (23, 12, (11249 : ℤ))],
  [(24, 7, (784 : ℤ)), (24, 13, (11746 : ℤ)), (25, 8, (4459 : ℤ)), (26, 9, (16709 : ℤ))],
  [(27, 10, (3773 : ℤ)), (28, 11, (13573 : ℤ)), (29, 12, (8379 : ℤ)), (30, 7, (1372 : ℤ))],
  [(30, 13, (6321 : ℤ)), (32, 9, (4802 : ℤ)), (33, 10, (3773 : ℤ)), (34, 11, (1029 : ℤ))],
  [(35, 12, (15092 : ℤ)), (36, 13, (13377 : ℤ)), (40, 11, (7203 : ℤ)), (41, 12, (7203 : ℤ))]]
def QA : List (Tm ℤ) := QAg.flatten
def PBg : List (List (Tm ℤ)) := [
  [(1, 0, (1 : ℤ)), (13, 6, (8911 : ℤ))],
  [(19, 6, (96187 : ℤ)), (20, 7, (98 : ℤ))],
  [(21, 8, (588 : ℤ)), (22, 9, (2107 : ℤ))],
  [(23, 10, (98 : ℤ)), (23, 11, (7203 : ℤ))],
  [(24, 11, (1519 : ℤ)), (25, 6, (43218 : ℤ))],
  [(25, 12, (102116 : ℤ)), (28, 9, (1029 : ℤ))],
  [(29, 10, (1715 : ℤ)), (29, 14, (16807 : ℤ))],
  [(30, 11, (2058 : ℤ)), (30, 12, (16807 : ℤ))],
  [(31, 6, (64827 : ℤ)), (31, 12, (90209 : ℤ))],
  [(31, 13, (16807 : ℤ)), (32, 13, (19208 : ℤ))],
  [(33, 14, (14749 : ℤ)), (33, 15, (100842 : ℤ))],
  [(34, 15, (103929 : ℤ)), (34, 16, (33614 : ℤ))],
  [(35, 16, (67571 : ℤ)), (35, 17, (84035 : ℤ))],
  [(36, 17, (78890 : ℤ)), (37, 12, (7203 : ℤ))],
  [(37, 18, (67571 : ℤ)), (38, 13, (112847 : ℤ))],
  [(39, 14, (2401 : ℤ)), (40, 15, (52822 : ℤ))],
  [(42, 17, (26411 : ℤ)), (43, 12, (100842 : ℤ))],
  [(43, 18, (98441 : ℤ)), (44, 13, (100842 : ℤ))],
  [(46, 15, (67228 : ℤ)), (47, 16, (100842 : ℤ))],
  [(48, 17, (67228 : ℤ))]]
def PB : List (Tm ℤ) := PBg.flatten
def QBg : List (List (Tm ℤ)) := [
  [(0, 1, (1 : ℤ)), (12, 7, (258 : ℤ))],
  [(18, 7, (294 : ℤ)), (19, 8, (88690 : ℤ))],
  [(20, 9, (37702 : ℤ)), (21, 10, (67851 : ℤ))],
  [(22, 11, (86331 : ℤ)), (22, 12, (74431 : ℤ))],
  [(23, 12, (57897 : ℤ)), (24, 7, (98 : ℤ))],
  [(24, 8, (50421 : ℤ)), (24, 13, (45360 : ℤ))],
  [(25, 8, (54880 : ℤ)), (25, 9, (50421 : ℤ))],
  [(26, 9, (57526 : ℤ)), (26, 10, (16807 : ℤ))],
  [(27, 10, (10976 : ℤ)), (27, 11, (16807 : ℤ))],
  [(28, 11, (25578 : ℤ)), (28, 12, (50421 : ℤ))],
  [(28, 15, (100842 : ℤ)), (29, 12, (99617 : ℤ))],
  [(29, 13, (33614 : ℤ)), (30, 13, (47138 : ℤ))],
  [(30, 14, (7203 : ℤ)), (31, 8, (67228 : ℤ))],
  [(31, 14, (9604 : ℤ)), (31, 15, (76832 : ℤ))],
  [(32, 9, (9604 : ℤ)), (32, 15, (65856 : ℤ))],
  [(32, 16, (110446 : ℤ)), (33, 10, (13377 : ℤ))],
  [(33, 16, (85407 : ℤ)), (33, 17, (81634 : ℤ))],
  [(34, 11, (37044 : ℤ)), (34, 17, (105987 : ℤ))],
  [(34, 18, (14406 : ℤ)), (35, 12, (67914 : ℤ))],
  [(35, 18, (3773 : ℤ)), (36, 13, (46991 : ℤ))],
  [(37, 8, (84035 : ℤ)), (37, 14, (9604 : ℤ))],
  [(37, 15, (100842 : ℤ)), (38, 9, (7203 : ℤ))],
  [(38, 15, (67228 : ℤ)), (38, 16, (84035 : ℤ))],
  [(39, 10, (45619 : ℤ)), (39, 16, (98441 : ℤ))],
  [(40, 11, (4802 : ℤ)), (40, 17, (33614 : ℤ))],
  [(40, 18, (33614 : ℤ)), (41, 12, (40817 : ℤ))],
  [(41, 18, (52822 : ℤ)), (42, 13, (48020 : ℤ))],
  [(43, 14, (4802 : ℤ)), (44, 15, (12005 : ℤ))],
  [(45, 10, (16807 : ℤ)), (45, 16, (2401 : ℤ))],
  [(46, 11, (16807 : ℤ)), (47, 12, (16807 : ℤ))],
  [(47, 18, (19208 : ℤ)), (48, 13, (50421 : ℤ))],
  [(50, 15, (100842 : ℤ)), (51, 16, (50421 : ℤ))],
  [(52, 17, (50421 : ℤ)), (53, 18, (67228 : ℤ))]]
def QB : List (Tm ℤ) := QBg.flatten
def WA1 : List ℤ := [0, 6]
def WA2 : List ℤ := [12, 18]
def WA3 : List ℤ := [24, 30]
def WA4 : List ℤ := [36, 42]
def WA5 : List ℤ := [48, 54]
def WA6 : List ℤ := [60]
def WA : List ℤ := WA1 ++ WA2 ++ WA3 ++ WA4 ++ WA5 ++ WA6
def WB1 : List ℤ := [0]
def WB2 : List ℤ := [6]
def WB3 : List ℤ := [11]
def WB4 : List ℤ := [12]
def WB5 : List ℤ := [14]
def WB6 : List ℤ := [17]
def WB7 : List ℤ := [18]
def WB8 : List ℤ := [20]
def WB9 : List ℤ := [22]
def WB10 : List ℤ := [23]
def WB11 : List ℤ := [24]
def WB12 : List ℤ := [25]
def WB13 : List ℤ := [26]
def WB14 : List ℤ := [28]
def WB15 : List ℤ := [29]
def WB16 : List ℤ := [30]
def WB17 : List ℤ := [31]
def WB18 : List ℤ := [32]
def WB19 : List ℤ := [34]
def WB20 : List ℤ := [35]
def WB21 : List ℤ := [36]
def WB22 : List ℤ := [37]
def WB23 : List ℤ := [38]
def WB24 : List ℤ := [40]
def WB25 : List ℤ := [41]
def WB26 : List ℤ := [42]
def WB27 : List ℤ := [44]
def WB28 : List ℤ := [47]
def WB29 : List ℤ := [48]
def WB30 : List ℤ := [50]
def WB31 : List ℤ := [53]
def WB32 : List ℤ := [54]
def WB33 : List ℤ := [60]
def WB34 : List ℤ := [66]
def WB : List ℤ := WB1 ++ WB2 ++ WB3 ++ WB4 ++ WB5 ++ WB6 ++ WB7 ++ WB8 ++ WB9 ++ WB10 ++ WB11 ++ WB12 ++ WB13 ++ WB14 ++ WB15 ++ WB16 ++ WB17 ++ WB18 ++ WB19 ++ WB20 ++ WB21 ++ WB22 ++ WB23 ++ WB24 ++ WB25 ++ WB26 ++ WB27 ++ WB28 ++ WB29 ++ WB30 ++ WB31 ++ WB32 ++ WB33 ++ WB34

variable {R : Type*} [Ring R] {u v : R}

set_option maxHeartbeats 0 in
/-- **Paper, table row 117649 (second pair, orders (18,18)).** -/
theorem cert_B_117649 (hvu : v * u = u * v + 1) (h : ((117649 : ℤ) : R) = 0) :
    eval u v QB * eval u v PB - eval u v PB * eval u v QB = 1 := by
  have c1 : WB1.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c2 : WB2.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c3 : WB3.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c4 : WB4.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c5 : WB5.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c6 : WB6.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c7 : WB7.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c8 : WB8.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c9 : WB9.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c10 : WB10.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c11 : WB11.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c12 : WB12.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c13 : WB13.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c14 : WB14.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c15 : WB15.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c16 : WB16.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c17 : WB17.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c18 : WB18.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c19 : WB19.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c20 : WB20.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c21 : WB21.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c22 : WB22.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c23 : WB23.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c24 : WB24.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c25 : WB25.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c26 : WB26.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c27 : WB27.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c28 : WB28.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c29 : WB29.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c30 : WB30.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c31 : WB31.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c32 : WB32.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c33 : WB33.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have c34 : WB34.all (okW 117649 PBg QBg one) = true := by decide +kernel
  have call : WB.all (okW 117649 PBg QBg one) = true :=
    (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app c1 c2) c3) c4) c5) c6) c7) c8) c9) c10) c11) c12) c13) c14) c15) c16) c17) c18) c19) c20) c21) c22) c23) c24) c25) c26) c27) c28) c29) c30) c31) c32) c33) c34)
  have := comm_eq_of_check_pwg hvu 117649 h PBg QBg one WB (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (okW_sound 117649 PBg QBg one WB call)
  have e1 : eval u v one = 1 := by simp [one, eval, evalT]
  rw [e1] at this
  exact this

/-- reductions mod 7 of the second pair. -/
theorem reduction_B : redList 7 PB = [(1, 0, 1)] ∧ (redList 7 QB).Perm [(0, 1, 1), (12, 7, 6)] := by
  decide +kernel

/-- orders of the reductions of the second pair: 7^3 -> (12,13), then (18,18) at 7^4, 7^5, 7^6. -/
theorem orders_B :
    (order (redList 343 PB), order (redList 343 QB)) = (12, 13) ∧
    (order (redList 2401 PB), order (redList 2401 QB)) = (18, 18) ∧
    (order (redList 16807 PB), order (redList 16807 QB)) = (18, 18) ∧
    (order (redList 117649 PB), order (redList 117649 QB)) = (18, 18) := by
  decide +kernel

/-- the fourth digit of the reductions of the two pairs differ, the first three coincide mod 343. -/
theorem prefix_343 : redList 343 PA = redList 343 PB ∧ redList 343 QA = redList 343 QB := by
  decide +kernel

end Note12

#print axioms Note12.cert_B_117649
#print axioms Note12.reduction_B
#print axioms Note12.orders_B
#print axioms Note12.prefix_343
