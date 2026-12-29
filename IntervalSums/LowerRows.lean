/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LowerCounts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Affine inequalities for a quadratic Boolean function

Each equation has three variables, one auxiliary variable and a Boolean
right side. Repeated pairs from different equations are kept separate.
The only assumption on the system for the lower bound on words is a
lower bound on the quadratic function on the Boolean cube.
-/

namespace IntervalSums.Lower
open Finset
noncomputable section

structure Eqn (m : ℕ) where
  i : Fin m
  j : Fin m
  k : Fin m
  v : Fin m
  ij : i < j
  jk : j < k
  kv : k < v
  rhs : Bool

variable {m M A : ℕ}

def Eqn.src (q : Eqn m) : Fin 6 → Fin m
  | 0 | 1 | 3 => q.i
  | 2 | 4 => q.j
  | 5 => q.k

def Eqn.dst (q : Eqn m) : Fin 6 → Fin m
  | 0 => q.j
  | 1 | 2 => q.k
  | 3 | 4 | 5 => q.v

theorem Eqn.lt (q : Eqn m) (p : Fin 6) : q.src p < q.dst p := by
  have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact q.ij
  · exact q.ij.trans q.jk
  · exact q.jk
  · exact q.ij.trans (q.jk.trans q.kv)
  · exact q.jk.trans q.kv
  · exact q.kv

def weight (p : Fin 6) : ℝ := if p.val < 3 then 2 else -4

theorem weight_le (p : Fin 6) : |weight p| ≤ 4 := by
  unfold weight
  split <;> norm_num

def Eqn.c (q : Eqn m) : ℝ := if q.rhs then 1 else 0

def Eqn.square (q : Eqn m) (z : Fin m → ℝ) :=
  (z q.i + z q.j + z q.k - 2 * z q.v - q.c)^2

def Eqn.linearPart (q : Eqn m) (z : Fin m → ℝ) :=
  q.c + (1 - 2*q.c) * (z q.i + z q.j + z q.k) + (4 + 4*q.c) * z q.v

private theorem sum_six (f : Fin 6 → ℝ) :
    ∑ p, f p = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show (univ : Finset (Fin 6)) = {0,1,2,3,4,5} by decide]
  simp
  ring

def Cube (z : Fin m → ℝ) : Prop := ∀ i, z i = 0 ∨ z i = 1

theorem Eqn.expand (q : Eqn m) {z : Fin m → ℝ} (hz : Cube z) :
    q.linearPart z + ∑ p, weight p * (z (q.src p) * z (q.dst p)) = q.square z := by
  have he (i) : z i ^ 2 = z i := by rcases hz i with h|h <;> simp [h]
  have hc : q.c ^ 2 = q.c := by unfold Eqn.c; split <;> simp
  rw [sum_six]
  norm_num [weight, Eqn.src, Eqn.dst, Eqn.linearPart, Eqn.square]
  linarith only [he q.i, he q.j, he q.k, he q.v, hc]

abbrev Count (m M A : ℕ) := Fin m ⊕ Fin M × Fin 6 × Threshold A × Threshold A
abbrev Support (m M : ℕ) := Fin m ⊕ Fin M × Fin 6
abbrev System (m M : ℕ) := Fin M → Eqn m
abbrev Test (m A : ℕ) := Fin m → Threshold A

theorem card_count (m M A : ℕ) : Fintype.card (Count m M A) = m + 6*M*(A-1)^2 := by
  simp [Count, Threshold]
  ring

theorem card_support (m M : ℕ) : Fintype.card (Support m M) = m + 6*M := by
  simp [Support, Nat.mul_comm]

def answers (E : System m M) (x : ArrayWord m A) : Count m M A → ℝ
  | .inl i => clip (total x i)
  | .inr (e,p,s,t) => cross x ((E e).src p) ((E e).dst p) s t

def address (E : System m M) (r : Test m A) (e : Fin M) (p : Fin 6) : Count m M A :=
  .inr (e,p,r ((E e).src p),r ((E e).dst p))

def pick (E : System m M) (r : Test m A) : Support m M → Count m M A
  | .inl i => .inl i
  | .inr (e,p) => address E r e p

theorem pick_injective (E : System m M) (r : Test m A) : Function.Injective (pick E r) := by
  rintro (i|⟨e,p⟩) (j|⟨f,q⟩) <;> simp [pick, address]
  tauto

def bits (r : Test m A) (w : Fin m → Fin A) (i : Fin m) := bit (r i) (w i)

theorem bits_cube (r : Test m A) (w : Fin m → Fin A) : Cube (bits r w) :=
  fun _ => bit_cases _ _

def quadratic (E : System m M) (z : Fin m → ℝ) := (∑ e, (E e).square z) - (M:ℝ)/8

def productTerm (E : System m M) (r : Test m A) (x : ArrayWord m A)
    (C : Count m M A → ℝ) (e : Fin M) (p : Fin 6) : ℝ :=
  gap ((E e).src p) ((E e).dst p) * C (address E r e p) -
    gap ((E e).src p) ((E e).dst p) + pref x ((E e).src p) (r ((E e).src p))

def expanded (E : System m M) (r : Test m A) (x : ArrayWord m A)
    (C : Count m M A → ℝ) (e : Fin M) :=
  (E e).linearPart (fun i => pref x i (r i)) + ∑ p, weight p * productTerm E r x C e p

def row (E : System m M) (r : Test m A) (x : ArrayWord m A) (C : Count m M A → ℝ) :=
  (∑ e, expanded E r x C e) - (M:ℝ)/8 +
    72 * M * ∑ i, (1 + total x i - 2 * C (.inl i))

theorem canonical_row (E : System m M) (r : Test m A) (w : Fin m → Fin A) :
    row E r (canonical w) (answers E (canonical w)) = quadratic E (bits r w) := by
  have prod (e : Fin M) (p : Fin 6) :
      productTerm E r (canonical w) (answers E (canonical w)) e p =
        bits r w ((E e).src p) * bits r w ((E e).dst p) :=
    threshold_product w ((E e).lt p) _ _
  have terms (e : Fin M) :
      expanded E r (canonical w) (answers E (canonical w)) e = (E e).square (bits r w) := by
    simp only [expanded, prod, canonical_pref]
    exact (E e).expand (bits_cube r w)
  unfold row
  simp only [terms, answers]
  change quadratic E (bits r w) + 72 * M * repairCost (canonical w) = _
  rw [canonical_cost, mul_zero, add_zero]

theorem expanded_dist (E : System m M) (r : Test m A) (x y : ArrayWord m A) (e : Fin M) :
    |expanded E r x (answers E x) e - expanded E r y (answers E y) e| ≤ 72 * flips x y := by
  have pos := flips_nonneg x y
  have lin :
      |(E e).linearPart (fun i => pref x i (r i)) -
       (E e).linearPart (fun i => pref y i (r i))| ≤ 11 * flips x y := by
    have h (i) := abs_le.mp (pref_dist x y i (r i))
    unfold Eqn.linearPart Eqn.c
    split <;> rw [abs_le] <;> constructor <;>
      linarith only [pos, h (E e).i, h (E e).j, h (E e).k, h (E e).v]
  have term (p : Fin 6) :
      |weight p * productTerm E r x (answers E x) e p -
       weight p * productTerm E r y (answers E y) e p| ≤ 8 * flips x y := by
    rw [← mul_sub, abs_mul, show 8 * flips x y = 4 * (2 * flips x y) by ring]
    exact mul_le_mul (weight_le _) (surrogate_dist x y ((E e).lt p) _ _) (abs_nonneg _) (by norm_num)
  unfold expanded
  rw [add_sub_add_comm, ← sum_sub_distrib]
  apply (abs_add_le ..).trans
  apply (add_le_add lin ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun p _ => term p)))).trans
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith

theorem repair_bound (E : System m M) (r : Test m A) {x : ArrayWord m A}
    (hA : 0 < A) (hx : Binary x) :
    ∃ w, quadratic E (bits r w) ≤ row E r x (answers E x) := by
  obtain ⟨w, hw⟩ := repair hA hx
  refine ⟨w, ?_⟩
  have hd := sum_le_sum (s := univ) (fun e _ =>
    (abs_le.mp (expanded_dist E r x (canonical w) e)).1)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hw, sum_sub_distrib] at hd
  rw [← canonical_row]
  change ((∑ e, expanded E r (canonical w) (answers E (canonical w)) e) - (M:ℝ)/8 +
    72 * M * repairCost (canonical w)) ≤
    ((∑ e, expanded E r x (answers E x) e) - (M:ℝ)/8 + 72 * M * repairCost x)
  rw [canonical_cost]
  linarith

def Sound (E : System m M) : Prop := ∀ z, Cube z → (M:ℝ)/8 ≤ quadratic E z

theorem row_lower {E : System m M} (hE : Sound E) (r : Test m A) {x : ArrayWord m A}
    (hA : 0 < A) (hx : Binary x) : (M:ℝ)/8 ≤ row E r x (answers E x) := by
  obtain ⟨w, hw⟩ := repair_bound E r hA hx
  exact (hE _ (bits_cube r w)).trans hw

/-- Different rows select different addresses, but a fixed address has
the same coefficient in every row using it. -/
def coeff (E : System m M) : Count m M A → ℝ
  | .inl _ => -144 * M
  | .inr (e,p,_,_) => weight p * gap ((E e).src p) ((E e).dst p)

theorem coeff_le (E : System m M) (hm : m ≤ 36*M) (j : Count m M A) :
    |coeff E j| ≤ 144 * M := by
  rcases j with i|⟨e,p,s,t⟩
  · simp [coeff, abs_mul]
  rw [coeff, abs_mul, abs_of_pos (zero_lt_one.trans_le (gap_one ((E e).lt p)))]
  have he : (m:ℝ) ≤ 36 * M := by exact_mod_cast hm
  exact (mul_le_mul (weight_le p) (gap_le ..)
    (zero_le_one.trans (gap_one ((E e).lt p))) (by norm_num)).trans (by linarith)

theorem row_sub (E : System m M) (r : Test m A) (x : ArrayWord m A) (C C' : Count m M A → ℝ) :
    row E r x C - row E r x C' =
      ∑ u, coeff E (pick E r u) * (C (pick E r u) - C' (pick E r u)) := by
  unfold row
  rw [add_sub_add_comm, sub_sub_sub_cancel_right, ← mul_sub, Fintype.sum_sum_type, add_comm]
  congr 1
  · rw [← sum_sub_distrib, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [coeff, pick]
    ring
  rw [← sum_sub_distrib, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [expanded, expanded, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [productTerm, pick, address, coeff]
  ring

theorem row_dist (E : System m M) (hm : m ≤ 36*M) (r : Test m A) (x : ArrayWord m A)
    (C C' : Count m M A → ℝ) :
    |row E r x C - row E r x C'| ≤ 144 * M * ∑ u, |C (pick E r u) - C' (pick E r u)| := by
  rw [row_sub, Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun u _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (coeff_le E hm _) (abs_nonneg _)

end
end IntervalSums.Lower
