/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting ordered lists of cell indices

Write each index as a quotient and a low part modulo `2^b`. Adding the
position of an index to its quotient gives a strictly increasing sequence.
A bit vector records the image of this sequence, even if some original cell
indices coincide. The second component stores the low parts in order.
-/
namespace IntervalSums.ListCode

/-- Weakly increasing lists of length `s` over `C` cells. -/
abbrev Lists (s C : ℕ) := {v : Fin s → Fin C // Monotone v}

/-- The quotient bound `a` need not equal the actual length `s`. -/
abbrev Code (s a b : ℕ) := (Fin (s+a) → Bool) × (Fin s → Fin (2^b))

variable {s C a b : ℕ}

def tag (b : ℕ) (v : Lists s C) (i : Fin s) : ℕ :=
  (v.val i).val / 2^b + i.val

theorem tag_strict (b : ℕ) (v : Lists s C) : StrictMono (tag b v) := by
  intro i j hij
  have h : (v.val i).val ≤ (v.val j).val := v.property hij.le
  exact Nat.add_lt_add_of_le_of_lt (Nat.div_le_div_right h) hij

theorem tag_bound (h : C ≤ a * 2^b) (v : Lists s C) (i : Fin s) :
    tag b v i < s+a := by
  have hq := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr
    (lt_of_lt_of_le (v.val i).isLt h)
  unfold tag
  omega

def encode (a b : ℕ) (v : Lists s C) : Code s a b :=
  (fun j => decide (∃ i, tag b v i = j.val),
   fun i => ⟨(v.val i).val % 2^b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)

private theorem image_inclusion (h : C ≤ a * 2^b) {v u : Lists s C}
    (e : encode a b v = encode a b u) (i : Fin s) :
    ∃ j, tag b u j = tag b v i := by
  let k : Fin (s+a) := ⟨_, tag_bound h v i⟩
  have he := congrFun (congrArg Prod.fst e) k
  change decide (∃ i, tag b v i = k.val) = decide (∃ j, tag b u j = k.val) at he
  exact of_decide_eq_true (he.symm.trans (decide_eq_true (show ∃ j, tag b v j = k.val from ⟨i,rfl⟩)))

/-- Since both tag sequences increase strictly, their common image determines
each term. Equal low parts then recover every index by Euclidean division. -/
theorem encode_injective (h : C ≤ a * 2^b) :
    Function.Injective (encode (s := s) (C := C) a b) := by
  intro v u e
  have tags (n : ℕ) (i : Fin s) (hi : i.val = n) : tag b v i = tag b u i := by
    induction n using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      apply le_antisymm
      · obtain ⟨j, hj⟩ := image_inclusion h e.symm i
        rcases lt_or_ge j i with ht | ht
        · have hs := ih j (by rw [← hi]; exact ht) j rfl
          exact (ne_of_lt (tag_strict b u ht) (hs.symm.trans hj)).elim
        · exact (tag_strict b v).monotone ht |>.trans_eq hj
      · obtain ⟨j, hj⟩ := image_inclusion h e i
        rcases lt_or_ge j i with ht | ht
        · have hs := ih j (by rw [← hi]; exact ht) j rfl
          exact (ne_of_lt (tag_strict b v ht) (hs.trans hj)).elim
        · exact (tag_strict b u).monotone ht |>.trans_eq hj
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hq : (v.val i).val / 2^b = (u.val i).val / 2^b := Nat.add_right_cancel (tags i i rfl)
  have hr : (v.val i).val % 2^b = (u.val i).val % 2^b :=
    congrArg Fin.val (congrFun (congrArg Prod.snd e) i)
  calc
    _ = _ := (Nat.mod_add_div _ (2^b)).symm
    _ = _ := by rw [hq, hr, Nat.mod_add_div]

open Classical

theorem card_le (s : ℕ) (h : C ≤ a * 2^b) :
    Fintype.card (Lists s C) ≤ 2 ^ (s + a + b*s) := by
  apply (Fintype.card_le_of_injective (encode a b) (encode_injective h)).trans
  simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  exact le_of_eq (by rw [pow_add 2 (s+a) (b*s), pow_mul])

/-- For a ratio bound expressed using the actual list length, two extra
bits per entry suffice beyond the low parts. -/
theorem card_le_length (h : C ≤ s * 2^b) :
    Fintype.card (Lists s C) ≤ 2 ^ (s * (b+2)) := by
  apply (card_le s h).trans
  exact le_of_eq (by congr 1; ring)

/-- Upper bound on the number of unverified thresholds, apart from the
possible extra mark. Truncation below one gives a bound of one. -/
def capacity (m k i : ℕ) := 2 ^ (m - k/2 - i)

def cells (m k : ℕ) := 2 * (2^m * (k+1)^2)

theorem cells_bound (m k i : ℕ) :
    cells m k ≤ capacity m k i * 2^(1+3*k+i) := by
  have hh : k+1 ≤ 2^k := Nat.lt_two_pow_self
  unfold cells capacity
  calc
    _ ≤ 2 * (2^m * (2^k)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hh _))
    _ = 2^(1 + (m + k*2)) := by rw [pow_add 2 1, pow_one, pow_add, pow_mul]
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem capacity_bound (m k i : ℕ) :
    2 ^ (m - k/2) / 2^i ≤ capacity m k i := by
  unfold capacity
  apply Nat.div_le_iff_le_mul (Nat.two_pow_pos i) |>.mpr
  rw [← pow_add]
  have h := Nat.pow_le_pow_right (n := 2) (by decide)
    (show m - k/2 ≤ m - k/2 - i + i by omega)
  have := Nat.two_pow_pos i
  omega

/-- At distance `k` and depth `i` the state budget is proportional to the
capacity, even for a shorter list. The premise is exactly the unresolved
list bound for `q₀ = 2^m` and `qₖ = 2^(m-⌊k/2⌋)`. -/
theorem card_bound (m k i : ℕ) (hs : s ≤ 2 ^ (m - k/2) / 2^i + 1) :
    Fintype.card (Lists s (cells m k)) ≤ 2 ^ (capacity m k i * (5 + 6*k + 2*i)) := by
  have hs' : s ≤ 2 * capacity m k i := by
    have hc : 0 < capacity m k i := Nat.two_pow_pos _
    have := capacity_bound m k i
    omega
  apply (card_le s (cells_bound m k i)).trans
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 2 * capacity m k i + capacity m k i + (1+3*k+i) * (2 * capacity m k i) :=
      Nat.add_le_add (Nat.add_le_add_right hs' _) (Nat.mul_le_mul_left _ hs')
    _ = _ := by ring

theorem capacity_eq {m k i : ℕ} (hi : i ≤ m - k/2) :
    capacity m k i = 2 ^ (m - k/2) / 2^i := by
  symm
  apply Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos i)
  unfold capacity
  rw [← pow_add, Nat.sub_add_cancel hi]

open Finset

/-- Summing over depths of descendants inside a block. -/
theorem depth_sum (h a : ℕ) :
    (∑ i ∈ range (h+1), 2^(h-i) * (a + 2*i)) ≤ 2^h * (2*a+4) := by
  induction h generalizing a with
  | zero => simp; omega
  | succ h ih =>
    rw [sum_range_succ']
    have step (i : ℕ) : a + 2 * (i+1) = a+2 + 2*i := by omega
    simp only [Nat.succ_sub_succ_eq_sub, step, Nat.sub_zero, Nat.mul_zero, Nat.add_zero]
    apply (Nat.add_le_add_right (ih (a+2)) _).trans
    exact le_of_eq (by rw [pow_succ]; ring)

/-- At distance `k` a node can lie above a block in `k` ways. Each
possibility costs one full list. The remaining lists are charged by depth. -/
def budget (m k : ℕ) : ℕ :=
  k * (capacity m k 0 * (5 + 6*k)) +
    ∑ i ∈ range (m - k/2 + 1), capacity m k i * (5 + 6*k + 2*i)

private def P (k : ℕ) := 6*k^2 + 17*k + 14

private def F (k : ℕ) := 24*k^2 + 188*k + 574

private theorem budget_le (m k : ℕ) : budget m k ≤ 2^(m-k/2) * P k := by
  unfold budget capacity
  apply (Nat.add_le_add_left (depth_sum (m-k/2) (5+6*k)) _).trans
  exact le_of_eq (by rw [Nat.sub_zero]; unfold P; ring)

private theorem paired_sum (m k : ℕ) :
    (∑ j ∈ range (2*(m+1)), 2^(m - j/2) * P (k+j)) ≤ 2^m * F k := by
  induction m generalizing k with
  | zero =>
    rw [show 2*(0+1) = 1+1 from rfl, sum_range_succ, sum_range_one]
    simp only [Nat.zero_sub, pow_zero, Nat.one_mul, Nat.add_zero]
    have h : P k + P (k+1) + (12*k^2 + 142*k + 523) = F k := by unfold P F; ring
    exact Nat.le.intro h
  | succ m ih =>
    rw [show 2*(m.succ+1) = 2*(m+1)+1+1 by omega, sum_range_succ', sum_range_succ']
    have e (j : ℕ) : m.succ - (j+1+1)/2 = m - j/2 := by omega
    have f (j : ℕ) : k + (j+1+1) = k+2+j := by omega
    have shift : (∑ j ∈ range (2*(m+1)), 2 ^ (m.succ - (j+1+1)/2) * P (k+(j+1+1))) =
        (∑ j ∈ range (2*(m+1)), 2^(m - j/2) * P (k+2+j)) := by
      exact sum_congr rfl fun j _ => by rw [e j, f j]
    rw [shift]
    change (_ + 2^m.succ * P (k+1)) + 2^m.succ * P k ≤ _
    apply (Nat.add_le_add_right (Nat.add_le_add_right (ih (k+2)) _) _).trans
    exact le_of_eq (by unfold P F; simp only [pow_succ 2 m]; ring)

/-- For one family of lists, all distances, depths and positions on the
path down to the block together cost at most `574 q₀` bits. This counts
the ordered cell lists only. The grids and other state data are separate. -/
theorem total_budget (m : ℕ) :
    (∑ k ∈ range (2*(m+1)), budget m k) ≤ 574 * 2^m := by
  have h := paired_sum m 0
  simp only [Nat.zero_add] at h
  rw [Nat.mul_comm 574]
  exact (sum_le_sum fun k _ => budget_le m k).trans h

/-- Product of the numbers of choices for all lists in this family. Before
reaching a block there can be `k` copies of its full list. Inside the block
the length `s k i` is prescribed by the unresolved index range. -/
theorem product_bound (m : ℕ) (s : ℕ → ℕ → ℕ)
    (hs : ∀ k < 2*(m+1), ∀ i ≤ m - k/2, s k i ≤ 2 ^ (m - k/2) / 2^i + 1) :
    (∏ k ∈ range (2*(m+1)),
      Fintype.card (Lists (2^(m - k/2)+1) (cells m k)) ^ k *
        ∏ i ∈ range (m - k/2 + 1), Fintype.card (Lists (s k i) (cells m k))) ≤
        2 ^ (574 * 2^m) := by
  calc
    _ ≤ ∏ k ∈ range (2*(m+1)), 2 ^ budget m k := by
      apply prod_le_prod'
      intro k hk
      unfold budget
      rw [pow_add 2, Nat.mul_comm k (capacity m k 0 * (5 + 6*k)), pow_mul,
        ← prod_pow_eq_pow_sum]
      apply Nat.mul_le_mul
      · apply Nat.pow_le_pow_left
        simpa only [Nat.mul_zero, Nat.add_zero] using
          (card_bound (s := 2^(m - k/2)+1) m k 0 (by simp))
      · apply prod_le_prod'
        intro i hi
        exact card_bound m k i (hs k (mem_range.mp hk) i (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ ≤ _ := by
      rw [prod_pow_eq_pow_sum]
      exact Nat.pow_le_pow_right (by decide) (total_budget m)

end IntervalSums.ListCode
