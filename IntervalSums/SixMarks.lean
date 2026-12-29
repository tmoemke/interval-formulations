/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Flow
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering three labels from six mark requests

For a fixed transcript the event that the three labels reach thresholds
a, b, c has table mass C a b c. At each lattice point only the two
adjacent tests on each axis are needed together. Their law can vary
from one lattice point to the next. No joint law on all marks is used.

There are Q labels 0, ..., Q-1. Thus Q = q+2 for q+1 ordered tests.
The first and last tail events are the whole space and the empty set.
-/
namespace IntervalSums.Six
open Flow Finset
noncomputable section

abbrev Tails := ℕ → ℕ → ℕ → ℝ
abbrev Answers := Fin 3 → Bool → Bool

def flag (b : Bool) : ℝ := if b then 1 else 0
def corner (a b c : Bool) (x : Answers) := flag (x 0 a) * flag (x 1 b) * flag (x 2 c)

def Ordered (x : Answers) := ∀ i, x i true = true → x i false = true

def difference (C : Tails) (i j k : ℕ) :=
  ((C i j k - C i j (k+1)) - (C i (j+1) k - C i (j+1) (k+1))) -
  ((C (i+1) j k - C (i+1) j (k+1)) - (C (i+1) (j+1) k - C (i+1) (j+1) (k+1)))

def inc (i : ℕ) (b : Bool) := if b then i+1 else i

/-- All tests can be conditioned on a transcript. Masses need not be
normalized. Agreement of the eight subrequests is the only consistency
requirement within the table of a triple of labels. -/
structure Consistent (Q : ℕ) (C : Tails) : Prop where
  last₁ : ∀ j k, C Q j k = 0
  last₂ : ∀ i k, C i Q k = 0
  last₃ : ∀ i j, C i j Q = 0
  table : ∀ i < Q, ∀ j < Q, ∀ k < Q,
    ∃ L : Law Answers, L.Supports Ordered ∧
      ∀ a b c, C (inc i a) (inc j b) (inc k c) = L.avg (corner a b c)

variable {C : Tails} {Q : ℕ}
def select (x : Answers) :=
  (flag (x 0 false) - flag (x 0 true)) * (flag (x 1 false) - flag (x 1 true)) *
  (flag (x 2 false) - flag (x 2 true))

theorem select_nonneg (x : Answers) (h : Ordered x) : 0 ≤ select x := by
  have ha (i : Fin 3) : 0 ≤ flag (x i false) - flag (x i true) := by
    by_cases hb : x i true = true
    · simp [flag,h i hb,hb]
    · simp [flag,hb]
      split <;> simp
  exact mul_nonneg (mul_nonneg (ha _) (ha _)) (ha _)

theorem local_difference (i j k : ℕ) (L : Law Answers)
    (h : ∀ a b c, C (inc i a) (inc j b) (inc k c) = L.avg (corner a b c)) :
    difference C i j k = L.avg select := by
  have e := h
  change ((C (inc i false) (inc j false) (inc k false) -
    C (inc i false) (inc j false) (inc k true)) -
    (C (inc i false) (inc j true) (inc k false) - C (inc i false) (inc j true) (inc k true))) -
    ((C (inc i true) (inc j false) (inc k false) - C (inc i true) (inc j false) (inc k true)) -
    (C (inc i true) (inc j true) (inc k false) - C (inc i true) (inc j true) (inc k true))) = _
  simp only [e, ← Law.avg_sub]
  apply L.avg_congr
  intros
  unfold select corner
  ring

theorem Consistent.nonneg (h : Consistent Q C) (i j k : Fin Q) :
    0 ≤ difference C i j k := by
  obtain ⟨L,ho,he⟩ := h.table i i.isLt j j.isLt k k.isLt
  rw [local_difference _ _ _ L he]
  exact L.avg_nonneg fun x hx => select_nonneg _ (ho x hx)

/-- Discrete integration of a first difference above a threshold. -/
theorem sum_tail (f : ℕ → ℝ) (a : ℕ) (ha : a ≤ Q) :
    (∑ i : Fin Q, if a ≤ i.val then f i - f (i.val+1) else 0) = f a - f Q := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if a ≤ i then f i - f (i+1) else 0)]
  induction Q,ha using Nat.le_induction with
  | base =>
    rw [sum_eq_zero (fun i hi => if_neg (not_le.mpr (mem_range.mp hi))),sub_self]
  | succ n h ih =>
    rw [sum_range_succ, ih, if_pos h]
    ring

abbrev Labels (Q : ℕ) := Fin Q × Fin Q × Fin Q

def law (h : Consistent Q C) : Law (Labels Q) where
  Ω := Labels Q
  finite := inferInstance
  weight x := difference C x.1 x.2.1 x.2.2
  nonneg x := h.nonneg x.1 x.2.1 x.2.2
  draw := id

def tail (a b c : ℕ) (x : Labels Q) : ℝ :=
  if a ≤ x.1.val then if b ≤ x.2.1.val then if c ≤ x.2.2.val then 1 else 0 else 0 else 0

theorem recover (h : Consistent Q C) {a b c : ℕ} (ha : a ≤ Q) (hb : b ≤ Q) (hc : c ≤ Q) :
    (law h).avg (tail a b c) = C a b c := by
  let dx (i j k : ℕ) := C i j k - C (i+1) j k
  let dy (i j k : ℕ) := dx i j k - dx i (j+1) k
  have he (i j k) : difference C i j k = dy i j k - dy i j (k+1) := by
    unfold difference dy dx
    ring
  have hk (i j) : dy i j Q = 0 := by simp [dy,dx,h.last₃]
  have hj (i k) : dx i Q k = 0 := by simp [dx,h.last₂]
  simp only [Law.avg,law,tail,id_eq,Fintype.sum_prod_type,he,mul_ite,mul_one,mul_zero,
    ← ite_sum_zero]
  simp_rw [sum_tail _ c hc,hk,sub_zero]
  unfold dy
  have hmid (i : ℕ) := sum_tail (fun j => dx i j c) b hb
  simp_rw [hmid,hj,sub_zero]
  unfold dx
  rw [sum_tail (fun i => C i b c) a ha,h.last₁,sub_zero]

theorem total (h : Consistent Q C) : (law h).avg (fun _ => 1) = C 0 0 0 := by
  simpa [show @tail Q 0 0 0 = fun _ => 1 by funext x; simp [tail]] using recover h (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

def bitAt (i u : ℕ) : ℝ := if i ≤ u then 1 else 0

def read (i j k : ℕ) (x : Labels Q) : Answers :=
  fun a b => if a = 0 then decide (inc i b ≤ x.1.val) else
    if a = 1 then decide (inc j b ≤ x.2.1.val) else decide (inc k b ≤ x.2.2.val)

theorem read_ordered (i j k : ℕ) (x : Labels Q) : Ordered (read i j k x) := by
  intro a
  unfold read
  split_ifs <;> simp [inc] <;> omega

theorem read_corner (i j k : ℕ) (x : Labels Q) (a b c : Bool) :
    corner a b c (read i j k x) = tail (inc i a) (inc j b) (inc k c) x := by
  simp [corner,read,flag,tail,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  split_ifs <;> norm_num

def fromLaw (L : Law (Labels Q)) : Tails := fun i j k => L.avg (tail i j k)

theorem truthful (L : Law (Labels Q)) : Consistent Q (fromLaw L) where
  last₁ j k := by
    simp [fromLaw,Law.avg,tail,show ∀ x : Fin Q, ¬ Q ≤ x.val from fun x => not_le.mpr x.isLt]
  last₂ i k := by
    simp [fromLaw,Law.avg,tail,show ∀ x : Fin Q, ¬ Q ≤ x.val from fun x => not_le.mpr x.isLt]
  last₃ i j := by
    simp [fromLaw,Law.avg,tail,show ∀ x : Fin Q, ¬ Q ≤ x.val from fun x => not_le.mpr x.isLt]
  table i _ j _ k _ := by
    refine ⟨L.map (read i j k),fun u _ => read_ordered i j k _,?_⟩
    intro a b c
    simp only [fromLaw,Law.map_avg,read_corner]

theorem bit_diff (i u : ℕ) : bitAt i u - bitAt (i+1) u = if i = u then 1 else 0 := by
  unfold bitAt
  split_ifs <;> first | norm_num; done | omega

theorem read_select (x y : Labels Q) :
    select (read x.1 x.2.1 x.2.2 y) = if x = y then 1 else 0 := by
  simp only [select,flag,read,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
    show (1:Fin 3) ≠ 0 by decide,↓reduceIte,decide_eq_true_eq,inc,Bool.false_eq_true]
  have h (i u : ℕ) : (if i ≤ u then (1:ℝ) else 0) = bitAt i u := rfl
  simp only [h]
  simp only [bit_diff, Fin.val_inj, Prod.ext_iff]
  split_ifs <;> simp_all

theorem inverse (L : Law (Labels Q)) (f : Labels Q → ℝ) :
    (law (truthful L)).avg f = L.avg f := by
  have he (x : Labels Q) :
      difference (fromLaw L) x.1 x.2.1 x.2.2 = L.avg (fun y => if x = y then 1 else 0) := by
    rw [local_difference _ _ _ (L.map (read x.1 x.2.1 x.2.2))]
    · simp only [Law.map_avg,read_select]
    · intros
      simp only [Law.map_avg,fromLaw,read_corner]
  change ∑ x : Labels Q, difference (fromLaw L) x.1 x.2.1 x.2.2 * f x = _
  simp_rw [he]
  simp only [Law.avg,sum_mul,mul_assoc]
  rw [sum_comm]
  simp [ite_mul, mul_ite]

end
end IntervalSums.Six
