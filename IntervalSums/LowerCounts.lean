/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Model
public import Mathlib.Data.Fintype.Pi

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading products through interval counts

The lower-bound instance stores a word as an array of consecutive blocks.
Position `(i,a)` has index `i*A+a`. A threshold `t` denotes the nonempty
proper prefix of length `t+1`. Every interval and both of its endpoints
are specified independently of the word. Real arrays also describe
fractional letter marginals.
-/

namespace IntervalSums.Lower
open Finset
noncomputable section

abbrev ArrayWord (m A : ℕ) := Fin m → Fin A → ℝ
abbrev Threshold (A : ℕ) := Fin (A-1)

variable {m A : ℕ}

def Binary (x : ArrayWord m A) : Prop := ∀ i a, x i a = 0 ∨ x i a = 1

def canonical (w : Fin m → Fin A) : ArrayWord m A :=
  fun i a => if a = w i then 1 else 0

def before (x : ArrayWord m A) (b : ℕ) : ℝ :=
  ∑ i, ∑ a, if i.val * A + a.val < b then x i a else 0

def total (x : ArrayWord m A) (i : Fin m) : ℝ := ∑ a, x i a

def pref (x : ArrayWord m A) (i : Fin m) (t : Threshold A) : ℝ :=
  ∑ a, if a.val ≤ t.val then x i a else 0

def cut (i : Fin m) (t : Threshold A) := i.val * A + t.val + 1

def bit (t : Threshold A) (a : Fin A) : ℝ := if a.val ≤ t.val then 1 else 0

theorem bit_cases (t : Threshold A) (a : Fin A) : bit t a = 0 ∨ bit t a = 1 := by
  unfold bit
  split <;> simp

theorem canonical_binary (w : Fin m → Fin A) : Binary (canonical w) := by
  intro i a
  unfold canonical
  split <;> simp

@[simp] theorem canonical_total (w : Fin m → Fin A) (i : Fin m) :
    total (canonical w) i = 1 := by simp [total, canonical]

@[simp] theorem canonical_pref (w : Fin m → Fin A) (i : Fin m) (t : Threshold A) :
    pref (canonical w) i t = bit t (w i) := by
  unfold pref bit
  rw [sum_eq_single (w i)]
  · simp [canonical]
  · intro j _ hj
    simp [canonical, hj]
  · simp

theorem cut_bounds (i : Fin m) (t : Threshold A) :
    i.val * A < cut i t ∧ cut i t < (i.val+1)*A := by
  unfold cut
  rw [Nat.succ_mul]
  have ht := t.isLt
  unfold Threshold at *
  omega

theorem cut_lt {i j : Fin m} (h : i < j) (s t : Threshold A) :
    cut i s < cut j t :=
  ((cut_bounds i s).2.trans_le (Nat.mul_le_mul_right A (show i.val+1 ≤ j.val from h))).trans
    (cut_bounds j t).1

theorem cut_le (i : Fin m) (s : Threshold A) : cut i s ≤ m*A :=
  (cut_bounds i s).2.le.trans (Nat.mul_le_mul_right A i.isLt)

def prior (x : ArrayWord m A) (j : ℕ) : ℝ :=
  ∑ i, if i.val < j then total x i else 0

theorem before_boundary (x : ArrayWord m A) (j : ℕ) :
    before x (j*A) = prior x j := by
  apply sum_congr rfl
  intro i _
  by_cases h : i.val < j
  · rw [if_pos h]
    apply sum_congr rfl
    intro a _
    have ha := Nat.mul_le_mul_right A (show i.val + 1 ≤ j from h)
    rw [Nat.succ_mul] at ha
    exact if_pos (by omega)
  · rw [if_neg h]
    apply sum_eq_zero
    intro a _
    have ha := Nat.mul_le_mul_right A (not_lt.mp h)
    exact if_neg (by omega)

theorem block_count (x : ArrayWord m A) (i : Fin m) :
    answer 1 (before x (i.val*A)) (before x ((i.val+1)*A)) = clip (total x i) := by
  rw [answer, div_one, before_boundary, before_boundary, prior, prior, ← sum_sub_distrib,
    sum_eq_single i]
  · simp
  · intro b _ h
    have ne : b.val ≠ i.val := fun e => h (Fin.ext e)
    have he : b.val < i.val+1 ↔ b.val < i.val := by omega
    simp [he]
  · simp

theorem before_cut (x : ArrayWord m A) (i : Fin m) (t : Threshold A) :
    before x (cut i t) = prior x i.val + pref x i t := by
  have split : before x (cut i t) - prior x i.val = pref x i t := by
    rw [before, prior, ← sum_sub_distrib, sum_eq_single i]
    · simp [cut, pref, Nat.lt_succ_iff]
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with hl | hr
      · rw [if_pos (show b.val < i.val from hl)]
        apply sub_eq_zero.mpr
        apply sum_congr rfl
        intro a _
        have ha := Nat.mul_le_mul_right A (show b.val+1 ≤ i.val from hl)
        rw [Nat.succ_mul] at ha
        have := (cut_bounds i t).1
        exact if_pos (by omega)
      · rw [if_neg (not_lt.mpr (show i.val ≤ b.val from hr.le)), sub_zero]
        apply sum_eq_zero
        intro a _
        have ha := Nat.mul_le_mul_right A (show i.val+1 ≤ b.val from hr)
        have := (cut_bounds i t).2
        exact if_neg (by omega)
    · simp
  linarith

@[simp] theorem canonical_prior (w : Fin m → Fin A) (i : Fin m) :
    prior (canonical w) i.val = i.val := by
  simp only [prior, canonical_total]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < i.val then (1:ℝ) else 0),
    sum_boole, show (range m).filter (fun j => j < i.val) = range i.val by
      ext j; simp only [mem_filter, mem_range]; omega, card_range]

def gap (i j : Fin m) := (j.val:ℝ) - i.val

theorem gap_one {i j : Fin m} (h : i < j) : 1 ≤ gap i j := by
  have he : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  unfold gap
  linarith

theorem gap_le (i j : Fin m) : gap i j ≤ m := by
  have he : (j.val:ℝ) < m := by exact_mod_cast j.isLt
  unfold gap
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

/-- Count on the actual flat interval between the two threshold cuts. -/
def cross (x : ArrayWord m A) (i j : Fin m) (s t : Threshold A) :=
  answer (gap i j) (before x (cut i s)) (before x (cut j t))

theorem canonical_count (w : Fin m → Fin A) (i j : Fin m) (s t : Threshold A) :
    before (canonical w) (cut j t) - before (canonical w) (cut i s) =
      gap i j - bit s (w i) + bit t (w j) := by
  simp only [before_cut, canonical_prior, canonical_pref, gap]
  ring

theorem threshold_product (w : Fin m → Fin A) {i j : Fin m} (h : i < j) (s t : Threshold A) :
    gap i j * cross (canonical w) i j s t - gap i j + pref (canonical w) i s =
      bit s (w i) * bit t (w j) := by
  rw [cross, answer, canonical_count, canonical_pref]
  have hd := gap_one h
  have hp := zero_lt_one.trans_le hd
  rcases bit_cases s (w i) with ha | ha <;> rcases bit_cases t (w j) with hb | hb <;>
    rw [ha, hb]
  · rw [clip_eq_one ((le_div_iff₀ hp).mpr (by linarith))]
    ring
  · rw [clip_eq_one ((le_div_iff₀ hp).mpr (by linarith))]
    ring
  · rw [clip, max_eq_right ((le_div_iff₀ hp).mpr (by linarith)),
      min_eq_right ((div_le_iff₀ hp).mpr (by linarith)), mul_div_cancel₀ _ hp.ne']
    ring
  · rw [clip_eq_one ((le_div_iff₀ hp).mpr (by linarith))]
    ring

/-- For binary words the sum is exactly the required number of flips. -/
def repairCost (x : ArrayWord m A) :=
  ∑ i, (1 + total x i - 2 * clip (total x i))

def flips (x y : ArrayWord m A) := ∑ i, ∑ a, |x i a - y i a|

@[simp] theorem canonical_cost (w : Fin m → Fin A) : repairCost (canonical w) = 0 := by
  simp [repairCost, clip_eq_one le_rfl]
  norm_num

theorem repair {x : ArrayWord m A} (hA : 0 < A) (hx : Binary x) :
    ∃ w : Fin m → Fin A, flips x (canonical w) = repairCost x := by
  have one (i : Fin m) : ∃ t : Fin A,
      (∑ a, |x i a - (if a = t then 1 else 0)|) = 1 + total x i - 2 * clip (total x i) := by
    have hpos (a) : 0 ≤ x i a := by rcases hx i a with h|h <;> simp [h]
    by_cases h : ∃ a, x i a = 1
    · obtain ⟨t, ht⟩ := h
      have ht' : 1 ≤ total x i := ht ▸ (single_le_sum (f := x i) (fun a _ => hpos a) (mem_univ t))
      refine ⟨t, ?_⟩
      rw [clip_eq_one ht']
      have sub (a : Fin A) : |x i a - (if a = t then 1 else 0)| = x i a - (if a = t then 1 else 0) := by
        by_cases ha : a = t
        · simp [ha, ht]
        simp [ha, abs_of_nonneg (hpos a)]
      simp_rw [sub]
      rw [sum_sub_distrib, Fintype.sum_ite_eq']
      unfold total
      ring
    · have hzero (a : Fin A) : x i a = 0 := (hx i a).resolve_right (fun e => h ⟨a,e⟩)
      refine ⟨⟨0,hA⟩, ?_⟩
      simp [hzero, total, clip, apply_ite abs]
  choose w hw using one
  exact ⟨w, sum_congr rfl fun i _ => hw i⟩

theorem flips_nonneg (x y : ArrayWord m A) : 0 ≤ flips x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem pref_dist (x y : ArrayWord m A) (i : Fin m) (t : Threshold A) :
    |pref x i t - pref y i t| ≤ flips x y := by
  unfold pref
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (single_le_sum (f := fun b => ∑ a, |x b a - y b a|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
  refine sum_le_sum fun a _ => ?_
  split <;> simp [abs_nonneg]

theorem interval_dist (x y : ArrayWord m A) (l u : ℕ) :
    |(before x u - before x l) - (before y u - before y l)| ≤ flips x y := by
  unfold before
  simp only [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun a _ => ?_
  split_ifs <;> simp [abs_nonneg]
  rw [show -x i a + y i a = -(x i a - y i a) by ring, abs_neg]

theorem cross_dist (x y : ArrayWord m A) {i j : Fin m} (h : i < j) (s t : Threshold A) :
    |gap i j * cross x i j s t - gap i j * cross y i j s t| ≤ flips x y := by
  have hp := zero_lt_one.trans_le (gap_one h)
  rw [← mul_sub, abs_mul, abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left (clip_dist _ _) hp.le).trans
  rw [← sub_div, abs_div, abs_of_pos hp, mul_div_cancel₀ _ hp.ne']
  exact interval_dist x y _ _

def surrogate (x : ArrayWord m A) (i j : Fin m) (s t : Threshold A) : ℝ :=
  gap i j * cross x i j s t - gap i j + pref x i s

theorem surrogate_dist (x y : ArrayWord m A) {i j : Fin m} (h : i < j) (s t : Threshold A) :
    |surrogate x i j s t - surrogate y i j s t| ≤ 2 * flips x y := by
  have he := abs_le.mp (cross_dist x y h s t)
  have he' := abs_le.mp (pref_dist x y i s)
  unfold surrogate
  rw [abs_le]
  constructor <;> linarith

end
end IntervalSums.Lower
