/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorPivots

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Allocating walks to a fixed set of pivots

Number the nodes of a retained pivot tree in preorder. The names never
depend on the comparison answers. A pivot inherits its search interval
from its ancestors and therefore knows how many walks to use before its
own search starts. Within a pivot, walk j uses only earlier walks.
The total length is the walk count of a tree of the original shape.
-/

namespace IntervalSums.Anchor.Search.Requests
open Finset

/-- After k comparison walks at one pivot. Feedback takes the walk number
and the proposed midpoint. A singleton interval stays put. -/
def seek (f : ℕ → ℕ → Bool) (l h : ℕ) : ℕ → ℕ × ℕ
  | 0 => (l,h)
  | k+1 =>
    let v := seek f l h k
    let j := (v.1 + v.2)/2
    if v.1 < v.2 then
      if f k j then (v.1,j) else (j+1,v.2)
    else v

theorem seek_past {f g : ℕ → ℕ → Bool} (l h k : ℕ)
    (he : ∀ i < k, f i = g i) : seek f l h k = seek g l h k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [seek, seek, ih (fun i hi => he i (by omega)), he k (by omega)]

theorem seek_bounds (f : ℕ → ℕ → Bool) {l h : ℕ} (hl : l ≤ h) (k : ℕ) :
    let v := seek f l h k
    l ≤ v.1 ∧ v.1 ≤ v.2 ∧ v.2 ≤ h := by
  induction k with
  | zero => exact ⟨le_rfl,hl,le_rfl⟩
  | succ k ih =>
    simp only [seek] at *
    split_ifs <;> omega

def cost (w : ℕ × ℕ) := Nat.clog 2 (w.2 - w.1 + 1)

def result (f : ℕ → ℕ → Bool) (l h : ℕ) := (seek f l h (cost (l,h))).1

theorem result_bounds (f : ℕ → ℕ → Bool) {l h : ℕ} (hl : l ≤ h) :
    l ≤ result f l h ∧ result f l h ≤ h := by
  have hh := seek_bounds f hl (cost (l,h))
  exact ⟨hh.1, hh.2.1.trans hh.2.2⟩

/-- The number of named pivots, independent of all answers. -/
def size : Requests → ℕ
  | .empty => 0
  | .pivot _ a b => (a.size + b.size) + 1

/-- Strict ancestors in preorder with the root at offset o. -/
def ancestor : Requests → ℕ → ℕ → ℕ → Prop
  | .empty, _, _, _ => False
  | .pivot _ a b, o, i, j =>
    o < i ∧ (j = o ∨
      if i < o+1+a.size then a.ancestor (o+1) i j else b.ancestor (o+1+a.size) i j)

theorem ancestor_lt (x : Requests) {o i j : ℕ} (ha : x.ancestor o i j) : j < i := by
  induction x generalizing o with
  | empty => exact False.elim ha
  | pivot t a b ha' hb' =>
    obtain ⟨hi,hj|hd⟩ := ha
    · exact hj.trans_lt hi
    split at hd
    · exact ha' hd
    · exact hb' hd

abbrev Feedback := ℕ → ℕ → ℕ → Bool

/-- The search interval inherited by pivot i. Nodes outside the indicated
subtree do not occur in the sum of lengths. -/
def window : Requests → Feedback → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | .empty, _, _, l, h, _ => (l,h)
  | .pivot _ a b, f, o, l, h, i =>
    if o < i then
      let p := result (f o) l h
      if i < o+1+a.size then a.window f (o+1) l p i else b.window f (o+1+a.size) p h i
    else (l,h)

theorem window_past (x : Requests) {f g : Feedback} (o l h i : ℕ)
    (he : ∀ j, x.ancestor o i j → f j = g j) :
    x.window f o l h i = x.window g o l h i := by
  induction x generalizing o l h with
  | empty => rfl
  | pivot t a b ha hb =>
    rw [window,window]
    by_cases hi : o < i
    · have h0 := he o ⟨hi,Or.inl rfl⟩
      simp only [if_pos hi,h0]
      split
      · rename_i hleft
        exact ha _ _ _ (fun j hj => he j ⟨hi,Or.inr (by rwa [if_pos hleft])⟩)
      · rename_i hright
        exact hb _ _ _ (fun j hj => he j ⟨hi,Or.inr (by rwa [if_neg hright])⟩)
    · simp [hi]

/-- Replacing each callback by the comparison with its realized answer
does not change any inherited width. This keeps the existing walk count
applicable even when the answers depend on walk numbers. -/
def realized : Requests → Feedback → ℕ → ℕ → ℕ → Requests
  | .empty, _, _, _, _ => .empty
  | .pivot _ a b, f, o, l, h =>
    let p := result (f o) l h
    .pivot (fun j => decide (p ≤ j)) (a.realized f (o+1) l p)
      (b.realized f (o+1+a.size) p h)

theorem realized_height (x : Requests) (f : Feedback) (o l h : ℕ) :
    (x.realized f o l h).height = x.height := by
  induction x generalizing o l h <;> simp [realized,height, *]

theorem realized_ends (x : Requests) (f : Feedback) (o l h : ℕ) :
    (x.realized f o l h).ends = x.ends := by
  induction x generalizing o l h <;> simp [realized,ends, *]

theorem realized_answer (f : ℕ → ℕ → Bool) {l h : ℕ} (hl : l ≤ h) :
    answer (fun j => decide (result f l h ≤ j)) l h = result f l h :=
  answer_exact _ (fun _ _ _ => decide_eq_true_iff) (result_bounds f hl)

theorem sum_cost (x : Requests) (f : Feedback) (o : ℕ) {l h : ℕ} (hl : l ≤ h) :
    (∑ i ∈ range x.size, cost (x.window f o l h (o+i))) =
      (x.realized f o l h).walkCount l h := by
  induction x generalizing o l h with
  | empty => simp [size,realized,walkCount]
  | pivot t a b ha hb =>
    let p := result (f o) l h
    have hp : l ≤ p ∧ p ≤ h := result_bounds _ hl
    simp only [realized, walkCount, realized_answer _ hl, size, sum_range_succ', sum_range_add]
    rw [← ha (o+1) hp.1, ← hb (o+1+a.size) hp.2]
    rw [Nat.add_comm _ (cost _)]
    congr 1
    · simp [window,cost]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [window, if_pos (by omega)]
      simp only [if_pos (show o+1+i < o+1+a.size by omega), p,
        show o + (i+1) = o+1+i by omega]
    · refine sum_congr rfl fun i _ => ?_
      rw [window, if_pos (by omega)]
      simp only [if_neg (show ¬ o+1+a.size+i < o+1+a.size by omega), p,
        show o + (a.size + i + 1) = o+1+a.size+i by omega]

theorem output_size (x : Requests) (l h : ℕ) : (x.output l h).length = x.size := by
  induction x generalizing l h with
  | empty => rfl
  | pivot t a b ha hb => simp [output,size,ha,hb,Nat.add_assoc]

/-- Every length and midpoint will be computed from this one table of
possible comparison outcomes. It need not be truthful. -/
abbrev Answers (P R : ℕ) := Fin P × Fin R → ℕ → Bool

variable {P R m s b : ℕ} (x : Requests)

def extend (f : Answers P R) : Feedback :=
  fun i j => if hi : i < P then if hj : j < R then f (⟨i,hi⟩,⟨j,hj⟩) else fun _ => false
    else fun _ => false

def prior (i j : Fin x.size) : Prop := x.ancestor 0 i j

def before (u v : Fin x.size × Fin R) : Prop :=
  x.prior u.1 v.1 ∨ (v.1 = u.1 ∧ v.2 < u.2)

def rank (u : Fin x.size × Fin R) := u.1.val * R + u.2.val

theorem before_lt (u v : Fin x.size × Fin R) (hv : x.before u v) : x.rank v < x.rank u := by
  unfold rank
  rcases hv with h|⟨he,h⟩
  · have := Nat.mul_le_mul_right R (x.ancestor_lt h)
    rw [Nat.succ_mul] at this
    omega
  · rw [he]
    omega

def spanAt (l h : ℕ) (f : Answers x.size R) (i : Fin x.size) :=
  x.window (extend f) 0 l h i

def lengths (l h : ℕ) (f : Answers x.size R) (i : Fin x.size) :=
  cost (x.spanAt l h f i)

def midpoint (l h : ℕ) (f : Answers x.size R) (u : Fin x.size × Fin R) :=
  let w := x.spanAt l h f u.1
  let v := seek (extend f u.1) w.1 w.2 u.2
  (v.1 + v.2)/2

theorem span_past (l h : ℕ) (f g : Answers x.size R) (i : Fin x.size)
    (he : ∀ j, x.prior i j → ∀ r, f (j,r) = g (j,r)) :
    x.spanAt l h f i = x.spanAt l h g i := by
  apply window_past
  intro j hj
  have hj' := (x.ancestor_lt hj).trans i.isLt
  funext k
  by_cases hk : k < R
  · simp only [extend, dif_pos hj', dif_pos hk]
    exact he ⟨j,hj'⟩ hj ⟨k,hk⟩
  · simp [extend,hk]

theorem lengths_past (l h : ℕ) (f g : Answers x.size R) (i : Fin x.size)
    (he : ∀ j, x.prior i j → ∀ r, f (j,r) = g (j,r)) :
    x.lengths l h f i = x.lengths l h g i :=
  congrArg cost (x.span_past l h f g i he)

theorem midpoint_past (l h : ℕ) (f g : Answers x.size R) (u : Fin x.size × Fin R)
    (he : ∀ v, x.before u v → f v = g v) :
    x.midpoint l h f u = x.midpoint l h g u := by
  have hs := x.span_past l h f g u.1 (fun j hj r => he (j,r) (Or.inl hj))
  have hk (k : ℕ) (hk : k < u.2.val) : extend f u.1 k = extend g u.1 k := by
    have hk' := hk.trans u.2.isLt
    simp only [extend, dif_pos u.1.isLt, dif_pos hk']
    exact he (u.1,⟨k,hk'⟩) (Or.inr ⟨rfl,hk⟩)
  simp only [midpoint, hs, seek_past _ _ _ hk]

theorem lengths_sum (f : Answers x.size R) {l h : ℕ} (hl : l ≤ h) :
    (∑ i, x.lengths l h f i) = (x.realized (extend f) 0 l h).walkCount l h := by
  rw [← x.sum_cost _ 0 hl]
  simp only [lengths,spanAt,Nat.zero_add]
  exact Fin.sum_univ_eq_sum_range (fun i => cost (x.window (extend f) 0 l h i)) x.size

theorem lengths_bound (f : Answers x.size R) {l h : ℕ} (hm : x.height ≤ m)
    (hl : l ≤ h) (hh : h-l ≤ 2^m) (hs : x.ends ≤ s) (hs' : 0 < s) (hb : 2^m ≤ s*2^b) :
    (∑ i, x.lengths l h f i) ≤ s*(b+2)^2 := by
  rw [x.lengths_sum f hl]
  exact walks_le _ (by rwa [realized_height]) hl hh (by rwa [realized_ends]) hs' hb

theorem window_bounds (f : Feedback) {l h : ℕ} (hl : l ≤ h) (o i : ℕ) :
    let w := x.window f o l h i
    l ≤ w.1 ∧ w.1 ≤ w.2 ∧ w.2 ≤ h := by
  induction x generalizing o l h with
  | empty => exact ⟨le_rfl,hl,le_rfl⟩
  | pivot t a b ha hb =>
    have hp := result_bounds (f o) hl
    have ha' := ha hp.1 (o+1)
    have hb' := hb hp.2 (o+1+a.size)
    rw [window]
    split_ifs
    · exact ⟨ha'.1, ha'.2.1, ha'.2.2.trans hp.2⟩
    · exact ⟨hp.1.trans hb'.1, hb'.2⟩
    · exact ⟨le_rfl,hl,le_rfl⟩

private theorem fixed (g : ℕ → Bool) (k l h : ℕ) (hl : ¬ l < h) :
    findBin g k l h = l := by
  cases k <;> simp [findBin,hl]

/-- Equality with the usual binary search requires agreement only on the
midpoints actually encountered. The comparison function g is arbitrary. -/
theorem result_eq (f : ℕ → ℕ → Bool) (g : ℕ → Bool) (l h : ℕ)
    (ht : ∀ i < cost (l,h),
      let v := seek f l h i
      let j := (v.1 + v.2)/2
      f i j = g j) : result f l h = findBin g (cost (l,h)) l h := by
  have invariant (i k : ℕ) (hi : i+k = cost (l,h)) :
      let v := seek f l h i
      findBin g k v.1 v.2 = findBin g (cost (l,h)) l h := by
    induction i generalizing k with
    | zero =>
      rw [zero_add] at hi
      rw [hi]
      rfl
    | succ i ih =>
      have he := ht i (by omega)
      rw [← ih (k+1) (by omega)]
      simp only [seek,findBin] at *
      rw [he]
      split_ifs <;> first | rfl | apply fixed; assumption
  exact invariant _ 0 rfl

/-- The answer at a named node after all its walks. -/
def bin (l h : ℕ) (f : Answers x.size R) (i : Fin x.size) :=
  let w := x.spanAt l h f i
  result (extend f i) w.1 w.2

theorem midpoint_bounds (f : Answers x.size R) {l h : ℕ} (hl : l ≤ h)
    (u : Fin x.size × Fin R) :
    l ≤ x.midpoint l h f u ∧ x.midpoint l h f u ≤ h := by
  have hw := x.window_bounds (extend f) hl 0 u.1
  have hv := seek_bounds (extend f u.1) hw.2.1 u.2
  simp only [midpoint,spanAt]
  omega

theorem bin_bounds (f : Answers x.size R) {l h : ℕ} (hl : l ≤ h) (i : Fin x.size) :
    let w := x.spanAt l h f i
    w.1 ≤ x.bin l h f i ∧ x.bin l h f i ≤ w.2 :=
  result_bounds _ (x.window_bounds (extend f) hl 0 i).2.1

theorem bin_eq (f : Answers x.size R) (g : ℕ → Bool) (l h : ℕ) (i : Fin x.size)
    (hw : (∑ j, x.lengths l h f j) ≤ R)
    (ht : ∀ r : Fin R, r.val < x.lengths l h f i →
      let j := x.midpoint l h f (i,r)
      f (i,r) j = g j) :
    x.bin l h f i = answer g (x.spanAt l h f i).1 (x.spanAt l h f i).2 := by
  have hi : x.lengths l h f i ≤ R :=
    (single_le_sum (f := x.lengths l h f) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hw
  apply result_eq (extend f i) g
  intro k hk v j
  have hkr : k < R := lt_of_lt_of_le hk hi
  simp only [extend, dif_pos i.isLt, dif_pos hkr]
  exact ht ⟨k,hkr⟩ hk

theorem bin_exact (f : Answers x.size R) (l h : ℕ) (i : Fin x.size) (z : ℕ)
    (hw : (∑ j, x.lengths l h f j) ≤ R)
    (hz : (x.spanAt l h f i).1 ≤ z ∧ z ≤ (x.spanAt l h f i).2)
    (ht : ∀ r : Fin R, r.val < x.lengths l h f i →
      let j := x.midpoint l h f (i,r)
      f (i,r) j = true ↔ z ≤ j) :
    x.bin l h f i = z := by
  rw [x.bin_eq f (fun j => decide (z ≤ j)) l h i hw]
  · exact answer_exact _ (fun _ _ _ => decide_eq_true_iff) hz
  intro r hr
  exact Bool.eq_iff_iff.mpr ((ht r hr).trans decide_eq_true_iff.symm)

end IntervalSums.Anchor.Search.Requests
