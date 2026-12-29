/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalPlan

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Metered preprocessing of the query scales

Duplicates are removed by a list scan. Merge sorting, calculating the
height and transforming one table entry do not depend on the range
of the original contributions.
-/
namespace IntervalSums.Enumerate.Counted
open Scale.Rational

def distinct : List ℚ → List ℚ × ℕ
  | [] => ([],1)
  | y :: ys =>
    let z := distinct ys
    (if y ∈ ys then z.1 else y :: z.1, z.2 + 2 * ys.length + 1)

theorem distinct_spec (xs : List ℚ) :
    (distinct xs).1 = xs.dedup ∧ (distinct xs).2 ≤ xs.length^2+1 := by
  induction xs with
  | nil => simp [distinct]
  | cons y ys ih =>
    rw [distinct]
    constructor
    · by_cases h : y ∈ ys
      · simp [h,ih.1,List.dedup_cons_of_mem]
      · simp [h,ih.1,List.dedup_cons_of_notMem]
    dsimp only [List.length_cons]
    nlinarith [ih.2]

def order (xs : List ℚ) : List ℚ × ℕ :=
  let v := distinct xs
  let z := sort (fun x y => decide (x ≤ y)) v.1
  (z.1, v.2 + z.2)

theorem order_spec (xs : List ℚ) :
    (order xs).1 = ordered xs ∧ (order xs).2 ≤ 9 * xs.length^2+2 := by
  let f := fun x y : ℚ => decide (x ≤ y)
  obtain ⟨hd,hc⟩ := distinct_spec xs
  have ha := sort_spec f xs.dedup
  dsimp only [order]
  rw [hd]
  constructor
  · change (sort f xs.dedup).1 = _
    rw [ha.1]
    have hperm := List.mergeSort_perm xs.dedup f
    have hu := hperm.symm.nodup (List.nodup_dedup xs)
    have he : (xs.dedup.mergeSort f).toFinset = xs.toFinset := by
      ext t
      rw [List.mem_toFinset,List.mem_toFinset,hperm.mem_iff,List.mem_dedup]
    have hp := List.pairwise_mergeSort (le:=f)
      (by simp only [f,decide_eq_true_eq]; exact fun _ _ _ a b => le_trans a b)
      (by simp only [f,Bool.or_eq_true,decide_eq_true_eq]; exact le_total) xs.dedup
    simp only [f,decide_eq_true_eq] at hp
    unfold ordered
    rw [← he]
    exact ((List.toFinset_sort (· ≤ ·) hu).mpr hp).symm
  · change (distinct xs).2 + (sort f xs.dedup).2 ≤ _
    have hl := Nat.pow_le_pow_left (List.dedup_sublist xs).length_le 2
    omega

def pass (R x : ℚ) : List ℚ → ℚ × ℕ
  | [] => (0,1)
  | [s] => (min 1 (x/s),4)
  | s :: t :: xs =>
    let z := pass R x (t::xs)
    (max (min 1 (x/s)) (min R (t/s) * z.1),z.2+8)

theorem pass_spec (R x : ℚ) (xs : List ℚ) :
    (pass R x xs).1 = compress R x xs ∧ (pass R x xs).2 ≤ 8*xs.length+1 := by
  fun_induction pass R x xs
  · simp [compress]
  · simp [compress]
  · rename_i z ih
    simp only [z,compress,ih.1,true_and,List.length_cons]
    simp only [List.length_cons] at ih
    omega

end IntervalSums.Enumerate.Counted

