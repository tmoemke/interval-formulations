/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowSolve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting the sorting step

The following implementation uses the same split and same tie
rule as List.mergeSort. One visit is charged per call of merge
and four per element for splitting, measuring and rebuilding the
lists. The quadratic estimate suffices for the compact bound.
-/
namespace IntervalSums.Enumerate.Counted

variable {T : Type} (le : T → T → Bool)

def merge : List T → List T → List T × ℕ
  | [], ys => (ys,1)
  | xs, [] => (xs,1)
  | x :: xs, y :: ys =>
    if le x y then
      let z := merge xs (y :: ys)
      (x :: z.1,z.2+1)
    else
      let z := merge (x :: xs) ys
      (y :: z.1,z.2+1)

theorem merge_spec (xs ys : List T) :
    (merge le xs ys).1 = xs.merge ys le ∧ (merge le xs ys).2 ≤ xs.length + ys.length + 1 := by
  fun_induction merge le xs ys <;> simp_all
  all_goals
    rename_i ih
    exact ⟨ih.1,ih.2.trans (by omega)⟩

open List.MergeSort.Internal in
def sort : List T → List T × ℕ
  | [] => ([],1)
  | [x] => ([x],1)
  | x :: y :: xs =>
    let p := splitInTwo ⟨x :: y :: xs,rfl⟩
    have hright : p.2.val.length < (x :: y :: xs).length := by
      rw [p.2.2]; simp only [List.length_cons]; omega
    have hleft : p.1.val.length < (x :: y :: xs).length := by
      rw [p.1.2]; simp only [List.length_cons]; omega
    let l := sort p.1.val
    let r := sort p.2.val
    let w := merge le l.1 r.1
    (w.1,l.2+r.2+w.2+4*(x::y::xs).length)
termination_by xs => xs.length
decreasing_by all_goals first | exact hleft | exact hright

theorem sort_spec (xs : List T) :
    (sort le xs).1 = xs.mergeSort le ∧ (sort le xs).2 ≤ 8*xs.length^2+1 := by
  fun_induction sort le xs
  · simp
  · simp
  · rename_i x y xs p _ _ l r w ihl ihr
    have hm := merge_spec le l.1 r.1
    have hl : l.1.length = p.1.val.length := by rw [show l.1 = _ from ihl.1,List.length_mergeSort]
    have hr : r.1.length = p.2.val.length := by rw [show r.1 = _ from ihr.1,List.length_mergeSort]
    rw [hl,hr] at hm
    constructor
    · change (merge le l.1 r.1).1 = _
      rw [hm.1,show l.1 = _ from ihl.1,show r.1 = _ from ihr.1]
      have h₁ : p.2.val.length ≤ p.1.val.length := by rw [p.1.2,p.2.2]; omega
      have h₂ : p.1.val.length ≤ p.2.val.length + 1 := by rw [p.1.2,p.2.2]; omega
      rw [← List.mergeSort_append _ _ h₁ h₂]
      exact congrArg (fun z => z.mergeSort le)
        (List.MergeSort.Internal.splitInTwo_fst_append_splitInTwo_snd ⟨x :: y :: xs,rfl⟩)
    have hp := p.1.property
    have hq := p.2.property
    have he : (x::y::xs).length = p.1.val.length + p.2.val.length := by omega
    change l.2+r.2+(merge le l.1 r.1).2+4*(x::y::xs).length ≤ _
    have hl' : l.2 ≤ _ := ihl.2
    have hr' : r.2 ≤ _ := ihr.2
    have hn : 1 ≤ p.1.val.length := by simp only [List.length_cons] at hp; omega
    have hn' : 1 ≤ p.2.val.length := by simp only [List.length_cons] at hq; omega
    rw [he]
    nlinarith [hm.2,Nat.mul_le_mul hn hn', Nat.le_mul_of_pos_left p.2.val.length hn,
      Nat.le_mul_of_pos_right p.1.val.length hn']
end IntervalSums.Enumerate.Counted
