/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorSublist

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Restricting an already pruned description

At each depth, a further restriction keeps at most the previous
number of splits. Their numerical multiplicity witnesses can be
selected from the old witnesses, without reconstructing a full tree.
-/
namespace IntervalSums.Anchor
open Finset

theorem Shape.Restricts.level_le {x y : Shape} (h : x.Restricts y) (i : ℕ) :
    y.level i ≤ x.level i := by
  induction h generalizing i with
  | empty => exact Nat.zero_le _
  | leaf => exact le_rfl
  | fork _ _ _ hl hr =>
    cases i with
    | zero => exact le_rfl
    | succ i => exact Nat.add_le_add (hl i) (hr i)

theorem SplitLevel.select {q s D j t s' t' : ℕ} (h : SplitLevel q s D j t)
    (ht : t' ≤ t) (hs : t' ≤ s') : SplitLevel q s' D j t' := by
  obtain ⟨f,hf,hg⟩ := h.groups
  let e : Fin t' ↪ Fin t := Fin.castLEEmb ht
  refine ⟨hs,fun i => f (e i),?_,fun i => hg (e i)⟩
  rw [← sum_image (f := f) (g := e) e.injective.injOn]
  exact (sum_le_sum_of_subset (subset_univ _)).trans hf

namespace Description
variable {m s D : ℕ} (u : Description m s D) {w : List (List Bool)}
    (hw : w.Sublist (forestPaths u.left u.right))

include hw in
theorem prune_with (indices : ListCode.Lists w.length (2^m)) (offsets : Fin w.length → Offset D) :
    ∃ v : Description m w.length D, forestPaths v.left v.right = w ∧
      v.indices = indices ∧ v.offsets = offsets := by
  obtain ⟨a,b,rfl,ha,hb⟩ := List.sublist_append_iff.mp hw
  obtain ⟨l,hl,rfl⟩ := List.sublist_map_iff.mp ha
  obtain ⟨r,hr,rfl⟩ := List.sublist_map_iff.mp hb
  obtain ⟨x,hx,rfl⟩ := u.left.restrict_paths hl
  obtain ⟨y,hy,rfl⟩ := u.right.restrict_paths hr
  have hlen : x.marks + y.marks = (forestPaths x y).length := by
    simp only [forestPaths,List.length_append,List.length_map,Shape.paths_length]
  refine ⟨⟨x,y,hlen,⟨hx.pruned,hy.pruned⟩,?_,indices,offsets⟩,rfl,rfl,rfl⟩
  intro j
  exact (u.deep j).select (Nat.add_le_add (hx.level_le _) (hy.level_le _))
    ((Nat.add_le_add (Shape.level_marks hx.pruned _)
      (Shape.level_marks hy.pruned _)).trans_eq hlen)

include hw in
theorem prune_again :
    ∃ v : Description m w.length D, forestPaths v.left v.right = w := by
  obtain ⟨v,hv,_,_⟩ := u.prune_with hw
    ⟨fun _ => ⟨0,Nat.two_pow_pos _⟩,fun _ _ _ => le_rfl⟩ (fun _ => none)
  exact ⟨v,hv⟩

end Description
end IntervalSums.Anchor
