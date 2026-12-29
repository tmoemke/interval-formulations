/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.NodeBlocks
public import IntervalSums.BlockFold

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical physical cuts at a tuple

A meeting of adjacent occupied blocks forces both children of the
meeting node to be occupied. Its physical split is therefore the first
cut of the right child. Away from a meeting only the endpoints matter.
-/
namespace IntervalSums.RankData

variable {n H h x l r : ℕ} {X : RankData n H} {T : Marks.Tree}

def pivot (T : Marks.Tree) (l : ℕ) :=
  match T with
  | .node j _ _ => j
  | _ => l

theorem Arm.meeting_occupied {m : ℕ} (a : X.Arm m h x) (he : a.t = a.k.val) :
    2*x ∈ X.occupied (h-1) ∧ 2*x+1 ∈ X.occupied (h-1) := by
  have hp := a.distance_pos
  have hh := a.height
  have ht : a.t-1 < a.k.val := by omega
  have hc := a.meeting_node he
  have hj := meeting_children (x := x) (a.separate _ ht)
    (by rw [show a.t-1+1 = a.t by omega]; exact hc.1)
    (by rw [show a.t-1+1 = a.t by omega]; exact hc.2)
  have hl := X.ancestor_mem a.left_mem (a.t-1)
  have hr := X.ancestor_mem a.right_mem (a.t-1)
  rw [show a.h+(a.t-1) = h-1 by omega,hj.1] at hl
  rw [show a.h+(a.t-1) = h-1 by omega,hj.2] at hr
  exact ⟨hl,hr⟩

namespace Canonical

theorem correct (hc : X.Canonical T h x l r) (ho : l < r) (m : ℕ) :
    (Cuts.mk l r (pivot T l)).Correct X m h x := by
  have hb := hc.endpoints (hc.occupied.mpr ho)
  refine ⟨hb.1.symm,hb.2.symm,?_⟩
  intro a he
  have hp := a.distance_pos
  have hh := a.height
  have hr := (a.meeting_occupied he).2
  have hv := hc.valid
  cases h with
  | zero => omega
  | succ h =>
    cases T with
    | gap => rw [Marks.Tree.Valid] at hv; omega
    | leaf => simp [Marks.Tree.Valid] at hv
    | node j L R => exact (hc.children.2.endpoints hr).1.symm

end Canonical
end IntervalSums.RankData
