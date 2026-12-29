/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapPivotEnum
public import IntervalSums.MixedCodes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Enumerating legal pivots from an ordinary request tape -/
namespace IntervalSums.MixedPivot.Case
open Machine Adaptive PivotOrder
noncomputable section

variable (C : Case)

def states : Enumerate.Input (Node C.X C.B) := PivotOrder.nodes C.X C.es

def rules : Enumerate.Input (Act C.X C.B) := PivotOrder.actions C.X C.es

def candidate (u : Block C.n × MixedService.Letter C.G C.n C.B) :=
  Frame.encode (block u.1) (C.data.letter C.key u.2)

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {D : ι → Case}

theorem blocks_pt (h : PT R x (fun i => (D i).input)) :
    PT R x (fun i => table block (PivotOrder.blocks (D i).n).data) := by
  have a := index_pt (len_pt h)
  exact a.depProduct (a.depProduct (bit_pt h.input))

theorem check_bool {u : ι → Bool} (h : PT R x (fun i => [u i])) (b : Bool) :
    TestsPT R x (fun i => u i = b) := by
  apply (h.same (PT.const h.input [b])).eq
  intro i
  cases e : u i <;> cases b <;> simp [e]

theorem legal_pt {u : (i : ι) → Block (D i).n × MixedService.Letter (D i).G (D i).n (D i).B}
    (h : PT R x (fun i => (D i).candidate (u i))) :
    PT R x (fun i => [legal (D i).X (u i)]) := by
  have j := h.right.right.left
  have b := h.left.left.addNat (PT.const h.input (field 1))
  have g := h.right.right.right.right.left
  have within := (le_pt b j).truth.andBit (le_pt j h.left.right.left).truth
  have emptyBlock := (check_bool h.left.right.right true).impBit (check_bool g false)
  have first := (check_bool g false).impBit (same_pt j b).truth
  exact within.andBit (emptyBlock.andBit first)

theorem pivots_pt (h : PT R x (fun i => (D i).input)) :
    PT R x (fun i => table (D i).pivot (pivots (D i).X (D i).es).data) := by
  have a : PT R x (fun i => table (D i).candidate (candidates (D i).es).data) :=
    (blocks_pt h).depProduct (es_pt h)
  let l := fun i => (candidates (D i).es).data
  have check := legal_pt (D := fun j : StepIndex l => D j.1) (u := record l)
    a.localInput.left
  apply (a.filterRows (fun i => legal (D i).X) check).eq
  intro i
  rw [← pivots_map]
  simp only [table,List.map_map]
  rfl

theorem pivot_key_pt {p : (i : ι) → Pivot (D i).X (D i).B}
    (h : PT R x (fun i => (D i).pivot (p i))) :
    PT R x (fun i => (D i).pivotKey (p i)) :=
  h.left.pair h.right.left

end
end IntervalSums.MixedPivot.Case
