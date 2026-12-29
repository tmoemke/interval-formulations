/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalFrame
public import IntervalSums.GramEnumerateRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable alphabets of the padded layer and frame columns
-/
namespace IntervalSums.Signed.Gram
open Comparison.Pivot.Band Anchor.Subdivision Upper Upper.NamedKey Upper.NamedKey.GridFit

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n M m e : ℕ} {j : Fin (IntervalSums.Full.cap m)}

def SlotPlan.alphabet (p : SlotPlan n M j) (B : Allocation (m-j.val/2)) :
    Fintype (p.Entry B) := by
  letI : Fintype (B.PhysicalRow M j.val p.header) :=
    Slice.Rational.Record.rowFintype p.cell (m-j.val/2) (D M j.val) p.d p.f
      B.selected B.excess (U M j.val) (by unfold D; omega)
      (fun h => (perfect_scale B h).enough)
  unfold Entry
  infer_instance

def SlotPlan.equality (p : SlotPlan n M j) (B : Allocation (m-j.val/2)) :
    DecidableEq (p.Entry B) := by
  letI : DecidableEq (B.PhysicalRow M j.val p.header) :=
    Slice.Rational.Record.rowEq p.cell (m-j.val/2) (D M j.val) p.d p.f
      B.selected B.excess (U M j.val)
  unfold Entry
  infer_instance

def LayerPlan.alphabet (p : LayerPlan n m M) : Fintype p.Column := by
  letI : ∀ i, Fintype ((p i).Entry (budget i)) := fun i => (p i).alphabet _
  unfold Column
  infer_instance

def LayerPlan.equality (p : LayerPlan n m M) : DecidableEq p.Column := by
  letI : ∀ i, DecidableEq ((p i).Entry (budget i)) := fun i => (p i).equality _
  unfold Column
  infer_instance

def FramePlan.alphabet (p : FramePlan n m M e) : Fintype p.Column := by
  letI : ∀ b, ∀ s, Fintype (p s b).Column := fun b s => (p s b).alphabet
  unfold Column
  infer_instance

def FramePlan.equality (p : FramePlan n m M e) : DecidableEq p.Column := by
  letI : ∀ b, ∀ s, DecidableEq (p s b).Column := fun b s => (p s b).equality
  unfold Column
  infer_instance

end IntervalSums.Signed.Gram
