/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPFrameSpec
public import IntervalSums.MachinePhysicalRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Writing the slot records -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.Uniform
open Single Comparison.Pivot.Band
open Enumerate (Input)

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

variable {ι : Type} {R n m M : ι → ℕ} {x : ι → Tape}
    {j : (i : ι) → Source (m i)}
    {p : (i : ι) → LayerPlan (n i) (m i) (M i)}
    {q : (i : ι) → FramePlan (n i) (m i) (M i) 16}

namespace FrameData

def slots : Tables where
  rows := fun {n m M} j p => ReaderData.optOrder (Physical.rows p.cell
    (m-j.1.val/2) (Upper.D M j.1.val) p.d p.f (LayerPlan.budget j).selected
    (LayerPlan.budget j).excess (Upper.U M j.1.val)
    (by unfold Upper.D; omega) (fun h => (perfect_scale (LayerPlan.budget j) h).enough))
  write := by
    intro ι R n m M x j p hm hM hj hp hb hwidth
    have ⟨hs,he⟩ := allocation_pt hm hj hb.depth
    unfold Gate.slot at hp
    exact optional (Physical.rows_pt hp.right.right.right.right.right (height_pt hm hj)
      (d_pt hM hj.left) hp.right.right.right.left hp.right.right.right.right.left
      hs he (u_pt hM hj.left) (hb.one j) (fun _ => by unfold Upper.D; omega)
      (fun i h => (perfect_scale (LayerPlan.budget (j i)) h).enough) hwidth)

end FrameData
end
end IntervalSums.Machine.GramLP
