/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPFrameAccess
public import IntervalSums.MachineLPFrameRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Construction of the complete frame column family -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram Signed.Gram.Parameters Upper Upper.Uniform
open TurnRead.Physical.Build.Closed Single
open Enumerate (Input)
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {w : ι → Bool}

open FrameData

def frames (h : PT R x (fun i => (p i).input)) (hM : PT R x (fun i => ticks (M i)))
    (hw : PT R x (fun i => [w i])) (hb : FrameBudget R n (fun i => (p i).m) M) :
    Frames R x p M w where
  rows := fun i v W => slots.frame ((p i).frame (M i) (w i) v W)
  code := fun i v W => frameKey ((p i).frame (M i) (w i) v W)
  inj := fun _ _ _ => frameKey_inj _
  write := by
    intro κ ix y v W hy hv hW
    have H := hy.comp (h.pull ix)
    have hm := depth_pt 17 (inverse H)
    have hN := hy.comp (hM.pull ix)
    have ht := Gate.Coords.fromRequest H (hy.comp (hw.pull ix))
    have g := supports (v := v) (ScalarRaw.length (base_pt H)) hm hN (hb.pull ix) hv hW ht
    exact slots.frame_pt hm hN (hb.pull ix) g
  read := by
    intro κ ix y v W j hy hv hW hj
    have H := hy.comp (h.pull ix)
    have hm := depth_pt 17 (inverse H)
    have hN := hy.comp (hM.pull ix)
    have ht := Gate.Coords.fromRequest H (hy.comp (hw.pull ix))
    have g := supports (v := v) (ScalarRaw.length (base_pt H)) hm hN (hb.pull ix) hv hW ht
    exact Supports.read (v := j) (memory H) (height H) hm hN (hb.pull ix) g hj

end
end IntervalSums.Machine.GramLP
