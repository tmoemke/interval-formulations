/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptivePathPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Simultaneous updates of the two encoded children -/
namespace IntervalSums.Adaptive
open Machine
variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {v : ι → View} {w : ι → Batch}
  {J I : ι → Cell} {C h j z k : ι → ℕ}

theorem View.add_pt (d : Bool) (hv : PT R x (fun i => (v i).code))
    (hJ : PT R x (fun i => (J i).code)) (hC : PT R x (fun i => field (C i)))
    (hh : PT R x (fun i => ticks (h i))) (hz : PT R x (fun i => field (z i)))
    (hk : PT R x (fun i => field (k i))) :
    PT R x (fun i => ((v i).add (J i) (C i) (h i) d (z i) (k i)).code) := by
  have t := Tree.push_pt d hv.afterNat.afterNat hJ hC hh hz hk
  have g := PT.const hv.input (field 0)
  cases d
  · exact (hv.firstNat.addNat g).append ((hv.afterNat.firstNat.addNat hk).append t)
  · exact (hv.firstNat.addNat hk).append ((hv.afterNat.firstNat.addNat g).append t)

theorem View.issue_pt (d : Bool) (hv : PT R x (fun i => (v i).code))
    (hJ : PT R x (fun i => (J i).code)) (hC : PT R x (fun i => field (C i)))
    (hh : PT R x (fun i => ticks (h i))) (hj : PT R x (fun i => field (j i)))
    (hz : PT R x (fun i => field (z i))) (hk : PT R x (fun i => field (k i))) :
    PT R x (fun i => ((v i).issue (J i) (C i) (h i) (j i) d (z i) (k i)).code) :=
  select_pt code (same_pt hz hj) hv (add_pt d hv hJ hC hh hz hk)

theorem Batch.send_pt (hw : PT R x (fun i => (w i).code))
    (hJ : PT R x (fun i => (J i).code)) (hC : PT R x (fun i => field (C i)))
    (hh : PT R x (fun i => ticks (h i))) (hj : PT R x (fun i => field (j i)))
    (hI : PT R x (fun i => (I i).code)) (hk : PT R x (fun i => field (k i))) :
    PT R x (fun i => ((w i).send (J i) (C i) (h i) (j i) (I i) (k i)).code) :=
  (hw.firstNat.addNat hk).append
    ((View.issue_pt false hw.afterNat.left hJ hC hh hj hI.firstNat hk).pair
      (View.issue_pt true hw.afterNat.right hJ hC hh hj hI.afterNat hk))

end IntervalSums.Adaptive
