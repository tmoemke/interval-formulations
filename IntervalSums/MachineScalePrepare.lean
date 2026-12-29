/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleParams
public import IntervalSums.MachineScaleOrder
public import IntervalSums.RationalStartup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Preparing the cache from unprocessed rational data

The tape carries the cap and the height, followed by the sorted distinct scales.
The three fields suffice to evaluate all subsequent accesses.
-/
namespace IntervalSums.Machine
open Scale.Rational Enumerate

def ScalePT.encode (t : Scale.Rational.Table) : Tape :=
  Frame.encode (ratField t.cap) (Frame.encode (field t.height) (table ratField t.scales))

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape} {ε : ι → ℚ} {ys : ι → List ℚ}
    {T : ι → Scale.Rational.Table}

theorem PT.prepareScale (hn : PT R x (fun i => field (n i)))
    (he : PT R x (fun i => ratField (ε i)))
    (hy : PT R x (fun i => table ratField (ys i))) :
    PT R x (fun i => ScalePT.encode (prepare (n i) (ε i / 2) (ys i))) := by
  have two : PT R x (fun _ => ratField 2) := PT.const he.input _
  have eight : PT R x (fun _ => ratField 8) := PT.const he.input _
  have hc := (eight.mulRat hn.natRat).divRat (he.divRat two)
  have hl := hy.orderedRat
  have hh := hn.clogNat.addNat (hl.size.countNat.mulNat hc.ceilRat.clogNat)
  exact hc.pair (hh.pair hl)

theorem PT.startScale (hn : PT R x (fun i => field (n i)))
    (he : PT R x (fun i => ratField (ε i)))
    (hy : PT R x (fun i => table ratField (ys i))) :
    PT R x (fun i => ScalePT.encode (Counted.start (n i) (ε i) (ys i)).1) :=
  (hn.prepareScale he hy).eq (fun i => by rw [(Counted.start_spec ..).1])

theorem PT.scaleCap (ht : PT R x (fun i => ScalePT.encode (T i))) :
    PT R x (fun i => ratField (T i).cap) := by
  unfold ScalePT.encode at ht
  exact ht.left

theorem PT.scaleHeight (ht : PT R x (fun i => ScalePT.encode (T i))) :
    PT R x (fun i => field (T i).height) := by
  unfold ScalePT.encode at ht
  exact ht.right.left

theorem PT.scaleEntries (ht : PT R x (fun i => ScalePT.encode (T i))) :
    PT R x (fun i => table ratField (T i).scales) := by
  unfold ScalePT.encode at ht
  exact ht.right.right

end IntervalSums.Machine
