/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleCompress
public import IntervalSums.MachineScalePrepare
public import IntervalSums.RationalGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Accesses to the prepared scale table

Each operation starts with a tape containing the table and a query value.
The scale, integer contribution and level share the same compressed value.
-/
namespace IntervalSums.Machine
open Scale.Rational Enumerate

variable {ι : Type} {R m k : ι → ℕ} {x : ι → Tape} {a : ι → ℚ}
    {T : ι → Scale.Rational.Table}

theorem PT.scalarPrecision (hm : PT R x (fun i => ticks (m i)))
    (hk : PT R x (fun i => field (k i))) :
    PT R x (fun i => field (precision (m i) (k i))) := by
  have t := hk.addNat (b := fun _ => 1) (PT.const hk.input _)
  exact (hm.powTwo.mulNat (t.mulNat t)).eq (fun i => by rw [precision,sq])

theorem PT.scaleValue (ht : PT R x (fun i => ScalePT.encode (T i)))
    (ha : PT R x (fun i => ratField (a i))) :
    PT R x (fun i => ratField ((T i).scale (a i))) :=
  ht.scaleCap.mulRat (ht.scaleCap.compressRat ha ht.scaleEntries)

theorem PT.scaleUnit (ht : PT R x (fun i => ScalePT.encode (T i)))
    (ha : PT R x (fun i => ratField (a i))) :
    PT R x (fun i => field ((T i).unit (a i))) := (ht.scaleValue ha).floorRat

theorem PT.scaleLevelTicks (ht : PT R x (fun i => ScalePT.encode (T i)))
    (ha : PT R x (fun i => ratField (a i))) :
    PT R x (fun i => ticks ((T i).level (a i))) := (ht.scaleValue ha).ceilRat.tickClog

theorem PT.scaleLevel (ht : PT R x (fun i => ScalePT.encode (T i)))
    (ha : PT R x (fun i => ratField (a i))) :
    PT R x (fun i => field ((T i).level (a i))) := (ht.scaleLevelTicks ha).countNat

def ScalePT.entry (t : Scale.Rational.Table) (a : ℚ) : Tape :=
  Frame.encode (ratField (t.scale a)) (Frame.encode (field (t.unit a)) (field (t.level a)))

theorem PT.scaleEntry (ht : PT R x (fun i => ScalePT.encode (T i)))
    (ha : PT R x (fun i => ratField (a i))) :
    PT R x (fun i => ScalePT.entry (T i) (a i)) := by
  have v := ht.scaleValue ha
  have z := PT.id v.output
  exact v.comp (z.pair (z.floorRat.pair z.ceilRat.clogNat))

theorem PT.scaleBatch {l : ι → List ℚ} (ht : PT R x (fun i => ScalePT.encode (T i)))
    (hl : PT R x (fun i => table ratField (l i))) :
    PT R x (fun i => table (ScalePT.entry (T i)) (l i)) := by
  have z := hl.localInput
  have hv := z.right.comp (ht.pull (fun j : StepIndex l => j.1))
  exact hl.tabulate (fun i => ScalePT.entry (T i)) (hv.scaleEntry z.left)

end IntervalSums.Machine
