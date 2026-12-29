/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing rank bounds before computing an accuracy power

The branch test needs a binary exponent and no high precision power.
The finite width computation receives the power after the branch has
been chosen. The uniform width computation never uses it.
-/

namespace IntervalSums.Machine.VectorBudget

variable {ι : Type} {R u m d q : ι → Nat} {ε : ι → Rat} {x : ι → Tape}

theorem testPT (hu : PT R x (fun i => field (u i)))
    (hm : PT R x (fun i => field (m i))) (hd : PT R x (fun i => field (d i)))
    (he : PT R x (fun i => ratField (ε i))) (hq : PT R x (fun i => field (q i))) :
    PT R x (fun i => [decide (useFinite (m i) (d i) (u i) (q i) (ε i))]) := by
  have two : PT R x (fun _ => field 2) := PT.const hu.input _
  have one : PT R x (fun _ => field 1) := PT.const hu.input _
  have seven : PT R x (fun _ => field 7) := PT.const hu.input _
  have h := hu.tickDigits.countNat
  have l := he.cutResolution.countNat
  have suffix := seven.addNat ((l.mulNat (hq.addNat one)).addNat hd.tickDigits.countNat)
  have f := (((two.mulNat hm).logNat).addNat h).addNat ((h.addNat one).mulNat suffix)
  have w := (h.addNat one).mulNat h
  apply (f.ltNat (w.addNat one)).eq
  intro i
  congr 1


theorem finitePT (hu : PT R x (fun i => field (u i)))
    (hm : PT R x (fun i => field (m i))) (hd : PT R x (fun i => field (d i)))
    (he : PT R x (fun i => ratField (ε i)))
    (hδ : PT R x (fun i => ratField ((ε i/4)^(q i)))) :
    PT R x (fun i => field (finiteWidth (m i) (d i) (u i) (q i) (ε i))) := by
  have two : PT R x (fun _ => field 2) := PT.const hu.input _
  have one : PT R x (fun _ => field 1) := PT.const hu.input _
  have K := he.cutResolution.powTwo
  have k := K.cutPrecision hd hδ
  have bits := ((two.mulNat k).addNat two).tickDigits.countNat
  have h := hu.tickDigits.countNat
  have r := (((two.mulNat hm).logNat).addNat h).addNat
    ((h.addNat one).mulNat (bits.addNat one))
  exact (two.mulNat K).mulNat r

theorem uniformPT (hu : PT R x (fun i => field (u i)))
    (he : PT R x (fun i => ratField (ε i))) :
    PT R x (fun i => field (uniformWidth (u i) (ε i))) := by
  have two : PT R x (fun _ => field 2) := PT.const hu.input _
  have one : PT R x (fun _ => field 1) := PT.const hu.input _
  have h := hu.tickDigits.countNat
  exact ((two.mulNat he.cutResolution.powTwo).mulNat (h.addNat one)).mulNat h

end IntervalSums.Machine.VectorBudget
