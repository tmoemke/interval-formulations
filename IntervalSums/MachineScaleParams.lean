/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRatPTDigits
public import IntervalSums.RationalData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scalar precision and recursion depth on tape

The two ceiling logarithms are computed from the original rational tolerance.
The output is available in unary for iteration and in binary for arithmetic.
-/
namespace IntervalSums.Machine
open Enumerate

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {ε : ι → ℚ}

theorem PT.scalarDelta (he : PT R x (fun i => ratField (ε i))) :
    PT R x (fun i => ratField (ε i / 2 / 8)) :=
  (he.divRat (b := fun _ => 2) (PT.const he.input _)).divRat
    (b := fun _ => 8) (PT.const he.input _)

theorem PT.scalarBitTicks (he : PT R x (fun i => ratField (ε i))) :
    PT R x (fun i => ticks (bits (ε i))) := by
  have t : PT R x (fun _ => ratField 16) := PT.const he.input _
  exact (t.divRat (he.divRat (b := fun _ => 2) (PT.const he.input _))).ceilRat.tickClog

theorem PT.scalarDepthTicks (he : PT R x (fun i => ratField (ε i))) :
    PT R x (fun i => ticks (depth (ε i))) := by
  have t : PT R x (fun _ => ratField (2^19)) := PT.const he.input _
  exact (t.divRat he).ceilRat.tickClog

theorem PT.scalarBits (he : PT R x (fun i => ratField (ε i))) :
    PT R x (fun i => field (bits (ε i))) := he.scalarBitTicks.countNat

theorem PT.scalarDepth (he : PT R x (fun i => ratField (ε i))) :
    PT R x (fun i => field (depth (ε i))) := he.scalarDepthTicks.countNat

end IntervalSums.Machine
