/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldOrders
public import IntervalSums.MachinePhysicalRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The uniform enumerator for top resolution rows -/
namespace IntervalSums.Machine.Yield

noncomputable def rows : Rows where
  order c a D L f U hp := Physical.rows c a D L f (2^a) 0 U hp (fun _ => by simp)
  print hc ha hD hL hf hU hr hp hb :=
    Physical.rows_pt hc ha hD hL hf (ha.powTwo.ticksNat hr.pivots)
      (PT.const ha.input (ticks 0)) hU hr hp (fun _ _ => by simp) hb

end IntervalSums.Machine.Yield
