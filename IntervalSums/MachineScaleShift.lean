/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleLogic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shift records and directional charges

A shift is supplied as its block index. Cancelling the common power of two
avoids expanding a block of height h. The tail test inspects the last
turn only when the truncation cap has not yet been reached.
-/
namespace IntervalSums.Machine
open Enumerate Shift Words.Dimensions

variable {ι : Type} {R H h K u k : ι → ℕ} {x : ι → Tape} {q : ι → ℚ}

theorem PT.shiftMask (dir : Bool) (hk : PT R x (fun i => ticks (k i))) :
    PT R x (fun i => field (mask dir (k i))) := by
  cases dir
  · exact PT.const hk.input (field 0)
  · exact hk.powTwo.subNat (b := fun _ => 1) (PT.const hk.input _)

theorem PT.shiftRecord (dir : Bool) (hH : PT R x (fun i => field (H i)))
    (hh : PT R x (fun i => field (h i))) (hK : PT R x (fun i => field (K i)))
    (hu : PT R x (fun i => field (u i))) (hk : PT R x (fun i => ticks (k i))) :
    PT R x (fun i => [decide (Records (H i) (h i) (K i) (u i * 2^h i) dir (k i))]) := by
  have one : PT R x (fun _ => field 1) := PT.const hk.input _
  have j := Words.Threshold.tick_sub hk (b := fun _ => 1) (PT.const hk.input _)
  have past := (hu.modNat j.powTwo).decNatEq (PT.shiftMask dir j)
  have now := (hu.modNat hk.powTwo).decNatEq (PT.shiftMask dir hk)
  have tail := (hk.countNat.decNatEq hK).decOr now.decNot
  have height := (hh.addNat hk.countNat).decNatLe (hH.addNat one)
  apply ((one.decNatLe hk.countNat).decAnd
    ((hk.countNat.decNatLe hK).decAnd (height.decAnd (past.decAnd tail)))).eq
  intro i
  simp only [Records,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem PT.directionalFee (dir : Bool) (hH : PT R x (fun i => field (H i)))
    (hh : PT R x (fun i => field (h i))) (hK : PT R x (fun i => ticks (K i)))
    (hu : PT R x (fun i => field (u i))) (hq : PT R x (fun i => ratField (q i))) :
    PT R x (fun i => ratField
      (PriceData.directional (H i) (h i) (K i) (u i * 2^h i) dir (q i))) := by
  unfold PriceData.directional
  apply PT.sumRange hK
  let idx := fun j : StepIndex (fun i => List.range (K i)) => j.1
  have z := (Words.Lists.range_pt hK).localInput
  have hk := tick_add z.left (b := fun _ => 1) (PT.const z.input _)
  have test := PT.shiftRecord dir (z.right.comp (hH.pull idx)) (z.right.comp (hh.pull idx))
    (z.right.comp (hK.countNat.pull idx)) (z.right.comp (hu.pull idx)) hk
  have hj := hk.countNat.divNat (b := fun _ => 2) (PT.const z.input _)
  have half := hj.ticksNat (hk.count_bound.mono (fun _ => Nat.div_le_self _ _))
  have two : PT _ _ (fun _ => ratField 2) := PT.const z.input _
  exact test.decRat ((two.powRat half).divRat (z.right.comp (hq.pull idx)))
    (b := fun _ => 0) (PT.const z.input _)

theorem PT.shiftFee {v : (i : ι) → Fin (2^K i)}
    (hH : PT R x (fun i => field (H i)))
    (hh : PT R x (fun i => field (h i))) (hK : PT R x (fun i => ticks (K i)))
    (hu : PT R x (fun i => field (v i).val)) (hq : PT R x (fun i => ratField (q i))) :
    PT R x (fun i => ratField (PriceData.fee (H i) (h i) (K i) (v i) (q i))) := by
  have one : PT R x (fun _ => ratField 1) := PT.const hK.input _
  have c : PT R x (fun _ => ratField 36) := PT.const hK.input _
  have a := (one.divRat hq).addRat (PT.directionalFee false hH hh hK hu hq)
  exact c.mulRat (a.addRat (PT.directionalFee true hH hh hK hu hq))

theorem PT.scalarCap {m : ι → ℕ} (hm : PT R x (fun i => ticks (m i))) :
    PT R x (fun i => ticks (Full.cap (m i))) := by
  have hs := tick_add hm (b := fun _ => 1) (PT.const hm.input _)
  exact tick_mul (a := fun _ => 2) (PT.const hm.input _) hs

end IntervalSums.Machine
