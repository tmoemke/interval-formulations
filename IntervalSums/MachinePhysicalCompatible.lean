/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePhysicalKey
public import IntervalSums.MachineSinglePoints

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Comparing physical names at the two extreme offsets -/
namespace IntervalSums.Machine.Physical
open Comparison Comparison.Pivot Comparison.Pivot.Band Anchor.Subdivision
open Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {ι : Type} {R a D d f s b U : ι → ℕ} {x : ι → Machine.Tape}
    {c : ι → Slice.Rational.Cell}
open Single Slice.Rational Words.Dimensions
variable {n : ι → ℕ} {u v : (i : ι) → LeafName (n i) (D i) (f i)}

theorem value_pt {z : (i : ι) → Number (d i)}
    (hd : PT R x (fun i => ticks (d i))) (hf : PT R x (fun i => ticks (f i)))
    (hc : PT R x (fun i => Cells.code (c i))) (hu : PT R x (fun i => leaf (u i)))
    (hz : PT R x (fun i => field (z i).val)) (hb : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => ratField (Record.value (d i) (c i) (u i) (z i))) := by
  have hk := Names.bits_pt hd hf hu
  have hr := Cells.follow_pt hc hu.left.bitRows (Names.path_bound u hb)
  have he := hz.minNat (hk.powTwo.subNat (b := fun _ => 1) (PT.const hd.input _))
  exact hr.left.addRat (he.natRat.mulRat (hr.right.divRat (Cells.two_pt hk)))

theorem before_pt (hd : PT R x (fun i => ticks (d i))) (hf : PT R x (fun i => ticks (f i)))
    (hc : PT R x (fun i => Cells.code (c i))) (hu : PT R x (fun i => leaf (u i)))
    (hv : PT R x (fun i => leaf (v i))) (hb : Bound R (fun i => 2^(f i+1))) :
    TestsPT R x (fun i => Record.before (d i) (c i) (u i) (v i)) := by
  have a := value_pt (z := fun i => Record.top (d i)) hd hf hc hu
    (hd.powTwo.subNat (b := fun _ => 1) (PT.const hd.input _)) hb
  have b := value_pt (z := fun i => Record.bottom (d i)) hd hf hc hv (PT.const hd.input (field 0)) hb
  exact ((tick_add hu.right.left hu.right.right.left).countNat.decNatLe
    hv.right.left.countNat).truth.andBit (a.leRat b).truth

theorem compatible_pt (hd : PT R x (fun i => ticks (d i))) (hf : PT R x (fun i => ticks (f i)))
    (hc : PT R x (fun i => Cells.code (c i))) (hu : PT R x (fun i => leaf (u i)))
    (hv : PT R x (fun i => leaf (v i))) (hb : Bound R (fun i => 2^(f i+1))) :
    TestsPT R x (fun i => Record.compatible (d i) (c i) (u i) (v i)) := by
  have eq := (hu.same hv).decideBit.truth.iffBit (q := fun i => u i = v i)
    (fun i => by simp [leaf_inj.eq_iff])
  exact bit_or eq (bit_or (before_pt hd hf hc hu hv hb) (before_pt hd hf hc hv hu hb))

end
end IntervalSums.Machine.Physical
