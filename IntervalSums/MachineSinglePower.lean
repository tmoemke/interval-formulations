/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleFollow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Clipped exponents for physical cells -/
namespace IntervalSums.Machine.Single.Cells
open Anchor.Subdivision.Slice.Rational Words.Dimensions Words.Threshold

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R f a d j k : ι → ℕ} {x : ι → Tape}
    {p : ι → List Bool} {v g y : ι → ℚ} {c : ι → Cell} {s t : ι → Finset ℕ}

theorem two_pt (ha : PT R x (fun i => ticks (a i))) :
    PT R x (fun i => ratField (2^a i)) :=
  (PT.const ha.input (ratField 2)).powRat ha

theorem four_pt (hd : PT R x (fun i => field (d i))) :
    PT R x (fun i => field (d i ^ 4)) :=
  ((hd.mulNat hd).mulNat (hd.mulNat hd)).eq
    (by intro i; exact congrArg field (by ring))

theorem degree_pt (hd : PT R x (fun i => field (d i)))
    (hg : PT R x (fun i => ratField (g i))) :
    PT R x (fun i => ticks (degree (d i) (g i))) := by
  have b := tick_add hg.ceilRat.tickClog (b := fun _ => 1) (PT.const hd.input _)
  exact ((hd.subNat (PT.const hd.input (field 1))).minNat b.countNat).ticksNat
    (b.count_bound.mono (fun _ => Nat.min_le_right _ _))

theorem bits_pt (hd : PT R x (fun i => field (d i)))
    (hf : PT R x (fun i => ticks (f i))) :
    PT R x (fun i => ticks (bits (d i) (f i))) := by
  have b := tick_add hf (b := fun _ => 1) (PT.const hd.input _)
  have he := (hd.minNat b.countNat).ticksNat
    (b.count_bound.mono (fun _ => Nat.min_le_right _ _))
  have pow := ((four_pt hd).natRat.powRat he).floorRat.eq (z := fun i =>
    field ((d i ^ 4) ^ min (d i) (f i+1))) (by intro i; simp only [← Nat.cast_pow,Nat.floor_natCast])
  exact (hf.countNat.minNat pow.clogNat).ticksNat
    (hf.count_bound.mono (fun _ => Nat.min_le_left _ _))

theorem levels_pt (hd : PT R x (fun i => field (d i)))
    (hf : PT R x (fun i => ticks (f i))) (hs : PT R x (fun i => ticks (s i).card)) :
    PT R x (fun i => ticks (levels (d i) (f i) (s i))) := by
  exact ((hs.countNat.decNatLe (four_pt hd)).ite (bits_pt hd hf)
    (PT.const hd.input (ticks 0))).eq (by intro i; simp [levels,apply_ite ticks])

theorem refine_pt (hc : PT R x (fun i => code (c i)))
    (hk : PT R x (fun i => ticks (k i))) (hv : PT R x (fun i => ratField (v i))) :
    PT R x (fun i => ratField (Anchor.Subdivision.Slice.Rational.refine (c i) (k i) (v i))) := by
  unfold code at hc
  have step := hc.right.divRat (two_pt hk)
  exact hc.left.addRat ((((hv.subRat hc.left).divRat step).floorRat.natRat).mulRat step)

theorem contains_pt (hc : PT R x (fun i => code (c i)))
    (hv : PT R x (fun i => ratField (v i))) :
    PT R x (fun i => [decide (contains (c i) (v i))]) := by
  unfold code at hc
  exact (hc.left.leRat hv).decAnd (hv.ltRat (hc.left.addRat hc.right))

theorem need_pt (hd : PT R x (fun i => field (d i)))
    (ha : PT R x (fun i => ticks (a i))) (hk : PT R x (fun i => ticks (k i)))
    (hg : PT R x (fun i => ratField (g i))) (hs : PT R x (fun i => ticks (s i).card))
    (hc : PT R x (fun i => code (c i))) :
    PT R x (fun i => [decide (need (d i) (a i) (k i) (g i) (s i) (c i))]) := by
  unfold code at hc

  have pos := ((PT.const hd.input (field 0)).ltNat hs.countNat).eq
    (z := fun i => [decide (s i).Nonempty]) (by intro i; simp [Finset.card_pos])
  have large := (PT.const hd.input (ratField 1)).ltRat hc.right
  have cmp := hg.ltRat ((hc.right.mulRat (two_pt ha)).mulRat
    (hs.countNat.natRat.powRat (degree_pt hd hg)))
  exact pos.decAnd (large.decAnd ((hk.countNat.ltNat ha.countNat).decOr
    (((four_pt hd).ltNat hs.countNat).decAnd cmp)))

end IntervalSums.Machine.Single.Cells
