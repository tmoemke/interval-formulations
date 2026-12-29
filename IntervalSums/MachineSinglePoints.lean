/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleSequences
public import IntervalSums.MachinePhysicalKey
public import IntervalSums.MachineBitRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Boundaries, leaf bits and the dyadic raw answer -/
namespace IntervalSums.Machine.Single.Names
open Words.Dimensions Words.Threshold Comparison.Pivot.Band
open Anchor.Subdivision.Slice Anchor.Subdivision.Slice.Rational

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n a D d f k l r : ι → ℕ} {x : ι → Tape}
    {S : ι → Finset ℚ} {w : ι → ℚ} {c : ι → Rational.Cell}
    {e : (i : ι) → LeafName (n i) (D i) (f i)}
    {j : (i : ι) → Fin (perfect (a i)).size}
    {v : (i : ι) → Rational.Guess (n i) (S i)}

def ends (c : Rational.Cell) := [c.lo,c.lo+c.width]
def points (c : Rational.Cell) (p : List Bool) :=
  ends (follow c p) ++ ends (follow c p.dropLast)

theorem points_eq (c : Rational.Cell) (p : List Bool) :
    (points c p).toFinset = endpoints c p := by
  ext t
  simp [points,ends,endpoints,Rational.edges]
  tauto

theorem path_bound (e : (i : ι) → LeafName (n i) (D i) (f i))
    (hb : Bound R (fun i => 2^(f i+1))) : Bound R (fun i => 2^(e i).path.length) :=
  hb.mono (fun i => Nat.pow_le_pow_right (by decide) (e i).depth)

theorem ends_pt (hc : PT R x (fun i => Cells.code (c i))) :
    PT R x (fun i => table ratField (ends (c i))) := by
  unfold Cells.code at hc
  exact hc.left.pair ((hc.left.addRat hc.right).pair (PT.const hc.input []))

theorem endpoints_pt (hc : PT R x (fun i => Cells.code (c i)))
    (he : PT R x (fun i => Physical.leaf (e i))) (hb : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => table ratField (points (c i) (e i).path)) := by
  unfold Physical.leaf at he
  have hp := he.left.bitRows
  have h := path_bound e hb
  have u := ends_pt (Cells.follow_pt hc hp h)
  have v := ends_pt (Cells.follow_pt hc (Cells.parent_pt hp) (h.mono (by
    intro i
    exact Nat.pow_le_pow_right (by decide) (by rw [List.length_dropLast]; omega))))
  exact (u.append v).eq (by intro i; simp only [points,table_append])

theorem bits_pt (hd : PT R x (fun i => ticks (d i)))
    (hf : PT R x (fun i => ticks (f i))) (he : PT R x (fun i => Physical.leaf (e i))) :
    PT R x (fun i => ticks ((e i).bits (d i))) := by
  unfold Physical.leaf at he
  have b := minimum (tick_sub (succ hf) he.left.bitRows.size) hd
  exact (he.right.right.right.ite b (PT.const he.input (ticks 0))).eq (by
    intro i
    simp [LeafName.bits,apply_ite ticks])

theorem raw_pt (hd : PT R x (fun i => ticks (d i)))
    (hf : PT R x (fun i => ticks (f i))) (hc : PT R x (fun i => Cells.code (c i)))
    (he : PT R x (fun i => Physical.leaf (e i))) (hw : PT R x (fun i => ratField (w i)))
    (hb : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => field (raw (follow (c i) (e i).path) ((e i).bits (d i)) (d i) (w i)).val) := by
  have b := bits_pt hd hf he
  unfold Physical.leaf at he
  have u := Cells.follow_pt hc he.left.bitRows (path_bound e hb)
  unfold Cells.code at u
  exact (((hw.subRat u.left).divRat (u.right.divRat (Cells.two_pt b))).floorRat).minNat
    (hd.powTwo.subNat (PT.const hd.input (field 1)))

end IntervalSums.Machine.Single.Names
