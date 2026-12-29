/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScalePacket

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Decoding a packet at arbitrary depth

The tape position of a pending mark is the number of smaller pending
marks. The capacity certificate ensures that this position is in range.
-/
namespace IntervalSums.Machine
open Enumerate Packets Words.Threshold

namespace ScalePT

theorem packed_slice {m : ℕ} (f : Family m) (k : Fin (Full.cap m))
    (d : ℕ) (hd : d ≤ k.val + (m - k.val / 2)) :
    packed (slice f k d hd) =
      if h : d < k.val then packed ((f k).1 ⟨d,h⟩)
      else packed ((f k).2 ⟨d-k.val,by omega⟩) := by
  by_cases h : d < k.val
  · rw [slice,dif_pos h,dif_pos h]
    congr 1
    · rw [Nat.sub_eq_zero_of_le h.le]
    · exact eqRec_heq ..
  · rw [slice,dif_neg h,dif_neg h]

end ScalePT

variable {ι : Type} {R m d N C a : ι → ℕ} {x : ι → Tape}
    {k : (i : ι) → Fin (Full.cap (m i))} {f : (i : ι) → Family (m i)}
    {s : ι → Finset ℕ} {v : (i : ι) → ListCode.Lists (N i) (C i)}

theorem PT.sliceRow (h : PT R x (fun i => ScalePT.family (f i)))
    (hk : PT R x (fun i => ticks (k i).val)) (hd : PT R x (fun i => ticks (d i)))
    (hd' : ∀ i, d i ≤ (k i).val + (m i - (k i).val/2)) :
    PT R x (fun i => ScalePT.packed (slice (f i) (k i) (d i) (hd' i))) := by
  unfold ScalePT.family Catalog.vec at h
  have t := h.finIndex (v := k) hk
  unfold ScalePT.pair Catalog.vec at t
  have b := hd.countNat.ltNat hk.countNat
  apply b.split
  · let ix := fun j : {i // decide (d i < (k i).val) = false} => j.val
    have pos (j : {i // decide (d i < (k i).val) = false}) :
        d j.val - (k j.val).val < m j.val - (k j.val).val/2 + 1 := by
      have := hd' j.val
      omega
    exact ((t.right.pull ix).finIndex (v := fun j => ⟨_,pos j⟩)
      ((tick_sub hd hk).pull ix)).eq (fun j => by
        rw [ScalePT.packed_slice,dif_neg (of_decide_eq_false j.property)])
  · let ix := fun j : {i // decide (d i < (k i).val) = true} => j.val
    exact ((t.left.pull ix).finIndex (v := fun j => ⟨_,of_decide_eq_true j.property⟩)
      (hd.pull ix)).eq (fun j => by rw [ScalePT.packed_slice,dif_pos (of_decide_eq_true j.property)])

theorem PT.unpackMark (hs : PT R x (fun i => table ticks (s i).sort))
    (hv : PT R x (fun i => ScalePT.packed (v i)))
    (ha : PT R x (fun i => ticks (a i))) (hmem : ∀ i, a i ∈ s i)
    (bound : ∀ i, (s i).card ≤ N i) :
    PT R x (fun i => field (unpack (s i) (v i) (a i))) := by
  let r := fun i => (((s i).orderIsoOfFin rfl).symm ⟨a i,hmem i⟩)
  let idx := fun j : StepIndex (fun i => (s i).sort) => j.1
  have z := hs.localInput
  have pre := hs.filterRows (fun i j => decide (j < a i))
    (z.left.countNat.ltNat (z.right.comp (ha.pull idx)).countNat)
  have pos : PT R x (fun i => ticks (r i).val) := pre.size.eq (by
    intro i
    rw [ScalePT.filter_sort,Finset.length_sort,Local.rank_eq (s i) (hmem i)])
  unfold ScalePT.packed Catalog.vec Catalog.fin at hv
  have ht := hv.finIndex (v := fun i => ⟨(r i).val,(r i).isLt.trans_le (bound i)⟩) pos
  exact ht.countNat.eq (fun i => by
    rw [unpack,dif_pos (hmem i)]
    dsimp only
    rw [dif_pos ((r i).isLt.trans_le (bound i))])

end IntervalSums.Machine
