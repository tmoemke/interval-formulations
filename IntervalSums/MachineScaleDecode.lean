/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleFamily
public import IntervalSums.MachineCatalog

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The scalar price from the tag's packet contents

At depth zero every key is pending. Thus the sorted position of a key
is the key itself. The full row has precisely the necessary length.
-/
namespace IntervalSums.Machine
open Enumerate Packets

namespace ScalePT

theorem unpack_range {N C : ℕ} (a : ListCode.Lists N C) (i : Fin N) :
    unpack (Finset.range N) a i.val = (a.val i).val := by
  have hi := Finset.mem_range.mpr i.isLt
  have hf : (Finset.range N).filter (· < i.val) = Finset.range i.val := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [← Local.scan_val]
  simp [Local.scan,hi,hf,i.isLt]

theorem unpack_table {N C : ℕ} (a : ListCode.Lists N C) :
    table (fun i => field (a.val i).val) (List.finRange N) =
      table (fun j => field (unpack (Finset.range N) a j)) (List.range N) := by
  rw [table,table,← List.map_coe_finRange_eq_range,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact congrArg field (unpack_range a i).symm

theorem report_row {m : ℕ} (c : Contents m) (e b : ℕ) (k : Fin (Full.cap m))
    (p : Fin 96) (a : Fin 3) :
    table (fun j => field (read e b c k.val 0 p a j))
      (List.range (Full.resolution m k.val + 1)) =
    table (fun i => field (((slice (c p a) k 0 (Nat.zero_le _)).val i).val))
      (List.finRange (len m k (0-k.val))) := by
  rw [unpack_table]
  simp [Packets.read,pendingAt,k.isLt,len]

end ScalePT

variable {ι : Type} {R n m : ι → ℕ} {x : ι → Tape}
    {k : (i : ι) → Fin (Full.cap (m i))} {c : (i : ι) → Contents (m i)}

theorem PT.unpackSlots (e b : ι → ℕ)
    (h : PT R x (fun i => ScalePT.contents (c i)))
    (hk : PT R x (fun i => ticks (k i).val)) :
    PT R x (fun i => ScalePT.slots (Full.resolution (m i) (k i).val)
      (read (e i) (b i) (c i) (k i).val 0)) := by
  unfold ScalePT.slots ScalePT.marks
  apply PT.fixedTab _ _ h.input
  intro p
  apply PT.fixedTab _ _ h.input
  intro a
  unfold ScalePT.contents Catalog.vec at h
  have row := PT.fullRow (k := k) ((h.finAt p).finAt a) hk
  unfold ScalePT.packed Catalog.vec Catalog.fin at row
  apply (row.tabulate (fun i j => field
    ((slice (c i p a) (k i) 0 (Nat.zero_le _)).val j).val) row.localInput.left.countNat).eq
  intro i
  exact (ScalePT.report_row ..).symm

theorem PT.makeReport {tag : (i : ι) → Protocol.Tag (n i) (m i)} (e : ι → ℕ)
    (h : PT R x (fun i => ScalePT.contents (tag i).1))
    (hm : PT R x (fun i => ticks (m i))) :
    PT R x (fun i => ScalePT.report (m i) (Protocol.report (tag i) (e i))) := by
  have gen := hm.scalarCap.finRows
  let l := fun i => List.finRange (Full.cap (m i))
  let idx := fun j : StepIndex l => j.1
  have z := gen.localInput
  have slots := PT.unpackSlots (k := record l) (fun j => e (idx j))
    (fun j => (tag (idx j)).2.2.val) (z.right.comp (h.pull idx)) z.left
  apply (gen.tabulate (fun i k => ScalePT.slots (Full.resolution (m i) k.val)
    (Protocol.report (tag i) (e i) k.val)) slots).eq
  intro i
  rw [ScalePT.report,table,table,← List.map_coe_finRange_eq_range,List.map_map]
  rfl


variable {H lo hi e : ι → ℕ} {S A I Z : ι → Type}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {L : (i : ι) → Levels (I i) (H i)} {w : (i : ι) → Z i → ℝ}
    {D : (i : ι) → PriceData (P i) (L i) (w i)}
    {zs : (i : ι) → Input (Z i)} {code : (i : ι) → Z i → Tape}
    [∀ i, Fintype (Z i)]

theorem PT.priceTag {tag : (i : ι) → Protocol.Tag (n i) (m i)}
    (he : ScalePT.Evaluates (fun i => (D i).score) code)
    (hc : PT R x (fun i => table (code i) (zs i).data))
    (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hn : PT R x (fun i => field (n i))) (hH : PT R x (fun i => field (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hp : PT R x (fun i => field (e i)))
    (hl : PT R x (fun i => field (lo i))) (hr : PT R x (fun i => field (hi i)))
    (hb : PT R x (fun i => Catalog.tag (tag i))) :
    PT R x (fun i => ratField ((D i).price (m i) (e i) (lo i) (hi i) (tag i))) := by
  unfold Catalog.tag pairKey Catalog.fin at hb
  exact PT.scalePrice (tag := tag) he hc h hn hH hm hp hl hr
    (PT.makeReport (tag := tag) e hb.left hm) hb.right.right.countNat

end IntervalSums.Machine
