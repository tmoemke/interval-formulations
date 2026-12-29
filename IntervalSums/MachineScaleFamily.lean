/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleIncome
public import IntervalSums.MachineDepRows
public import IntervalSums.RationalReadCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Access to the full packet row at depth zero

Two vectors make up each family at distance k. The full row at depth
zero occurs in the first vector if k is positive, and in the second
vector if k is zero.
-/
namespace IntervalSums.Machine
open Enumerate Packets

namespace ScalePT

def packed {N C : ℕ} (a : ListCode.Lists N C) : Tape :=
  Catalog.vec (fun _ => Catalog.fin) a.val

def pair {m : ℕ} (k : Fin (Full.cap m))
    (v : (Fin k.val → Row m k 0) × (∀ i : Fin (m-k.val/2+1), Row m k i)) : Tape :=
  Frame.encode (Catalog.vec (fun _ => packed) v.1) (Catalog.vec (fun _ => packed) v.2)

def family {m : ℕ} (f : Family m) : Tape := Catalog.vec (pair (m := m)) f

def contents {m : ℕ} (c : Contents m) : Tape :=
  Catalog.vec (fun _ => Catalog.vec (fun _ => family)) c

theorem packed_unfold {m : ℕ} (f : Family m) (k : Fin (Full.cap m)) :
    packed (slice f k 0 (Nat.zero_le _)) =
      if h : 0 < k.val then packed ((f k).1 ⟨0,h⟩) else packed ((f k).2 ⟨0,by omega⟩) := by
  by_cases h : 0 < k.val
  · rw [slice,dif_pos h,dif_pos h]
    congr 1
    · simp
    · exact eqRec_heq ..
  · obtain ⟨j,hj⟩ := k
    change ¬ 0 < j at h
    have he : j = 0 := by omega
    subst j
    rfl

end ScalePT

variable {ι : Type} {R n m : ι → ℕ} {x : ι → Tape}
    {k : (i : ι) → Fin (Full.cap (m i))} {f : (i : ι) → Family (m i)}

theorem PT.finIndex {en : (i : ι) → Fin (n i) → Tape} {v : (i : ι) → Fin (n i)}
    (h : PT R x (fun i => table (en i) (List.finRange (n i))))
    (a : PT R x (fun i => ticks (v i).val)) :
    PT R x (fun i => en i (v i)) := by
  apply h.nth (v := v) a
  intro i
  rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact (v i).isLt),
    List.getElem_finRange]
  rfl

theorem PT.firstEntry {en : (i : ι) → Fin (n i) → Tape}
    (h : PT R x (fun i => table (en i) (List.finRange (n i)))) (hn : ∀ i, 0 < n i) :
    PT R x (fun i => en i ⟨0,hn i⟩) :=
  h.finIndex (v := fun i => ⟨0,hn i⟩) (PT.const h.input (ticks 0))

theorem PT.fullRow (h : PT R x (fun i => ScalePT.family (f i)))
    (hk : PT R x (fun i => ticks (k i).val)) :
    PT R x (fun i => ScalePT.packed (slice (f i) (k i) 0 (Nat.zero_le _))) := by
  unfold ScalePT.family Catalog.vec at h
  have a := h.finIndex (v := k) hk
  unfold ScalePT.pair Catalog.vec at a
  have b := (PT.const hk.input (field 0) : PT R x (fun _ => field 0)).ltNat hk.countNat
  apply b.split
  · exact ((a.right.firstEntry (fun _ => Nat.succ_pos _)).pull Subtype.val).eq (fun j => by
      rw [ScalePT.packed_unfold,dif_neg (of_decide_eq_false j.property)])
  · let idx := fun j : {i // decide (0 < (k i).val) = true} => j.val
    have pos := fun j : {i // decide (0 < (k i).val) = true} => of_decide_eq_true j.property
    exact ((a.left.pull idx).firstEntry pos).eq (fun j => by
      rw [ScalePT.packed_unfold,dif_pos (pos j)])

end IntervalSums.Machine
