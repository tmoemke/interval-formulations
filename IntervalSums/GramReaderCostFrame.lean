/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReaderCostRecord
public import IntervalSums.GramInputReadersPlan
public import IntervalSums.GramEnumerateFrame
public import IntervalSums.GramReadyScript

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical frames and endpoint scripts

The cost is attached to each column, after the proposed key has been
chosen. The sum uses the seed selected by the column separately at each
of the sixteen layers. Vacant slots cost a visit. In the compressed case
the gate traverses both endpoint scripts at every location.
-/
namespace IntervalSums.Signed.Gram.ReaderCost
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.Uniform
  Anchor.Subdivision Comparison.Pivot.Band Enumerate

set_option maxRecDepth 8192
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 850000

variable {n m M B H : ℕ}

theorem distance_le (j : Fin (IntervalSums.Full.cap m)) :
    Upper.U M j.val ≤ Upper.U M (IntervalSums.Full.cap m) := by
  have := j.isLt
  unfold Upper.U Upper.D
  gcongr

section Slot
variable {j : Fin (IntervalSums.Full.cap m)} (p : SlotPlan n M j)
    (x : Allocation (m-j.val/2))

def slot (u : p.Entry x) : ℕ :=
  if x.selected = 0 then 1 else
  match u with
  | none => 1
  | some w =>
    let v : Slice.Row (m-j.val/2) (Upper.D M j.val) p.d p.f p.cell.real
        x.selected x.excess (Upper.U M j.val) := w
    1 + transcript p.cell v

theorem slot_le (hf : p.f ≤ Packets.digits n) (u : p.Entry x) :
    slot p x u ≤ 1 + record n m M := by
  unfold slot
  split
  · exact Nat.le_add_right ..
  cases u with
  | none => exact Nat.le_add_right ..
  | some w =>
    exact Nat.add_le_add_left (transcript_le p.cell
      (show Slice.Row (m-j.val/2) (Upper.D M j.val) p.d p.f p.cell.real
        x.selected x.excess (Upper.U M j.val) from w)
      (Nat.sub_le ..) hf x.within (Nat.sub_le ..) (distance_le j)) _

end Slot

section Frame
variable (p : FramePlan n m M 16)

def frame (z : p.Column) :=
  ∑ b : Fin 16, ∑ i : Source m, slot (p (z b).1 b i) (LayerPlan.budget i) ((z b).2 i)

def Short : Prop := ∀ s b i, (p s b i).f ≤ Packets.digits n

theorem fromKey_short (C : RankData.Cuts) (u : ℕ) (T : ℕ → ℕ → ℚ) (w : Skeleton n m 16) :
    Short (FramePlan.fromKey C u T M w) := by
  intro s b i
  unfold FramePlan.fromKey
  dsimp only
  split
  · exact Nat.zero_le _
  next z _ => exact z.2.1.2.isLt.le

theorem frame_le (h : Allowance B n H m) (hB : 1024 ≤ B) (hM : Within B M 4)
    (hf : Short p) (z : p.Column) : Within B (frame p z) 125 := by
  have h₁ := Within.one (show 1 ≤ B by omega)
  have hs : Within B (Fintype.card (Source m)) 2 :=
    (source_count _).trans ((Within.one (show 1000 ≤ B by omega)).mul (Within.one h.marks))
  have hc := h₁.add h.two (record_le h (by omega) hM)
  have hb (b : Fin 16) :
      (∑ i : Source m, slot (p (z b).1 b i) (LayerPlan.budget i) ((z b).2 i)) ≤
        Fintype.card (Source m) * (1 + record n m M) := by
    refine (sum_le_card_nsmul _ _ _ (fun i _ => slot_le _ _ (hf _ b i) _)).trans_eq ?_
    rw [card_univ,smul_eq_mul]
  have ht := sum_le_card_nsmul univ _ _ (fun b _ => hb b)
  rw [card_univ,Fintype.card_fin,smul_eq_mul] at ht
  exact ht.trans ((Within.one (show 16 ≤ B by omega)).mul (hs.mul hc))

end Frame

/-- `Script.check` loops over record numbers and over the individual
request slots, including the final bit. -/
def script (n m : ℕ) :=
  Fintype.card (Fin (Nat.clog 2 (Uniform.scale n m+1)) ×
    Comparison.Slot (Comparison.steps (Uniform.scale n m)))

def gate (n m : ℕ) (compressed : Bool) :=
  Fintype.card (Location m 16) * (32 + if compressed then 2 * script n m else 0)

theorem scale_le (h : Allowance B n H m) : Within B (Uniform.scale n m) 4 := by
  have hl : Nat.clog 2 (n+2) ≤ n+2 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hu : U₀ n ≤ B+B := by
    have := h.length
    have := h.room
    unfold U₀
    omega
  exact (Within.one h.marks).mul (show Within B (U₀ n) 3 from
    hu.trans (Within.add h.two (Within.one le_rfl) (Within.one le_rfl)))

theorem script_le (h : Allowance B n H m) (hB : 128 ≤ B) :
    Within B (script n m) 14 := by
  have h₁ := Within.one (show 1 ≤ B by omega)
  have h₃ := Within.one (show 3 ≤ B by omega)
  have he := scale_le h
  have hc : Within B (Nat.clog 2 (Uniform.scale n m+1)) 6 :=
    (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (he.add h.two h₁)
  rw [script,Fintype.card_prod,Fintype.card_fin,Comparison.slots_card]
  exact hc.mul ((h₃.mul (steps_le hB he)).add h.two h₁)

theorem gate_le (h : Allowance B n H m) (hB : 128 ≤ B) (compressed : Bool) :
    Within B (gate n m compressed) 28 := by
  have hl : Within B (Fintype.card (Location m 16)) 11 := by
    rw [← Nat.card_eq_fintype_card,locations]
    have hp := Within.one (show 1 ≤ B by omega)
    have hm := Within.one (Nat.lt_two_pow_self.le.trans h.marks)
    exact ((Within.one (show 8 ≤ B by omega)).mul (Within.one (show 16 ≤ B by omega))).mul
      ((hm.add h.two hp).pow 3)
  have hc : Within B (if compressed then 2 * script n m else 0) 15 := by
    split
    · exact (Within.one h.two).mul (script_le h hB)
    exact Nat.zero_le _
  exact hl.mul (Within.add h.two (Within.one (show 32 ≤ B by omega)) hc)

end IntervalSums.Signed.Gram.ReaderCost
