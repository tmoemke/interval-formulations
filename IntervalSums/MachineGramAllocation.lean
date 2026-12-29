/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramSources
public import IntervalSums.MachineSinglePlus

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Computing the selection and excess at a source -/
namespace IntervalSums.Machine.GramLP
open Upper Upper.NamedKey Comparison.Pivot.Band Signed.Gram Single Catalog Listing
open Enumerate (Input)
open Words.Dimensions
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {ι : Type} {R n m M k : ι → ℕ} {x : ι → Machine.Tape}


open Upper.NamedKey.GridFit

theorem fourth (h : PT R x (fun i => field (n i))) :
    PT R x (fun i => field (n i ^ 4)) :=
  ((h.mulNat h).mulNat (h.mulNat h)).eq (by intro i; exact congrArg field (by ring))

theorem slots_pt {t l q : ι → ℕ} (hq : PT R x (fun i => field (q i)))
    (ht : PT R x (fun i => ticks (t i))) (hl : PT R x (fun i => ticks (l i))) :
    PT R x (fun i => field (Upper.slots (q i) (t i) (l i))) := by
  have two := PT.const hq.input (field 2)
  have f := two.mulNat (hq.divNat ht.powTwo)
  have g := f.mulNat ((hl.powTwo.mulNat hl.powTwo).eq (z := fun i => field ((2^l i)^2))
    (fun i => by simp only [pow_two]))
  exact (g.mulNat (fourth (ht.countNat.addNat (b := fun _ => 1) (PT.const ht.input _)))).mulNat
    (fourth (hl.countNat.addNat (b := fun _ => 1) (PT.const ht.input _)))

theorem capacity_pt {t l q : ι → ℕ} (hq : PT R x (fun i => field (q i)))
    (ht : PT R x (fun i => ticks (t i))) (hl : PT R x (fun i => ticks (l i))) :
    PT R x (fun i => field (Upper.capacity (q i) (t i) (l i))) :=
  (PT.const hq.input (field 2)).mulNat ((slots_pt hq ht hl).addNat
    ((PT.const hq.input (field 2)).mulNat
      (slots_pt hq (tick_add ht (b := fun _ => 1) (PT.const ht.input _)) hl)))

variable {j : (i : ι) → Source (m i)}

theorem height_pt (hm : PT R x (fun i => ticks (m i)))
    (hj : PT R x (fun i => source (j i))) :
    PT R x (fun i => ticks (m i - (j i).1.val/2)) :=
  (hm.countNat.subNat (hj.left.countNat.divNat (b := fun _ => 2)
    (PT.const hm.input _))).ticksNat (hm.count_bound.mono fun _ => Nat.sub_le _ _)

theorem selected_pt {d : (i : ι) → Fin (Full.cap (m i))} {r : (i : ι) → RawRole (m i) (d i)}
    (ha : PT R x (fun i => ticks (m i-(d i).val/2))) (hr : PT R x (fun i => role (r i))) :
    PT R x (fun i => field (RawRole.allocation (GridFit.family (m i)) (r i)).selected) := by
  apply Single.bySum hr
  · intro κ ix t e _
    exact (ha.powTwo.pull ix).eq (by intro i; dsimp; rw [e]; rfl)
  · intro κ ix t e ht
    apply Single.bySum ht
    · intro τ iy l el hl
      exact ((ha.powTwo.pull (ix ∘ iy)).divNat hl.powTwo).eq (by intro i; dsimp; rw [e,el]; rfl)
    · intro τ iy l el hl
      have q := ha.powTwo.pull (ix ∘ iy)
      exact ((q.divNat hl.right.powTwo).minNat (capacity_pt q hl.left hl.right)).eq
        (by intro i; dsimp; rw [e,el]; rfl)

theorem allocation_pt (hm : PT R x (fun i => ticks (m i)))
    (hj : PT R x (fun i => source (j i))) (hb : Bound R (fun i => 2^m i)) :
    PT R x (fun i => ticks (LayerPlan.budget (j i)).selected) ∧
    PT R x (fun i => ticks (LayerPlan.budget (j i)).excess) := by
  have a := height_pt hm hj
  have v := selected_pt (r := fun i => (j i).2) a hj.right
  refine ⟨v.ticksNat (hb.mono fun i => (LayerPlan.budget (j i)).within.trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))),?_⟩
  unfold Allocation.excess
  simp only [← Nat.log2_eq_log_two]
  exact (a.countNat.subNat v.logNat).ticksNat (a.count_bound.mono fun _ => Nat.sub_le _ _)

end
end IntervalSums.Machine.GramLP
