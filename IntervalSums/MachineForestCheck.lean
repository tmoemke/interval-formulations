/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineForestTables
public import IntervalSums.MachinePhysicalRoom
public import IntervalSums.MachineRatPTPower

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Checking the subdivision constraints at every occupied level -/
namespace IntervalSums.Machine.Physical.Forest
open Anchor Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Words.Dimensions
variable {ι : Type} {R n N : ι → ℕ} {x : ι → Machine.Tape} {l r : ι → Shape}

variable {a s D j t : ι → ℕ}

theorem split_pt (ha : PT R x (fun i => ticks (a i))) (hs : PT R x (fun i => ticks (s i)))
    (hd : PT R x (fun i => ticks (D i))) (hj : PT R x (fun i => ticks (j i)))
    (ht : PT R x (fun i => ticks (t i))) :
    TestsPT R x (fun i => SplitLevel (2^a i) (s i) (D i) (j i) (t i)) := by
  have z := ht.countNat.decNatEq (m := fun _ => 0) (PT.const ht.input _)
  have f := ha.powTwo.divNat ht.countNat
  have g := (GramLP.fourth hd.countNat).ltNat f
  have e := Words.Threshold.tick_sub hd (b := fun _ => 1) (PT.const hd.input _)
  have w := hj.powTwo.natRat.ltRat (f.natRat.powRat e)
  apply ((ht.countNat.decNatLe hs.countNat).decAnd (z.decOr (g.decAnd w))).truth.iffBit
  intro i
  rw [splitLevel_iff]
  norm_cast

theorem level_pt (hN : PT R x (fun i => ticks (N i))) (hj : PT R x (fun i => ticks (j i)))
    (hl : PT R x (fun i => code (N i) (l i))) (h : ∀ i, size (l i) ≤ N i) :
    PT R x (fun i => ticks ((l i).level (j i))) := by
  apply (hj.countNat.ltNat hN.countNat).split
  · apply (PT.const (hN.input.pull Subtype.val) (ticks 0)).eq
    intro i
    exact congrArg ticks (Shape.level_zero _ _ ((height_le _).trans
      ((show (l i).nodes ≤ N i by have := h i; unfold size at this; omega).trans
        (le_of_not_gt (of_decide_eq_false i.property))))).symm
  · let ix := fun i : {i // decide (j i < N i) = true} => i.val
    let k := fun i => (⟨j (ix i),of_decide_eq_true i.property⟩ : Fin (N (ix i)))
    have hh := hl.right.right.left.pull ix
    unfold profile vec at hh
    exact hh.ordPos (j := k) (hj.pull ix)

theorem valid (ha : PT R x (fun i => ticks (a i))) (hs : PT R x (fun i => ticks (s i)))
    (hd : PT R x (fun i => ticks (D i))) (hN : PT R x (fun i => ticks (N i)))
    (hl : PT R x (fun i => code (N i) (l i))) (hr : PT R x (fun i => code (N i) (r i)))
    (h : ∀ i, l i ∈ trees (N i)) (g : ∀ i, r i ∈ trees (N i)) :
    TestsPT R x (fun i => Shape.Valid (a i) (s i) (D i) (l i) (r i)) := by
  have eq := (tick_add hl.right.left hr.right.left).countNat.decNatEq hs.countNat
  have b := hN.everyRange (fun i k => SplitLevel (2^a i) (s i) (D i) k
    ((l i).level (a i+k) + (r i).level (a i+k))) (by
      intro κ ix u y _ hy hu
      have j := tick_add (hy.comp (ha.pull ix)) hu
      have V := hy.comp (hN.pull ix)
      exact split_pt (hy.comp (ha.pull ix)) (hy.comp (hs.pull ix)) (hy.comp (hd.pull ix)) hu
        (tick_add (level_pt V j (hy.comp (hl.pull ix)) (fun k => (mem_trees.mp (h (ix k))).1))
          (level_pt V j (hy.comp (hr.pull ix)) (fun k => (mem_trees.mp (g (ix k))).1))))
  apply (eq.truth.andBit b).iffBit
  intro i
  obtain ⟨hl,pl⟩ := mem_trees.mp (h i)
  obtain ⟨hr,pr⟩ := mem_trees.mp (g i)
  constructor
  · rintro ⟨e,z⟩
    refine (Shape.valid_iff ..).mpr ⟨e,pl,pr,fun k hk => z k ?_⟩
    have := Finset.mem_range.mp hk
    have := height_le (l i)
    have := height_le (r i)
    unfold size at *
    omega
  · exact fun v => ⟨v.1,fun k _ => v.2.2.2 k⟩

end
end IntervalSums.Machine.Physical.Forest
