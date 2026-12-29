/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSinglePoints

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Looking up a monotone boundary count in a sorted finite set -/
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

theorem threshold_pt (hS : PT R x (fun i => table ratField ((S i).sort (· ≤ ·))))
    (hv : PT R x (fun i => Catalog.sorted (v i))) (hw : PT R x (fun i => ratField (w i))) :
    PT R x (fun i => ticks (Rational.threshold (v i) (w i))) := by
  have he := (hS.notMemRows hw (fun _ => Codec.rat.injective)).iffBit
    (q := fun i => w i ∉ S i) (by simp)
  apply he.split
  · let ix := fun i : {i // ScalePT.bit (w i ∉ S i) = false} => i.1
    have hm (i) : w (ix i) ∈ S (ix i) := by
      exact not_not.mp ((ScalePT.bit_false _).mp i.property)
    let idx := fun i => ((S (ix i)).orderIsoOfFin rfl).symm ⟨w (ix i),hm i⟩
    unfold table at hS
    have a := (hS.index hw).eq
      (z := fun i => ticks (((S i).sort (· ≤ ·)).idxOf (w i))) (fun i => by
        rw [idxOf_encode _ (fun _ _ h => (show Function.Injective ratField from Codec.rat.injective) h)])
    unfold Catalog.sorted Catalog.vec at hv
    exact ((hv.pull ix).finIndex (v := idx) (a.pull ix)).eq
      (fun i => by dsimp only [Rational.threshold]; rw [dif_pos (hm i)]; rfl)

  · exact (PT.const (hw.input.pull Subtype.val) (ticks 0)).eq (by
      intro i
      rw [Rational.threshold,dif_neg ((ScalePT.bit_true _).mp i.property)])

theorem consistent_pt (hS : PT R x (fun i => table ratField ((S i).sort (· ≤ ·))))
    (hv : PT R x (fun i => Catalog.sorted (v i))) (hj : PT R x (fun i => ticks (k i)))
    (hw : PT R x (fun i => ratField (w i))) :
    TestsPT R x (fun i => Rational.consistent (v i) (k i) (w i)) := by
  let ix := fun j : StepIndex (fun i => (S i).sort (· ≤ ·)) => j.1
  have y := hS.localInput
  have q := threshold_pt (y.right.comp (hS.pull ix)) (y.right.comp (hv.pull ix)) y.left
  have p := Cells.iff_pt ((y.right.comp (hw.pull ix)).ltRat y.left)
    ((y.right.comp (hj.countNat.pull ix)).ltNat q.countNat)
  exact (hS.everyRows (fun i r => w i < r ↔ k i < Rational.threshold (v i) r) p.truth).iffBit
    (by simp [Rational.consistent])

theorem first_ico (l r : ℕ) :
    first (Finset.Ico l r) = if l < r then l else 0 := by
  by_cases h : l < r
  · have hm : l ∈ Finset.Ico l r := Finset.mem_Ico.mpr ⟨le_rfl,h⟩
    rw [first,dif_pos ⟨l,hm⟩,if_pos h]
    exact le_antisymm (Finset.min'_le _ _ hm) (Finset.mem_Ico.mp (Finset.min'_mem _ _)).1
  · simp [first,Finset.Ico_eq_empty_of_le (le_of_not_gt h),h]

theorem readCell_pt (hS : PT R x (fun i => table ratField ((S i).sort (· ≤ ·))))
    (hv : PT R x (fun i => Catalog.sorted (v i))) (hc : PT R x (fun i => Cells.code (c i)))
    (hk : PT R x (fun i => ticks (k i))) :
    PT R x (fun i => ticks (Rational.readCell (v i) (c i)).card) ∧
    PT R x (fun i => ticks (first (Rational.readCell (v i) (c i)))) ∧
    PT R x (fun i => [decide (k i ∈ Rational.readCell (v i) (c i))]) := by
  unfold Cells.code at hc
  have l := threshold_pt hS hv hc.left
  have r := threshold_pt hS hv (hc.left.addRat hc.right)
  refine ⟨(tick_sub r l).eq ?_, ((l.countNat.ltNat r.countNat).ite l (PT.const hv.input
    (ticks 0))).eq ?_, ((l.countNat.decNatLe hk.countNat).decAnd
      (hk.countNat.ltNat r.countNat)).eq ?_⟩
  · intro i
    rw [Rational.readCell,Nat.card_Ico]
  · intro i
    simp [Rational.readCell,first_ico,apply_ite ticks]
  · intro i
    simp [Rational.readCell]

end IntervalSums.Machine.Single.Names
