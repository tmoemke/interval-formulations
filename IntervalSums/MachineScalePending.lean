/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleSlice
public import IntervalSums.MachineCatalogRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing the thresholds and pending marks

The full row at depth zero supplies the iteration length directly.
Larger offsets and thresholds stay in binary throughout the computation.
-/
namespace IntervalSums.Machine
open Enumerate Geometry Packets Words.Dimensions Words.Threshold

variable {ι : Type} {R n m e k d a v b : ι → ℕ} {x : ι → Tape}
    {tag : (i : ι) → Protocol.Tag (n i) (m i)}

theorem PT.tagTurns (h : PT R x (fun i => Catalog.tag (tag i))) :
    PT R x (fun i => ticks (tag i).2.2.val) := by
  unfold Catalog.tag pairKey at h
  exact h.right.right

theorem PT.tagFamily (p : Fin 96) (t : Fin 3)
    (h : PT R x (fun i => Catalog.tag (tag i))) :
    PT R x (fun i => ScalePT.family ((tag i).1 p t)) := by
  unfold Catalog.tag pairKey Catalog.contents Catalog.vec at h
  exact (h.left.finAt p).finAt t

theorem PT.markCount (h : PT R x (fun i => Catalog.tag (tag i)))
    (hk : PT R x (fun i => ticks (k i))) (hk' : ∀ i, k i < Full.cap (m i)) :
    PT R x (fun i => ticks (Full.resolution (m i) (k i) + 1)) := by
  have g := (h.tagFamily 0 0).fullRow (k := fun i => ⟨k i,hk' i⟩) hk
  unfold ScalePT.packed Catalog.vec at g
  exact g.size.eq (by intro i; simp [len])

theorem PT.tagOffset (he : PT R x (fun i => ticks (e i)))
    (hd : PT R x (fun i => ticks (d i))) (ha : PT R x (fun i => ticks (a i))) :
    PT R x (fun i => field (offset (e i) (d i) (a i))) :=
  (ha.countNat.modNat hd.powTwo).mulNat he.powTwo

theorem PT.markThreshold (hm : PT R x (fun i => ticks (m i)))
    (he : PT R x (fun i => ticks (e i))) (hk : PT R x (fun i => ticks (k i)))
    (hd : PT R x (fun i => ticks (d i))) (hb : PT R x (fun i => field (b i)))
    (hv : PT R x (fun i => ticks (v i))) :
    PT R x (fun i => field (Route.threshold (e i+d i-k i) (m i-k i/2) (b i) (v i))) := by
  have q := (tick_sub hm (Catalog.half_pt hk)).powTwo
  have width := (tick_sub (tick_add he hd) hk).powTwo
  have top := ((hv.countNat.mulNat width).addNat q).subNat
    (b := fun _ => 1) (PT.const hm.input _)
  exact (hb.mulNat width).addNat (top.divNat q)

theorem PT.markKeys (hm : PT R x (fun i => ticks (m i)))
    (he : PT R x (fun i => ticks (e i))) (hk : PT R x (fun i => ticks (k i)))
    (hd : PT R x (fun i => ticks (d i))) (hb : PT R x (fun i => field (b i)))
    (ht : PT R x (fun i => Catalog.tag (tag i))) (hk' : ∀ i, k i < Full.cap (m i)) :
    PT R x (fun i => table ticks
      (pendingAt (m i) (k i) (e i) (d i) (tag i).2.2.val (b i)).sort) := by
  have all := Words.Lists.range_pt (ht.markCount hk hk')
  let idx := fun j : StepIndex (fun i => List.range (Full.resolution (m i) (k i)+1)) => j.1
  have u := all.localInput
  have z := PT.markThreshold (u.right.comp (hm.pull idx)) (u.right.comp (he.pull idx))
    (u.right.comp (hk.pull idx)) (u.right.comp (hd.pull idx)) (u.right.comp (hb.pull idx)) u.left
  have start := he.tagOffset hd ht.tagTurns
  have inside := ((u.right.comp (start.pull idx)).ltNat z).decAnd
    (z.ltNat (u.right.comp ((start.addNat he.powTwo).pull idx)))
  have live := all.filterRows (fun i j => decide (
    offset (e i) (d i) (tag i).2.2.val < Route.threshold (e i+d i-k i) (m i-k i/2) (b i) j ∧
    Route.threshold (e i+d i-k i) (m i-k i/2) (b i) j <
      offset (e i) (d i) (tag i).2.2.val + 2^e i)) inside
  apply ((hd.countNat.decNatEq (m := fun _ => 0) (PT.const hd.input _)).ite all live).eq
  intro i
  simp only [pendingAt,Route.inside,decide_eq_true_eq]
  split
  · rw [Finset.sort_range]
  · rw [← ScalePT.filter_sort,Finset.sort_range]

end IntervalSums.Machine
