/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldField
public import IntervalSums.MachineSingleChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Compiling the indicator of one output tag -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single TurnRead.Physical.Direct

set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
noncomputable section

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (Z i)]
    {z : (i : ι) → Z i} {w : ι → Bool} {τ : (i : ι) → Tag (n i) (p i).m}

local notation "label" => fun i (t : (p i).Tuple) => LPPT.tuple (p i).sk (p i).ak t

theorem indicator (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input)) (hz : PT R x (fun i => (p i).address (z i)))
    (hw : PT R x (fun i => [w i])) (hM : PT R x (fun i => field (M i)))
    (ht : PT R x (fun i => Yield.name (τ i)))
    (hb : Bound R (fun i => 2^(2^(p i).m))) :
    Single.Ready R x (label) (fun i => Literal.indicator (p i).F (z i)
      ((p i).atLevel (w i) (z i)) (M i) (τ i)) := by
  have hn := ScalarRaw.length (base_pt h)
  have hc := addressCut 1 hn hz
  have hu := fun b : Bool => addressCut (if b then 2 else 0) hn hz
  have hm := depth_pt 17 (inverse h)
  have hh := addressLevel hz
  have hH := planHeight h
  have hT : Coordinates R x (fun i => (p i).atLevel (w i) (z i)) := fun ix => chart h hw hz ix
  unfold Yield.name at ht
  have hsel := Yield.atSide ht.left
  have hs := Yield.atSide ht.right.right.right.right.left
  have hv := ht.right.right.right.right.right
  have hq := ht.right.left
  have hl := bands_pt (sel := fun i => (τ i).1) hH hm hh hq hsel
  have hd := fun b => distance_pt (sel := fun i => (τ i).1) b hH hm hh hq (hsel b)
  unfold Literal.indicator Literal.reader Literal.spans Literal.picks Literal.counts Literal.pair
  refine Ready.both (Ready.spanTest hc hh hv) (Ready.both ?_
    (Ready.both (Ready.turnTest hc hh (Catalog.cap_pt hm) hq)
      (Ready.both ?_ (Ready.both (Ready.bucketTest hc hh hl ht.right.right.left) ?_))))
  · exact Ready.both (Ready.spanTest (hu false) hh (hs false))
      (Ready.spanTest (hu true) hh (hs true))
  · exact Ready.both (Ready.choiceTest false hH hc hh (hu false) hT hm hM (hs false) hv hq (hsel false))
      (Ready.choiceTest true hH hc hh (hu true) hT hm hM (hs true) hv hq (hsel true))
  · have room := fun b => chartRoom (z := z) (w := w) hμ h
      (fun i => (τ i).2.2.2.2.1 b) (fun i => (τ i).2.2.2.2.2)
    exact Ready.both
      (Ready.rawTest (memory h) (hu false) hh hT hm hM (hd false) (hs false) hv
        (Yield.atSide ht.right.right.right.left false) hb (room false))
      (Ready.rawTest (memory h) (hu true) hh hT hm hM (hd true) (hs true) hv
        (Yield.atSide ht.right.right.right.left true) hb (room true))

end
end IntervalSums.Machine.GramLP
