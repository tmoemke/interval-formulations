/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldDirect
public import IntervalSums.MachineYieldBelow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The rational test for both endpoint records -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single TurnRead.Physical.Direct
open TurnRead.Physical.Build.Closed

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option quotPrecheck false
noncomputable section

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (Z i)]
    {z : (i : ι) → Z i} {w : ι → Bool}

local notation "label" => fun i (t : (p i).Tuple) => LPPT.tuple (p i).sk (p i).ak t

open Upper Upper.NamedKey Upper.NamedKey.GridFit
open Enumerate (Input)

variable {τ : (i : ι) → Tag (n i) (p i).m} {seed : (i : ι) → PhysicalSeeds (p i).m (M i)}

theorem directReady (hμ : ∀ i j, 0 ≤ (p i).μ j)
    {e : (i : ι) → PairRows (M i) (p i).P (p i).model (p i).μ (hμ i) (w i) (z i) (τ i)}
    (h : PT R x (fun i => (p i).input)) (hz : PT R x (fun i => (p i).address (z i)))
    (hw : PT R x (fun i => [w i])) (hM : PT R x (fun i => ticks (M i)))
    (hq : PT R x (fun i => (physical (p i).m (M i)).code (seed i)))
    (ht : PT R x (fun i => Yield.name (τ i)))
    (he : PT R x (fun i => (p i).rowKey (hμ i) (w i) (M i) (z i) (τ i) (e i)))
    (hr : Yield.Room R (fun i => (p i).m) M false) :
    Single.Ready R x (label) (fun i => Literal.rationalDirect (p i).P (p i).model
      (p i).μ (hμ i) (w i) (z i) (seed i) (τ i) (e i) (p i).F ((p i).atLevel (w i) (z i))
      ((p i).atLevel_eq (hμ i) (w i) (z i))) := by
  have hn := ScalarRaw.length (base_pt h)
  have hm := depth_pt 17 (inverse h)
  have hh := addressLevel hz
  have hH := planHeight h
  have hT : Coordinates R x (fun i => (p i).atLevel (w i) (z i)) := fun ix => chart h hw hz ix
  unfold Literal.rationalDirect Literal.pair
  refine Single.Ready.both (indicator hμ h hz hw hM.countNat ht hr.full) ?_
  unfold Yield.name at ht
  unfold Request.rowKey at he
  have hd := fun b => distance_pt (sel := fun i => (τ i).1) b hH hm hh
    ht.right.left (Yield.atSide ht.left b)
  have side (b : Bool) :=
    Yield.rawReady (P := fun i => (p i).P) (sk := fun i => (p i).sk) (ak := fun i => (p i).ak)
      (X := fun i => Ordinary.integerTable (p i).P (p i).model) (δ := fun i => ((p i).ε : ℝ)/8)
      (H := fun i => (p i).model.H) (D := fun i => Scale.digits (p i).ε)
      (fun i => Literal.computed_distance (p i).P (p i).model (z i) (τ i) b (p i).F)
      (fun i => Literal.computed_header (p i).P (p i).model (p i).μ (hμ i) (w i) (z i)
        (τ i) b (p i).F ((p i).atLevel (w i) (z i)) ((p i).atLevel_eq (hμ i) (w i) (z i)) (M i))
      (memory h) (addressCut (if b then 2 else 0) hn hz) hh hm hM (hd b) hT
      (Yield.atSide ht.right.right.right.right.left b) ht.right.right.right.right.right
      (Yield.atSeed hq (hd b)) (flags_get b he) hr (chartRoom (w := w) (z := z) hμ h _ _)
  exact Single.Ready.both (side false) (side true)

theorem directAux (g : Yield.Rows) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input))
    (hw : PT R x (fun i => [w i])) (hM : PT R x (fun i => ticks (M i)))
    (hr : Yield.Room R (fun i => (p i).m) M false) :
    Auxiliary R x p (fun i j => (p i).localSup (hμ i) (w i) (M i) (.inl j)) := by
  have ht := directList_pt g hμ h hw hM hr
  refine ⟨_,_,fun i => (p i).directKey_inj (hμ i) (w i) (M i),ht,Family.intro ht ?_⟩
  intro κ ix y j hy hj
  unfold Request.directKey sigmaKey pairKey at hj
  exact directReady (fun i => hμ (ix i)) (hy.comp (h.pull ix)) hj.left
    (hy.comp (hw.pull ix)) (hy.comp (hM.pull ix)) hj.right.left hj.right.right.left
    hj.right.right.right (hr.pull ix)
end
end IntervalSums.Machine.GramLP
