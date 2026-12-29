/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPFrameSpec
public import IntervalSums.MachineSinglePhysical

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Reading a physical slot -/
namespace IntervalSums.Machine.GramLP.FrameData
open Single
open Flow.TreeGram.Automaton
open Signed.Gram

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K m M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

open Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.Uniform
open Comparison.Pivot.Band

variable {j : (i : ι) → Source (m i)}
    {p : (i : ι) → SlotPlan (n i) (M i) (j i).1}
    {u : (i : ι) → (p i).Entry (LayerPlan.budget (j i))}

theorem Access.read (hk : PT R x (fun i => ticks (k i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i)))
    (hb : FrameBudget R n m M) (hj : PT R x (fun i => source (j i)))
    (hp : Access R x j p) (hu : PT R x (fun i => slotKey (j i) (p i) (u i))) :
    Ready R x (label) (fun i => (p i).read (LayerPlan.budget (j i)) (u i)) := by
  unfold slotKey at hu
  apply Ready.byOption hu
  · intro κ ix eq
    simp only [eq,SlotPlan.read,ite_self]
    exact Ready.fixed (r := fun _ => 1) (PT.const (hu.pull ix).input _)
  intro κ ix v eq hv
  simp only [eq,SlotPlan.read]
  have hs := (allocation_pt hm hj hb.depth).1
  apply Ready.choose ((hs.countNat.decNatEq (PT.const hs.input (field 0))).pull ix)
  · exact Ready.fixed (r := fun _ => 1) (PT.const hv.input _)
  have a := hp.data.pull ix
  unfold Gate.slot at a
  exact Ready.reader (v := v) (p := fun i => (p (ix i)).loc)
    (t := fun i => (p (ix i)).seed) (T := fun i => (p (ix i)).coord)
    (hk.pull ix) (hH.pull ix) a.left a.right.left a.right.right.left
    (fun l y j hy ht => hp.coord (ix ∘ l) y j hy ht)
    ((height_pt hm hj).pull ix) ((d_pt hM hj.left).pull ix)
    a.right.right.right.left a.right.right.right.right.left
    ((u_pt hM hj.left).pull ix) a.right.right.right.right.right hv
    (hp.seed.pull ix) ((hb.one j).pivots.pull ix) (hp.width.pull ix)
    (row_bound (u := v) (fun i h => (perfect_scale (LayerPlan.budget (j (ix i))) h).enough)
      ((hb.one j).walk.pull ix))

end IntervalSums.Machine.GramLP.FrameData
