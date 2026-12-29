/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPFrameReader

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Reading the joint tests for layers and frames -/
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

variable {p : (i : ι) → LayerPlan (n i) (m i) (M i)}
    {q : (i : ι) → FramePlan (n i) (m i) (M i) 16}
    {u : (i : ι) → (p i).Column} {v : (i : ι) → (q i).Column}

theorem Layer.read (hk : PT R x (fun i => ticks (k i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i)))
    (hb : FrameBudget R n m M) (hp : Layer R x p)
    (hu : PT R x (fun i => layerKey (p i) (u i))) :
    Ready R x (label) (fun i => (p i).read (u i)) := by
  classical
  have g := hb.layerStates.mono (fun i => LayerPlan.read_states (P := P i) (X := X i) (δ := δ i)
    (H := H i) (E := D i) (k := k i) (p i) (u i))
  refine Ready.allOf (B := fun i j => (p i j).read (LayerPlan.budget j) (u i j))
    (js := fun i => sources (m i)) (f := fun _ => source)
    (sources_pt hm) (fun _ => source_inj) g ?_
  intro κ ix y j hy hj
  have ht := hy.comp (hm.pull ix)
  have he := slot_at (p := fun i => p (ix i)) (u := fun i => u (ix i))
    ht hj (hy.comp (hu.pull ix))
  exact Access.read (hy.comp (hk.pull ix)) (hy.comp (hH.pull ix)) ht (hy.comp (hM.pull ix))
    (hb.pull ix) hj (hp.atSource ix y j hy hj) he

theorem Supports.read (hk : PT R x (fun i => ticks (k i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i)))
    (hb : FrameBudget R n m M) (hq : Supports R x q)
    (hv : PT R x (fun i => frameKey (q i) (v i))) :
    Ready R x (label) (fun i => (q i).read (v i)) := by
  classical
  have g := hb.frameStates.mono (fun i => FramePlan.read_states (P := P i) (X := X i) (δ := δ i)
    (H := H i) (E := D i) (k := k i) (q i) (v i))
  refine Ready.allOf (B := fun i b => (q i (v i b).1 b).read (v i b).2)
    (js := fun _ => finOrder 16) (f := fun _ => Catalog.fin)
    (PT.const hm.input _) (fun _ => Catalog.fin_inj) g ?_
  intro κ ix y b hy hcol
  have ht := layer_at (q := fun i => q (ix i)) (v := fun i => v (ix i))
    hcol (hy.comp (hv.pull ix))
  exact Layer.read (u := fun i => (v (ix i) (b i)).2) (hy.comp (hk.pull ix))
    (hy.comp (hH.pull ix)) (hy.comp (hm.pull ix)) (hy.comp (hM.pull ix)) (hb.pull ix)
    (hq.atLayer ix y b (fun i => (v (ix i) (b i)).1) hy hcol ht.left) ht.right

end IntervalSums.Machine.GramLP.FrameData
