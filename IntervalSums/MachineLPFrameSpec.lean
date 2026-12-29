/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPFrameKeys

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Addressing a compiled frame -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.Uniform
open Single Comparison.Pivot.Band
open Enumerate (Input)

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

variable {ι : Type} {R n m M : ι → ℕ} {x : ι → Tape}
    {j : (i : ι) → Source (m i)}
    {p : (i : ι) → LayerPlan (n i) (m i) (M i)}
    {q : (i : ι) → FramePlan (n i) (m i) (M i) 16}

namespace FrameData

structure Access (R : ι → ℕ) (x : ι → Tape) (j : (i : ι) → Source (m i))
    (z : (i : ι) → SlotPlan (n i) (M i) (j i).1) : Prop where
  data : PT R x (fun i => Gate.slot (z i))
  width : Bound R (fun i => 2^((z i).f+1))
  seed : PT R x (fun i => (seeds (Upper.U (M i) (j i).1.val) (pos_U _ _)).code (z i).seed)
  coord : Coordinates R x (fun i => (z i).coord)

structure Layer (R : ι → ℕ) (x : ι → Tape)
    (p : (i : ι) → LayerPlan (n i) (m i) (M i)) : Prop where
  atSource : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (j : (i : κ) → Source (m (ix i))),
    PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun i => source (j i)) →
    Access (R ∘ ix) y j (fun i => p (ix i) (j i))

structure Supports (R : ι → ℕ) (x : ι → Tape)
    (q : (i : ι) → FramePlan (n i) (m i) (M i) 16) : Prop where
  atLayer : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape)
    (b : κ → Fin 16) (s : (i : κ) → PhysicalSeeds (m (ix i)) (M (ix i))),
    PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun i => Catalog.fin (b i)) →
    PT (R ∘ ix) y (fun i => (physical (m (ix i)) (M (ix i))).code (s i)) →
    Layer (R ∘ ix) y (fun i => q (ix i) (s i) (b i))

theorem Tables.layer_pt (r : Tables)
    (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i)))
    (hb : FrameBudget R n m M) (h : Layer R x p) :
    PT R x (fun i => table (layerKey (p i)) (r.layer (p i)).data) := by
  letI : ∀ i j, Fintype ((p i j).Entry (LayerPlan.budget j)) :=
    fun i j => (p i j).alphabet _
  unfold layerKey Tables.layer
  refine allRows (sources_pt hm) (hb.layer p) ?_
  intro κ ix y j hy hj
  have g := h.atSource ix y j hy hj
  exact r.write (hy.comp (hm.pull ix)) (hy.comp (hM.pull ix)) hj g.data (hb.pull ix) g.width

theorem Tables.frame_pt (r : Tables)
    (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i)))
    (hb : FrameBudget R n m M) (h : Supports R x q) :
    PT R x (fun i => table (frameKey (q i)) (r.frame (q i)).data) := by
  letI : ∀ i b s, Fintype (q i s b).Column := fun i b s => (q i s b).alphabet
  unfold frameKey Tables.frame
  refine allRows (l := fun _ => finOrder 16) (f := fun _ => Catalog.fin)
    (PT.const hm.input _) (hb.frame q) ?_
  intro κ ix y b hy hcol
  refine PT.sigmaNames (l := fun i => (physical (m (ix i)) (M (ix i))).input)
    (hy.comp ((hb.seed_pt hm hM).pull ix)) ?_
  intro κ' l s z hz hs
  have g := hz.comp (hy.pull l)
  exact r.layer_pt (g.comp (hm.pull (ix ∘ l))) (g.comp (hM.pull (ix ∘ l))) (hb.pull (ix ∘ l))
    (h.atLayer (ix ∘ l) z (b ∘ l) s g (hz.comp (hcol.pull l)) hs)

end FrameData
end
end IntervalSums.Machine.GramLP
