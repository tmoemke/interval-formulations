/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPFrameProduct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Names for frame and layer columns -/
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

section
variable {n m M : ℕ}

def slotKey (j : Source m) (p : SlotPlan n M j.1) : p.Entry (LayerPlan.budget j) → Tape :=
  Catalog.opt Physical.row

theorem slotKey_inj (j : Source m) (p : SlotPlan n M j.1) : Function.Injective (slotKey j p) :=
  Catalog.opt_inj Physical.row_inj

def layerKey (p : LayerPlan n m M) : p.Column → Tape :=
  Factor.key (sources m) (fun j => slotKey j (p j))

theorem layerKey_inj (p : LayerPlan n m M) : Function.Injective (layerKey p) :=
  Factor.key_inj _ (fun j => slotKey_inj j (p j))

def frameKey (q : FramePlan n m M 16) : q.Column → Tape :=
  Factor.key (finOrder 16) (fun b =>
    sigmaKey (physical m M).code (fun s => layerKey (q s b)))

theorem frameKey_inj (q : FramePlan n m M 16) : Function.Injective (frameKey q) :=
  Factor.key_inj _ (fun b => sigma_inj (physical m M).inj (fun s => layerKey_inj (q s b)))

end

structure Tables where
  rows : ∀ {n m M : ℕ} (j : Source m) (p : SlotPlan n M j.1), Input (p.Entry (LayerPlan.budget j))
  write : ∀ {ι : Type} {R n m M : ι → ℕ} {x : ι → Tape}
    {j : (i : ι) → Source (m i)} {p : (i : ι) → SlotPlan (n i) (M i) (j i).1},
    PT R x (fun i => ticks (m i)) → PT R x (fun i => ticks (M i)) →
    PT R x (fun i => source (j i)) → PT R x (fun i => Gate.slot (p i)) →
    FrameBudget R n m M → Bound R (fun i => 2^((p i).f+1)) →
    PT R x (fun i => table (slotKey (j i) (p i)) (rows (j i) (p i)).data)

namespace Tables
variable (h : Tables)

def layer {n m M : ℕ} (p : LayerPlan n m M) : Input p.Column :=
  Factor.order (sources m) fun j => h.rows j (p j)

def frame {n m M : ℕ} (q : FramePlan n m M 16) : Input q.Column :=
  Factor.order (finOrder 16) fun b =>
    ReaderData.sigmaOrder (physical m M).input (fun s => h.layer (q s b))

end Tables

variable {b : ι → Fin 16} {s : (i : ι) → PhysicalSeeds (m i) (M i)}
    {u : (i : ι) → (p i).Column} {v : (i : ι) → (q i).Column}

theorem slot_at (hm : PT R x (fun i => ticks (m i))) (hj : PT R x (fun i => source (j i)))
    (hu : PT R x (fun i => layerKey (p i) (u i))) :
    PT R x (fun i => slotKey (j i) (p i (j i)) (u i (j i))) :=
  atIndex (sources_pt hm) (fun _ => source_inj) hu hj

theorem layer_at (hb : PT R x (fun i => Catalog.fin (b i)))
    (hv : PT R x (fun i => frameKey (q i) (v i))) :
    PT R x (fun i => Frame.encode ((physical (m i) (M i)).code (v i (b i)).1)
      (layerKey (q i (v i (b i)).1 (b i)) (v i (b i)).2)) := by
  unfold frameKey at hv
  exact atIndex (l := fun _ => finOrder 16) (f := fun _ => Catalog.fin)
    (PT.const hv.input _) (fun _ => Catalog.fin_inj) hv hb

theorem seed_at (hs : PT R x (fun i => (physical (m i) (M i)).code (s i)))
    (hj : PT R x (fun i => source (j i))) :
    PT R x (fun i => (seeds (Upper.U (M i) (j i).1.val) (pos_U _ _)).code (s i (j i).1)) := by
  change PT R x (fun i => Catalog.vec (fun d => (seeds (Upper.U (M i) d.val) (pos_U _ _)).code)
    (s i)) at hs
  unfold Catalog.vec at hs
  exact hs.ordPos hj.left

end FrameData
end
end IntervalSums.Machine.GramLP
