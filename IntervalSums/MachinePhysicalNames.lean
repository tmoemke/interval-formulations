/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePhysicalDecode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Generating the complete descriptor table from a pivot mask -/
namespace IntervalSums.Machine.Physical
open Comparison Comparison.Pivot Comparison.Pivot.Band Anchor.Subdivision
open Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {ι : Type} {R a D d f s b U : ι → ℕ} {x : ι → Machine.Tape}
    {c : ι → Slice.Rational.Cell}
open Anchor Slice.Rational Single
variable {K : (i : ι) → Key (a i) (s i)} {w : (i : ι) → Proposal (D i) (s i) (b i)}
local notation "selected" => fun i => Anchor.Search.Requests.kept (perfect (a i)) (Subtype.val (K i))


theorem descriptors_pt (hc : PT R x (fun i => Cells.code (c i)))
    (ha : PT R x (fun i => ticks (a i))) (hD : PT R x (fun i => ticks (D i)))
    (hd : PT R x (fun i => ticks (d i))) (hf : PT R x (fun i => ticks (f i)))
    (hs : PT R x (fun i => ticks (s i))) (hb : PT R x (fun i => ticks (b i)))
    (hk : PT R x (fun i => mask (K i).val)) (h : Room R a D s b U)
    (hp : ∀ i, 0 < D i) (hg : ∀ i, 0 < s i → 2^a i ≤ s i*2^b i)
    (hw : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => table (nameData (c i) (K i))
      (descriptors (c i) (K i) (D i) (d i) (f i) (b i) (hp i) (hg i)).data) := by
  apply image_pt (proposals_pt ha hD hs hb h hp) (fun _ => data_inj ..)
  intro κ ix t y ht hy hv
  exact decode_pt (ha := hy.comp (ha.pull ix)) (hD := hy.comp (hD.pull ix))
    (hy.comp (hd.pull ix)) (hy.comp (hf.pull ix)) (hy.comp (hc.pull ix)) (hy.comp (hk.pull ix))
    (hy.comp ((h.trees ha hs hb).pull ix)) hv
    (fun j => (List.mem_product.mp (ht j)).1)
    (fun j => (List.mem_product.mp (List.mem_product.mp (ht j)).2).1)
    (h.pivots.pull ix) (hw.pull ix) (fun j => hg (ix j))

end
end IntervalSums.Machine.Physical
