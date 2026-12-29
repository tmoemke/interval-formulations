/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineForestBuild

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Listing the subdivision trees on tape -/
namespace IntervalSums.Machine.Physical.Forest
open Anchor Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Words.Dimensions
variable {ι : Type} {R n N : ι → ℕ} {x : ι → Machine.Tape} {l r : ι → Shape}

theorem step (h : PT R x (fun i => state (N i) (n i))) :
    PT R x (fun i => state (N i) (n i+1)) := by
  have hn := tick_add h.right.left (b := fun _ => 1) (PT.const h.input _)
  have leaves := Words.Lists.range_pt hn
  let ix := fun j : StepIndex (fun i => List.range (n i+1)) => j.1
  have z := leaves.localInput
  have a := leaves.mapRows (f := fun i => code (N i)) (fun _ => Shape.leaf)
    (leaf_code (z.right.comp (h.left.pull ix)) z.left)
  have b := h.right.right.depProduct h.right.right
  let iy := fun j : StepIndex (fun i => (trees (n i)).product (trees (n i))) => j.1
  have w := b.localInput
  have c := b.mapRows (f := fun i => code (N i)) (fun _ p => Shape.fork p.1 p.2)
    (fork_code (w.right.comp (h.left.pull iy)) w.left.left w.left.right)
  let ja := fun j : StepIndex (fun i => (List.range (n i+1)).map Shape.leaf) => j.1
  let jc := fun j : StepIndex (fun i => ((trees (n i)).product (trees (n i))).map
    (fun p => Shape.fork p.1 p.2)) => j.1
  have ha := a.filterRows (fun i t => decide (size t ≤ n i+1))
    (a.localInput.left.left.countNat.decNatLe (a.localInput.right.comp (hn.pull ja)).countNat)
  have hc := c.filterRows (fun i t => decide (size t ≤ n i+1 ∧ 0 < t.marks))
    ((c.localInput.left.left.countNat.decNatLe (c.localInput.right.comp (hn.pull jc)).countNat).decAnd
      ((PT.const c.localInput.input (field 0)).ltNat c.localInput.left.right.left.countNat))
  refine h.left.pair (hn.pair ((ha.append hc).eq ?_))
  intro i
  rw [trees,table_append]

theorem generate (hn : PT R x (fun i => ticks (N i))) (hb : Bound R (fun i => 2^N i)) :
    PT R x (fun i => table (code (N i)) (trees (N i))) := by
  let ix := fun j : (i : ι) × Fin (N i) => j.1
  have h0 : PT R x (fun i => state (N i) 0) := hn.pair (PT.const hn.input (Frame.encode (ticks 0) []))
  have hs := short (n := fun j : (i : ι) × Fin (N i) => j.2.val)
    (hn.count_bound.pull ix) (hb.pull ix) (fun j => j.2.isLt.le)
  exact (hn.iter (fun i => state (N i)) h0 (step (PT.id hs))).right.right

end
end IntervalSums.Machine.Physical.Forest
