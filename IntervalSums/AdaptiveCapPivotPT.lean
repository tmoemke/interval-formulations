/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapPivotRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Constructing all first-open states and actions
The offer at a scan position is obtained by an actual indexed tape read.
No operation is given any of the lists of possible pivots or decisions. -/
namespace IntervalSums.MixedPivot.Case
open Machine PivotOrder
noncomputable section
set_option maxHeartbeats 600000

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {D : ι → Case}

theorem stage_pt {p : (i : ι) → Pivot (D i).X (D i).B}
    (h : PT R x (fun i => (D i).input)) (g : PT R x (fun i => (D i).pivot (p i))) :
    PT R x (fun i => table (fun k => (D i).node (atScan (p i) k))
      (List.finRange ((p i).offers.length + 1))) := by
  have n := (offers_pt h g).size
  have ord := index_pt ((n.append (PT.const h.input (ticks 1))).eq
    (z := fun i => ticks ((p i).offers.length + 1)) (fun _ => ticks_append _ _))
  have z := ord.localInput
  have key := z.right.comp ((pivot_key_pt g).pull
    (fun j : StepIndex (fun i => (indices ((p i).offers.length + 1)).data) => j.1))
  exact ord.tabulate _ ((PT.const z.input [true]).pair (key.pair z.left))

theorem stages_pt (h : PT R x (fun i => (D i).input)) :
    PT R x (fun i => table (fun a => (D i).node (.inr a))
      (stages (D i).X (D i).es).data) := by
  have p := pivots_pt h
  let l := fun i => (pivots (D i).X (D i).es).data
  let ix := fun j : StepIndex l => j.1
  have z := p.localInput
  exact p.sigmaTable (D := fun _ a => Fin (a.offers.length+1))
    (fun i a => (D i).node (.inr a)) (fun _ a => List.finRange (a.offers.length+1))
    (stage_pt (p := record l) (z.right.comp (h.pull ix)) z.left)

theorem states_pt (h : PT R x (fun i => (D i).input)) :
    PT R x (fun i => table (D i).node (D i).states.data) := by
  have s := blocks_pt h
  have z := s.localInput.left
  have a := s.mapRows (f := fun i => (D i).node) (fun _ => Sum.inl)
    ((PT.const z.input [false]).pair z)
  apply (a.append (stages_pt h)).eq
  intro i
  simp only [states,PivotOrder.nodes,Single.sumOrder,table,List.map_append,rows_append,
    List.map_map,Function.comp_def]

theorem scan_pt {p : (i : ι) → Pivot (D i).X (D i).B}
    (h : PT R x (fun i => (D i).input)) (g : PT R x (fun i => (D i).pivot (p i))) :
    PT R x (fun i => table (fun a => (D i).raw (.inr (.inl ⟨p i,a⟩)))
      ((List.finRange (p i).offers.length).product binary.data)) := by
  have o := offers_pt h g
  have a := o.size.finRows.depProduct (bit_pt h.input)
  let l := fun i => (List.finRange (p i).offers.length).product binary.data
  let ix := fun j : StepIndex l => j.1
  have z := a.localInput
  have tag := z.right.comp (g.pull ix)
  have f := z.right.comp (o.pull ix)
  have o' := get_pt (k := fun j => (record l j).1) f z.left.left
  have row := tag.pair (z.left.left.countNat.pair (z.left.right.pair o'))
  exact a.tabulate _ ((PT.const z.input [true]).pair ((PT.const z.input [false]).pair row))

theorem scans_pt (h : PT R x (fun i => (D i).input)) :
    PT R x (fun i => table (fun a => (D i).raw (.inr (.inl a)))
      (scans (D i).X (D i).es).data) := by
  have p := pivots_pt h
  let l := fun i => (pivots (D i).X (D i).es).data
  let ix := fun j : StepIndex l => j.1
  have z := p.localInput
  exact p.sigmaTable (D := fun _ a => Fin a.offers.length × Bool)
    (fun i a => (D i).raw (.inr (.inl a)))
    (fun _ a => (List.finRange a.offers.length).product binary.data)
    (scan_pt (p := record l) (z.right.comp (h.pull ix)) z.left)

theorem rules_pt (h : PT R x (fun i => (D i).input)) :
    PT R x (fun i => table (D i).raw (D i).rules.data) := by
  have p := pivots_pt h
  have s := p.depProduct (es_pt h)
  have z := s.localInput.left
  have a := s.mapRows (f := fun i => (D i).raw) (fun _ => Sum.inl)
    ((PT.const z.input [false]).pair z)
  have v := p.localInput.left
  have b := p.mapRows (f := fun i => (D i).raw) (fun _ p => Sum.inr (Sum.inr p))
    ((PT.const v.input [true]).pair ((PT.const v.input [true]).pair v))
  apply (a.append ((scans_pt h).append b)).eq
  intro i
  simp only [rules,PivotOrder.actions,Single.sumOrder,ReaderData.prodOrder,table,List.map_append,
    rows_append,List.map_map,Function.comp_def]
  rfl

end
end IntervalSums.MixedPivot.Case
