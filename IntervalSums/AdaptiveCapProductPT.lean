/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapCommon

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Compiling the sparse common-word product
Every step receives only the encoded original grammar and graph. The
product printer uses the explicit list of reachable capacity records. -/
namespace IntervalSums.Adaptive.Cap
open CutCommonWord Machine
open scoped Classical
noncomputable section

set_option maxHeartbeats 800000
variable {ι : Type} {q n : ι → ℕ} {x : ι → Tape}

namespace Joint
variable {d : ι → Common.Data}

theorem nodes_pt {l : (i : ι) → List (State (d i).S (d i).V)}
    (h : PT q x (fun i => table (d i).productState (l i))) :
    PT q x (fun i => table (d i).tuple (l i)) :=
  (h.tabulate (fun i => (d i).tuple) h.localInput.left.left).eq (by intro; rfl)

theorem roots_pt (h : PT q x (fun i => (d i).output)) :
    PT q x (fun i => table (d i).tuple (listing (d i)).roots) :=
  nodes_pt (h.left.filterRows (fun i => root (d i)) h.left.localInput.left.right)

end Joint

namespace Book
variable {S R A V E : ι → Type} {H : (i : ι) → Graph (V i) (E i) (A i)}
    {G : (i : ι) → Grammar (S i) (R i) (A i)}
    {L : (i : ι) → Layout (G i) (n i)} {P : (i : ι) → Config (n i)}
    {B : (i : ι) → Book (L i) (P i)} {D : (i : ι) → GraphBook (H i)}

theorem raw_states_pt (h : PT q x (fun i => (B i).output)) :
    PT q x (fun i => table (B i).rawState (B i).deck.nodes) := by
  have a := h.left
  have z := a.localInput
  let l := fun i => (B i).deck.nodes
  let ix := fun j : StepIndex l => j.1
  have hs := z.right.comp (h.right.left.pull ix)
  have no := hs.notMemRows (a := record l) z.left (fun j => (B j.1).node_inj)
  have tag := no.ite (PT.const z.input [false]) (PT.const z.input [true])
  apply a.tabulate (fun i => (B i).rawState)
  apply (z.left.pair tag).eq
  intro j
  simp only [rawState,flag,ix,ScalePT.bit_true]
  by_cases e : record (fun i => (B i).deck.nodes) j ∈ (B j.1).deck.roots <;> simp [l,e]

theorem raw_rules_pt (h : PT q x (fun i => (B i).output)) :
    PT q x (fun i => table (B i).rawRule (B i).deck.arcs) := by
  have a := h.right.right
  have z := a.localInput.left
  exact a.tabulate (fun i => (B i).rawRule)
    ((z.left.pair z.right.left).pair z.right.right)

theorem common_pt (hp : PT q x (fun i => (B i).output))
    (hg : PT q x (fun i => (D i).input (B i).ak)) :
    PT q x (fun i => ((B i).common (D i)).input) :=
  (hg.pair ((raw_states_pt hp).pair (raw_rules_pt hp))).eq (fun _ => (common_input ..).symm)

theorem product_output_pt (h : PT q x (fun i => ((B i).common (D i)).output)) :
    PT q x (fun i => (B i).productTape (D i)) := by
  let d := fun i => (B i).common (D i)
  have ss := Joint.nodes_pt h.left
  have rr := Joint.roots_pt h
  have ts := h.right
  have z := ts.localInput.left
  let f := fun i => Listing.column (product (H i) (B i).deck.grammar)
    (d i).tuple (d i).productRule (D i).arc (fun t => (B i).value t.1.val.val.1)
  have hc : PT q x (fun i => table (f i) (d i).allRules.data) := by
    apply ts.tabulate f
    apply (z.pair (z.left.right.pair z.right)).eq
    intro j
    let u := record (fun i => (d i).allRules.data) j
    change _ = Frame.encode _ (Frame.encode _ (Frame.encode _
      (table (Listing.part (d j.1).tuple (d j.1).arc)
      ((product (d j.1).H (d j.1).G).parts u))))
    rw [Joint.emitted]
    rfl
  exact ss.pair (rr.pair hc)

/-- The arity bound concerns the original recursive rule. Product
letters and all rule payloads are explicit in the output. -/
theorem product_pt (r : ℕ) (h : PT q x (fun i => (B i).input))
    (p : Bound q (fun i => 2 ^ bits (P i)))
    (hg : PT q x (fun i => (D i).input (B i).ak))
    (hl : ∀ i t, ((B i).deck.grammar.parts t).length ≤ r) :
    PT q x (fun i => (B i).productTape (D i)) :=
  product_output_pt (Common.pt (r := r) (common_pt (expanded_pt h p) hg) hl)

end Book
end
end IntervalSums.Adaptive.Cap
