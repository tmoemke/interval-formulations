/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapUniform
public import IntervalSums.MachineCommonTime

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Synchronizing a capacity-constrained recursion with a graph

The input graph has independent vertex and arc names. The original
rule payload is retained through the capacity expansion and through the
common-word product. The output also records each actual graph arc. -/
namespace IntervalSums.Adaptive.Cap
open CutCommonWord Machine Enumerate
open scoped Classical
noncomputable section

variable {V E S R A : Type} {H : Graph V E A} {n : ℕ} {G : Grammar S R A}
    {L : Layout G n} {P : Config n}

structure GraphBook (H : Graph V E A) where
  vs : Input V
  es : Input E
  vertex : V → Tape
  arc : E → Tape
  vertex_inj : Function.Injective vertex
  arc_inj : Function.Injective arc
  start : V → Bool
  final : V → Bool
  start_iff : ∀ u, start u = true ↔ H.initial u
  final_iff : ∀ u, final u = true ↔ H.final u

namespace GraphBook
variable (D : GraphBook H)

def node (u : V) := Frame.encode (D.vertex u) (Frame.encode [D.start u] [D.final u])

def edge (a : A → Tape) (e : E) := Frame.encode (D.arc e) (Frame.encode (D.vertex (H.src e))
  (Frame.encode (D.vertex (H.dst e)) (a (H.label e))))

def input (a : A → Tape) :=
  Frame.encode (table D.node D.vs.data) (table (D.edge a) D.es.data)

end GraphBook

private def enumeration {X : Type} {l : List X} (h : l.Nodup) : Input {x // x ∈ l} where
  data := l.attach
  nodup := by
    apply List.Nodup.of_map Subtype.val
    exact (List.attach_map_val (f := id) |>.trans (List.map_id _)).symm ▸ h
  complete := by simp

namespace Book
variable (B : Book L P) (D : GraphBook H)

def flag (x : S × Store P) : Bool := decide (x ∈ B.deck.roots)

def rawState (x : S × Store P) := Frame.encode (B.node x) [B.flag x]

def name (t : L.Rule P) := Frame.encode (B.arc t) (B.value t.val.1)

def rawRule (t : L.Rule P) :=
  Frame.encode (B.name t) (Frame.encode (B.node ((L.expand P).src t))
    (table (Listing.part B.node B.ak) ((L.expand P).parts t)))

def common : Common.Data where
  S := B.deck.Node
  T := B.deck.Arc
  A := A
  V := V
  E := E
  G := B.deck.grammar
  H := H
  ss := enumeration B.deck.nodup_nodes
  ts := enumeration B.deck.nodup_arcs
  vs := D.vs
  es := D.es
  state := B.node ∘ Subtype.val
  rule := B.name ∘ Subtype.val
  label := B.ak
  vertex := D.vertex
  arc := D.arc
  state_inj := B.node_inj.comp Subtype.val_injective
  rule_inj := fun _ _ h => Subtype.ext (B.arc_inj (frame_pair h).1)
  label_inj := B.ai
  vertex_inj := D.vertex_inj
  arc_inj := D.arc_inj
  root := B.flag ∘ Subtype.val
  start := D.start
  final := D.final
  root_iff := fun _ => decide_eq_true_iff
  start_iff := D.start_iff
  final_iff := D.final_iff

theorem state_table :
    table (B.common D).stateRow (B.common D).ss.data = table B.rawState B.deck.nodes := by
  exact congrArg rows (List.attach_map_val (l := B.deck.nodes) (f := B.rawState))

theorem rule_row (t : B.deck.Arc) : (B.common D).ruleRow t = B.rawRule t.val := by
  have he : (B.common D).part = Listing.part (B.node ∘ Subtype.val) B.ak := by
    funext p; cases p <;> rfl
  rw [Common.Data.ruleRow,he]
  change Frame.encode _ (Frame.encode _
    (table (Listing.part (B.node ∘ Subtype.val) B.ak) (B.deck.grammar.parts t))) = _
  rw [B.deck.part_column]
  rfl

theorem rule_table :
    table (B.common D).ruleRow (B.common D).ts.data = table B.rawRule B.deck.arcs := by
  unfold table
  apply congrArg rows
  refine Eq.trans ?_ (List.attach_map_val (f := B.rawRule))
  apply List.map_congr_left
  intro t _
  exact B.rule_row D t

theorem common_input :
    (B.common D).input = Frame.encode (D.input B.ak)
      (Frame.encode (table B.rawState B.deck.nodes) (table B.rawRule B.deck.arcs)) := by
  rw [Common.Data.input,B.state_table,B.rule_table]; rfl

end Book

end
end IntervalSums.Adaptive.Cap

namespace IntervalSums.Adaptive.Cap
open CutCommonWord Machine
noncomputable section

namespace Joint
variable (d : Common.Data)

def root (s : State d.S d.V) := d.root s.1 && d.start s.2.1 && d.final s.2.2

def listing : Listing (product d.H d.G) where
  nodes := d.allStates.data
  roots := d.allStates.data.filter (root d)
  arcs := d.allRules.data
  nodup_nodes := d.allStates.nodup
  nodup_roots := d.allStates.nodup.filter _
  nodup_arcs := d.allRules.nodup
  roots_iff s := by rw [List.mem_filter]; exact (and_iff_right (d.allStates.complete s)).trans (d.isRoot s)
  starts s _ := d.allStates.complete s
  arcs_iff t := iff_of_true (d.allRules.complete t) (d.allStates.complete _)
  closed _ _ s _ := d.allStates.complete s

theorem emitted : Listing.part d.tuple d.arc = d.emitted := by
  funext p; cases p <;> rfl
end Joint

namespace Book
variable {V E S R A : Type} {H : Graph V E A} {n : ℕ} {G : Grammar S R A}
    {L : Layout G n} {P : Config n} (B : Book L P) (D : GraphBook H)

def productList : Listing (product H B.deck.grammar) := Joint.listing (B.common D)

def productTape :=
  (B.productList D).sparse (B.common D).tuple (B.common D).productRule D.arc
    (fun t => B.value t.1.val.val.1)

theorem product_names :
    Function.Injective (B.common D).tuple ∧
    Function.Injective (B.common D).productRule ∧ Function.Injective D.arc :=
  ⟨(B.common D).tuple_inj,(B.common D).ruleRow_inj,D.arc_inj⟩
end Book
end
end IntervalSums.Adaptive.Cap
