/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathEdges
public import IntervalSums.CutCommonWord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Listing the product recursion for a common word

At a child part the exit vertex is unrestricted. A letter can use
exactly the arcs with the current source and the prescribed label.
The enumeration keeps parallel arcs distinct and uses one empty plan
at every vertex when there are no parts.
-/

namespace IntervalSums.Machine.Common
open CutCommonWord
open Enumerate (Input)

structure Data where
  S : Type
  T : Type
  A : Type
  V : Type
  E : Type
  G : Grammar S T A
  H : Graph V E A
  ss : Input S
  ts : Input T
  vs : Input V
  es : Input E
  state : S → Tape
  rule : T → Tape
  label : A → Tape
  vertex : V → Tape
  arc : E → Tape
  state_inj : Function.Injective state
  rule_inj : Function.Injective rule
  label_inj : Function.Injective label
  vertex_inj : Function.Injective vertex
  arc_inj : Function.Injective arc
  root : S → Bool
  start : V → Bool
  final : V → Bool
  root_iff : ∀ s, root s = true ↔ G.root s
  start_iff : ∀ u, start u = true ↔ H.initial u
  final_iff : ∀ u, final u = true ↔ H.final u

namespace Data
variable (d : Data)

def matchesArc (u : d.V) (a : d.A) (e : d.E) :=
  (d.vertex (d.H.src e) == d.vertex u) && (d.label (d.H.label e) == d.label a)

theorem matches_iff (u : d.V) (a : d.A) (e : d.E) :
    d.matchesArc u a e = true ↔ d.H.src e = u ∧ d.H.label e = a := by
  simp [matchesArc,d.vertex_inj.eq_iff,d.label_inj.eq_iff]

def matching (u : d.V) (a : d.A) : List {e // d.H.src e = u ∧ d.H.label e = a} :=
  (d.es.data.filter (d.matchesArc u a)).attachWith _
    (fun e he => (d.matches_iff u a e).mp (List.mem_filter.mp he).2)

theorem matching_map (u : d.V) (a : d.A) :
    (d.matching u a).map Subtype.val = d.es.data.filter (d.matchesArc u a) :=
  List.attachWith_map_subtype_val _

theorem matching_nodup (u : d.V) (a : d.A) : (d.matching u a).Nodup := by
  apply List.Nodup.of_map Subtype.val
  rw [matching_map]
  exact d.es.nodup.filter _

theorem matching_complete (u : d.V) (a : d.A) (e) : e ∈ d.matching u a := by
  rw [matching,List.mem_attachWith,List.mem_filter,matches_iff]
  exact ⟨d.es.complete _,e.property⟩

def plans : (ps : List (d.S ⊕ d.A)) → (u : d.V) → List (Plan d.H ps u)
  | [], _ => [()]
  | .inl _ :: ps, _ => d.vs.data.sigma fun v => plans ps v
  | .inr a :: ps, u => (d.matching u a).sigma fun e => plans ps (d.H.dst e.val)

theorem plans_nodup (ps : List (d.S ⊕ d.A)) (u : d.V) : (d.plans ps u).Nodup := by
  induction ps generalizing u with
  | nil => exact List.nodup_singleton _
  | cons z ps ih =>
    cases z with
    | inl s => exact d.vs.nodup.sigma (fun v => ih v)
    | inr a => exact (d.matching_nodup u a).sigma (fun e => ih (d.H.dst e.val))

theorem plans_complete (ps : List (d.S ⊕ d.A)) (u : d.V) (p) : p ∈ d.plans ps u := by
  induction ps generalizing u with
  | nil => cases p; exact List.mem_singleton_self _
  | cons z ps ih =>
    cases z with
    | inl s =>
      obtain ⟨v,q⟩ := p
      exact List.mem_sigma.mpr ⟨d.vs.complete v,ih v q⟩
    | inr a =>
      obtain ⟨e,q⟩ := p
      exact List.mem_sigma.mpr ⟨d.matching_complete u a e,ih (d.H.dst e.val) q⟩

def allStates : Input (State d.S d.V) :=
  ⟨d.ss.data.product (d.vs.data.product d.vs.data),
    d.ss.nodup.product (d.vs.nodup.product d.vs.nodup),
    fun ⟨_,_,_⟩ => List.mem_product.mpr ⟨d.ss.complete _,List.mem_product.mpr
      ⟨d.vs.complete _,d.vs.complete _⟩⟩⟩

def allRules : Input (Rule d.G d.H) :=
  ⟨d.ts.data.sigma (fun t => d.vs.data.sigma (fun u => d.plans (d.G.parts t) u)),
    d.ts.nodup.sigma (fun _ => d.vs.nodup.sigma (fun _ => d.plans_nodup _ _)),
    fun ⟨_,_,_⟩ => List.mem_sigma.mpr ⟨d.ts.complete _,List.mem_sigma.mpr
      ⟨d.vs.complete _,d.plans_complete _ _ _⟩⟩⟩

end Data
end IntervalSums.Machine.Common
