/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathChecks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The input interface for the layered graph generator

Arc names and endpoints are listed once. For each layer the base
table lists the availability bit and increments of each base edge.
The counter states and the expanded graph are generated separately.
-/
namespace IntervalSums.Machine.Path.Counter
open Enumerate (Input)
open CutLocal

structure Layout (V G C : Type) (N B n : Nat) where
  cs : Input C
  gs : Input G
  key : C → Tape
  node : V → Tape
  edge : G → Tape
  key_inj : Function.Injective key
  node_inj : Function.Injective node
  edge_inj : Function.Injective edge
  src : G → V
  dst : G → V
  check : Fin (n+1) → G → Bool
  inc : Fin n → G → C → Nat
  reward : Fin (n+1) → Edge G C N B → Rat

namespace Layout
variable {V G C : Type} {N B n : Nat} (a : Layout V G C N B n)

def endpoints := assoc a.edge (fun g => Frame.encode (a.node (a.src g)) (a.node (a.dst g))) a.gs.data

def checks := table (fun j => assoc a.edge (fun g =>
  Frame.encode [a.check j g] (increments a.cs.data (incAt (fun k => a.inc k g) j))) a.gs.data)
  (List.finRange (n+1))

def coords := table a.key a.cs.data
def input := Frame.encode a.coords (Frame.encode a.endpoints a.checks)

variable [Fintype C] [DecidableEq C]

def names := Counter.names N B a.cs a.gs a.node a.edge a.node_inj a.edge_inj
def edges := table a.names.edge a.names.order.data

def plan : Compile.Plan (V × State C N B) (Edge G C N B) n :=
  ⟨fun e => (a.src e.1,e.2.1),fun e => (a.dst e.1,e.2.2),a.names.node,a.names.edge,
    a.names.node_inj,a.names.edge_inj,a.names.order,
    fun j e => a.check j e.1 && valid j e.2.1 e.2.2 (fun k => a.inc k e.1),a.reward⟩

end Layout
variable {ι : Type} {R N B n : ι → Nat} {x : ι → Tape}
    {C G V : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (a : (i : ι) → Layout (V i) (G i) (C i) (N i) (B i) (n i))

/-- The caller of graph generation supplies a uniform computation
of one local signed reward. The context carries the original input,
a layer number and the name of the current expanded edge. -/
def Local (R : ι → Nat) (x : ι → Tape) : Prop :=
  ∀ {κ : Type} (ix : κ → ι) {y : κ → Tape}
    (j : (t : κ) → Fin (n (ix t)+1))
    (e : (t : κ) → Edge (G (ix t)) (C (ix t)) (N (ix t)) (B (ix t))),
    PT (R ∘ ix) y (x ∘ ix) →
    PT (R ∘ ix) y (fun t => ticks (j t).val) →
    PT (R ∘ ix) y (fun t => edgeName (a (ix t)).edge (a (ix t)).cs.data (e t)) →
    PT (R ∘ ix) y (fun t => ratField ((a (ix t)).reward (j t) (e t)))

end IntervalSums.Machine.Path.Counter
