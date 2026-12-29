/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCommonPlans

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Input and output of the common word construction

Names are framed binary strings. Rules preserve their original name,
the product source and the entire list of emitted child occurrences
or arc names. A state carries its root flag.
-/

namespace IntervalSums.Machine

theorem PT.sigmaTable {ι : Type} {R : ι → Nat} {x : ι → Tape}
    {A : ι → Type} {D : (i : ι) → A i → Type}
    {l : (i : ι) → List (A i)} {key : (i : ι) → A i → Tape}
    (h : PT R x (fun i => table (key i) (l i)))
    (f : (i : ι) → ((a : A i) × D i a) → Tape)
    (g : (i : ι) → (a : A i) → List (D i a))
    (hbody : PT (fun j : StepIndex l => R j.1)
      (fun j => Frame.encode (key j.1 (record l j)) (x j.1))
      (fun j => table (fun b => f j.1 ⟨record l j,b⟩) (g j.1 (record l j)))) :
    PT R x (fun i => table (f i) ((l i).sigma (g i))) := by
  apply (h.collect (fun i a => table (fun b => f i ⟨a,b⟩) (g i a)) hbody).eq
  intro i
  rw [List.sigma,table_flatMap]
  simp only [table,List.map_map,Function.comp_def]

namespace Common.Data
open CutCommonWord
variable (d : Data)

def part : d.S ⊕ d.A → Tape
  | .inl s => Frame.encode [false] (d.state s)
  | .inr a => Frame.encode [true] (d.label a)

def tuple (s : State d.S d.V) :=
  Frame.encode (d.state s.1) (Frame.encode (d.vertex s.2.1) (d.vertex s.2.2))

def emitted : State d.S d.V ⊕ d.E → Tape
  | .inl s => Frame.encode [false] (d.tuple s)
  | .inr e => Frame.encode [true] (d.arc e)

def row (ps : List (d.S ⊕ d.A)) (u : d.V) (p : Plan d.H ps u) :=
  Frame.encode (d.vertex (endAt d.H ps u p)) (table d.emitted (emit d.H ps u p))

def paths (ps : List (d.S ⊕ d.A)) (u : d.V) := table (d.row ps u) (d.plans ps u)

def node (u : d.V) :=
  Frame.encode (d.vertex u) (Frame.encode [d.start u] [d.final u])

def edge (e : d.E) := Frame.encode (d.arc e) (Frame.encode (d.vertex (d.H.src e))
  (Frame.encode (d.vertex (d.H.dst e)) (d.label (d.H.label e))))

def nodes := table d.node d.vs.data
def edges := table d.edge d.es.data
def graph := Frame.encode d.nodes d.edges

def stateRow (s : d.S) := Frame.encode (d.state s) [d.root s]
def ruleRow (t : d.T) :=
  Frame.encode (d.rule t) (Frame.encode (d.state (d.G.src t)) (table d.part (d.G.parts t)))

def input := Frame.encode d.graph
  (Frame.encode (table d.stateRow d.ss.data) (table d.ruleRow d.ts.data))

def productState (s : State d.S d.V) :=
  Frame.encode (d.tuple s) [d.root s.1 && d.start s.2.1 && d.final s.2.2]

def productRule (t : Rule d.G d.H) :=
  Frame.encode (d.rule t.1) (Frame.encode (d.tuple ((product d.H d.G).src t))
    (table d.emitted ((product d.H d.G).parts t)))

def output := Frame.encode (table d.productState d.allStates.data)
  (table d.productRule d.allRules.data)

theorem isRoot (s : State d.S d.V) :
    (d.root s.1 && d.start s.2.1 && d.final s.2.2) = true ↔ (product d.H d.G).root s := by
  simp [product,d.root_iff,d.start_iff,d.final_iff,and_assoc]

end Common.Data
end IntervalSums.Machine
