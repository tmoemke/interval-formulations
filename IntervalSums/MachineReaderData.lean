/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineNamed
public import IntervalSums.MachineProductPT
public import IntervalSums.MachineRatPTSum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Input to the table builder

Each reader supplies its own transition table. A row is indexed by the
production label and the names of the child states in that same reader.
There are no pairs of readers or products of their coefficients in the
input. A missing transition has coefficient zero.
-/
namespace IntervalSums.Machine.ReaderData
open Named

abbrev Cell := Tape × Rat

structure Vertex where
  id : Tape
  final : Rat
  cells : List Cell

structure Rule where
  id : Tape
  src : Tape
  left : Option Tape
  right : Option Tape

abbrev Reader := List Vertex
abbrev Pair := Vertex × Vertex
abbrev Node := Tape × Bool
abbrev Group := Reader × Reader
abbrev Index := Node × Pair

structure Book where
  nodes : List Node
  rules : List Rule
  readers : List Reader

def vertex (v : Vertex) :=
  Frame.encode v.id (Frame.encode (ratField v.final) (table (pairKey id ratField) v.cells))
def rule (t : Rule) :=
  Frame.encode t.id (Frame.encode t.src (Frame.encode (child t.left) (child t.right)))
def node := pairKey (id : Tape → Tape) (fun b : Bool => [b])
def reader := table vertex
def pair := pairKey vertex vertex
def group := pairKey reader reader
def index := pairKey node pair
def input (b : Book) :=
  Frame.encode (table node b.nodes) (Frame.encode (table rule b.rules) (table reader b.readers))

def name (s : Tape) (p : Pair) := Frame.encode s (Frame.encode p.1.id p.2.id)
def key (t : Tape) (a b : Option Tape) := Frame.encode t (Frame.encode (child a) (child b))
def find (v : Vertex) (k : Tape) :=
  (v.cells.map fun c => if c.1 == k then c.2 else 0).sum

variable {ι : Type} {R : ι → Nat} {x y : ι → Tape} {v : ι → Vertex} {q : ι → Pair}

theorem find_pt (h : PT R x (fun i => vertex (v i))) (g : PT R x y) :
    PT R x (fun i => ratField (find (v i) (y i))) := by
  have hc := h.right.right
  have z := hc.localInput
  have b := z.left.left.same (z.right.comp (g.pull (fun j : StepIndex (fun i => (v i).cells) => j.1)))
  apply hc.sumMapRat (fun i c => if c.1 == y i then c.2 else 0)
  exact (b.ite z.left.right (PT.const b.input (ratField 0))).eq (fun j => by
    simp only [id_eq]; split <;> rfl)

theorem name_pt (h : PT R x y) (g : PT R x (fun i => pair (q i))) :
    PT R x (fun i => name (y i) (q i)) :=
  h.pair (g.left.left.pair g.right.left)

theorem some_pt (h : PT R x y) :
    PT R x (fun i => child (some (y i))) :=
  (PT.const h.input [true]).pair h

def cellKey (t : Tape) (a b : Option Vertex) := key t (a.map Vertex.id) (b.map Vertex.id)
def weights (t : Tape) (q : Pair) (a b : Option Pair) : Factor :=
  (find q.1 (cellKey t (a.map Prod.fst) (b.map Prod.fst)),
   find q.2 (cellKey t (a.map Prod.snd) (b.map Prod.snd)))

def names (a : Option Pair) : Tape :=
  Frame.encode (child (a.map (fun v => v.1.id))) (child (a.map (fun v => v.2.id)))

theorem names_pt (h : PT R x (fun i => pair (q i))) :
    PT R x (fun i => names (some (q i))) :=
  (some_pt h.left.left).pair (some_pt h.right.left)

theorem weights_pt {a b : ι → Option Pair} (h : PT R x y)
    (g : PT R x (fun i => pair (q i)))
    (ha : PT R x (fun i => names (a i))) (hb : PT R x (fun i => names (b i))) :
    PT R x (fun i => factor (weights (y i) (q i) (a i) (b i))) := by
  apply ((find_pt g.left (h.pair (ha.left.pair hb.left))).pair
    (find_pt g.right (h.pair (ha.right.pair hb.right)))).eq
  intro i
  simp only [weights,cellKey,Option.map_map,Function.comp_def,key,factor]

end IntervalSums.Machine.ReaderData
