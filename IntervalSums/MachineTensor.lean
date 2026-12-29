/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScript
public import IntervalSums.MachineGramCell

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling the transitions of a tree automaton

A cell instruction is a sum of products. Each product consists of a
literal rational coefficient followed by at most two references to
the preceding table. A missing factor is one. The map from local
indices to the ambient table allows many automata to run in parallel.
-/
namespace IntervalSums.Machine.Tensor
open Flow Flow.TreeGram
open Script (Code render)
open Enumerate (Input)

variable {α S T Q : Type}

abbrev Job (α : Type) := Rat × Option α × Option α

def child : Option α → Code α
  | none => Script.emit (ratField 1)
  | some i => [Sum.inr i]

def factor (p : Job α) : Code α :=
  Script.emit (ratField p.1) ++ child p.2.1 ++ child p.2.2

def sumCode (ps : List (Job α)) : Code α :=
  Script.emit (unary ps.length) ++ ps.flatMap factor

def args (f : α → Rat) (p : Job α) : Triple.Term :=
  (p.1, p.2.1.elim 1 f, p.2.2.elim 1 f)

theorem render_child (f : α → Rat) (i : Option α) :
    render f (child i) = ratField (i.elim 1 f) := by
  cases i <;> simp [child]

theorem render_sum (f : α → Rat) (ps : List (Job α)) :
    render f (sumCode ps) = Triple.input (ps.map (args f)) := by
  simp only [sumCode, Script.render_append, Script.render_emit, Script.render_flatMap,
    factor, render_child, Triple.input, Triple.body, Triple.pack, List.length_map,
    List.flatMap_map, args]

variable (G : System S T) (A : Automaton T Q)
    (idx : S × Q → α)

def production (qs : Input Q) (q : Q) (t : T) : List (Job α) :=
  match G.kids t with
  | .leaf => [(A.leaf t q, none, none)]
  | .unary i => qs.data.map fun a => (A.unary t q a, none, some (idx (i,a)))
  | .split i j => qs.data.flatMap fun a => qs.data.map fun b =>
      (A.split t q a b, some (idx (i,a)), some (idx (j,b)))

variable [DecidableEq S]

def jobs (ts : Input T) (qs : Input Q) (s : S) (q : Q) :=
  ts.data.flatMap fun t =>
    if G.src t = s then production G A idx qs q t else []

variable [DecidableEq Q] [Fintype Q] [Fintype T] [Fintype S]

omit [Fintype Q] [Fintype T] [Fintype S] in
theorem production_eq (qs : Input Q) (q : Q) (t : T) (D : Table (S × Q))
    (f : α → Rat) (h : ∀ i, f (idx i) = (D.read i).val) :
    (production G A idx qs q t).map (args f) = GramDot.termTriples G A qs D q t := by
  rw [production, GramDot.termTriples]
  cases G.kids t <;> simp [args, List.map_flatMap, Function.comp_def, h]

theorem jobs_eq (ts : Input T) (qs : Input Q) (s : S) (q : Q)
    (d : Nat) (f : α → Rat) (h : ∀ i, f (idx i) = ((table G A d).read i).val) :
    (jobs G A idx ts qs s q).map (args f) = GramDot.cellTriples G A ts qs d s q := by
  rw [jobs, GramDot.cellTriples, List.map_flatMap]
  congr 1
  funext t
  split
  · exact production_eq G A idx qs q t _ f h
  · rfl

theorem update_eq (ts : Input T) (qs : Input Q) (s : S) (q : Q)
    (d : Nat) (f : α → Rat) (h : ∀ i, f (idx i) = ((table G A d).read i).val) :
    Triple.total ((jobs G A idx ts qs s q).map (args f)) =
      ((table G A (d+1)).read (s,q)).val := by
  rw [jobs_eq G A idx ts qs s q d f h, GramDot.total_cell]

variable [DecidablePred G.root]

def root (ss : Input S) (qs : Input Q) : Code α :=
  Script.emit (unary (ss.data.length * qs.data.length)) ++
    ss.data.flatMap fun s => qs.data.flatMap fun q =>
      Script.emit (ratField (if G.root s then A.final q else 0)) ++ [Sum.inr (idx (s,q))]

theorem root_eq (ss : Input S) (qs : Input Q) (d : Nat)
    (f : α → Rat) (h : ∀ i, f (idx i) = ((table G A d).read i).val) :
    render f (root G A idx ss qs) = Dot.input (GramDot.rootPairs G A ss qs d) := by
  have he : (GramDot.rootPairs G A ss qs d).length = ss.data.length * qs.data.length := by
    simp [GramDot.rootPairs, List.length_flatMap]
  rw [Dot.input, he]
  simp only [root, Script.render_append, Script.render_emit, Script.render_flatMap,
    Script.render_ref, h, GramDot.rootPairs, Dot.body, List.flatMap_assoc, List.flatMap_map]

end IntervalSums.Machine.Tensor
