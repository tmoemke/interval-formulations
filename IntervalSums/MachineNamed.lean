/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineAddressPT
public import IntervalSums.MachineRatPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling named products

A matrix entry is a sum of products. For each term the input supplies
the two separate reader coefficients and the names of up to two child
entries. The names are arbitrary binary strings. Positions are found
by comparing the actual strings, including their terminating blanks.
-/
namespace IntervalSums.Machine.Named

abbrev Factor := Rat × Rat
abbrev Term := Factor × Option Tape × Option Tape
abbrev Final := Factor × Tape

def factor (p : Factor) := Frame.encode (ratField p.1) (ratField p.2)
def child (c : Option Tape) := Frame.encode [c.isSome] (c.getD [])
def entry (p : Term) := Frame.encode (factor p.1) (Frame.encode (child p.2.1) (child p.2.2))
def term (p : Final) := Frame.encode (factor p.1) p.2

def literal (p : Factor) := Tag.encode (ratField (p.1 * p.2))
def fetch (l : List Tape) (v : Tape) := true :: unary (l.idxOf v)
def reference (l : List Tape) (c : Option Tape) :=
  if c.isSome then fetch l (c.getD []) else Tag.encode (ratField 1)
def summand (l : List Tape) (p : Term) :=
  literal p.1 ++ reference l p.2.1 ++ reference l p.2.2
def operand (l : List Tape) (p : Final) := literal p.1 ++ fetch l p.2
def countCode (n : Nat) := Tag.encode (unary n)
def row (l : List Tape) (ts : List Term) := countCode ts.length ++ ts.flatMap (summand l)
def dot (l : List Tape) (ps : List Final) := countCode ps.length ++ ps.flatMap (operand l)

variable {ι : Type} {R : ι → Nat} {x : ι → Tape} {l : ι → List Tape}

theorem lit {p : ι → Factor} (h : PT R x (fun i => factor (p i))) :
    PT R x (fun i => literal (p i)) :=
  (h.left.mulRat h.right).tag

theorem read {v : ι → Tape} (h : PT R x (fun i => rows (l i))) (g : PT R x v) :
    PT R x (fun i => fetch (l i) (v i)) :=
  (PT.const h.input [true]).append (h.index g).toUnary

theorem ref {c : ι → Option Tape} (h : PT R x (fun i => rows (l i)))
    (g : PT R x (fun i => child (c i))) :
    PT R x (fun i => reference (l i) (c i)) :=
  g.left.ite (read h g.right) (PT.const h.input _)

theorem product {p : ι → Term} (h : PT R x (fun i => rows (l i)))
    (g : PT R x (fun i => entry (p i))) :
    PT R x (fun i => summand (l i) (p i)) :=
  ((lit g.left).append (ref h g.right.left)).append (ref h g.right.right)

theorem finalProduct {p : ι → Final} (h : PT R x (fun i => rows (l i)))
    (g : PT R x (fun i => term (p i))) :
    PT R x (fun i => operand (l i) (p i)) :=
  (lit g.left).append (read h g.right)

theorem row_pt {ts : ι → List Term} (h : PT R x (fun i => rows (l i)))
    (g : PT R x (fun i => table entry (ts i))) :
    PT R x (fun i => row (l i) (ts i)) := by
  have z := g.localInput
  have a := z.right.comp (h.pull (fun j : StepIndex ts => j.1))
  exact g.size.toUnary.tag.append (g.collect (fun i => summand (l i)) (product a z.left))

theorem dot_pt {ts : ι → List Final} (h : PT R x (fun i => rows (l i)))
    (g : PT R x (fun i => table term (ts i))) :
    PT R x (fun i => dot (l i) (ts i)) := by
  have z := g.localInput
  have a := z.right.comp (h.pull (fun j : StepIndex ts => j.1))
  exact g.size.toUnary.tag.append (g.collect (fun i => operand (l i)) (finalProduct a z.left))

structure Plan where
  names : List Tape
  updates : List (List Term)
  roots : List (List Final)
  rounds : Nat
  dimension : Nat

namespace Plan

def input (p : Plan) :=
  Frame.encode (rows p.names) (Frame.encode (table (table entry) p.updates)
    (Frame.encode (table (table term) p.roots) (Frame.encode (ticks p.rounds) (ticks p.dimension))))

def update (p : Plan) := p.updates.flatMap (row p.names)
def finish (p : Plan) := countCode p.dimension ++ p.roots.flatMap (dot p.names)
def initial (p : Plan) := p.names.flatMap (fun _ => ratField 0)
def compiled (p : Plan) := Frame.encode p.finish
  (Frame.encode p.initial (Iterate.schedule p.rounds (Frame.encode p.update [])))

def bytes (p : Plan) := p.input.length

theorem data_pt : PT bytes input input := PT.id (Bound.base bytes)

theorem update_pt : PT bytes input update := by
  have h := data_pt.right.left
  have a := h.localInput
  exact h.collect (fun i => row i.names) (row_pt
    (a.right.comp (data_pt.left.pull (fun j : StepIndex updates => j.1))) a.left)

theorem finish_pt : PT bytes input finish := by
  have h := data_pt.right.right.left
  have a := h.localInput
  exact data_pt.right.right.right.right.toUnary.tag.append
    (h.collect (fun i => dot i.names) (dot_pt
      (a.right.comp (data_pt.left.pull (fun j : StepIndex roots => j.1))) a.left))

theorem initial_pt : PT bytes input initial := by
  have h : PT bytes input (fun i => table id i.names) :=
    data_pt.left.eq (fun i => by simp [table])
  exact h.forEach (PT.const h.input (ratField 0))

theorem compile_pt : PT bytes input compiled :=
  finish_pt.pair (initial_pt.pair
    (data_pt.right.right.right.left.schedule (update_pt.pair (PT.const data_pt.input []))))

end Plan
end IntervalSums.Machine.Named
