/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineReaderTerms
public import IntervalSums.MachineNamedCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Tabulating every pair of readers and evaluating the named plan
-/
namespace IntervalSums.Machine.ReaderData
open Named SumProgram

def pairs (g : Group) := g.1 ×ˢ g.2
def indices (nodes : List Node) (g : Group) := nodes ×ˢ pairs g
def label (i : Index) := name i.1.1 i.2
def finish (i : Index) : Final :=
  ((if i.1.2 then i.2.1.final else 0,i.2.2.final), label i)
def labels (nodes : List Node) (g : Group) := (indices nodes g).map label
def updates (nodes : List Node) (ts : List Rule) (g : Group) :=
  (indices nodes g).map (generate ts (pairs g))
def roots (nodes : List Node) (g : Group) := (indices nodes g.swap).map finish

def allGroups (a : Book) := a.readers ×ˢ a.readers
def build (a : Book) : Plan where
  names := (allGroups a).flatMap (labels a.nodes)
  updates := (allGroups a).flatMap (updates a.nodes a.rules)
  roots := (allGroups a).map (roots a.nodes)
  rounds := a.nodes.length
  dimension := a.readers.length

variable {ι : Type} {R : ι → Nat} {x : ι → Tape} {v : ι → Index}
    {ns : ι → List Node} {ts : ι → List Rule} {g : ι → Group}

theorem pairs_pt (h : PT R x (fun i => group (g i))) :
    PT R x (fun i => table pair (pairs (g i))) :=
  h.left.product h.right

theorem indices_pt (hn : PT R x (fun i => table node (ns i))) (h : PT R x (fun i => group (g i))) :
    PT R x (fun i => table index (indices (ns i) (g i))) :=
  hn.product (pairs_pt h)

theorem label_pt (h : PT R x (fun i => index (v i))) :
    PT R x (fun i => label (v i)) :=
  name_pt h.left.left h.right

theorem labels_pt (hn : PT R x (fun i => table node (ns i))) (h : PT R x (fun i => group (g i))) :
    PT R x (fun i => table id (labels (ns i) (g i))) := by
  have a := indices_pt hn h
  exact a.mapTable (f := id) (fun _ => label) (label_pt a.localInput.left)

theorem finish_pt (h : PT R x (fun i => index (v i))) :
    PT R x (fun i => term (finish (v i))) := by
  have z := h.left.right.ite h.right.left.right.left (PT.const h.input (ratField 0))
  have a := z.eq (z := fun i => ratField (if (v i).1.2 then (v i).2.1.final else 0))
    (fun i => by split <;> rfl)
  exact (a.pair h.right.right.right.left).pair (label_pt h)

theorem roots_pt (hn : PT R x (fun i => table node (ns i))) (h : PT R x (fun i => group (g i))) :
    PT R x (fun i => table term (roots (ns i) (g i))) := by
  have a := indices_pt (g := fun i => (g i).swap) hn (h.right.pair h.left)
  exact a.mapTable (f := term) (fun _ => finish) (finish_pt a.localInput.left)

theorem updates_pt (hn : PT R x (fun i => table node (ns i)))
    (ht : PT R x (fun i => table rule (ts i))) (h : PT R x (fun i => group (g i))) :
    PT R x (fun i => table (table entry) (updates (ns i) (ts i) (g i))) := by
  have a := indices_pt hn h
  have z := a.localInput
  let fst := fun j : StepIndex (fun i => indices (ns i) (g i)) => j.1
  have b := generate_pt (z.right.comp (ht.pull fst))
    (z.right.comp ((pairs_pt h).pull fst)) z.left
  exact a.mapTable (f := table entry) (fun i => generate (ts i) (pairs (g i))) b

def size (a : Book) := (input a).length

theorem data_pt : PT size input input := PT.id (Bound.base size)

theorem groups_pt : PT size input (fun a => table group (allGroups a)) :=
  data_pt.right.right.product data_pt.right.right

theorem build_pt : PT size input (fun a => (build a).input) := by
  let fst := fun j : StepIndex allGroups => j.1
  have z := groups_pt.localInput
  have hn := z.right.comp (data_pt.left.pull fst)
  have ht := z.right.comp (data_pt.right.left.pull fst)
  have l := groups_pt.bindTable (f := id) (fun i => labels i.nodes) (labels_pt hn z.left)
  have u := groups_pt.bindTable (f := table entry)
    (fun i => updates i.nodes i.rules) (updates_pt hn ht z.left)
  have r := groups_pt.mapTable (f := table term) (fun i => roots i.nodes) (roots_pt hn z.left)
  have lc := l.eq (z := fun a => rows (build a).names) (fun a => by simp [table,build])
  exact lc.pair (u.pair (r.pair (data_pt.left.size.pair data_pt.right.right.size)))

theorem uniform :
    ∃ (p : Prog) (d : Nat), ∀ (a : Book) (w : Nat) (out : Tape),
      Runs Schedule.program ((build a).allowance w) (build a).compiled [] out [] →
      Runs p (((input a).length+w+2)^d) (input a) [] out [] := by
  obtain ⟨p,t,ht,hp⟩ := build_pt.run
  obtain ⟨q,k,hq⟩ := Plan.uniform
  let r := fun j : Book × Nat => size j.1+j.2
  have hs : Bound r (fun j => size j.1) :=
    (Bound.base r).mono (fun j => Nat.le_add_right _ _)
  have hw : Bound r Prod.snd := (Bound.base r).mono (fun j => Nat.le_add_left _ _)
  have hv := hs.trans (build_pt.output.pull Prod.fst)
  obtain ⟨d,hd⟩ := ((hs.trans (ht.pull Prod.fst)).inc 1).add (((hv.add hw).inc 2).pow k)
  exact ⟨SumProgram.seq p q,d,fun a w out h =>
    ((hp a).seq (hq _ _ _ h)).mono (hd (a,w))⟩

end IntervalSums.Machine.ReaderData
