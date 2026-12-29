/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineNamedCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Relating the named entries to the tensor recurrence

The names need only distinguish the table positions. They can be
structural descriptions of states. They do not have to include offsets.
-/
namespace IntervalSums.Machine.Named
open Enumerate (Input)
open Flow Flow.TreeGram

variable {α β : Type} [DecidableEq α] (o : Input α)

theorem bits_app (x y : Script.Code α) :
    Script.bits o (x ++ y) = Script.bits o x ++ Script.bits o y := by
  simp only [Script.bits,List.map_append,List.flatMap_append]

theorem bits_flat (l : List β) (f : β → Script.Code α) :
    Script.bits o (l.flatMap f) = l.flatMap (fun a => Script.bits o (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,bits_app,ih,List.flatMap_cons]

theorem bits_emit (x : Tape) : Script.bits o (Script.emit x) = Tag.encode x := by
  simp only [Script.bits,Script.emit,List.map_map,List.flatMap_map]
  rfl

variable (e : α → Tape) (he : Function.Injective e)

include he in
theorem bits_fetch (v : α) : Script.bits o [Sum.inr v] = fetch (o.data.map e) (e v) := by
  rw [fetch,idxOf_encode _ (fun _ _ h => he h)]
  simp [Script.bits, Script.command,Gather.code]

include he in
theorem bits_child (c : Option α) :
    Script.bits o (Tensor.child c) = reference (o.data.map e) (c.map e) := by
  cases c with
  | none => exact bits_emit _ _
  | some v => exact bits_fetch _ e he v

abbrev Raw (α : Type) := Factor × Option α × Option α
def name (p : Raw α) : Term := (p.1,p.2.1.map e,p.2.2.map e)
def combine (p : Raw α) : Tensor.Job α := (p.1.1*p.1.2,p.2)

include he in
theorem bits_row (ps : List (Raw α)) :
    Script.bits o (Tensor.sumCode (ps.map combine)) =
      row (o.data.map e) (ps.map (name e)) := by
  simp only [Tensor.sumCode,bits_app,bits_flat,List.length_map,List.flatMap_map,
    Tensor.factor,bits_emit,bits_child o e he,combine,row,summand,name,countCode,literal]

variable {S T Q U : Type} (G : System S T) (A : Automaton T Q) (B : Automaton T U)
    (idx : S × Q × U → α) (qs : Input (Q × U))

def factors (q : Q × U) (t : T) : List (Raw α) :=
  match G.kids t with
  | .leaf => [((A.leaf t q.1,B.leaf t q.2),none,none)]
  | .unary i => qs.data.map fun a =>
      ((A.unary t q.1 a.1,B.unary t q.2 a.2),none,some (idx (i,a)))
  | .split i j => qs.data.flatMap fun a => qs.data.map fun b =>
      ((A.split t q.1 a.1 b.1,B.split t q.2 a.2 b.2),some (idx (i,a)),some (idx (j,b)))

variable [DecidableEq S] (ts : Input T)

def source (s : S) (q : Q × U) :=
  ts.data.flatMap fun t =>
    if G.src t = s then factors G A B idx qs q t else []

omit [DecidableEq α] in
theorem combine_source (s : S) (q : Q × U) :
    (source G A B idx qs ts s q).map combine =
      Tensor.jobs G (A.tensor B) idx ts qs s q := by
  rw [source,Tensor.jobs,List.map_flatMap]
  apply congrArg (fun f => ts.data.flatMap f)
  funext t
  split
  · rw [factors,Tensor.production]
    cases G.kids t <;> simp [List.map_flatMap,Function.comp_def,combine,Automaton.tensor]
  · rfl

variable [DecidablePred G.root] (ss : Input S)

def last : List Final :=
  ss.data.flatMap fun s => qs.data.map fun q =>
    ((if G.root s then A.final q.1 else 0, B.final q.2),e (idx (s,q)))

include he in
omit [DecidableEq S] in
theorem bits_root :
    Script.bits o (Tensor.root G (A.tensor B) idx ss qs) =
      dot (o.data.map e) (last e G A B idx qs ss) := by
  have h : (last e G A B idx qs ss).length = ss.data.length * qs.data.length := by
    simp [last,List.length_flatMap]
  rw [dot,h]
  simp only [last, Tensor.root,bits_app,bits_flat,bits_emit,bits_fetch o e he,countCode,
    List.flatMap_assoc,List.flatMap_map,operand,literal,Automaton.tensor]
  congr 1
  apply congrArg (fun f => ss.data.flatMap f)
  funext s
  by_cases hs : G.root s <;> simp [hs]

end IntervalSums.Machine.Named
