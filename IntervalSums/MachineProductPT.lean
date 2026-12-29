/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLookupPT
public import Mathlib.Data.List.ProdSigma

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Enumerating products of tables on tape
-/
namespace IntervalSums.Machine

def pairKey {α β : Type} (e : α → Tape) (f : β → Tape) (p : α × β) :=
  Frame.encode (e p.1) (f p.2)

variable {ι α β : Type} {R : ι → Nat} {x : ι → Tape}
    {a : ι → List α} {b : ι → List β} {e : α → Tape} {f : β → Tape}

theorem table_flatMap (l : List α) (g : α → List β) (f : β → Tape) :
    table f (l.flatMap g) = l.flatMap (fun x => table f (g x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons,table_append,ih,List.flatMap_cons]

theorem PT.bindTable (h : PT R x (fun i => table e (a i))) (g : ι → α → List β)
    (body : PT (fun j : StepIndex a => R j.1)
      (fun j => Frame.encode (e (record a j)) (x j.1))
      (fun j => table f (g j.1 (record a j)))) :
    PT R x (fun i => table f ((a i).flatMap (g i))) :=
  (h.collect (fun i v => table f (g i v)) body).eq (fun _ => (table_flatMap _ _ _).symm)

theorem PT.mapTable (h : PT R x (fun i => table e (a i))) (g : ι → α → β)
    (body : PT (fun j : StepIndex a => R j.1)
      (fun j => Frame.encode (e (record a j)) (x j.1))
      (fun j => f (g j.1 (record a j)))) :
    PT R x (fun i => table f ((a i).map (g i))) :=
  (h.tabulate (fun i v => f (g i v)) body).eq
    (fun i => by simp only [table,List.map_map,Function.comp_def])

theorem PT.singleRow {v : ι → α} (h : PT R x (fun i => e (v i))) :
    PT R x (fun i => table e [v i]) := h.pair (PT.const h.input [])

theorem PT.product (h : PT R x (fun i => table e (a i))) (g : PT R x (fun i => table f (b i))) :
    PT R x (fun i => table (pairKey e f) ((a i).product (b i))) := by
  have ha := h.localInput
  have hb := ha.right.comp (g.pull (fun j : StepIndex a => j.1))
  have hz := hb.localInput
  have hu := hz.right.left.pair hz.left
  have hv := hb.mapTable (f := pairKey e f) (fun j v => (record a j,v)) hu
  exact h.bindTable (fun i u => (b i).map (fun v => (u,v))) hv

theorem PT.filterTable (h : PT R x (fun i => table e (a i))) (g : ι → α → Bool)
    (test : PT (fun j : StepIndex a => R j.1)
      (fun j => Frame.encode (e (record a j)) (x j.1))
      (fun j => [g j.1 (record a j)])) :
    PT R x (fun i => table e ((a i).filter (g i))) := by
  have hz := h.localInput
  have hb := test.ite (hz.left.pair (PT.const test.input [])) (PT.const test.input [])
  apply (h.collect (fun i v => if g i v then Frame.encode (e v) [] else []) hb).eq
  intro i
  induction a i with
  | nil => rfl
  | cons u l ih =>
    rw [List.flatMap_cons,ih,List.filter_cons]
    split <;> simp [frame_append]

end IntervalSums.Machine
