/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRowsPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A uniform left fold over an encoded table

Only the next record and current accumulator are accessible to the body.
The machine splits off the remaining records and saves them until the
body returns. There is no address oracle or cost-free update of the table.
-/
namespace IntervalSums.Machine

variable {ι : Type} {R : ι → Nat} {x : ι → Tape} {A : ι → Type}
  {l : (i : ι) → List (A i)} {enc : (i : ι) → A i → Tape}

def table {α : Type} (e : α → Tape) (a : List α) := rows (a.map e)

@[simp] theorem table_nil {α : Type} (e : α → Tape) : table e [] = [] := rfl
@[simp] theorem table_cons {α : Type} (e : α → Tape) (a : α) (l : List α) :
    table e (a :: l) = Frame.encode (e a) (table e l) := rfl

@[simp] theorem table_append {α : Type} (e : α → Tape) (l m : List α) :
    table e (l ++ m) = table e l ++ table e m := by
  rw [table,List.map_append,rows_append]; rfl

theorem table_drop {α : Type} (e : α → Tape) (l : List α) (j : Nat) :
    (table e (l.drop j)).length ≤ (table e l).length := by
  have h := congrArg (fun t => (table e t).length) (List.take_append_drop j l)
  simp only [table_append,List.length_append] at h
  omega

theorem PT.size (h : PT R x (fun i => table (enc i) (l i))) :
    PT R x (fun i => ticks (l i).length) := by
  unfold table at h
  simpa only [List.length_map] using h.length

abbrev StepIndex (l : (i : ι) → List (A i)) := (i : ι) × Fin (l i).length

def record (l : (i : ι) → List (A i)) (j : StepIndex l) : A j.1 :=
  (l j.1)[j.2.val]

theorem record_mem (l : (i : ι) → List (A i)) (j : StepIndex l) :
    record l j ∈ l j.1 := List.getElem_mem _

theorem Short.pair {x y : ι → Tape} (h : Short R x) (g : Short R y) :
    Short R (fun i => Frame.encode (x i) (y i)) := by
  simpa only [Short,Frame.length_encode] using ((h.scale 2).inc 1).add g

theorem PT.fold (h : PT R x (fun i => table (enc i) (l i)))
    (s : ι → Nat → Tape) (h0 : PT R x (fun i => s i 0))
    (hstep : PT (fun j : StepIndex l => R j.1)
      (fun j => Frame.encode (enc j.1 (record l j)) (s j.1 j.2.val))
      (fun j => s j.1 (j.2.val+1))) :
    PT R x (fun i => s i (l i).length) := by
  let state := fun i k => Frame.encode (table (enc i) ((l i).drop k)) (s i k)
  have init : PT R x (fun i => state i 0) := by
    simpa only [state,List.drop_zero] using h.pair h0
  have step : PT (fun j : StepIndex l => R j.1)
      (fun j => state j.1 j.2.val) (fun j => state j.1 (j.2.val+1)) := by
    have hr : Short (fun j : StepIndex l => R j.1) (fun j => s j.1 j.2.val) := by
      apply hstep.input.mono
      intro j
      rw [Frame.length_encode]
      exact Nat.le_add_left _ _
    have hl : Short (fun j : StepIndex l => R j.1)
        (fun j => table (enc j.1) ((l j.1).drop j.2.val)) :=
      (h.output.pull (fun j : StepIndex l => j.1)).mono (fun j => table_drop _ _ _)
    have z := PT.id (hl.pair hr)
    have hh := z.left.eq (z := fun j => Frame.encode (enc j.1 (record l j))
      (table (enc j.1) ((l j.1).drop (j.2.val+1)))) (fun j => by
        rw [List.drop_eq_getElem_cons j.2.isLt]; rfl)
    exact hh.right.pair ((hh.left.pair z.right).comp hstep)
  exact (h.size.iter state init step).right

end IntervalSums.Machine
