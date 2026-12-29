/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineMapPT
public import IntervalSums.MachineAssemble

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Tabulation, repetition, and conversion between tape formats
-/
namespace IntervalSums.Machine
open SumProgram
variable {ι : Type} {R n : ι → Nat} {x y : ι → Tape} {A : ι → Type}
  {l : (i : ι) → List (A i)} {enc : (i : ι) → A i → Tape}

theorem table_flat {α : Type} (e : α → Tape) (a : List α) :
    table e a = a.flatMap (fun v => Frame.encode (e v) []) := by
  induction a with
  | nil => rfl
  | cons b l ih =>
    rw [table_cons,ih,List.flatMap_cons,frame_append,List.nil_append]

theorem entry_length {α : Type} (e : α → Tape) {a : α} {l : List α} (ha : a ∈ l) :
    (e a).length ≤ (table e l).length := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [table_cons,Frame.length_encode]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h
      omega

theorem PT.localInput (h : PT R x (fun i => table (enc i) (l i))) :
    PT (fun j : StepIndex l => R j.1)
      (fun j => Frame.encode (enc j.1 (record l j)) (x j.1))
      (fun j => Frame.encode (enc j.1 (record l j)) (x j.1)) := by
  apply PT.id
  apply Short.pair
  · exact (h.output.pull (fun j : StepIndex l => j.1)).mono
      (fun j => entry_length (enc j.1) (record_mem l j))
  · exact h.input.pull (fun j : StepIndex l => j.1)

theorem PT.tabulate (h : PT R x (fun i => table (enc i) (l i)))
    (f : (i : ι) → A i → Tape)
    (body : PT (fun j : StepIndex l => R j.1)
      (fun j => Frame.encode (enc j.1 (record l j)) (x j.1))
      (fun j => f j.1 (record l j))) :
    PT R x (fun i => table (f i) (l i)) :=
  (h.collect (fun i a => Frame.encode (f i a) [])
    (body.pair (PT.const body.input []))).eq (fun _ => (table_flat _ _).symm)

theorem PT.forEach (h : PT R x (fun i => table (enc i) (l i))) (g : PT R x y) :
    PT R x (fun i => (l i).flatMap (fun _ => y i)) :=
  h.collect (fun i _ => y i) (h.localInput.right.comp (g.pull (fun j : StepIndex l => j.1)))

theorem ticks_table (n : Nat) : ticks n = table (fun _ : Unit => []) (List.replicate n ()) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,table_cons,← ih]
    simp only [ticks,Frame.encode,List.replicate_succ]

theorem PT.repeatBits (h : PT R x (fun i => ticks (n i))) (g : PT R x y) :
    PT R x (fun i => (List.replicate (n i) (y i)).flatten) := by
  have hh := h.eq (z := fun i => table (fun _ : Unit => []) (List.replicate (n i) ()))
    (fun i => ticks_table _)
  apply (hh.forEach g).eq
  intro i
  induction n i with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.replicate_succ,List.flatMap_cons,List.flatten_cons,ih]

theorem PT.toUnary (h : PT R x (fun i => ticks (n i))) :
    PT R x (fun i => unary (n i)) := by
  apply ((h.repeatBits (PT.const h.input [true])).append (PT.const h.input [false])).eq
  intro i
  simp [unary]

theorem PT.reverse (h : PT R x y) : PT R x (fun i => (y i).reverse) := by
  apply h.comp
  refine ⟨h.output,SumProgram.seq Pipe.shift Assemble.finish,_,
    ((h.output.scale 2).inc 2).add h.output,fun i => ?_⟩
  have a := Assemble.finish_run (y i).reverse
  rw [List.length_reverse,List.reverse_reverse] at a
  exact (Pipe.send_run _).seq a

theorem PT.schedule (h : PT R x (fun i => ticks (n i))) (g : PT R x y) :
    PT R x (fun i => Iterate.schedule (n i) (y i)) := by
  apply (h.repeatBits (g.reverse.pair (PT.const h.input []))).eq
  intro i
  induction n i with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,List.flatten_cons,ih,frame_append,List.nil_append,Iterate.schedule]

end IntervalSums.Machine
