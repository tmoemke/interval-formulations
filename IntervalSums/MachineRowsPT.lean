/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLoopPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Processing lists on tape

A record is one framed bit string. The suffix is the stream of
remaining records. This costs one marker per bit and one per record,
independently of the total number of records.
-/
namespace IntervalSums.Machine
open Fields SumProgram

def rows (l : List Tape) := l.foldr Frame.encode []

@[simp] theorem rows_nil : rows [] = [] := rfl
@[simp] theorem rows_cons (a : Tape) (l : List Tape) :
    rows (a :: l) = Frame.encode a (rows l) := rfl

theorem frame_append (a x y : Tape) :
    Frame.encode a x ++ y = Frame.encode a (x ++ y) := by
  induction a with
  | nil => rfl
  | cons b a ih => simp only [Frame.encode,List.cons_append,ih]

@[simp] theorem rows_append (l m : List Tape) : rows (l ++ m) = rows l ++ rows m := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.cons_append,rows_cons,ih,frame_append]

theorem rows_length (l : List Tape) : l.length ≤ (rows l).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [List.length_cons,rows_cons,Frame.length_encode]
    omega

theorem rows_bound (l : List Tape) (k : Nat) (h : ∀ a ∈ l, a.length ≤ k) :
    (rows l).length ≤ l.length*(2*k+1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have hx := h a List.mem_cons_self
    have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.length_cons,rows_cons,Frame.length_encode,Nat.succ_mul l.length]
    omega

namespace Tally

def machine : Control Bool where
  enumerate _ := [false,true]
  complete s := by cases s <;> decide
  instruction q h := if q then some (false,⟨.pop,.stay,.stay,.stay⟩)
    else h.src.map fun b => (b,⟨.pop,.stay,.stay,save (!b) false⟩)

def program : Prog := ⟨Bool,machine,false⟩

theorem record (a x y : Tape) :
    machine.run (2*a.length+1) (false,streams (Frame.encode a x) y) =
      some (false,streams x (false :: y)) := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    rw [List.length_cons,Nat.mul_succ]
    exact ih

theorem scan (l : List Tape) (y : Tape) :
    machine.run (rows l).length (false,streams (rows l) y) =
      some (false,streams [] (ticks l.length ++ y)) := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    rw [rows_cons,Frame.length_encode,List.length_cons,ticks,List.replicate_succ',
      List.append_assoc,List.singleton_append]
    exact machine.run_append (record _ _ _) (ih _)

theorem run (l : List Tape) :
    Runs program (rows l).length (rows l) [] [] (ticks l.length) := by
  have h := scan l []
  rw [List.append_nil] at h
  exact ⟨_,Nat.le_refl _,false,h,rfl⟩

end Tally

variable {ι : Type} {R : ι → Nat} {x : ι → Tape} {l : ι → List Tape}

theorem PT.length (h : PT R x (fun i => rows (l i))) :
    PT R x (fun i => ticks (l i).length) := by
  apply h.comp
  have ht := h.output.mono (g := fun i => (l i).length) (fun i => rows_length _)
  refine ⟨h.output,SumProgram.seq Tally.program (rev Pipe.shift),_,
    (h.output.inc 1).add ((ht.scale 2).inc 1),fun i => ?_⟩
  have hs := (Pipe.send_run (ticks (l i).length)).rev
  rw [length_ticks] at hs
  exact (Tally.run (l i)).seq hs

end IntervalSums.Machine
