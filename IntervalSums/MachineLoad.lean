/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSumProgram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Loading a command stream and a table from one tape

A one introduces a command bit. A zero in this marker position ends
the commands and starts the unframed table. First accumulate the two
streams in reverse on separate scratch stacks, then restore them in
parallel. Both empty inputs and empty tables are allowed.
-/
namespace IntervalSums.Machine.Load
open Fields Multitape SumProgram

def input (commands table : Tape) := Frame.encode commands table

@[simp] theorem length_input (commands table : Tape) :
    (input commands table).length = 2*commands.length + 1 + table.length :=
  Frame.length_encode _ _

inductive State where
  | marker | bit | readTable | restore
  deriving DecidableEq, Repr

open State

def machine : Control State where
  enumerate _ := [marker,bit,readTable,restore]
  complete s := by cases s <;> decide
  instruction s h :=
    match s with
    | .marker => h.src.map fun b => (if b then bit else readTable,⟨.pop,.stay,.stay,.stay⟩)
    | .bit => h.src.map fun b => (marker,⟨.pop,.push b,.stay,.stay⟩)
    | .readTable =>
      match h.src with
      | some b => some (readTable,⟨.pop,.stay,.push b,.stay⟩)
      | none => some (restore,⟨.stay,.stay,.stay,.stay⟩)
    | .restore =>
      match h.width,h.buf with
      | some a,some b => some (restore,⟨.push a,.pop,.pop,.push b⟩)
      | some a,none => some (restore,⟨.push a,.pop,.stay,.stay⟩)
      | none,some b => some (restore,⟨.stay,.stay,.pop,.push b⟩)
      | none,none => none

def program : Prog := ⟨State,machine,marker⟩

theorem commands_run (commands table acc : Tape) :
    machine.run (2*commands.length+1) (marker,⟨input commands table,acc,[],[]⟩) =
      some (readTable,⟨table,commands.reverse ++ acc,[],[]⟩) := by
  induction commands generalizing acc with
  | nil => rfl
  | cons a commands ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ]
    exact ih (a :: acc)

theorem table_run (table saved acc : Tape) :
    machine.run (table.length+1) (readTable,⟨table,saved,acc,[]⟩) =
      some (restore,⟨[],saved,table.reverse ++ acc,[]⟩) := by
  induction table generalizing acc with
  | nil => rfl
  | cons b table ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b :: acc)

theorem restore_run (u v xs ys : Tape) :
    machine.run (max u.length v.length) (restore,⟨xs,u,v,ys⟩) =
      some (restore,streams (u.reverse ++ xs) (v.reverse ++ ys)) := by
  induction u generalizing v xs ys with
  | nil =>
    rw [List.length_nil,Nat.zero_max]
    induction v generalizing ys with
    | nil => rfl
    | cons b v ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (b :: ys)
  | cons a u ih =>
    cases v with
    | nil =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,
        List.length_nil,Nat.max_zero]
      have h := ih [] (a :: xs) ys
      rw [List.length_nil,Nat.max_zero] at h
      exact h
    | cons b v =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
        List.singleton_append,List.singleton_append,List.length_cons,List.length_cons,
        show max (u.length+1) (v.length+1) = max u.length v.length + 1 by omega]
      exact ih v (a :: xs) (b :: ys)

def steps (commands table : Tape) :=
  2*commands.length + 1 + (table.length + 1) + max commands.length table.length

theorem exact_steps (commands table : Tape) :
    machine.Halts (steps commands table) (marker,streams (input commands table) [])
      (restore,streams commands table) := by
  have hc := commands_run commands table []
  have ht := table_run table commands.reverse []
  have hr := restore_run commands.reverse table.reverse [] []
  rw [List.append_nil] at hc ht
  rw [List.length_reverse,List.length_reverse,List.reverse_reverse,List.reverse_reverse,
    List.append_nil,List.append_nil] at hr
  exact ⟨machine.run_append (machine.run_append hc ht) hr,rfl⟩

theorem run (commands table : Tape) :
    Runs program (2*(input commands table).length) (input commands table) [] commands table :=
  ⟨steps commands table, by rw [length_input,steps]; omega,restore,exact_steps commands table⟩

theorem tapes (commands table : Tape) :
    (compile machine).Halts (2*steps commands table)
      (setup (marker,streams (input commands table) []))
      (setup (restore,streams commands table)) :=
  simulate _ (exact_steps commands table)

end IntervalSums.Machine.Load
