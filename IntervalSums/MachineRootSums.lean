/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineBatch
public import IntervalSums.MachineAssemble
public import IntervalSums.MachineDotEval

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From a square array of root sums to the two LP blocks

The input gives the dimension, followed by one list of pairs per
matrix entry. The machine evaluates all entries, writes the identity
and pairs each entry with its negative. Every intermediate result is
in the canonical field format.
-/
namespace IntervalSums.Machine.RootSums
open Fields Multitape SumProgram
open Lookup (cells)

def header : Control Bool where
  enumerate _ := [true,false]
  complete b := by cases b <;> decide
  instruction q h := if q then h.src.map (fun b => (b, ⟨.pop,.stay,.stay,.push b⟩)) else none

theorem scan (n : Nat) (xs ys : Tape) :
    header.run (n+1) (true, streams (unary n ++ xs) ys) =
      some (false, streams xs ((unary n).reverse ++ ys)) := by
  induction n generalizing ys with
  | zero => rfl
  | succ n ih =>
    rw [Lookup.unary_succ, List.reverse_cons, List.append_assoc, Control.run]
    exact ih (true :: ys)

def dimension : Prog := ⟨Bool,header,true⟩

theorem copy (n : Nat) (xs : Tape) :
    Runs dimension (n+1) (unary n ++ xs) [] xs (unary n).reverse := by
  have h := scan n xs []
  rw [List.append_nil] at h
  exact ⟨_,Nat.le_refl _,false,h,rfl⟩

abbrev ArrayOfPairs := List (List Dot.Pair)

def input (n : Nat) (xs : ArrayOfPairs) := unary n ++ Batch.input xs
def values (xs : ArrayOfPairs) := xs.map Dot.dot
def output (n : Nat) (xs : ArrayOfPairs) := Assemble.output n (values xs)
def program := SumProgram.seq (SumProgram.seq (SumProgram.seq dimension Batch.program)
  Assemble.finish) Assemble.program
def time (s : Nat) := Batch.time s + 128*s + 6

theorem length (xs : ArrayOfPairs) :
    (cells (values xs)).length ≤ 7*(Batch.input xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p xs ih =>
    have h := Batch.length_result p
    have e := Dot.length_input p
    rw [show cells (values (p::xs)) = ratField (Dot.dot p) ++ cells (values xs) from
          List.flatMap_cons, show Batch.input (p::xs) = Dot.input p ++ Batch.input xs from
          List.flatMap_cons, List.length_append, List.length_append]
    omega

theorem run (n : Nat) (xs : ArrayOfPairs) (h : xs.length = n^2) :
    let s := (input n xs).length
    Runs program (Batch.stackTime s + 64*s + 3) (input n xs) [] (output n xs) [] := by
  have ha := (copy n (Batch.input xs)).seq (Batch.run xs (unary n).reverse)
  rw [← List.reverse_append] at ha
  have hb := ha.seq (Assemble.finish_run (Assemble.source n (values xs)))
  have he : (values xs).length = n^2 := by rw [values, List.length_map, h]
  apply (hb.seq (Assemble.run _ _ he)).mono
  have hm := Batch.stackTime_mono
    (show (Batch.input xs).length ≤ (input n xs).length by
      rw [input, List.length_append]; omega)
  have hl := length xs
  simp only [Batch.cost, input, Assemble.source, List.length_append, length_unary] at hm ⊢
  omega

theorem computes (n : Nat) (xs : ArrayOfPairs) (h : xs.length = n^2) :
    Assemble.Computes program (time (input n xs).length) (input n xs) (output n xs) := by
  rw [show time (input n xs).length =
      2*(Batch.stackTime (input n xs).length + 64*(input n xs).length+3) by
        unfold time Batch.time; omega]
  exact Assemble.realize (run n xs h)

def execute (src : Tape) : Option Tape :=
  (runUntil program.machine (time src.length) (setup (program.start, streams src []))).map
    fun r => outputBits r.2.2.src

theorem execute_eq (n : Nat) (xs : ArrayOfPairs) (h : xs.length = n^2) :
    execute (input n xs) = some (output n xs) := by
  obtain ⟨t,ht,q,hr,_⟩ := computes n xs h
  have he := (runUntil_iff program.machine).mpr ⟨ht,hr⟩
  rw [execute, he, Option.map_some]
  exact congrArg some (outputBits_strip _)

end IntervalSums.Machine.RootSums
