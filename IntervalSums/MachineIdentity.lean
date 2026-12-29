/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLookup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Printing a rational identity block

The unary input length is copied to the output while its ones are counted
on the width stack. Its zero terminator remains as a sentinel above the
unread input. In row i, the buffer holds i ones and the width stack holds
n-i ones. One width bit is reserved for the diagonal. Each remaining bit
in either stack gives a zero entry as it moves onto the input stack. The
sentinel makes it possible to move those bits back without inspecting
any of the saved data. Finally the diagonal bit joins the buffer.

All output is written in reverse order, ready for a final reversal
together with any other blocks. There is one outer length header.
-/
namespace IntervalSums.Machine.Identity
open Fields Lookup

def diag (n : Nat) : List Rat :=
  (List.range n).flatMap fun i => (List.range n).map fun j => if i = j then 1 else 0

def row (n i : Nat) : List Rat := (List.range n).map fun j => if i = j then 1 else 0

theorem row_eq (i q : Nat) :
    row (i + (q+1)) i = List.replicate i 0 ++ 1 :: List.replicate q 0 := by
  let f := fun j => if i = j then (1:Rat) else 0
  have h₁ : (List.range' 0 i).map f = List.replicate i 0 := by
    have e : (List.range' 0 i).map f = List.replicate (List.range' 0 i).length 0 := by
      apply List.map_eq_replicate_iff.mpr
      intro j hj
      rw [List.mem_range'_1] at hj
      exact if_neg (by omega)
    rwa [List.length_range'] at e
  have h₂ : (List.range' (i+1) q).map f = List.replicate q 0 := by
    have e : (List.range' (i+1) q).map f = List.replicate (List.range' (i+1) q).length 0 := by
      apply List.map_eq_replicate_iff.mpr
      intro j hj
      rw [List.mem_range'_1] at hj
      exact if_neg (by omega)
    rwa [List.length_range'] at e
  change (List.range (i+(q+1))).map f = _
  rw [List.range_eq_range', ← List.range'_append_1, Nat.zero_add, List.range'_succ,
    List.map_append, List.map_cons, h₁, h₂]
  simp [f]

inductive Segment where
  | left
  | diagonal
  | right
  deriving DecidableEq, Repr

inductive State where
  | start
  | nextRow
  | scan (left : Bool)
  | restore (left : Bool)
  | emit (part : Segment) (index : Fin 7)
  | clear
  | done
  deriving DecidableEq, Repr

open State

def statesFor (p : Segment) := List.ofFn (emit p : Fin 7 → State)

theorem mem_statesFor (p : Segment) (j : Fin 7) : emit p j ∈ statesFor p :=
  List.mem_ofFn.mpr ⟨j,rfl⟩

def after : Segment → State
  | .left => scan true
  | .diagonal | .right => scan false

def idle : Four Op := ⟨.stay,.stay,.stay,.stay⟩
def write (q : State) (b : Bool) : Option (State × Four Op) :=
  some (q, ⟨.stay,.stay,.stay,.push b⟩)

def machine : Control State where
  enumerate _ := [start,nextRow,scan true,scan false,restore true,restore false,clear,done] ++
    statesFor .left ++ statesFor .diagonal ++ statesFor .right
  complete v := by
    cases v with
    | emit p j =>
      cases p with
      | left => exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (mem_statesFor _ _)))
      | diagonal => exact List.mem_append_left _ (List.mem_append_right _ (mem_statesFor _ _))
      | right => exact List.mem_append_right _ (mem_statesFor _ _)
    | scan b | restore b => cases b <;> decide
    | _ => decide
  instruction q h :=
    match q with
    | .start => h.src.map fun b => if b then
          (start, ⟨.pop,.push true,.stay,.push true⟩)
        else (nextRow, ⟨.stay,.stay,.stay,.push false⟩)
    | .nextRow =>
      match h.width with
      | some _ => some (scan true, ⟨.stay,.pop,.stay,.stay⟩)
      | none => some (clear, idle)
    | .scan true =>
      match h.buf with
      | some _ => some (emit .left 0, ⟨.push true,.stay,.pop,.stay⟩)
      | none => some (restore true, idle)
    | .scan false =>
      match h.width with
      | some _ => some (emit .right 0, ⟨.push true,.pop,.stay,.stay⟩)
      | none => some (restore false, idle)
    | .restore true => h.src.map fun b =>
        if b then (restore true, ⟨.pop,.stay,.push true,.stay⟩)
        else (emit .diagonal 0, idle)
    | .restore false => h.src.map fun b =>
        if b then (restore false, ⟨.pop,.push true,.stay,.stay⟩)
        else (nextRow, ⟨.stay,.stay,.push true,.stay⟩)
    | .emit p 0 => write (emit p 1) false
    | .emit p 1 => write (emit p 2) true
    | .emit p 2 => write (emit p 3) false
    | .emit p 3 => write (emit p 4) (decide (p = .diagonal))
    | .emit p 4 => write (emit p 5) true
    | .emit p 5 => write (emit p 6) false
    | .emit p 6 => write (after p) true
    | .clear =>
      match h.buf with
      | some _ => some (clear, ⟨.stay,.stay,.pop,.stay⟩)
      | none => some (done, ⟨.pop,.stay,.stay,.stay⟩)
    | .done => none

def ones (k : Nat) : Tape := List.replicate k true

theorem ones_tail (k : Nat) (xs : Tape) :
    ones (k+1) ++ xs = ones k ++ true :: xs := by
  rw [ones, List.replicate_succ', List.append_assoc, List.singleton_append]
  rfl

theorem start_run (n : Nat) (xs w ys : Tape) :
    machine.run (n+1) (start, ⟨unary n ++ xs, w, [], ys⟩) =
      some (nextRow, ⟨false :: xs, ones n ++ w, [], (unary n).reverse ++ ys⟩) := by
  induction n generalizing w ys with
  | zero => rfl
  | succ n ih =>
    rw [Lookup.unary_succ, List.reverse_cons, List.append_assoc, List.singleton_append,
      ones_tail]
    exact ih (true :: w) (true :: ys)

def store (left : Bool) (x other active y : Tape) : Four Tape :=
  if left then ⟨x, other, active, y⟩ else ⟨x, active, other, y⟩

theorem zero_run (left : Bool) (k : Nat) (xs other ys : Tape) :
    machine.run (8*k+1) (scan left, store left xs other (ones k) ys) =
      some (restore left, store left (ones k ++ xs) other []
        ((cells (List.replicate k 0)).reverse ++ ys)) := by
  induction k generalizing xs ys with
  | zero => cases left <;> rfl
  | succ k ih =>
    rw [ones_tail, List.replicate_succ, cells, List.flatMap_cons, List.reverse_append,
      List.append_assoc, show 8*(k+1)+1 = (8*k+1)+8 by omega]
    cases left <;> exact ih (true :: xs) ((ratField 0).reverse ++ ys)

theorem restore_run (left : Bool) (k : Nat) (xs other active ys : Tape) :
    machine.run k (restore left, store left (ones k ++ xs) other active ys) =
      some (restore left, store left xs other (ones k ++ active) ys) := by
  induction k generalizing active with
  | zero => cases left <;> rfl
  | succ k ih =>
    rw [ones_tail k active]
    cases left <;> exact ih (true :: active)

theorem zeros (left : Bool) (k : Nat) (xs other ys : Tape) :
    machine.run (9*k+1) (scan left, store left xs other (ones k) ys) =
      some (restore left, store left xs other (ones k)
        ((cells (List.replicate k 0)).reverse ++ ys)) := by
  have h := machine.run_append (zero_run left k xs other ys)
    (restore_run left k xs other [] _)
  rw [List.append_nil, show 8*k+1+k = 9*k+1 by omega] at h
  exact h

theorem row_run (i q : Nat) (xs ys : Tape) :
    machine.run (9*(i+(q+1))+3) (nextRow, ⟨false :: xs, ones (q+1), ones i, ys⟩) =
      some (nextRow, ⟨false :: xs, ones q, ones (i+1),
        (cells (row (i+(q+1)) i)).reverse ++ ys⟩) := by
  let a := (cells (List.replicate i 0)).reverse ++ ys
  let b := (ratField 1).reverse ++ a
  let c := (cells (List.replicate q 0)).reverse ++ b
  have h₀ : machine.run 1 (nextRow, ⟨false :: xs, ones (q+1), ones i, ys⟩) =
      some (scan true, store true (false :: xs) (ones q) (ones i) ys) := rfl
  have h₁ := zeros true i (false :: xs) (ones q) ys
  have h₂ : machine.run 8 (restore true, store true (false :: xs) (ones q) (ones i) a) =
      some (scan false, store false (false :: xs) (ones i) (ones q) b) := rfl
  have h₃ := zeros false q (false :: xs) (ones i) b
  have h₄ : machine.run 1 (restore false, store false (false :: xs) (ones i) (ones q) c) =
      some (nextRow, ⟨false :: xs, ones q, ones (i+1), c⟩) := rfl
  rw [row_eq, cells, List.flatMap_append, List.flatMap_cons, List.reverse_append,
    List.reverse_append, List.append_assoc, List.append_assoc,
    show 9*(i+(q+1))+3 = 1+(9*i+1)+8+(9*q+1)+1 by omega]
  exact machine.run_append (machine.run_append (machine.run_append
    (machine.run_append h₀ h₁) h₂) h₃) h₄

theorem rows_run (i q : Nat) (xs ys : Tape) :
    machine.run (q * (9*(i+q)+3)) (nextRow, ⟨false :: xs, ones q, ones i, ys⟩) =
      some (nextRow, ⟨false :: xs, [], ones (i+q),
        (cells ((List.range' i q).flatMap (row (i+q)))).reverse ++ ys⟩) := by
  induction q generalizing i ys with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ q ih =>
    let v := (cells (row (i+(q+1)) i)).reverse ++ ys
    have g := ih (i+1) v
    rw [show i+1+q = i+(q+1) by omega] at g
    rw [List.range'_succ, List.flatMap_cons, cells, List.flatMap_append,
      List.reverse_append, List.append_assoc, Nat.succ_mul, Nat.add_comm (q * _)]
    exact machine.run_append (row_run i q xs ys) g

theorem clear_run (n : Nat) (xs ys : Tape) :
    machine.run (n+1) (clear, ⟨false :: xs, [], ones n, ys⟩) =
      some (done, ⟨xs, [], [], ys⟩) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def steps (n : Nat) := 9*n^2 + 5*n + 3

theorem run (n : Nat) (xs ys : Tape) :
    machine.Halts (steps n) (start, ⟨unary n ++ xs, [], [], ys⟩)
      (done, ⟨xs, [], [], (unary n ++ cells (diag n)).reverse ++ ys⟩) := by
  have h := start_run n xs [] ys
  rw [List.append_nil] at h
  have b := rows_run 0 n xs ((unary n).reverse ++ ys)
  rw [Nat.zero_add, ← List.range_eq_range'] at b
  have c : machine.run (n+1+1)
      (nextRow, ⟨false :: xs, [], ones n, (cells (diag n)).reverse ++ ((unary n).reverse ++ ys)⟩) =
      some (done, ⟨xs, [], [], (cells (diag n)).reverse ++ ((unary n).reverse ++ ys)⟩) :=
    clear_run n xs _
  rw [List.reverse_append, List.append_assoc, show steps n =
      n+1+n*(9*n+3)+(n+1+1) by
        rw [steps, Nat.pow_two, Nat.mul_add, Nat.mul_left_comm n 9, Nat.mul_comm n 3]
        omega]
  exact ⟨machine.run_append (machine.run_append h b) c, rfl⟩

end IntervalSums.Machine.Identity
