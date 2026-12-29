/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSumProgram
public import IntervalSums.MachineLookup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Removing row lengths from a stream of rational fields

Copy the leading unary number and all signed fields to the destination,
omitting the unary row lengths. Reverse the destination onto the source
to restore the original order. The width stack counts the remaining cells
in a row, and the buffer counts the bits left in a natural field.

Each row length pays for the extra transition after the numerator of
each cell and the transition at the end of the row. The total is exactly
twice the length of the input, even for empty rows.
-/
namespace IntervalSums.Machine.Flatten
open Fields SumProgram
open Lookup (cells row rows)

inductive State where
  | outer
  | countRow
  | header (first : Bool)
  | body (first : Bool)
  | restore
  deriving DecidableEq, Repr

open State

def machine : Control State where
  enumerate _ := [outer, countRow, header true, header false, body true, body false, restore]
  complete s := by
    cases s with
    | header b | body b => cases b <;> decide
    | _ => decide
  instruction q h :=
    match q with
    | .outer => h.src.map fun b => (if b then outer else countRow,
        ⟨.pop,.stay,.stay,.push b⟩)
    | .countRow =>
      match h.src with
      | some b => some (if b then countRow else body false, ⟨.pop,save b true,.stay,.stay⟩)
      | none => h.dst.map fun b => (restore, ⟨.push b,.stay,.stay,.pop⟩)
    | .header first => h.src.map fun b => (if b then header first else body first,
        ⟨.pop,.stay,save b true,.push b⟩)
    | .body first =>
      match h.buf with
      | some _ => h.src.map fun b => (body first, ⟨.pop,.stay,.pop,.push b⟩)
      | none =>
        if first then some (header false, Arithmetic.idle)
        else match h.width with
          | some _ => h.src.map fun s => (header true, ⟨.pop,.pop,.stay,.push s⟩)
          | none => some (countRow, Arithmetic.idle)
    | .restore => h.dst.map fun b => (restore, ⟨.push b,.stay,.stay,.pop⟩)

def program : Prog := ⟨State, machine, outer⟩

theorem outer_run (n : Nat) (xs ys : Tape) :
    machine.run (n+1) (outer, streams (unary n ++ xs) ys) =
      some (countRow, streams xs ((unary n).reverse ++ ys)) := by
  induction n generalizing ys with
  | zero => rfl
  | succ n ih =>
    rw [Lookup.unary_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (true :: ys)

theorem count_run (k : Nat) (xs w ys : Tape) :
    machine.run (k+1) (countRow, ⟨unary k ++ xs, w, [], ys⟩) =
      some (body false, ⟨xs, List.replicate k true ++ w, [], ys⟩) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [Lookup.unary_succ, List.replicate_succ',List.append_assoc,List.singleton_append]
    exact ih (true :: w)

theorem header_run (m : Bool) (k : Nat) (xs w buf ys : Tape) :
    machine.run (k+1) (header m, ⟨unary k ++ xs, w, buf, ys⟩) =
      some (body m, ⟨xs, w, List.replicate k true ++ buf, (unary k).reverse ++ ys⟩) := by
  induction k generalizing buf ys with
  | zero => rfl
  | succ k ih =>
    rw [Lookup.unary_succ, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.replicate_succ', List.append_assoc, List.singleton_append]
    exact ih (true :: buf) (true :: ys)

theorem body_run (m : Bool) (bits xs w ys : Tape) :
    machine.run bits.length
      (body m, ⟨bits ++ xs, w, List.replicate bits.length true, ys⟩) =
      some (body m, ⟨xs, w, [], bits.reverse ++ ys⟩) := by
  induction bits generalizing ys with
  | nil => rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      List.replicate_succ]
    exact ih (b :: ys)

theorem field_run (m : Bool) (a : Nat) (xs w ys : Tape) :
    machine.run (field a).length (header m, ⟨field a ++ xs, w, [], ys⟩) =
      some (body m, ⟨xs, w, [], (field a).reverse ++ ys⟩) := by
  have ha := header_run m (digits a) (word (digits a) a ++ xs) w [] ys
  have hb := body_run m (word (digits a) a) xs w ((unary (digits a)).reverse ++ ys)
  rw [List.append_nil] at ha
  rw [length_word] at hb
  rw [field, List.length_append, length_unary, length_word, List.append_assoc,
    List.reverse_append, List.append_assoc]
  exact machine.run_append ha hb

theorem rat_run (x : Rat) (xs w ys : Tape) :
    machine.run ((ratField x).length+1)
      (body false, ⟨ratField x ++ xs, true :: w, [], ys⟩) =
      some (body false, ⟨xs, w, [], (ratField x).reverse ++ ys⟩) := by
  let z := decide (x.num < 0) :: ys
  have ha := field_run true x.num.natAbs (field x.den ++ xs) w z
  have hb := field_run false x.den xs w ((field x.num.natAbs).reverse ++ z)
  have hc : machine.run ((field x.den).length+1)
      (body true, ⟨field x.den ++ xs, w, [], (field x.num.natAbs).reverse ++ z⟩) =
      some (body false, ⟨xs, w, [], (field x.den).reverse ++
        ((field x.num.natAbs).reverse ++ z)⟩) := hb
  rw [ratField, List.length_cons, List.length_append, List.cons_append, List.append_assoc,
    List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append,
    List.append_assoc, Nat.add_assoc (field x.num.natAbs).length (field x.den).length 1]
  have h := machine.run_append ha hc
  exact h

theorem cells_run (r : List Rat) (xs ys : Tape) :
    machine.run ((cells r).length + r.length + 1)
      (body false, ⟨cells r ++ xs, List.replicate r.length true, [], ys⟩) =
      some (countRow, streams xs ((cells r).reverse ++ ys)) := by
  induction r generalizing ys with
  | nil => rfl
  | cons a r ih =>
    rw [show cells (a::r) = ratField a ++ cells r from List.flatMap_cons,
      List.append_assoc, List.length_cons, List.replicate_succ, List.length_append,
      List.reverse_append, List.append_assoc,
      show (ratField a).length + (cells r).length + (r.length+1) + 1 =
        (ratField a).length+1+((cells r).length+r.length+1) by omega]
    exact machine.run_append (rat_run a _ _ _) (ih _)

theorem row_run (r : List Rat) (xs ys : Tape) :
    machine.run (r.length + 1 + ((cells r).length + r.length + 1))
      (countRow, streams (row r ++ xs) ys) =
      some (countRow, streams xs ((cells r).reverse ++ ys)) := by
  have h := count_run r.length (cells r ++ xs) [] ys
  rw [List.append_nil] at h
  rw [show row r = unary r.length ++ cells r from rfl, List.append_assoc]
  exact machine.run_append h (cells_run r _ _)

theorem rows_run (rs : List (List Rat)) (ys : Tape) :
    ∃ t, t + (cells rs.flatten).length = 2*(rows rs).length ∧
      machine.run t (countRow, streams (rows rs) ys) =
        some (countRow, streams [] ((cells rs.flatten).reverse ++ ys)) := by
  induction rs generalizing ys with
  | nil => exact ⟨0, rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨t,ht,h⟩ := ih ((cells r).reverse ++ ys)
    have he : cells (r::rs).flatten = cells r ++ cells rs.flatten := by
      rw [List.flatten_cons, cells, List.flatMap_append]
      rfl
    rw [he, show rows (r::rs) = row r ++ rows rs from List.flatMap_cons,
      List.reverse_append, List.append_assoc, List.length_append, List.length_append]
    refine ⟨_, ?_, machine.run_append (row_run r _ _) h⟩
    rw [show row r = unary r.length ++ cells r from rfl, List.length_append, length_unary]
    omega

theorem restore_run (xs ys : Tape) :
    machine.Halts ys.length (restore, streams xs ys)
      (restore, streams (ys.reverse ++ xs) []) := by
  induction ys generalizing xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons b ys ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ⟨(ih (b :: xs)).1, rfl⟩

theorem finish (ys : Tape) (hy : 0 < ys.length) :
    machine.Halts ys.length (countRow, streams [] ys) (restore, streams ys.reverse []) := by
  cases ys with
  | nil => contradiction
  | cons b ys =>
    rw [List.reverse_cons]
    exact ⟨(restore_run [b] ys).1, rfl⟩

theorem exact_steps (n : Nat) (rs : List (List Rat)) :
    machine.Halts (2*(unary n ++ rows rs).length)
      (outer, streams (unary n ++ rows rs) [])
      (restore, streams (unary n ++ cells rs.flatten) []) := by
  have a := outer_run n (rows rs) []
  rw [List.append_nil] at a
  obtain ⟨t,ht,b⟩ := rows_run rs (unary n).reverse
  have c := finish ((cells rs.flatten).reverse ++ (unary n).reverse) (by
    simp only [List.length_append, List.length_reverse, length_unary]
    omega)
  rw [List.length_append, List.length_reverse, List.length_reverse, List.reverse_append,
    List.reverse_reverse, List.reverse_reverse] at c
  rw [show 2*(unary n ++ rows rs).length =
      n+1+t+((cells rs.flatten).length+(unary n).length) by
        rw [List.length_append, length_unary]
        omega]
  exact ⟨machine.run_append (machine.run_append a b) c.1, c.2⟩

theorem run (n : Nat) (rs : List (List Rat)) :
    Runs program (2*(unary n ++ rows rs).length) (unary n ++ rows rs) []
      (unary n ++ cells rs.flatten) [] :=
  ⟨_, Nat.le_refl _, restore, exact_steps n rs⟩

open Multitape

theorem tapes (n : Nat) (rs : List (List Rat)) :
    (compile machine).Halts (4*(unary n ++ rows rs).length)
      (setup (outer, streams (unary n ++ rows rs) []))
      (setup (restore, streams (unary n ++ cells rs.flatten) [])) := by
  rw [show 4 = 2*2 by rfl, Nat.mul_assoc]
  exact simulate _ (exact_steps n rs)

end IntervalSums.Machine.Flatten
