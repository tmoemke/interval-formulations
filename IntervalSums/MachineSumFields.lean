/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSumProgram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Copying, duplicating and rearranging fields

A duplicate is made in two passes. The width counter controls the first
pass, which stores the complete field on the buffer. The second pass
writes each bit to both streams. Both suffixes survive unchanged.
-/
namespace IntervalSums.Machine.SumProgram
open Fields

namespace Duplicate

inductive State where
  | header | body | rewind | done
  deriving DecidableEq, Repr

open State

def machine : Control State where
  enumerate _ := [header, body, rewind, done]
  complete s := by cases s <;> decide
  instruction s h :=
    match s with
    | .header => h.src.map fun b =>
        (if b then header else body, ⟨.pop, save b true, .push b, .stay⟩)
    | .body =>
      match h.width with
      | some _ => h.src.map fun b => (body, ⟨.pop, .pop, .push b, .stay⟩)
      | none => some (rewind, Arithmetic.idle)
    | .rewind =>
      match h.buf with
      | some b => some (rewind, ⟨.push b, .stay, .pop, .push b⟩)
      | none => some (done, Arithmetic.idle)
    | .done => none

theorem header_run (k : Nat) (xs w buf ys : Tape) :
    machine.run (k+1) (header, ⟨unary k ++ xs, w, buf, ys⟩) =
      some (body, ⟨xs, List.replicate k true ++ w, (unary k).reverse ++ buf, ys⟩) := by
  induction k generalizing w buf with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) = true :: unary k by simp [unary, List.replicate_succ],
      List.reverse_cons, List.append_assoc, List.singleton_append, List.replicate_succ',
      List.append_assoc, List.singleton_append]
    exact ih (true :: w) (true :: buf)

theorem body_run (bits xs buf ys : Tape) :
    machine.run (bits.length+1) (body, ⟨bits ++ xs, List.replicate bits.length true, buf, ys⟩) =
      some (rewind, ⟨xs, [], bits.reverse ++ buf, ys⟩) := by
  induction bits generalizing buf with
  | nil => rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, List.replicate_succ]
    exact ih (b :: buf)

theorem rewind_run (bits xs ys : Tape) :
    machine.run (bits.length+1) (rewind, ⟨xs, [], bits, ys⟩) =
      some (done, streams (bits.reverse ++ xs) (bits.reverse ++ ys)) := by
  induction bits generalizing xs ys with
  | nil => rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.append_assoc,
      List.singleton_append, List.singleton_append]
    exact ih (b :: xs) (b :: ys)

theorem run (a : Nat) (xs ys : Tape) :
    machine.Halts (2 * (field a).length + 2)
      (header, streams (field a ++ xs) ys)
      (done, streams (field a ++ xs) (field a ++ ys)) := by
  have ha := header_run (digits a) (word (digits a) a ++ xs) [] [] ys
  have hb := body_run (word (digits a) a) xs (unary (digits a)).reverse ys
  rw [List.append_nil, List.append_nil] at ha
  rw [length_word] at hb
  have h : machine.run ((field a).length+1) (header, streams (field a ++ xs) ys) =
      some (rewind, ⟨xs, [], (field a).reverse, ys⟩) := by
    rw [show (field a).length + 1 = digits a + 1 + (digits a + 1) by rw [length_field]; omega,
      field, List.append_assoc, List.reverse_append]
    exact machine.run_append ha hb
  have g := rewind_run (field a).reverse xs ys
  rw [List.reverse_reverse, List.length_reverse] at g
  rw [show 2 * (field a).length + 2 = (field a).length+1+((field a).length+1) by omega]
  exact ⟨machine.run_append h g, rfl⟩

end Duplicate

def push : Prog := ⟨Fields.Phase, fields Fields.copy, .header false⟩
def twice : Prog := ⟨Duplicate.State, Duplicate.machine, .header⟩
def swap : Prog := ⟨Swap.State, Swap.machine, .headA⟩
def arith (op : Arithmetic.Kind) : Prog := ⟨Apply.State, Apply.machine op, .header true⟩

abbrev cons (a : Nat) (xs : Tape) := field a ++ xs
abbrev size (a : Nat) := (field a).length

theorem move (a : Nat) (xs ys : Tape) :
    Runs push (2*size a+2) (cons a xs) ys xs (cons a ys) :=
  ⟨_, Nat.le_refl _, Fields.Phase.done, copy_field a xs ys⟩

theorem duplicate (a : Nat) (xs ys : Tape) :
    Runs twice (2*size a+2) (cons a xs) ys (cons a xs) (cons a ys) :=
  ⟨_, Nat.le_refl _, Duplicate.State.done, Duplicate.run a xs ys⟩

theorem flip (a b : Nat) (xs ys : Tape) :
    Runs swap (2*size a+4*size b+4) (cons a (cons b xs)) ys (cons b (cons a xs)) ys :=
  ⟨_, Nat.le_refl _, Swap.State.done, Swap.run a b xs ys⟩

def charge (l : Nat) := 7 * Arithmetic.time .mul l + 6*l + 18

theorem pay {l : Nat} (op : Arithmetic.Kind) (a b : Nat) (xs ys : Tape)
    (h : size a + size b ≤ l) :
    Runs (arith op) (charge l) (cons a (cons b xs)) ys xs (cons (Arithmetic.eval op a b) ys) := by
  obtain ⟨t, ht, g⟩ := Apply.run op a b xs ys
  rw [List.length_append] at ht
  rw [List.append_assoc] at g
  refine ⟨t, ?_, Apply.State.done, g⟩
  have hm : Arithmetic.time op (size a + size b) ≤ Arithmetic.time .mul l := by
    have hg := Nat.mul_le_mul h (Nat.mul_le_mul_left 3 h)
    have hpos : 2 ≤ size a + size b := by unfold size; rw [length_field,length_field]; omega
    have he := Nat.mul_le_mul (show 1 ≤ l by omega) (Nat.le_refl (3*l))
    rw [Nat.one_mul] at he
    cases op <;> simp only [Arithmetic.time] <;> omega
  unfold charge
  unfold size at h hm
  omega

end IntervalSums.Machine.SumProgram
