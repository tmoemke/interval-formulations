/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineIterate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Copying, erasing and joining streams

The first stream is scanned into a reversal buffer. On the way back,
the controller can restore it, copy it to the other stream, or both.
The copy can be marked so that Load recovers the two components.
-/

namespace IntervalSums.Machine.Pipe
open Fields SumProgram

inductive State where
  | read | write | mark
  deriving DecidableEq, Repr

open State

def machine (keep send frame : Bool) : Control State where
  enumerate _ := [read,write,mark]
  complete s := by cases s <;> decide
  instruction s h := match s with
    | .read => match h.src with
      | some b => some (read,⟨.pop,.stay,.push b,.stay⟩)
      | none => some (write,⟨.stay,.stay,.stay,save frame false⟩)
    | .write => h.buf.map fun b =>
      (if frame then mark else write,⟨save keep b,.stay,.pop,save send b⟩)
    | .mark => some (write,⟨.stay,.stay,.stay,.push true⟩)

def move (keep send frame : Bool) : Prog := ⟨State, machine keep send frame, read⟩
def dup := move true true false
def wipe := move false false false
def shift := move false true false
def pack := move false true true

theorem scan (k s f : Bool) (x y z : Tape) :
    (machine k s f).run (x.length+1) (read,⟨x,[],z,y⟩) =
      some (write,⟨[],[],x.reverse ++ z,(save f false).exec y⟩) := by
  induction x generalizing z with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b :: z)

theorem restore (k s : Bool) (z x y : Tape) :
    (machine k s false).run z.length (write,⟨x,[],z,y⟩) =
      some (write,streams (kept k z.reverse ++ x) (kept s z.reverse ++ y)) := by
  induction z generalizing x y with
  | nil => cases k <;> cases s <;> rfl
  | cons b z ih =>
    rw [List.reverse_cons]
    have h := ih ((save k b).exec x) ((save s b).exec y)
    cases k <;> cases s <;> simp only [kept, Bool.false_eq_true, if_false, if_true,
      List.append_assoc, List.singleton_append, List.nil_append] at h ⊢ <;> exact h

theorem run (k s : Bool) (x y : Tape) :
    Runs (move k s false) (2*x.length+1) x y (kept k x) (kept s x ++ y) := by
  have a := scan k s false x y []
  have b := restore k s x.reverse [] y
  rw [List.append_nil] at a
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at b
  exact ⟨_, by show x.length+1+x.length ≤ _; omega, write,
    (machine k s false).run_append a b,rfl⟩

theorem dup_run (x : Tape) : Runs dup (2*x.length+1) x [] x x := by
  have h := run true true x []
  rw [List.append_nil] at h
  exact h

theorem wipe_run (x y : Tape) : Runs wipe (2*x.length+1) x y [] y :=
  run false false x y

theorem shift_run (x y : Tape) : Runs shift (2*x.length+1) x y [] (x ++ y) :=
  run false true x y

theorem send_run (x : Tape) : Runs shift (2*x.length+1) x [] [] x := by
  simpa only [List.append_nil] using shift_run x []

theorem restore_pack (z x y : Tape) :
    (machine false true true).run (2*z.length) (write,⟨[],[],z,Frame.encode x y⟩) =
      some (write,streams [] (Frame.encode (z.reverse ++ x) y)) := by
  induction z generalizing x with
  | nil => rfl
  | cons b z ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ]
    exact ih (b :: x)

theorem pack_run (x y : Tape) : Runs pack (3*x.length+1) x y [] (Frame.encode x y) := by
  have a := scan false true true x y []
  have b := restore_pack x.reverse [] y
  rw [List.append_nil] at a
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at b
  exact ⟨x.length+1+2*x.length, by omega, write,
    (machine false true true).run_append a b,rfl⟩

end IntervalSums.Machine.Pipe
