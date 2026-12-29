/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineFields

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Binary addition on four stacks

The first two stacks contain the operands in little-endian order. A blank
input supplies a zero bit while the other operand is still being read. The
machine holds the carry in its finite control. Once both inputs are empty
it writes any final carry directly to the destination and reverses the low
bits from the buffer onto it. An arbitrary destination suffix is preserved.
-/

namespace IntervalSums.Machine.Binary
open Fields

def bit (a b c : Bool) : Bool := (a ^^ b) ^^ c
def carry (a b c : Bool) : Bool := (a && b) || ((a || b) && c)
def spill (c : Bool) : Tape := if c then [true] else []

theorem full_adder (a b c : Bool) :
    (bit a b c).toNat + 2 * (carry a b c).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- The arithmetic specification, including the empty word for zero. -/
def plus : Tape → Tape → Bool → Tape
  | [], [], c => spill c
  | [], b :: bs, c => bit false b c :: plus [] bs (carry false b c)
  | a :: as, [], c => bit a false c :: plus as [] (carry a false c)
  | a :: as, b :: bs, c => bit a b c :: plus as bs (carry a b c)

theorem value_cons (b : Bool) (xs : Tape) :
    value (b :: xs) = 2 * value xs + b.toNat := rfl

theorem value_nil : value [] = 0 := rfl

theorem value_plus (a b : Tape) (c : Bool) :
    value (plus a b c) = value a + value b + c.toNat := by
  induction a, b, c using plus.induct with
  | case1 c => rw [plus]; cases c <;> rfl
  | case2 b bs c ih =>
    have := full_adder false b c
    have hfalse : false.toNat = 0 := rfl
    rw [plus, value_cons, value_cons, ih, value_nil]
    omega
  | case3 a as c ih =>
    have := full_adder a false c
    have hfalse : false.toNat = 0 := rfl
    rw [plus, value_cons, value_cons, ih, value_nil]
    omega
  | case4 a as b bs c ih =>
    have := full_adder a b c
    rw [plus, value_cons, value_cons, value_cons, ih]
    omega

theorem length_plus (a b : Tape) (c : Bool) :
    (plus a b c).length ≤ max a.length b.length + 1 := by
  induction a, b, c using plus.induct with
  | case1 c => cases c <;> rw [plus] <;> decide
  | _ => rw [plus] <;> simp only [List.length_cons, List.length_nil] at * <;> omega

inductive AddState where
  | scan (c : Bool)
  | rewind
  | done
  deriving DecidableEq, Repr

open AddState

def adder : Control AddState where
  enumerate _ := [scan false, scan true, rewind, done]
  complete q := by
    cases q with
    | scan c => cases c <;> decide
    | _ => decide
  instruction q h :=
    match q with
    | .scan c =>
      match h.src, h.width with
      | none, none => some (rewind, ⟨.stay, .stay, .stay, save c true⟩)
      | x, y =>
        let a := x.getD false
        let b := y.getD false
        some (scan (carry a b c), ⟨.pop, .pop, .push (bit a b c), .stay⟩)
    | .rewind =>
      match h.buf with
      | some b => some (rewind, ⟨.stay, .stay, .pop, .push b⟩)
      | none => some (done, ⟨.stay, .stay, .stay, .stay⟩)
    | .done => none

theorem rewind_add (buf dst : Tape) :
    adder.run (buf.length + 1) (rewind, ⟨[], [], buf, dst⟩) =
      some (done, ⟨[], [], [], buf.reverse ++ dst⟩) := by
  induction buf generalizing dst with
  | nil => rfl
  | cons b buf ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Control.run]
    exact ih (b :: dst)

theorem scan_add (a b : Tape) (c : Bool) (buf dst : Tape) :
    adder.run (2 * max a.length b.length + buf.length + 2)
      (scan c, ⟨a, b, buf, dst⟩) =
      some (done, ⟨[], [], [], buf.reverse ++ (plus a b c ++ dst)⟩) := by
  induction a, b, c using plus.induct generalizing buf with
  | case1 c =>
    rw [plus, show 2 * max ([] : Tape).length ([] : Tape).length + buf.length + 2 =
        buf.length + 1 + 1 by simp, Control.run]
    cases c <;> exact rewind_add buf _
  | case2 b bs c ih =>
    specialize ih (bit false b c :: buf)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at ih
    rw [plus, show 2 * max ([] : Tape).length (b :: bs).length + buf.length + 2 =
        2 * max ([] : Tape).length bs.length + (bit false b c :: buf).length + 2 + 1 by
          simp only [List.length_cons, List.length_nil]; omega, Control.run]
    exact ih
  | case3 a as c ih =>
    specialize ih (bit a false c :: buf)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at ih
    rw [plus, show 2 * max (a :: as).length ([] : Tape).length + buf.length + 2 =
        2 * max as.length ([] : Tape).length + (bit a false c :: buf).length + 2 + 1 by
          simp only [List.length_cons, List.length_nil]; omega, Control.run]
    exact ih
  | case4 a as b bs c ih =>
    specialize ih (bit a b c :: buf)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at ih
    rw [plus, show 2 * max (a :: as).length (b :: bs).length + buf.length + 2 =
        2 * max as.length bs.length + (bit a b c :: buf).length + 2 + 1 by
          simp only [List.length_cons]; omega, Control.run]
    exact ih

theorem add (a b dst : Tape) :
    adder.Halts (2 * max a.length b.length + 2)
      (scan false, ⟨a, b, [], dst⟩) (done, ⟨[], [], [], plus a b false ++ dst⟩) ∧
    value (plus a b false) = value a + value b := by
  exact ⟨⟨scan_add a b false [] dst, rfl⟩, value_plus a b false⟩

end IntervalSums.Machine.Binary
