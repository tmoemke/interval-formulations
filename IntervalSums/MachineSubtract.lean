/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePack

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Subtraction and comparison in one scan

The last borrow decides strict order. The rewind pass either emits the
nonnegative difference (empty on underflow) or a single comparison bit.
The two modes use the same transitions on the input words.
-/
namespace IntervalSums.Machine.Binary
open Fields

def borrow (a b c : Bool) := carry (!a) b c

theorem full_subtractor (a b c : Bool) :
    (bit a b c).toNat + b.toNat + c.toNat = a.toNat + 2 * (borrow a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

def prepend (d : Bool) (r : Tape × Bool) : Tape × Bool := (d :: r.1, r.2)

def diff : Tape → Tape → Bool → Tape × Bool
  | [], [], c => ([], c)
  | [], b :: bs, c => prepend (bit false b c) (diff [] bs (borrow false b c))
  | a :: as, [], c => prepend (bit a false c) (diff as [] (borrow a false c))
  | a :: as, b :: bs, c => prepend (bit a b c) (diff as bs (borrow a b c))

theorem length_diff (a b : Tape) (c : Bool) :
    (diff a b c).1.length = max a.length b.length := by
  induction a, b, c using diff.induct <;>
    rw [diff] <;> simp only [prepend, List.length_cons, List.length_nil] at * <;> omega

theorem balance (a b : Tape) (c : Bool) :
    value (diff a b c).1 + value b + c.toNat =
      value a + 2 ^ max a.length b.length * (diff a b c).2.toNat := by
  induction a, b, c using diff.induct with
  | case1 c => rw [diff]; simp [value_nil]
  | case2 b bs c ih =>
    have h := full_subtractor false b c
    rw [diff]
    simp only [prepend, value_cons, value_nil, Bool.toNat_false, List.length_nil,
      List.length_cons, Nat.zero_max, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at *
    omega
  | case3 a as c ih =>
    have h := full_subtractor a false c
    rw [diff]
    simp only [prepend, value_cons, value_nil, Bool.toNat_false, List.length_nil,
      List.length_cons, Nat.max_zero, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at *
    omega
  | case4 a as b bs c ih =>
    have h := full_subtractor a b c
    rw [diff, List.length_cons, List.length_cons, show
      max (as.length + 1) (bs.length + 1) = max as.length bs.length + 1 by omega,
      Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    simp only [prepend, value_cons]
    omega

theorem borrow_lt (a b : Tape) :
    (diff a b false).2 = decide (value a < value b) := by
  have h := balance a b false
  have g := value_lt (diff a b false).1
  rw [length_diff] at g
  cases e : (diff a b false).2 <;> rw [e] at h <;>
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.mul_zero, Nat.mul_one] at h <;>
    simp <;> omega

def answer (compareOnly neg : Bool) (bits : Tape) : Tape :=
  if compareOnly then [neg] else if neg then [] else bits

def minus (compareOnly : Bool) (a b : Tape) : Tape :=
  answer compareOnly (diff a b false).2 (diff a b false).1

theorem value_minus (a b : Tape) : value (minus false a b) = value a - value b := by
  have h := balance a b false
  have g := borrow_lt a b
  unfold minus answer
  cases e : (diff a b false).2 <;> rw [e] at h g <;>
    simp [value_nil] at h g ⊢ <;> omega

theorem value_less (a b : Tape) :
    value (minus true a b) = (decide (value a < value b)).toNat := by
  simp [minus, answer, borrow_lt, value_cons, value_nil]

theorem length_minus (mode : Bool) (a b : Tape) :
    (minus mode a b).length ≤ max a.length b.length + 1 := by
  unfold minus answer
  split
  · simp
  split <;> simp [length_diff]


inductive SubState where
  | scan (c : Bool)
  | rewind (neg : Bool)
  | done
  deriving DecidableEq, Repr

open SubState

def subtractor (compareOnly : Bool) : Control SubState where
  enumerate _ := [scan false, scan true, rewind false, rewind true, done]
  complete q := by
    cases q with
    | scan c | rewind c => cases c <;> decide
    | done => decide
  instruction q h :=
    match q with
    | .scan c =>
      match h.src, h.width with
      | none, none => some (rewind c, ⟨.stay, .stay, .stay, .stay⟩)
      | x, y =>
        let a := x.getD false
        let b := y.getD false
        some (scan (borrow a b c), ⟨.pop, .pop, .push (bit a b c), .stay⟩)
    | .rewind neg =>
      match h.buf with
      | some b => some (rewind neg, ⟨.stay, .stay, .pop, save (!(compareOnly || neg)) b⟩)
      | none => some (done, ⟨.stay, .stay, .stay, save compareOnly neg⟩)
    | .done => none

variable (mode : Bool)

theorem rewind_sub (neg : Bool) (buf dst : Tape) :
    (subtractor mode).run (buf.length + 1) (rewind neg, ⟨[], [], buf, dst⟩) =
      some (done, ⟨[], [], [], answer mode neg buf.reverse ++ dst⟩) := by
  induction buf generalizing dst with
  | nil => cases mode <;> cases neg <;> rfl
  | cons b buf ih =>
    rw [List.length_cons, List.reverse_cons, Control.run]
    cases mode <;> cases neg
    · simp only [answer, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append]
      exact ih (b :: dst)
    all_goals exact ih dst

theorem scan_sub (a b : Tape) (c : Bool) (buf dst : Tape) :
    (subtractor mode).run (2 * max a.length b.length + buf.length + 2)
      (scan c, ⟨a, b, buf, dst⟩) =
      some (done, ⟨[], [], [], answer mode (diff a b c).2
        (buf.reverse ++ (diff a b c).1) ++ dst⟩) := by
  induction a, b, c using diff.induct generalizing buf with
  | case1 c =>
    rw [diff, show 2 * max ([] : Tape).length ([] : Tape).length + buf.length + 2 =
        buf.length + 1 + 1 by simp, Control.run]
    simp only [List.append_nil]
    exact rewind_sub mode c buf dst
  | case2 b bs c ih =>
    specialize ih (bit false b c :: buf)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at ih
    rw [diff, show 2 * max ([] : Tape).length (b :: bs).length + buf.length + 2 =
        2 * max ([] : Tape).length bs.length + (bit false b c :: buf).length + 2 + 1 by
          simp only [List.length_cons, List.length_nil]; omega, Control.run]
    exact ih
  | case3 a as c ih =>
    specialize ih (bit a false c :: buf)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at ih
    rw [diff, show 2 * max (a :: as).length ([] : Tape).length + buf.length + 2 =
        2 * max as.length ([] : Tape).length + (bit a false c :: buf).length + 2 + 1 by
          simp only [List.length_cons, List.length_nil]; omega, Control.run]
    exact ih
  | case4 a as b bs c ih =>
    specialize ih (bit a b c :: buf)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at ih
    rw [diff, show 2 * max (a :: as).length (b :: bs).length + buf.length + 2 =
        2 * max as.length bs.length + (bit a b c :: buf).length + 2 + 1 by
          simp only [List.length_cons]; omega, Control.run]
    exact ih

theorem subtract (a b dst : Tape) :
    (subtractor mode).Halts (2 * max a.length b.length + 2)
      (scan false, ⟨a, b, [], dst⟩) (done, ⟨[], [], [], minus mode a b ++ dst⟩) :=
  ⟨scan_sub mode a b false [] dst, rfl⟩

end IntervalSums.Machine.Binary
