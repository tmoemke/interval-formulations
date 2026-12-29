/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePack

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Multiplication on four binary stacks

The first two stacks hold the multiplicand and multiplier in little-endian
order. We reverse the multiplier onto the last stack. Every round doubles
the accumulator on the second stack, then adds the multiplicand if the
next multiplier bit is set. During addition we save each multiplicand bit
`a` as a pair `true,a` above a single `false` separator on the last stack.
This lets us restore the multiplicand without reading a length or losing
any unread multiplier bits. The third stack reverses the sum as in `adder`.

The result is a raw word, possibly with leading zeroes, on the second
stack. The multiplicand is preserved and both temporary stacks are empty.
-/

namespace IntervalSums.Machine.Binary
open Fields hiding unpack

inductive MulState where
  | start
  | readBit
  | mark
  | sum (c : Bool)
  | tag (c : Bool)
  | rewind
  | unpack
  | putBack
  deriving DecidableEq, Repr

open MulState

def multiplier : Control MulState where
  enumerate _ := [start, readBit, mark, sum false, sum true, tag false, tag true,
    rewind, unpack, putBack]
  complete q := by
    cases q with
    | sum c | tag c => cases c <;> decide
    | _ => decide
  instruction q h :=
    match q with
    | .start =>
      match h.width with
      | some b => some (start, ⟨.stay, .pop, .stay, .push b⟩)
      | none => some (readBit, ⟨.stay, .stay, .stay, .stay⟩)
    | .readBit => h.dst.map (fun d =>
        (if d then mark else readBit, ⟨.stay, .push false, .stay, .pop⟩))
    | .mark => some (sum false, ⟨.stay, .stay, .stay, .push false⟩)
    | .sum c =>
      match h.src, h.width with
      | none, none => some (rewind, ⟨.stay, save c true, .stay, .stay⟩)
      | none, some b => some (sum (carry false b c),
          ⟨.stay, .pop, .push (bit false b c), .stay⟩)
      | some a, y =>
        let b := y.getD false
        some (tag (carry a b c), ⟨.pop, .pop, .push (bit a b c), .push a⟩)
    | .tag c => some (sum c, ⟨.stay, .stay, .stay, .push true⟩)
    | .rewind =>
      match h.buf with
      | some b => some (rewind, ⟨.stay, .push b, .pop, .stay⟩)
      | none => some (unpack, ⟨.stay, .stay, .stay, .stay⟩)
    | .unpack => h.dst.map (fun t =>
        (if t then putBack else readBit, ⟨.stay, .stay, .stay, .pop⟩))
    | .putBack => h.dst.map (fun a => (unpack, ⟨.push a, .stay, .stay, .pop⟩))

theorem start_mul (x y dst : Tape) :
    multiplier.run (y.length + 1) (start, ⟨x, y, [], dst⟩) =
      some (readBit, ⟨x, [], [], y.reverse ++ dst⟩) := by
  induction y generalizing dst with
  | nil => rfl
  | cons b y ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Control.run]
    exact ih (b :: dst)

theorem rewind_mul (buf acc dst : Tape) :
    multiplier.run (buf.length + 1) (rewind, ⟨[], acc, buf, dst⟩) =
      some (unpack, ⟨[], buf.reverse ++ acc, [], dst⟩) := by
  induction buf generalizing acc with
  | nil => rfl
  | cons b buf ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Control.run]
    exact ih (b :: acc)

def packed (x : Tape) : Tape := x.reverse.flatMap (fun a => [true, a])

theorem packed_cons (a : Bool) (x dst : Tape) :
    packed (a :: x) ++ dst = packed x ++ true :: a :: dst := by
  simp [packed]

theorem unpack_mul (x src acc dst : Tape) :
    multiplier.run (2 * x.length) (unpack, ⟨src, acc, [], packed x ++ dst⟩) =
      some (unpack, ⟨x ++ src, acc, [], dst⟩) := by
  induction x generalizing dst with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons, Nat.mul_succ, packed_cons]
    exact multiplier.run_append (ih (true :: a :: dst)) rfl

theorem sum_mul (a b : Tape) (c : Bool) (buf dst : Tape) :
    multiplier.run (2 * max a.length b.length + a.length + buf.length + 2)
      (sum c, ⟨a, b, buf, dst⟩) =
      some (unpack, ⟨[], buf.reverse ++ plus a b c, [], packed a ++ dst⟩) := by
  induction a, b, c using plus.induct generalizing buf dst with
  | case1 c =>
    rw [plus, show 2 * max ([] : Tape).length ([] : Tape).length +
        ([] : Tape).length + buf.length + 2 = buf.length + 1 + 1 by simp, Control.run]
    cases c <;> exact rewind_mul buf _ dst
  | case2 b bs c ih =>
    specialize ih (bit false b c :: buf) dst
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at ih
    rw [plus, show 2 * max ([] : Tape).length (b :: bs).length + ([] : Tape).length +
        buf.length + 2 = 2 * max ([] : Tape).length bs.length + ([] : Tape).length +
        (bit false b c :: buf).length + 2 + 1 by
          simp only [List.length_cons, List.length_nil]; omega, Control.run]
    exact ih
  | case3 a as c ih =>
    specialize ih (bit a false c :: buf) (true :: a :: dst)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at ih
    rw [plus, packed_cons, show 2 * max (a :: as).length ([] : Tape).length +
        (a :: as).length + buf.length + 2 = 2 * max as.length ([] : Tape).length +
        as.length + (bit a false c :: buf).length + 2 + 2 by
          simp only [List.length_cons, List.length_nil]; omega, Control.run]
    exact ih
  | case4 a as b bs c ih =>
    specialize ih (bit a b c :: buf) (true :: a :: dst)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at ih
    rw [plus, packed_cons, show 2 * max (a :: as).length (b :: bs).length +
        (a :: as).length + buf.length + 2 = 2 * max as.length bs.length +
        as.length + (bit a b c :: buf).length + 2 + 2 by
          simp only [List.length_cons]; omega, Control.run]
    exact ih

def advance (x acc : Tape) (d : Bool) : Tape :=
  if d then plus x (false :: acc) false else false :: acc

def advanceTime (x acc : Tape) (d : Bool) : Nat :=
  if d then 2 * max x.length (acc.length + 1) + 3 * x.length + 5 else 1

theorem advance_mul (x acc dst : Tape) (d : Bool) :
    multiplier.run (advanceTime x acc d) (readBit, ⟨x, acc, [], d :: dst⟩) =
      some (readBit, ⟨x, advance x acc d, [], dst⟩) := by
  cases d with
  | false => rfl
  | true =>
    have h := sum_mul x (false :: acc) false [] (false :: dst)
    have g := unpack_mul x [] (advance x acc true) (false :: dst)
    rw [List.append_nil] at g
    rw [show advanceTime x acc true = 2 + (2 * max x.length (false :: acc).length +
        x.length + ([] : Tape).length + 2 + (2 * x.length + 1)) by
          simp only [advanceTime, ↓reduceIte, List.length_cons, List.length_nil]; omega]
    exact multiplier.run_append (y := (sum false, ⟨x, false :: acc, [], false :: dst⟩))
      rfl (multiplier.run_append h (multiplier.run_append g rfl))

theorem value_advance (x acc : Tape) (d : Bool) :
    value (advance x acc d) = 2 * value acc + d.toNat * value x := by
  cases d <;> simp [advance, value_cons, value_plus, Nat.add_comm]

theorem length_advance (x acc : Tape) (d : Bool) :
    (advance x acc d).length ≤ max x.length acc.length + 2 := by
  have h := length_plus x (false :: acc) false
  rw [List.length_cons] at h
  cases d <;> simp [advance] <;> omega

/-- Process the remaining multiplier bits from most to least significant. -/
def product (x : Tape) : Tape → Tape → Tape
  | acc, [] => acc
  | acc, d :: ds => product x (advance x acc d) ds

def work (x : Tape) : Tape → Tape → Nat
  | _, [] => 0
  | acc, d :: ds => advanceTime x acc d + work x (advance x acc d) ds

theorem process_mul (x acc ds : Tape) :
    multiplier.run (work x acc ds) (readBit, ⟨x, acc, [], ds⟩) =
      some (readBit, ⟨x, product x acc ds, [], []⟩) := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d ds ih => exact multiplier.run_append (advance_mul x acc ds d) (ih _)

theorem value_product (x acc ds : Tape) :
    value (product x acc ds) =
      2 ^ ds.length * value acc + value ds.reverse * value x := by
  induction ds generalizing acc with
  | nil => simp [product, value_nil]
  | cons d ds ih =>
    rw [product, ih, value_advance, List.reverse_cons, value_snoc, List.length_reverse,
      List.length_cons, Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    ac_rfl

theorem length_product (x acc ds : Tape) :
    (product x acc ds).length ≤ max x.length acc.length + 2 * ds.length := by
  induction ds generalizing acc with
  | nil => simp [product]; omega
  | cons d ds ih =>
    specialize ih (advance x acc d)
    have h := length_advance x acc d
    rw [product, List.length_cons]
    omega

theorem work_le (x acc ds : Tape) :
    work x acc ds ≤ ds.length *
      (2 * (max x.length acc.length + 2 * ds.length) + 3 * x.length + 5) := by
  induction ds generalizing acc with
  | nil => simp [work]
  | cons d ds ih =>
    rw [work, List.length_cons, Nat.succ_mul, Nat.add_comm (ds.length * _)]
    apply Nat.add_le_add
    · unfold advanceTime
      split <;> omega
    · apply Nat.le_trans (ih _)
      apply Nat.mul_le_mul_left
      have := length_advance x acc d
      omega

def times (x y : Tape) := product x [] y.reverse
def mulSteps (x y : Tape) := y.length + 1 + work x [] y.reverse

theorem multiply (x y : Tape) :
    multiplier.Halts (mulSteps x y)
      (start, ⟨x, y, [], []⟩) (readBit, ⟨x, times x y, [], []⟩) ∧
    value (times x y) = value x * value y ∧
    (times x y).length ≤ x.length + 2 * y.length ∧
    mulSteps x y ≤ y.length * (5 * x.length + 4 * y.length + 6) + 1 := by
  refine ⟨⟨?_, rfl⟩, ?_, ?_, ?_⟩
  · have h := start_mul x y []
    rw [List.append_nil] at h
    exact multiplier.run_append h (process_mul x [] y.reverse)
  · simp [times, value_product, value_nil, Nat.mul_comm]
  · simpa [times] using length_product x [] y.reverse
  · have h := work_le x [] y.reverse
    simp only [List.length_reverse, List.length_nil, Nat.max_eq_left (Nat.zero_le _)] at h
    rw [mulSteps, show 5 * x.length + 4 * y.length + 6 =
          (2 * (x.length + 2 * y.length) + 3 * x.length + 5) + 1 by omega,
      Nat.mul_succ]
    omega

end IntervalSums.Machine.Binary
