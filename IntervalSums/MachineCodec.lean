/-
SPDX-License-Identifier: Apache-2.0

Adapted from Alimi-Moemke-Research/wtap-lean at
6df0fc79ac653f3561065491e1ebe4af4421e2c4, Uniform/Frontier/{Interface,Codec}.lean.
The original bit fields are unchanged. This version works over Lean's standard
library, uses signed rational fields, and adds composable decoders and size bounds.
-/
module

public import Std

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Self-delimiting binary fields for the interval algorithms

Lengths of lists and widths of fields are unary. Numeric data (including
numerators and denominators) are binary, least significant bit first. Every
decoder returns the unconsumed suffix. The prefix laws below therefore apply
to fields embedded in any larger table. The total readers need not reject
malformed inputs. `Codec.decode?` checks the canonical encoding of a full tape.
-/

namespace IntervalSums.Machine

abbrev Tape := List Bool

def unary (n : Nat) : Tape := List.replicate n true ++ [false]
def digits (n : Nat) := n.log2 + 1
def word (k v : Nat) : Tape := List.ofFn (fun j : Fin k => v.testBit j.val)
def field (v : Nat) : Tape := unary (digits v) ++ word (digits v) v

def count (x : Tape) := x.idxOf false
def rest (x : Tape) := x.drop (count x + 1)
def value (x : Tape) := x.foldr (fun b n => 2 * n + b.toNat) 0

theorem count_unary (n : Nat) (x : Tape) : count (unary n ++ x) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show unary (n+1) = true :: unary n by simp [unary, List.replicate_succ]]
    simpa [count, List.idxOf_cons] using ih

@[simp] theorem length_unary (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

theorem rest_unary (n : Nat) (x : Tape) : rest (unary n ++ x) = x := by
  rw [rest, count_unary, List.drop_left' (length_unary n)]

@[simp] theorem length_word (k v : Nat) : (word k v).length = k := by
  simp [word]

theorem value_word {k n : Nat} (h : n < 2 ^ k) : value (word k n) = n := by
  induction k generalizing n with
  | zero => simp [word, show n = 0 by simpa using h, value]
  | succ k ih =>
    have step : word (k+1) n = n.testBit 0 :: word k (n/2) := by
      simp only [word, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.testBit_succ]
    rw [step, value, List.foldr_cons, ← value, ih (by rw [Nat.pow_succ] at h; omega),
      Nat.testBit_zero]
    by_cases hn : n % 2 = 1 <;> simp [hn] <;> omega

def readField (x : Tape) : Nat × Tape :=
  (value ((rest x).take (count x)), (rest x).drop (count x))

theorem read_field (n : Nat) (xs : Tape) : readField (field n ++ xs) = (n, xs) := by
  rw [readField, field, List.append_assoc, count_unary, rest_unary,
    List.take_left' (length_word _ _), List.drop_left' (length_word _ _),
    value_word (k := digits n) (n := n) Nat.lt_log2_self]

@[simp] theorem length_field (n : Nat) : (field n).length = 2 * digits n + 1 := by
  rw [field, List.length_append, length_unary, length_word]
  omega

theorem digits_le {n b : Nat} (hb : 0 < b) (h : n < 2 ^ b) : digits n ≤ b := by
  by_cases hn : n = 0
  · subst n
    exact hb
  · exact (Nat.log2_lt hn).mpr h

/-- The first bit encodes negativity, followed by two canonical natural fields. -/
def ratField (x : Rat) : Tape :=
  decide (x.num < 0) :: (field x.num.natAbs ++ field x.den)

def readRat (xs : Tape) : Rat × Tape :=
  let (num, tail) := readField xs.tail
  let (den, leftover) := readField tail
  let magnitude := Int.ofNat num
  (Rat.divInt (if xs.headD false then -magnitude else magnitude) den, leftover)

theorem read_ratField (x : Rat) (xs : Tape) : readRat (ratField x ++ xs) = (x, xs) := by
  have sign : (if decide (x.num < 0) then -Int.ofNat x.num.natAbs
      else Int.ofNat x.num.natAbs) = x.num := by
    by_cases h : x.num < 0
    · simp [h, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h)]
    · simp [h, Int.natAbs_of_nonneg (Int.le_of_not_gt h)]
  simp only [ratField, List.cons_append, List.append_assoc, readRat, List.tail_cons,
    List.headD_cons, read_field, sign, Rat.num_divInt_den]

@[simp] theorem length_ratField (x : Rat) :
    (ratField x).length = 2 * (digits x.num.natAbs + digits x.den) + 3 := by
  rw [ratField, List.length_cons, List.length_append, length_field, length_field]
  omega

theorem length_ratField_le {x : Rat} {b : Nat}
    (hn : x.num.natAbs < 2 ^ b) (hd : x.den < 2 ^ b) :
    (ratField x).length ≤ 4 * b + 3 := by
  have hb : 0 < b := by
    have := x.den_pos
    cases b with
    | zero => rw [Nat.pow_zero] at hd; omega
    | succ => omega
  have := digits_le hb hn
  have := digits_le hb hd
  rw [length_ratField]
  omega

/-- A parser for a field followed by an arbitrary suffix. -/
structure Codec (α : Type) where
  encode : α → Tape
  read : Tape → α × Tape
  read_encode_append : ∀ a xs, read (encode a ++ xs) = (a, xs)

namespace Codec

variable {α β : Type}

theorem prefix_injective (c : Codec α) {a b : α} {xs ys : Tape}
    (h : c.encode a ++ xs = c.encode b ++ ys) : a = b ∧ xs = ys := by
  have e := congrArg c.read h
  rwa [c.read_encode_append, c.read_encode_append, Prod.mk.injEq] at e

theorem injective (c : Codec α) : Function.Injective c.encode := by
  intro a b h
  exact (c.prefix_injective (xs := []) (ys := []) (by rw [h])).1

/-- This check rejects trailing garbage, noncanonical numerators and denominators,
improper widths, and truncated fields. -/
def decode? (c : Codec α) (x : Tape) : Option α :=
  let a := (c.read x).1
  if c.encode a = x then some a else none

@[simp] theorem decode?_encode (c : Codec α) (a : α) : c.decode? (c.encode a) = some a := by
  have hr := c.read_encode_append a []
  rw [List.append_nil] at hr
  simp [decode?, hr]

theorem decode?_eq_some_iff (c : Codec α) (xs : Tape) (a : α) :
    c.decode? xs = some a ↔ xs = c.encode a := by
  constructor
  · intro h
    simp only [decode?] at h
    split at h
    · next e => rw [← Option.some.inj h]; exact e.symm
    · contradiction
  · rintro rfl
    exact c.decode?_encode a

def bool : Codec Bool where
  encode x := [x]
  read xs := (xs.headD false, xs.tail)
  read_encode_append _ _ := rfl

def size : Codec Nat where
  encode := unary
  read x := (count x, rest x)
  read_encode_append n xs := by rw [count_unary, rest_unary]

def nat : Codec Nat := ⟨field, readField, read_field⟩
def rat : Codec Rat := ⟨ratField, readRat, read_ratField⟩

def prod (c : Codec α) (d : Codec β) : Codec (α × β) where
  encode p := c.encode p.1 ++ d.encode p.2
  read xs :=
    let x := c.read xs
    let y := d.read x.2
    (⟨x.1, y.1⟩, y.2)
  read_encode_append p xs := by
    simp only [List.append_assoc, c.read_encode_append, d.read_encode_append]

def readMany (c : Codec α) : Nat → Tape → List α × Tape
  | 0, xs => ([], xs)
  | n+1, xs =>
    let x := c.read xs
    let tail := c.readMany n x.2
    (x.1 :: tail.1, tail.2)

theorem readMany_flatMap (c : Codec α) (as : List α) (xs : Tape) :
    c.readMany as.length (as.flatMap c.encode ++ xs) = (as, xs) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readMany,
      c.read_encode_append, ih]

def list (c : Codec α) : Codec (List α) where
  encode as := unary as.length ++ as.flatMap c.encode
  read xs := c.readMany (count xs) (rest xs)
  read_encode_append as xs := by
    rw [List.append_assoc, count_unary, rest_unary, readMany_flatMap]

theorem length_list (c : Codec α) (as : List α) :
    (c.list.encode as).length = as.length + 1 + (as.map (fun x => (c.encode x).length)).sum := by
  simp [list, List.length_flatMap]

theorem length_list_le (c : Codec α) (as : List α) {k : Nat}
    (h : ∀ a ∈ as, (c.encode a).length ≤ k) :
    (c.list.encode as).length ≤ as.length * (k + 1) + 1 := by
  have hsum : (as.map (fun x => (c.encode x).length)).sum ≤ as.length * k := by
    induction as with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ k]
      exact Nat.add_le_add (h a List.mem_cons_self)
        (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
  rw [length_list, Nat.mul_add, Nat.mul_one]
  omega

end Codec
end IntervalSums.Machine
