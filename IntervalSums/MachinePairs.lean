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
# Printing opposite columns

The sign of the second copy is decided by the most significant digit of the
numerator. Thus a zero entry produces two canonical zeros. A single finite
control processes an arbitrary number of adjacent fields.
-/
namespace IntervalSums.Machine.Pairs
open Fields SumProgram
open Lookup (cells)

inductive State where
  | start
  | header (more neg : Bool)
  | body (more neg last : Bool)
  | unwind (neg : Bool)
  | emit
  deriving DecidableEq, Repr

open State

def machine : Control State where
  enumerate _ := [start, emit, unwind true, unwind false, header true true, header true false,
    header false true, header false false, body true true true, body true true false,
    body true false true, body true false false, body false true true,
    body false true false, body false false true, body false false false]
  complete q := by
    cases q with
    | body a b c => cases a <;> cases b <;> cases c <;> decide
    | header a b => cases a <;> cases b <;> decide
    | unwind a => cases a <;> decide
    | _ => decide
  instruction q h :=
    match q with
    | .start => h.src.map fun b => (header true (!b), ⟨.pop,.stay,.stay,.push b⟩)
    | .header more neg => h.src.map fun b =>
      (if b then header more neg else body more neg false,
       ⟨.pop, save b true, .push b, .push b⟩)
    | .body more neg last =>
      match h.width with
      | some _ => h.src.map fun b => (body more neg b, ⟨.pop,.pop,.push b,.push b⟩)
      | none => some (if more then header false (neg && last) else unwind neg, Arithmetic.idle)
    | .unwind neg =>
      match h.buf with
      | some b => some (unwind neg, ⟨.stay,.push b,.pop,.stay⟩)
      | none => some (emit, ⟨.stay,.stay,.stay,.push neg⟩)
    | .emit =>
      match h.width with
      | some b => some (emit, ⟨.stay,.pop,.stay,.push b⟩)
      | none => some (start, Arithmetic.idle)

theorem scan (more neg : Bool) (k : Nat) (x w acc y : Tape) :
    machine.run (k+1) (header more neg, ⟨unary k ++ x, w, acc, y⟩) =
      some (body more neg false, ⟨x, List.replicate k true ++ w,
        (unary k).reverse ++ acc, (unary k).reverse ++ y⟩) := by
  induction k generalizing w acc y with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) = true :: unary k by simp [unary, List.replicate_succ],
        List.reverse_cons, List.append_assoc, List.append_assoc, Control.run]
    rw [show List.replicate (k+1) true ++ w = List.replicate k true ++ true :: w by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]]
    exact ih (true :: w) (true :: acc) (true :: y)

theorem payload (more neg last : Bool) (bits xs acc y : Tape) :
    machine.run (bits.length+1)
      (body more neg last, ⟨bits ++ xs, List.replicate bits.length true, acc, y⟩) =
      some ((if more then header false (neg && bits.foldl (fun _ b => b) last) else unwind neg),
        ⟨xs, [], bits.reverse ++ acc, bits.reverse ++ y⟩) := by
  induction bits generalizing last acc y with
  | nil => rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.append_assoc, List.length_cons,
      List.replicate_succ, Control.run]
    exact ih b (b :: acc) (b :: y)

theorem high (n : Nat) :
    (word (digits n) n).foldl (fun _ b => b) false = decide (n ≠ 0) := by
  by_cases h : n = 0
  · subst n; rfl
  rw [word, digits, List.ofFn_succ_last, List.foldl_append]
  change n.testBit n.log2 = _
  simp [Nat.testBit_log2 h, h]

theorem natural (more neg : Bool) (n : Nat) (xs acc y : Tape) :
    machine.run ((field n).length+1) (header more neg, ⟨field n ++ xs, [], acc, y⟩) =
      some (if more then header false (neg && decide (n ≠ 0)) else unwind neg,
        ⟨xs, [], (field n).reverse ++ acc, (field n).reverse ++ y⟩) := by
  have hh := scan more neg (digits n) (word (digits n) n ++ xs) [] acc y
  have hb := payload more neg false (word (digits n) n) xs
    ((unary (digits n)).reverse ++ acc) ((unary (digits n)).reverse ++ y)
  rw [List.append_nil] at hh
  rw [length_word, high] at hb
  rw [show (field n).length + 1 = digits n + 1 + (digits n + 1) by
        rw [length_field]; omega,
      field, List.append_assoc, List.reverse_append, List.append_assoc, List.append_assoc]
  exact machine.run_append hh hb

theorem restore (neg : Bool) (bits xs w y : Tape) :
    machine.run (bits.length+1) (unwind neg, ⟨xs, w, bits, y⟩) =
      some (emit, ⟨xs, bits.reverse ++ w, [], neg :: y⟩) := by
  induction bits generalizing w with
  | nil => rfl
  | cons b bits ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, Control.run]
    exact ih (b :: w)

theorem write (bits xs y : Tape) :
    machine.run (bits.length+1) (emit, ⟨xs, bits, [], y⟩) =
      some (start, ⟨xs, [], [], bits.reverse ++ y⟩) := by
  induction bits generalizing y with
  | nil => rfl
  | cons b bits ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, Control.run]
    exact ih (b :: y)


theorem sign (a : Int) :
    ((!decide (a < 0)) && decide (a.natAbs ≠ 0)) = decide (-a < 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem pair (x : Rat) (xs ys : Tape) :
    machine.run (3*(ratField x).length+2) (start, streams (ratField x ++ xs) ys) =
      some (start, streams xs ((ratField x ++ ratField (-x)).reverse ++ ys)) := by
  let a := field x.num.natAbs
  let b := field x.den
  let s := decide (x.num < 0)
  let d := decide (-x.num < 0)
  let y := (a ++ b).reverse ++ (s :: ys)
  have h₀ : machine.run 1 (start, streams (ratField x ++ xs) ys) =
      some (header true (!s), ⟨a ++ (b ++ xs), [], [], s :: ys⟩) := by
    rw [ratField, List.cons_append, List.append_assoc]
    rfl
  have h₁ := natural true (!s) x.num.natAbs (b ++ xs) [] (s :: ys)
  simp only [↓reduceIte, List.append_nil, s, sign] at h₁
  have h₂ := natural false d x.den xs a.reverse (a.reverse ++ s :: ys)
  have hr : machine.run (1+(a.length+1)+(b.length+1)) (start, streams (ratField x ++ xs) ys) =
      some (unwind d, ⟨xs, [], (a ++ b).reverse, y⟩) := by
    dsimp only [y]
    rw [List.reverse_append, List.append_assoc]
    exact machine.run_append (machine.run_append h₀ h₁) h₂
  have h₃ := restore d (a ++ b).reverse xs [] y
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h₃
  have h₄ := write (a ++ b) xs (d :: y)
  rw [show 3*(ratField x).length+2 =
    1+(a.length+1)+(b.length+1)+((a++b).length+1)+((a++b).length+1) by
      simp only [ratField, List.length_cons, List.length_append, a, b]; omega]
  have he := machine.run_append (machine.run_append hr h₃) h₄
  have hrev : (ratField x ++ ratField (-x)).reverse ++ ys = (a ++ b).reverse ++ d :: y := by
    simp only [ratField, Rat.neg_num, Rat.neg_den, Int.natAbs_neg,
      List.reverse_append, List.reverse_cons, List.append_assoc, List.nil_append, List.cons_append, y, a, b, d, s]
  rw [hrev]
  exact he


def values (xs : List Rat) := xs.flatMap fun x => [x, -x]

def program : Prog := ⟨State, machine, start⟩

theorem run (xs : List Rat) (y : Tape) :
    machine.run (3*(cells xs).length + 2*xs.length) (start, streams (cells xs) y) =
      some (start, streams [] ((cells (values xs)).reverse ++ y)) := by
  induction xs generalizing y with
  | nil => rfl
  | cons x xs ih =>
    rw [show cells (x::xs) = ratField x ++ cells xs from List.flatMap_cons,
      show cells (values (x::xs)) = (ratField x ++ ratField (-x)) ++ cells (values xs) by
        simp [cells, values], List.reverse_append, List.append_assoc,
        List.length_append, List.length_cons, show
          3*((ratField x).length+(cells xs).length) + 2*(xs.length+1) =
            (3*(ratField x).length+2) + (3*(cells xs).length + 2*xs.length) by omega]
    exact machine.run_append (pair x (cells xs) y) (ih _)

theorem prints (xs : List Rat) (y : Tape) :
    Runs program (3*(cells xs).length + 2*xs.length) (cells xs) y []
      ((cells (values xs)).reverse ++ y) :=
  ⟨_, Nat.le_refl _, start, run xs y, rfl⟩

theorem length (xs : List Rat) : (cells (values xs)).length = 2*(cells xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show cells (x::xs) = ratField x ++ cells xs from List.flatMap_cons,
      show cells (values (x::xs)) = (ratField x ++ ratField (-x)) ++ cells (values xs) by
        simp [cells, values], List.length_append, List.length_append, List.length_append, ih]
    simp only [ratField, Rat.neg_num, Rat.neg_den, Int.natAbs_neg, List.length_cons]
    omega

end IntervalSums.Machine.Pairs
