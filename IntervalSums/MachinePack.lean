/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineAdd

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical binary output

A raw little-endian result may contain high zeroes. This finite control
reverses the word, drops those zeroes, and emits the significant bits while
counting them on the width stack. If the word was empty or all zeroes it
emits exactly one zero bit. The last pass prepends the unary width. The
result can be read by the same field parser used for the input.
-/

namespace IntervalSums.Machine.Binary
open Fields

theorem value_snoc (x : Tape) (b : Bool) :
    value (x ++ [b]) = value x + 2 ^ x.length * b.toNat := by
  induction x with
  | nil => simp [value_cons, value_nil]
  | cons a xs ih =>
    rw [List.cons_append, value_cons, ih, value_cons, List.length_cons, Nat.pow_succ,
      Nat.mul_comm (2 ^ xs.length) 2, Nat.mul_assoc, Nat.mul_add]
    omega

theorem value_lt (x : Tape) : value x < 2 ^ x.length := by
  induction x with
  | nil => decide
  | cons b x ih =>
    rw [value_cons, List.length_cons, Nat.pow_succ]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem word_value (x : Tape) : word x.length (value x) = x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    have step (k n : Nat) : word (k+1) n = n.testBit 0 :: word k (n/2) := by
      simp only [word, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.testBit_succ]
    rw [List.length_cons, step, Nat.testBit_zero, value_cons]
    cases b <;> simp [show (2 * value x + 1) / 2 = value x by omega, ih]

theorem field_true (x : Tape) :
    field (value (x ++ [true])) = unary (x.length + 1) ++ (x ++ [true]) := by
  have hp : 0 < 2 ^ x.length := Nat.pow_pos (by decide)
  have hlo : 2 ^ x.length ≤ value (x ++ [true]) := by simp [value_snoc]
  have hhi := value_lt (x ++ [true])
  rw [List.length_append, List.length_singleton] at hhi
  have hw : digits (value (x ++ [true])) = x.length + 1 :=
    congrArg Nat.succ ((Nat.log2_eq_iff (by omega)).mpr ⟨hlo, hhi⟩)
  have hr := word_value (x ++ [true])
  rw [List.length_append, List.length_singleton] at hr
  rw [field, hw, hr]

inductive PackState where
  | flip
  | trim
  | emit
  | header
  | done
  deriving DecidableEq, Repr

open PackState

def packer : Control PackState where
  enumerate _ := [flip, trim, emit, header, done]
  complete q := by cases q <;> decide
  instruction q h :=
    match q with
    | .flip =>
      match h.src with
      | some b => some (flip, ⟨.pop, .stay, .push b, .stay⟩)
      | none => some (trim, ⟨.stay, .stay, .stay, .stay⟩)
    | .trim =>
      match h.buf with
      | some false => some (trim, ⟨.stay, .stay, .pop, .stay⟩)
      | some true => some (emit, ⟨.stay, .push true, .pop, .push true⟩)
      | none => some (emit, ⟨.stay, .push true, .stay, .push false⟩)
    | .emit =>
      match h.buf with
      | some b => some (emit, ⟨.stay, .push true, .pop, .push b⟩)
      | none => some (header, ⟨.stay, .stay, .stay, .push false⟩)
    | .header =>
      match h.width with
      | some _ => some (header, ⟨.stay, .pop, .stay, .push true⟩)
      | none => some (done, ⟨.stay, .stay, .stay, .stay⟩)
    | .done => none

theorem flip_run (x buf dst : Tape) :
    packer.run (x.length + 1) (flip, ⟨x, [], buf, dst⟩) =
      some (trim, ⟨[], [], x.reverse ++ buf, dst⟩) := by
  induction x generalizing buf with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Control.run]
    exact ih (b :: buf)

theorem emit_run (rev dst : Tape) (k : Nat) :
    packer.run (rev.length + 1) (emit, ⟨[], List.replicate k true, rev, dst⟩) =
      some (header, ⟨[], List.replicate (k + rev.length) true, [], false :: (rev.reverse ++ dst)⟩) := by
  induction rev generalizing k dst with
  | nil => rfl
  | cons b rev ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Control.run, show k + (rev.length + 1) = k + 1 + rev.length by omega]
    exact ih (b :: dst) (k+1)

theorem header_run (k : Nat) (dst : Tape) :
    packer.run (k+1) (header, ⟨[], List.replicate k true, [], dst⟩) =
      some (done, ⟨[], [], [], List.replicate k true ++ dst⟩) := by
  induction k generalizing dst with
  | zero => rfl
  | succ k ih =>
    rw [show List.replicate (k+1) true ++ dst = List.replicate k true ++ true :: dst by
          rw [List.replicate_succ', List.append_assoc, List.singleton_append],
      List.replicate_succ, Control.run]
    exact ih (true :: dst)

theorem trim_run (rev dst : Tape) :
    ∃ t ≤ 2 * rev.length + 4, packer.run t (trim, ⟨[], [], rev, dst⟩) =
      some (done, ⟨[], [], [], field (value rev.reverse) ++ dst⟩) := by
  induction rev with
  | nil => exact ⟨4, Nat.le_refl _, rfl⟩
  | cons b rev ih =>
    rw [List.reverse_cons, List.length_cons]
    cases b with
    | false =>
      obtain ⟨t, ht, h⟩ := ih
      rw [value_snoc, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
      exact ⟨t+1, by omega, h⟩
    | true =>
      rw [field_true, List.length_reverse, unary, List.append_assoc, List.append_assoc,
        List.singleton_append, List.append_assoc, List.singleton_append]
      have h := emit_run rev (true :: dst) 1
      rw [Nat.add_comm 1] at h
      have g := header_run (rev.length+1) (false :: (rev.reverse ++ true :: dst))
      refine ⟨rev.length+1 + (rev.length+1+1) + 1, by omega, ?_⟩
      rw [Control.run]
      exact packer.run_append h g

theorem pack (x dst : Tape) :
    ∃ t ≤ 3 * x.length + 5, packer.Halts t (flip, ⟨x, [], [], dst⟩)
      (done, ⟨[], [], [], field (value x) ++ dst⟩) := by
  obtain ⟨t, ht, h⟩ := trim_run x.reverse dst
  rw [List.length_reverse] at ht
  rw [List.reverse_reverse] at h
  have g := flip_run x [] dst
  rw [List.append_nil] at g
  exact ⟨_, by omega, packer.run_append g h, rfl⟩

end IntervalSums.Machine.Binary
