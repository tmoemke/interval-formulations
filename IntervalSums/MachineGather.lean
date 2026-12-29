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
# Gathering rational fields from an ordered table

A command either emits one literal bit or selects a table entry by its
zero-based unary index. Commands start on the first stack and the table
on the fourth. Every read moves the traversed prefix onto the second
stack and then restores it. This permits repeated and out-of-order reads.
The third stack accumulates the output in reverse order. A temporary
counter above a zero sentinel on the first stack controls the width of
a field, without examining the pending commands below it.

When all commands are complete the machine clears the table and reverses
the output onto the first stack. The bound includes this final pass.
-/

namespace IntervalSums.Machine.Gather
open Fields
open Lookup (cells)

inductive Cmd where
  | bit (b : Bool)
  | fetch (i : Nat)
  deriving DecidableEq, Repr

def code : Cmd → Tape
  | .bit b => [false, b]
  | .fetch i => true :: unary i

def eval (table : List Rat) : Cmd → Tape
  | .bit b => [b]
  | .fetch i => ratField (table[i]?.getD 0)

def Valid (table : List Rat) : Cmd → Prop
  | .bit _ => True
  | .fetch i => i < table.length

/-- Stack transitions for m command bits and t table bits. -/
def cost (m t : Nat) := m * (3*t+3) + t + 3

inductive State where
  | start | literal | index
  | sign (keep : Bool)
  | header (keep more : Bool)
  | payload (keep more : Bool)
  | restore | clear | rewind | done
  deriving DecidableEq, Repr

open State

def after (keep more : Bool) : State :=
  if more then header keep false else if keep then restore else index

def scan (s : Op) (keep b : Bool) : Four Op :=
  ⟨s, .push b, save keep b, .pop⟩

def machine : Control State where
  enumerate _ := [start, literal, index, sign false, sign true,
    header false false, header false true, header true false, header true true,
    payload false false, payload false true, payload true false, payload true true,
    restore, clear, rewind, done]
  complete s := by
    cases s with
    | sign k => cases k <;> decide
    | header k m | payload k m => cases k <;> cases m <;> decide
    | _ => decide
  instruction q h :=
    match q with
    | .start =>
      match h.src with
      | none => some (clear, Arithmetic.idle)
      | some b => some (if b then index else literal, ⟨.pop,.stay,.stay,.stay⟩)
    | .literal => h.src.map fun b => (start, ⟨.pop,.stay,.push b,.stay⟩)
    | .index => h.src.map fun b => (sign (!b), ⟨.pop,.stay,.stay,.stay⟩)
    | .sign k => h.dst.map fun b => (header k true, scan (.push false) k b)
    | .header k m => h.dst.map fun b =>
        (if b then header k m else payload k m, scan (save b true) k b)
    | .payload k m =>
      match h.src with
      | some true => h.dst.map fun b => (payload k m, scan .pop k b)
      | some false => some (after k m, ⟨if m then .stay else .pop,.stay,.stay,.stay⟩)
      | none => none
    | .restore =>
      match h.width with
      | some b => some (restore, ⟨.stay,.pop,.stay,.push b⟩)
      | none => some (start, Arithmetic.idle)
    | .clear =>
      match h.dst with
      | some _ => some (clear, ⟨.stay,.stay,.stay,.pop⟩)
      | none => some (rewind, Arithmetic.idle)
    | .rewind =>
      match h.buf with
      | some b => some (rewind, ⟨.push b,.stay,.pop,.stay⟩)
      | none => some (done, Arithmetic.idle)
    | .done => none

def program : SumProgram.Prog := ⟨State, machine, start⟩

def pending (more : Bool) (x : Tape) := if more then false :: x else x

theorem header_run (k m : Bool) (n : Nat) (x w y z : Tape) :
    machine.run (n+1) (header k m, ⟨x, w, y, unary n ++ z⟩) =
      some (payload k m, ⟨List.replicate n true ++ x, (unary n).reverse ++ w,
        (kept k (unary n)).reverse ++ y, z⟩) := by
  induction n generalizing x w y with
  | zero => cases k <;> rfl
  | succ n ih =>
    rw [Lookup.unary_succ, List.reverse_cons, List.append_assoc, List.singleton_append,
      keep_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
    exact ih (true :: x) (true :: w) ((save k true).exec y)

theorem payload_run (k m : Bool) (bits x w y z : Tape) :
    machine.run (bits.length+1)
      (payload k m, ⟨List.replicate bits.length true ++ false :: x, w, y, bits ++ z⟩) =
      some (after k m, ⟨pending m x, bits.reverse ++ w, (kept k bits).reverse ++ y, z⟩) := by
  induction bits generalizing w y with
  | nil => cases m <;> cases k <;> rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, keep_cons,
      List.length_cons, List.replicate_succ]
    exact ih (b :: w) ((save k b).exec y)

theorem kept_append (k : Bool) (x y : Tape) : kept k (x ++ y) = kept k x ++ kept k y := by
  cases k <;> rfl

theorem field_run (k m : Bool) (a : Nat) (x w y z : Tape) :
    machine.run ((field a).length+1) (header k m, ⟨false :: x, w, y, field a ++ z⟩) =
      some (after k m, ⟨pending m x, (field a).reverse ++ w,
        (kept k (field a)).reverse ++ y, z⟩) := by
  have ha := header_run k m (digits a) (false :: x) w y (word (digits a) a ++ z)
  have hb := payload_run k m (word (digits a) a) x ((unary (digits a)).reverse ++ w)
    ((kept k (unary (digits a))).reverse ++ y) z
  rw [length_word] at hb
  rw [show (field a).length+1 = digits a+1+(digits a+1) by rw [length_field]; omega,
    field, List.append_assoc, kept_append, List.reverse_append, List.reverse_append,
    List.append_assoc, List.append_assoc]
  exact machine.run_append ha hb

theorem read_rat (k : Bool) (a : Rat) (x w y z : Tape) :
    machine.run ((ratField a).length+2) (sign k, ⟨x, w, y, ratField a ++ z⟩) =
      some (if k then restore else index, ⟨x, (ratField a).reverse ++ w,
        (kept k (ratField a)).reverse ++ y, z⟩) := by
  let b := decide (a.num < 0)
  let u := field a.num.natAbs
  let v := field a.den
  let acc := (save k b).exec y
  have ha := field_run k true a.num.natAbs x (b :: w) acc (v ++ z)
  have hb := field_run k false a.den x (u.reverse ++ b :: w)
    ((kept k u).reverse ++ acc) z
  have hf := machine.run_append ha hb
  rw [show (ratField a).length+2 = (u.length+1+(v.length+1))+1 by
        change (b :: (u ++ v)).length + 2 = _
        rw [List.length_cons, List.length_append]; omega]
  change machine.run _ (sign k, ⟨x, w, y, (b :: (u ++ v)) ++ z⟩) =
    some (if k then restore else index, ⟨x, (b :: (u ++ v)).reverse ++ w,
      (kept k (b :: (u ++ v))).reverse ++ y, z⟩)
  rw [List.cons_append, List.append_assoc, List.reverse_cons, List.append_assoc,
    List.singleton_append, keep_cons, kept_append, List.reverse_append, List.reverse_append,
    List.append_assoc, List.append_assoc]
  exact hf

/-- The scan consumes the unary index and the prefix through the selected
entry. The entire prefix is recorded but only the last entry is emitted. -/
theorem select (before : List Rat) (a : Rat) (x w y z : Tape) :
    let seen := cells before ++ ratField a
    machine.run (seen.length + 3*(before.length+1))
      (index, ⟨unary before.length ++ x, w, y, seen ++ z⟩) =
      some (restore, ⟨x, seen.reverse ++ w, (ratField a).reverse ++ y, z⟩) := by
  induction before generalizing w with
  | nil =>
    change machine.run ((ratField a).length + 3)
      (index, ⟨false :: x, w, y, ratField a ++ z⟩) = _
    exact read_rat true a x w y z
  | cons b before ih =>
    let seen := cells before ++ ratField a
    have g := read_rat false b (unary before.length ++ x) w y (seen ++ z)
    have h := ih ((ratField b).reverse ++ w)
    have f := machine.run_append g h
    intro full
    have e : full = ratField b ++ seen := by simp [full, seen, cells]
    rw [e, List.length_append, List.length_cons, Lookup.unary_succ,
      List.append_assoc, List.reverse_append, List.append_assoc seen.reverse,
      show (ratField b).length + seen.length + 3*(before.length+1+1) =
        (ratField b).length + 2 + (seen.length + 3*(before.length+1)) + 1 by omega]
    exact f

theorem restore_run (x w y z : Tape) :
    machine.run (w.length+1) (restore, ⟨x, w, y, z⟩) =
      some (start, ⟨x, [], y, w.reverse ++ z⟩) := by
  induction w generalizing z with
  | nil => rfl
  | cons b w ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: z)

theorem fetch (before : List Rat) (a : Rat) (x y z : Tape) :
    let seen := cells before ++ ratField a
    machine.run (2*seen.length + 3*(before.length+1) + 2)
      (start, ⟨code (.fetch before.length) ++ x, [], y, seen ++ z⟩) =
      some (start, ⟨x, [], (ratField a).reverse ++ y, seen ++ z⟩) := by
  intro seen
  have h := select before a x [] y z
  dsimp only at h
  rw [List.append_nil] at h
  have g := restore_run x seen.reverse ((ratField a).reverse ++ y) z
  rw [List.reverse_reverse, List.length_reverse] at g
  have f := machine.run_append h g
  rw [show 2*seen.length + 3*(before.length+1) + 2 =
        seen.length + 3*(before.length+1) + (seen.length+1) + 1 by omega]
  exact f

/-- Include the eventual cost of reversing the emitted field in the
allowance of this command. The table is exactly restored. -/
theorem one (table : List Rat) (c : Cmd) (hc : Valid table c) (x y : Tape) :
    ∃ k, k + (eval table c).length ≤ (code c).length * (3*(cells table).length+3) ∧
      machine.run k (start, ⟨code c ++ x, [], y, cells table⟩) =
        some (start, ⟨x, [], (eval table c).reverse ++ y, cells table⟩) := by
  cases c with
  | bit b =>
    refine ⟨2, ?_, rfl⟩
    simp only [code, eval, List.length_cons, List.length_nil]
    omega
  | fetch i =>
    change i < table.length at hc
    let before := table.take i
    let afters := table.drop (i+1)
    let a := table[i]
    let seen := cells before ++ ratField a
    have e : cells table = seen ++ cells afters := by
      have h := List.take_append_drop (i+1) table
      rw [List.take_succ_eq_append_getElem hc, List.append_assoc, List.singleton_append] at h
      have g := congrArg cells h.symm
      simpa only [cells, List.flatMap_append, List.flatMap_cons, seen,
        before, afters, a, List.append_assoc] using g
    have g := fetch before a x y (cells afters)
    have hl : before.length = i := List.length_take_of_le (Nat.le_of_lt hc)
    dsimp only at g
    rw [hl] at g
    have ha : eval table (.fetch i) = ratField a := by
      rw [eval, List.getElem?_eq_getElem hc]
      rfl
    rw [ha, e]
    refine ⟨_, ?_, g⟩
    rw [code, List.length_cons, length_unary, Nat.succ_mul (i+1), Nat.succ_mul i]
    have hm := Nat.mul_le_mul_left i
      (show 3 ≤ 3*(seen ++ cells afters).length+3 by omega)
    simp only [seen, List.length_append] at hm ⊢
    omega

theorem commands (table : List Rat) (cmds : List Cmd)
    (h : ∀ c ∈ cmds, Valid table c) (y : Tape) :
    ∃ k, k + (cmds.flatMap (eval table)).length ≤
        (cmds.flatMap code).length * (3*(cells table).length+3) ∧
      machine.run k (start, ⟨cmds.flatMap code, [], y, cells table⟩) =
        some (start, ⟨[], [], (cmds.flatMap (eval table)).reverse ++ y, cells table⟩) := by
  induction cmds generalizing y with
  | nil => exact ⟨0, Nat.zero_le _, rfl⟩
  | cons c cmds ih =>
    obtain ⟨a, ha, e⟩ := one table c (h c List.mem_cons_self) (cmds.flatMap code) y
    obtain ⟨b, hb, g⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
      ((eval table c).reverse ++ y)
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append,
      List.length_append, Nat.add_mul, List.reverse_append, List.append_assoc]
    exact ⟨a+b, by omega, machine.run_append e g⟩

theorem clear_run (y z : Tape) :
    machine.run (z.length+1) (clear, ⟨[], [], y, z⟩) =
      some (rewind, ⟨[], [], y, []⟩) := by
  induction z with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem rewind_run (x y : Tape) :
    machine.run (y.length+1) (rewind, ⟨x, [], y, []⟩) =
      some (done, ⟨y.reverse ++ x, [], [], []⟩) := by
  induction y generalizing x with
  | nil => rfl
  | cons b y ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: x)

theorem finish (y z : Tape) :
    machine.run (z.length+y.length+3) (start, ⟨[], [], y.reverse, z⟩) =
      some (done, ⟨y, [], [], []⟩) := by
  have g := rewind_run [] y.reverse
  rw [List.reverse_reverse, List.length_reverse, List.append_nil] at g
  have h := machine.run_append (clear_run y.reverse z) g
  rw [show z.length+y.length+3 = z.length+1+(y.length+1)+1 by omega]
  exact h

theorem run (table : List Rat) (cmds : List Cmd) (h : ∀ c ∈ cmds, Valid table c) :
    SumProgram.Runs program (cost (cmds.flatMap code).length (cells table).length)
      (cmds.flatMap code) (cells table) (cmds.flatMap (eval table)) [] := by
  obtain ⟨k, hk, hr⟩ := commands table cmds h []
  rw [List.append_nil] at hr
  have g := machine.run_append hr (finish (cmds.flatMap (eval table)) (cells table))
  exact ⟨_, by unfold cost; omega, done, g, rfl⟩

end IntervalSums.Machine.Gather
