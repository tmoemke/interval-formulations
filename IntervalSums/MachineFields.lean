/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCodec

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a field on binary stacks

Each step sees the finite control and one symbol (or blank) of each of four
stacks. It pops, pushes one bit or does nothing, independently for each stack.
A header is copied to the width stack as it is scanned. One width bit pays
for one payload bit. To preserve order, the selected bits first accumulate
in reverse and then move to the destination. No transition inspects a stack
length or performs an arithmetic operation on the represented number.

Theorems use exact step counts. The machine is allowed to halt on malformed
fields; decoding and checking a whole canonical input is a separate task.
-/

namespace IntervalSums.Machine.Fields

inductive Op where
  | stay
  | pop
  | push (bit : Bool)
  deriving DecidableEq, Repr

def Op.exec : Op → Tape → Tape
  | .stay, xs => xs
  | .pop, xs => xs.tail
  | .push b, xs => b :: xs

/-- Input, width counter, reversal buffer, output. -/
structure Four (α : Type) where
  src : α
  width : α
  buf : α
  dst : α
  deriving DecidableEq, Repr

def heads (s : Four Tape) : Four (Option Bool) :=
  ⟨s.src.head?, s.width.head?, s.buf.head?, s.dst.head?⟩

def applyOps (ops : Four Op) (s : Four Tape) : Four Tape :=
  ⟨ops.src.exec s.src, ops.width.exec s.width, ops.buf.exec s.buf, ops.dst.exec s.dst⟩

structure Control (Q : Type) where
  enumerate : Unit → List Q
  complete : ∀ q, q ∈ enumerate ()
  instruction : Q → Four (Option Bool) → Option (Q × Four Op)

/-- Enumeration certifies finiteness. Delay constructing the list until
it is requested, since a run uses only the transition function. -/
def Control.states {Q : Type} (p : Control Q) := p.enumerate ()

abbrev Config (Q : Type) := Q × Four Tape

namespace Control
variable {Q : Type} (p : Control Q)

def step (x : Config Q) : Option (Config Q) :=
  (p.instruction x.1 (heads x.2)).map (fun i => (i.1, applyOps i.2 x.2))

/-- Once a control has halted, asking for even one more step fails. -/
def run : Nat → Config Q → Option (Config Q)
  | 0, x => some x
  | n+1, x => (p.step x).bind (run n)

theorem run_append {n m : Nat} {x y z : Config Q}
    (h : p.run n x = some y) (g : p.run m y = some z) : p.run (n+m) x = some z := by
  induction n generalizing x with
  | zero =>
    rw [run, Option.some.injEq] at h
    rwa [Nat.zero_add, h]
  | succ n ih =>
    rw [Nat.succ_add, run]
    rw [run] at h
    obtain ⟨x', e, hx⟩ := Option.bind_eq_some_iff.mp h
    rw [e, Option.bind_some]
    exact ih hx

def Halts (n : Nat) (x y : Config Q) := p.run n x = some y ∧ p.step y = none

theorem unique {n m : Nat} {x y z : Config Q}
    (h : p.Halts n x y) (g : p.Halts m x z) : n = m ∧ y = z := by
  induction n generalizing m x with
  | zero =>
    have e : x = y := Option.some.inj h.1
    subst y
    cases m with
    | zero => exact ⟨rfl, Option.some.inj g.1⟩
    | succ m =>
      have k := g.1
      rw [run, h.2] at k
      contradiction
  | succ n ih =>
    have k := h.1
    rw [run] at k
    obtain ⟨x', e, hx⟩ := Option.bind_eq_some_iff.mp k
    cases m with
    | zero =>
      have he : x = z := Option.some.inj g.1
      rw [he, g.2] at e
      contradiction
    | succ m =>
      have k' := g.1
      rw [run, e, Option.bind_some] at k'
      obtain ⟨eq, out⟩ := ih (m := m) ⟨hx,h.2⟩ ⟨k',g.2⟩
      exact ⟨congrArg Nat.succ eq, out⟩
end Control

inductive Phase where
  | sign
  | header (more : Bool)
  | body (more : Bool)
  | rewind
  | done
  deriving DecidableEq, Repr

open Phase

/-- Select the header and the body independently. In particular one may
strip the unary width to make a little-endian operand available. -/
structure Mode where
  framing : Bool
  payload : Bool
  deriving DecidableEq, Repr

def copy : Mode := ⟨true, true⟩
def skip : Mode := ⟨false, false⟩
def unpack : Mode := ⟨false, true⟩

def save (keep b : Bool) : Op := if keep then .push b else .stay
def kept (keep : Bool) (x : Tape) := if keep then x else []

def fields (m : Mode) : Control Phase where
  enumerate _ := [sign, header false, header true, body false, body true, rewind, done]
  complete q := by
    cases q with
    | header b | body b => cases b <;> decide
    | _ => decide
  instruction q h :=
    match q with
    | .sign => h.src.map (fun b => (header true,
        ⟨.pop, .stay, save m.payload b, .stay⟩))
    | .header more => h.src.map (fun b =>
        (if b then header more else body more,
         ⟨.pop, save b true, save m.framing b, .stay⟩))
    | .body more =>
      match h.width with
      | some _ => h.src.map (fun b => (body more,
          ⟨.pop, .pop, save m.payload b, .stay⟩))
      | none => some (if more then header false else rewind,
          ⟨.stay, .stay, .stay, .stay⟩)
    | .rewind =>
      match h.buf with
      | some b => some (rewind, ⟨.stay, .stay, .pop, .push b⟩)
      | none => some (done, ⟨.stay, .stay, .stay, .stay⟩)
    | .done => none

variable (m : Mode)

theorem keep_cons (keep b : Bool) (xs acc : Tape) :
    (kept keep (b :: xs)).reverse ++ acc =
      (kept keep xs).reverse ++ (save keep b).exec acc := by
  cases keep <;> simp [kept, save, Op.exec]

theorem header_run (more : Bool) (k : Nat) (x w acc y : Tape) :
    (fields m).run (k+1) (header more, ⟨unary k ++ x, w, acc, y⟩) =
      some (body more, ⟨x, List.replicate k true ++ w,
        (kept m.framing (unary k)).reverse ++ acc, y⟩) := by
  induction k generalizing w acc with
  | zero =>
    cases m with
    | mk f p => cases f <;> rfl
  | succ k ih =>
    have hu : unary (k+1) = true :: unary k := by simp [unary, List.replicate_succ]
    rw [hu, keep_cons, Control.run]
    have hr : List.replicate (k+1) true ++ w = List.replicate k true ++ true :: w := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hr]
    exact ih (true :: w) ((save m.framing true).exec acc)

theorem body_run (more : Bool) (bits xs acc y : Tape) :
    (fields m).run (bits.length+1)
      (body more, ⟨bits ++ xs, List.replicate bits.length true, acc, y⟩) =
      some ((if more then header false else rewind),
        ⟨xs, [], (kept m.payload bits).reverse ++ acc, y⟩) := by
  induction bits generalizing acc with
  | nil =>
    cases m with
    | mk f p => cases p <;> rfl
  | cons b bits ih =>
    rw [keep_cons, List.length_cons, List.replicate_succ, Control.run]
    exact ih ((save m.payload b).exec acc)

theorem rewind_run (bits xs y : Tape) :
    (fields m).run (bits.length+1) (rewind, ⟨xs, [], bits, y⟩) =
      some (done, ⟨xs, [], [], bits.reverse ++ y⟩) := by
  induction bits generalizing y with
  | nil => rfl
  | cons b bits ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Control.run]
    exact ih (b :: y)

def selected (n : Nat) : Tape :=
  kept m.framing (unary (digits n)) ++ kept m.payload (word (digits n) n)

def selectedRat (x : Rat) : Tape :=
  kept m.payload [decide (x.num < 0)] ++ selected m x.num.natAbs ++ selected m x.den

theorem field_run (more : Bool) (n : Nat) (xs acc y : Tape) :
    (fields m).run ((field n).length+1)
      (header more, ⟨field n ++ xs, [], acc, y⟩) =
      some ((if more then header false else rewind),
        ⟨xs, [], (selected m n).reverse ++ acc, y⟩) := by
  have hh := header_run m more (digits n) (word (digits n) n ++ xs) [] acc y
  have hb := body_run m more (word (digits n) n) xs
    ((kept m.framing (unary (digits n))).reverse ++ acc) y
  rw [List.append_nil] at hh
  rw [length_word] at hb
  have hr := (fields m).run_append hh hb
  rw [show (field n).length + 1 = digits n + 1 + (digits n + 1) by
        rw [length_field]; omega,
      field, List.append_assoc, selected, List.reverse_append, List.append_assoc]
  exact hr

theorem rat_run (x : Rat) (xs y : Tape) :
    (fields m).run ((ratField x).length + 2)
      (sign, ⟨ratField x ++ xs, [], [], y⟩) =
      some (rewind, ⟨xs, [], (selectedRat m x).reverse, y⟩) := by
  let b := decide (x.num < 0)
  have sn : (fields m).run 1 (sign, ⟨ratField x ++ xs, [], [], y⟩) =
      some (header true,
        ⟨field x.num.natAbs ++ (field x.den ++ xs), [], (kept m.payload [b]).reverse, y⟩) := by
    rw [ratField, List.cons_append, List.append_assoc]
    cases m with
    | mk f p => cases p <;> rfl
  have hn := field_run m true x.num.natAbs (field x.den ++ xs)
    (kept m.payload [b]).reverse y
  have hd := field_run m false x.den xs
    ((selected m x.num.natAbs).reverse ++ (kept m.payload [b]).reverse) y
  rw [selectedRat, List.reverse_append, List.reverse_append,
    show (ratField x).length + 2 =
      1 + ((field x.num.natAbs).length+1) + ((field x.den).length+1) by
        rw [ratField, List.length_cons, List.length_append]; omega]
  exact (fields m).run_append ((fields m).run_append sn hn) hd

/-- Clean entry and exit configurations. The suffix and the pre-existing
output are arbitrary. Both work stacks start and finish empty. -/
def clean (q : Phase) (x y : Tape) : Config Phase := (q, ⟨x, [], [], y⟩)

theorem halt_after_rewind {q : Phase} {t : Nat} {xs ys out src : Tape}
    (h : (fields m).run t (clean q src ys) =
      some (rewind, ⟨xs, [], out.reverse, ys⟩)) :
    (fields m).Halts (t + (out.length+1)) (clean q src ys) (clean done xs (out ++ ys)) := by
  have e := rewind_run m out.reverse xs ys
  rw [List.length_reverse, List.reverse_reverse] at e
  exact ⟨(fields m).run_append h e, rfl⟩

theorem field_halts (n : Nat) (xs y : Tape) :
    (fields m).Halts ((field n).length + 1 + ((selected m n).length+1))
      (clean (header false) (field n ++ xs) y)
      (clean done xs (selected m n ++ y)) := by
  apply halt_after_rewind
  have h := field_run m false n xs [] y
  rwa [List.append_nil] at h

theorem rat_halts (x : Rat) (xs y : Tape) :
    (fields m).Halts ((ratField x).length + 2 + ((selectedRat m x).length+1))
      (clean sign (ratField x ++ xs) y)
      (clean done xs (selectedRat m x ++ y)) :=
  halt_after_rewind m (rat_run m x xs y)

theorem copy_field (n : Nat) (xs y : Tape) :
    (fields copy).Halts (2 * (field n).length + 2)
      (clean (header false) (field n ++ xs) y) (clean done xs (field n ++ y)) := by
  have h := field_halts copy n xs y
  rw [show selected copy n = field n from rfl] at h
  rw [show 2 * (field n).length + 2 = (field n).length + 1 + ((field n).length + 1) by omega]
  exact h

theorem skip_field (n : Nat) (xs y : Tape) :
    (fields skip).Halts ((field n).length + 2)
      (clean (header false) (field n ++ xs) y) (clean done xs y) := by
  exact field_halts skip n xs y

theorem unpack_field (n : Nat) (xs y : Tape) :
    (fields unpack).Halts (3 * digits n + 3)
      (clean (header false) (field n ++ xs) y)
      (clean done xs (word (digits n) n ++ y)) := by
  have h := field_halts unpack n xs y
  rw [show selected unpack n = word (digits n) n from rfl, length_word, length_field] at h
  rw [show 3 * digits n + 3 = 2 * digits n + 1 + 1 + (digits n + 1) by omega]
  exact h

theorem copy_rat (x : Rat) (xs y : Tape) :
    (fields copy).Halts (2 * (ratField x).length + 3)
      (clean sign (ratField x ++ xs) y) (clean done xs (ratField x ++ y)) := by
  have h := rat_halts copy x xs y
  rw [show selectedRat copy x = ratField x by
      simp [selectedRat, copy, kept, ratField, selected, field]] at h
  rw [show 2 * (ratField x).length + 3 =
      (ratField x).length + 2 + ((ratField x).length + 1) by omega]
  exact h

theorem skip_rat (x : Rat) (xs y : Tape) :
    (fields skip).Halts ((ratField x).length + 3)
      (clean sign (ratField x ++ xs) y) (clean done xs y) := by
  exact rat_halts skip x xs y

end IntervalSums.Machine.Fields
