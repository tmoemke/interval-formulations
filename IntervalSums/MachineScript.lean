/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGather
public import IntervalSums.MachineLoad
public import IntervalSums.MachineRound
public import IntervalSums.MachineBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A fixed list of literals and table references

Only the table values change from one iteration to the next. Compile
the references to positions once, in any supplied enumeration. The
first machine expands them and the second evaluates the triple sums.
-/
namespace IntervalSums.Machine.Script
open Gather SumProgram
open Lookup (cells)
open Enumerate (Input)

abbrev Atom (α : Type) := Bool ⊕ α
abbrev Code (α : Type) := List (Atom α)
variable {α β : Type}

def emit (s : Tape) : Code α := s.map Sum.inl

def read (f : α → Rat) : Atom α → Tape
  | .inl b => [b]
  | .inr i => ratField (f i)

def render (f : α → Rat) (s : Code α) := s.flatMap (read f)

@[simp] theorem render_emit (f : α → Rat) (s : Tape) : render f (emit s) = s := by
  induction s with
  | nil => rfl
  | cons b s ih => exact congrArg (b :: ·) ih

@[simp] theorem render_append (f : α → Rat) (s t : Code α) :
    render f (s ++ t) = render f s ++ render f t := List.flatMap_append

@[simp] theorem render_flatMap (f : α → Rat) (xs : List β) (g : β → Code α) :
    render f (xs.flatMap g) = xs.flatMap (fun x => render f (g x)) := List.flatMap_assoc

@[simp] theorem render_ref (f : α → Rat) (i : α) : render f [Sum.inr i] = ratField (f i) :=
  List.append_nil _

variable [DecidableEq α] (o : Input α)

def command : Atom α → Cmd
  | .inl b => .bit b
  | .inr i => .fetch (o.data.idxOf i)

def bits (s : Code α) := (s.map (command o)).flatMap code

def data (o : Input α) (f : α → Rat) := cells (o.data.map f)

def program := SumProgram.seq (SumProgram.seq Load.program Gather.program) Round.program

theorem fetch (s : Code α) (f : α → Rat) :
    let m := (bits o s).length
    let l := (data o f).length
    Runs Gather.program (cost m l) (bits o s) (data o f) (render f s) [] ∧
      (render f s).length ≤ m*(3*l+3) := by
  have hv : ∀ c ∈ s.map (command o), Valid (o.data.map f) c := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    cases i with
    | inl => trivial
    | inr i =>
      rw [command, Valid, List.length_map]
      exact List.idxOf_lt_length_iff.mpr (o.complete _)
  have he : (s.map (command o)).flatMap (eval (o.data.map f)) = render f s := by
    rw [List.flatMap_map, render]
    congr 1
    funext a
    cases a with
    | inl => rfl
    | inr i => simp [eval, command, read, List.getElem?_idxOf (o.complete i)]
  obtain ⟨k,hk,_⟩ := commands _ _ hv []
  have hr := Gather.run _ _ hv
  rw [he] at hk hr
  exact ⟨hr, (Nat.le_add_left _ _).trans hk⟩

def preamble (s : Code α) := Frame.encode (bits o s) []

theorem load (s : Code α) (v : Tape) :
    preamble o s ++ v = Load.input (bits o s) v := by
  unfold preamble Load.input
  generalize bits o s = t
  induction t with
  | nil => rfl
  | cons b t ih => simp only [Frame.encode, List.cons_append, ih]

def allowance (m l : Nat) :=
  2*(2*m+1+l) + 1 + cost m l + 1 + Round.stackTime (m*(3*l+3))

theorem update (s : Code α) (f : α → Rat) (xs : List (List Triple.Term))
    (h : render f s = Round.input xs) {l : Nat} (hl : (data o f).length ≤ l) :
    Runs program (allowance (bits o s).length l) (preamble o s ++ data o f) []
      (cells (xs.map Triple.total)) [] := by
  obtain ⟨a,b⟩ := fetch o s f
  rw [h] at a b
  rw [load]
  apply (((Load.run _ _).seq a).seq (Round.run xs)).mono
  have hc := Nat.mul_le_mul_left (bits o s).length (show 3*(data o f).length+3 ≤ 3*l+3 by omega)
  have hd := Round.stackTime_mono (b.trans hc)
  rw [Load.length_input, allowance]
  unfold cost
  omega

end IntervalSums.Machine.Script
