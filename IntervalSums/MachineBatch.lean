/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDot
public import IntervalSums.MachineLookup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Consecutive dot products on four tapes

Each list of pairs is self-delimiting. Invoke the dot-product machine
until the source is empty, placing each canonical result in reverse
bit order on the destination. A single final reversal then restores
both the field order and the bit order in every field.

The total cost is quartic in the combined input length. We charge each
call to the bits of its own list, including its nonempty unary header.
-/
namespace IntervalSums.Machine.Batch
open Fields Multitape SumProgram
local infixl:60 " ⋄ " => SumProgram.seq

namespace Reverse

inductive State where
  | sign
  | header (more : Bool)
  | body (more : Bool)
  | done
  deriving DecidableEq, Repr

open State

/-- Move a rational field, pushing the bits in the order they are read. -/
def machine : Control State where
  enumerate _ := [sign, header true, header false, body true, body false, done]
  complete s := by
    cases s with
    | header b | body b => cases b <;> decide
    | _ => decide
  instruction q h :=
    match q with
    | .sign => h.src.map fun b => (header true, ⟨.pop, .stay, .stay, .push b⟩)
    | .header m => h.src.map fun b => (if b then header m else body m,
        ⟨.pop, save b true, .stay, .push b⟩)
    | .body m =>
      match h.width with
      | some _ => h.src.map fun b => (body m, ⟨.pop, .pop, .stay, .push b⟩)
      | none => some (if m then header false else done, Arithmetic.idle)
    | .done => none

def program : Prog := ⟨State, machine, sign⟩

theorem header_run (m : Bool) (k : Nat) (xs w ys : Tape) :
    machine.run (k+1) (header m, ⟨unary k ++ xs, w, [], ys⟩) =
      some (body m, ⟨xs, List.replicate k true ++ w, [], (unary k).reverse ++ ys⟩) := by
  induction k generalizing w ys with
  | zero => rfl
  | succ k ih =>
    rw [Lookup.unary_succ, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.replicate_succ', List.append_assoc, List.singleton_append]
    exact ih (true :: w) (true :: ys)

theorem body_run (m : Bool) (bits xs ys : Tape) :
    machine.run (bits.length+1)
      (body m, ⟨bits ++ xs, List.replicate bits.length true, [], ys⟩) =
      some (if m then header false else done, streams xs (bits.reverse ++ ys)) := by
  induction bits generalizing ys with
  | nil => rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, List.replicate_succ]
    exact ih (b :: ys)

theorem field_run (m : Bool) (a : Nat) (xs ys : Tape) :
    machine.run ((field a).length+1) (header m, streams (field a ++ xs) ys) =
      some (if m then header false else done, streams xs ((field a).reverse ++ ys)) := by
  have ha := header_run m (digits a) (word (digits a) a ++ xs) [] ys
  have hb := body_run m (word (digits a) a) xs ((unary (digits a)).reverse ++ ys)
  rw [List.append_nil] at ha
  rw [length_word] at hb
  rw [field, List.length_append, length_unary, length_word, List.append_assoc,
    List.reverse_append, List.append_assoc, Nat.add_assoc (digits a + 1)]
  exact machine.run_append ha hb

theorem run (x : Rat) (xs ys : Tape) :
    Runs program ((ratField x).length+2) (ratField x ++ xs) ys xs
      ((ratField x).reverse ++ ys) := by
  let z := decide (x.num < 0) :: ys
  have ha := field_run true x.num.natAbs (field x.den ++ xs) z
  have hb := field_run false x.den xs ((field x.num.natAbs).reverse ++ z)
  have hc := machine.run_append ha hb
  refine ⟨_, Nat.le_refl _, done, ?_, rfl⟩
  rw [show (ratField x).length + 2 =
        (field x.num.natAbs).length + 1 + ((field x.den).length + 1) + 1 by
          rw [ratField, List.length_cons, List.length_append]; omega,
      ratField, List.cons_append, List.append_assoc, List.reverse_cons, List.reverse_append,
      List.append_assoc, List.singleton_append, List.append_assoc]
  exact hc

end Reverse

namespace Loop

variable (p : Prog)

/-- Repeatedly call a program while the source stream is nonempty. -/
def machine : Control (Option p.State) where
  enumerate _ := none :: p.machine.states.map some
  complete v := by
    cases v with
    | none => exact List.mem_cons_self
    | some q => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (p.machine.complete q))
  instruction v h :=
    match v with
    | none => h.src.map fun _ => (some p.start, Arithmetic.idle)
    | some q =>
      match p.machine.instruction q h with
      | some (t,ops) => some (some t,ops)
      | none => some (none,Arithmetic.idle)

def program : Prog := ⟨Option p.State, machine p, none⟩

theorem invoke {t : Nat} {x y u v : Tape} (hx : 0 < x.length) (h : Runs p t x y u v) :
    ∃ k ≤ t+2, (machine p).run k (none, streams x y) = some (none, streams u v) := by
  obtain ⟨n,hn,q,h,hs⟩ := h
  have he : (machine p).run 1 (none, streams x y) = some (some p.start, streams x y) := by
    cases x with
    | nil => contradiction
    | cons => rfl
  have hc := p.machine.lift_run (machine p) some (by
    intro a b c d hh
    change (match p.machine.instruction a b with
      | some (c',d') => some (some c',d')
      | none => some (none,Arithmetic.idle)) = _
    rw [hh]) h
  have hf : (machine p).run 1 (some q, streams u v) = some (none, streams u v) := by
    rw [Control.step,Option.map_eq_none_iff] at hs
    change p.machine.instruction q (heads (streams u v)) = none at hs
    change ((match p.machine.instruction q (heads (streams u v)) with
      | some (c,d) => some (some c,d)
      | none => some (none,Arithmetic.idle)).map
      (fun i : Option p.State × Four Op => (i.1,applyOps i.2 (streams u v)))).bind
      ((machine p).run 0) = _
    rw [hs]
    rfl
  exact ⟨_,by omega,(machine p).run_append ((machine p).run_append he hc) hf⟩

/-- If each call consumes a nonempty block, its cost can be charged to
the length of that block. This statement also applies to empty batches. -/
theorem run {α : Type} (src : α → Tape) (dst : α → Rat) (rate : Nat → Nat)
    (mono : ∀ {s t : Nat}, s ≤ t → rate s ≤ rate t)
    (one : ∀ a xs ys, ∃ t, t+2 ≤ (src a).length * rate (src a).length ∧
      Runs p t (src a ++ xs) ys xs ((ratField (dst a)).reverse ++ ys))
    (xs : List α) (ys : Tape) :
    let l := (xs.flatMap src).length
    Runs (program p) (l * rate l) (xs.flatMap src) ys []
      ((Lookup.cells (xs.map dst)).reverse ++ ys) := by
  induction xs generalizing ys with
  | nil => exact ⟨0, Nat.zero_le _, none, rfl, rfl⟩
  | cons a xs ih =>
    intro l
    obtain ⟨t,ht,h⟩ := one a (xs.flatMap src) ys
    have hl : l = (src a).length + (xs.flatMap src).length := by
      rw [show l = ((a::xs).flatMap src).length from rfl, List.flatMap_cons, List.length_append]
    have hn : 0 < (src a ++ xs.flatMap src).length := by
      rw [List.length_append]
      by_cases hz : (src a).length = 0
      · rw [hz, Nat.zero_mul] at ht
        omega
      omega
    obtain ⟨i,hi,hu⟩ := invoke p hn h
    obtain ⟨j,hj,q,hv,hs⟩ := ih ((ratField (dst a)).reverse ++ ys)
    rw [List.flatMap_cons, List.map_cons, Lookup.cells, List.flatMap_cons,
      List.reverse_append, List.append_assoc]
    refine ⟨_,?_,q,(machine p).run_append hu hv,hs⟩
    have h₁ := Nat.mul_le_mul_left (src a).length
      (mono (show (src a).length ≤ l by omega))
    have h₂ := Nat.mul_le_mul_left (xs.flatMap src).length
      (mono (show (xs.flatMap src).length ≤ l by omega))
    rw [show l * rate l = (src a).length * rate l + (xs.flatMap src).length * rate l by
      rw [← Nat.add_mul, ← hl]]
    omega

end Loop

def evaluate : Prog := ⟨_, Dot.machine, .start⟩

def one := evaluate ⋄ rev Canonical.copy ⋄ Reverse.program

def rate (s : Nat) := Dot.cost s + 60

theorem rate_mono {s t : Nat} (h : s ≤ t) : rate s ≤ rate t := by
  have hm := Canonical.stackTime_mono .mul h
  have ha := Canonical.stackTime_mono .add (show 4*s+6 ≤ 4*t+6 by omega)
  unfold rate Dot.cost
  omega

theorem width_fold (a : Rat) (ps : List Dot.Pair) :
    Dot.width (ps.foldl Dot.step a) ≤ Dot.width a + (Dot.body ps).length := by
  induction ps generalizing a with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    have hg := Dot.growth a x y
    specialize ih (x*y+a)
    simp only [List.foldl_cons, Dot.step, Dot.body, List.flatMap_cons, List.length_append] at hg ⊢
    unfold Dot.body at ih
    omega

theorem length_result (ps : List Dot.Pair) :
    (ratField (Dot.dot ps)).length ≤ 4*(Dot.input ps).length+3 := by
  have hw := width_fold 0 ps
  rw [Dot.fold_eq, Rat.add_zero, Dot.width_zero] at hw
  have he := Dot.encoded_upper (Dot.dot ps)
  rw [Dot.length_input]
  omega

theorem one_run (ps : List Dot.Pair) (xs ys : Tape) :
    ∃ t, t+2 ≤ (Dot.input ps).length * rate (Dot.input ps).length ∧
      Runs one t (Dot.input ps ++ xs) ys xs ((ratField (Dot.dot ps)).reverse ++ ys) := by
  obtain ⟨k,hk,h⟩ := Dot.run ps xs ys
  have he : Runs evaluate k (Dot.input ps ++ xs) ys xs (ratField (Dot.dot ps) ++ ys) :=
    ⟨k,Nat.le_refl _,Dot.Loop.State.output .done,h⟩
  have hc := (Canonical.copy_run (Dot.dot ps) ys xs).rev
  have hr := Reverse.run (Dot.dot ps) xs ys
  refine ⟨_, ?_, (he.seq hc).seq hr⟩
  have hl := length_result ps
  have hp := Dot.length_input ps
  unfold Dot.Loop.stackTime at hk
  unfold rate
  rw [Nat.mul_add] at hk ⊢
  omega

def program := Loop.program one

def input (xs : List (List Dot.Pair)) := xs.flatMap Dot.input

def stackTime (s : Nat) := s * rate s

def cost (xs : List (List Dot.Pair)) := stackTime (input xs).length

theorem stackTime_mono {s t : Nat} (h : s ≤ t) : stackTime s ≤ stackTime t :=
  Nat.mul_le_mul h (rate_mono h)

theorem run (xs : List (List Dot.Pair)) (ys : Tape) :
    Runs program (cost xs) (input xs) ys [] ((Lookup.cells (xs.map Dot.dot)).reverse ++ ys) :=
  Loop.run one Dot.input Dot.dot rate rate_mono one_run xs ys

def time (s : Nat) := 2 * stackTime s

theorem time_eq (s : Nat) :
    time s = s * ((2016*s^3 + 5364*s^2 + 6464*s + 2742) +
      (2016*(4*s+6)^3 + 5490*(4*s+6)^2 + 6970*(4*s+6) + 3530) + 16*s+142) := by
  have he : 2 * rate s = Canonical.time .mul s + Canonical.time .add (4*s+6) +
      16*s+142 := by unfold rate Dot.cost Canonical.time; omega
  rw [time, stackTime, Nat.mul_left_comm 2 s, he, Canonical.time_eq, Canonical.time_eq]

theorem tapes (xs : List (List Dot.Pair)) (ys : Tape) :
    ∃ k ≤ time (input xs).length, ∃ q, (compile program.machine).Halts k
      (setup (program.start, streams (input xs) ys))
      (setup (q, streams [] ((Lookup.cells (xs.map Dot.dot)).reverse ++ ys))) :=
  (run xs ys).tapes

end IntervalSums.Machine.Batch
