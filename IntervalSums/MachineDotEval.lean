/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executing the compiled tape transitions

The list of every possible finite-control state certifies finiteness.
An execution needs only the current state. Projecting the transition
function before compiling executable Lean code avoids constructing that
list at runtime. The projected step is definitionally equal to the tape
step. The tail-recursive loop below returns exactly the halting time
and configuration, or none if the supplied time bound is exceeded.
-/

namespace IntervalSums.Machine.Multitape
open Fields hiding Phase
variable {Q : Type} (p : Control Q)

abbrev Configuration (Q : Type) := Phase Q × Layout

def transition (x : Configuration Q) : Option (Configuration Q) :=
  let h := readAll x.2
  let a : Option (Phase Q × Four Action) :=
    match x.1 with
    | .start v => (p.instruction v h).map fun i =>
        (.finish i.1 (pendingAll i.2), firstAll i.2 h)
    | .finish v b => some (.start v, secondAll b h)
  a.map fun i => (i.1, moveAll i.2 x.2)

theorem transition_eq (x : Configuration Q) : transition p x = (compile p).step x := rfl

def countRun : Nat → Nat → Configuration Q → Option (Nat × Configuration Q)
  | 0, k, x =>
    match transition p x with
    | none => some (k,x)
    | some _ => none
  | fuel+1, k, x =>
    match transition p x with
    | none => some (k,x)
    | some y => countRun fuel (k+1) y

def runUntil (fuel : Nat) (x : Configuration Q) := countRun p fuel 0 x

variable {x y : Configuration Q} {fuel t : Nat}

theorem countRun_of_halts (h : (compile p).Halts t x y) (le : t ≤ fuel) (k : Nat) :
    countRun p fuel k x = some (k+t,y) := by
  induction t generalizing x fuel k with
  | zero =>
    have e : x = y := Option.some.inj h.1
    subst x
    cases fuel <;> rw [countRun, transition_eq, h.2] <;> rfl
  | succ t ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hr := h.1
      rw [TM.run] at hr
      obtain ⟨z, he, hz⟩ := Option.bind_eq_some_iff.mp hr
      rw [countRun, transition_eq, he, show k+(t+1) = k+1+t by omega]
      exact ih ⟨hz,h.2⟩ (by omega) (k+1)

theorem countRun_sound {k : Nat} (h : countRun p fuel k x = some (t,y)) :
    ∃ j ≤ fuel, t = k+j ∧ (compile p).Halts j x y := by
  induction fuel generalizing x k with
  | zero =>
    rw [countRun, transition_eq] at h
    cases e : (compile p).step x with
    | none =>
      rw [e] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨0, Nat.le_refl _, rfl, rfl, e⟩
    | some z => rw [e] at h; contradiction
  | succ fuel ih =>
    rw [countRun, transition_eq] at h
    cases e : (compile p).step x with
    | none =>
      rw [e] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨0, Nat.zero_le _, rfl, rfl, e⟩
    | some z =>
      rw [e] at h
      obtain ⟨j,hj,ht,hr,hs⟩ := ih (x := z) (k := k+1) h
      refine ⟨j+1, by omega, by omega, ?_, hs⟩
      rw [TM.run, e, Option.bind_some, hr]

theorem runUntil_iff : runUntil p fuel x = some (t,y) ↔
    t ≤ fuel ∧ (compile p).Halts t x y := by
  constructor
  · intro h
    obtain ⟨j, hj, ht, hr⟩ := countRun_sound p h
    rw [Nat.zero_add] at ht
    rw [ht]
    exact ⟨hj,hr⟩
  · rintro ⟨ht,h⟩
    simpa only [Nat.zero_add] using! countRun_of_halts p h ht 0

def outputBits (s : Strip) := (s.read :: s.right).filterMap id

theorem outputBits_strip (bits : Tape) : outputBits (strip bits) = bits := by
  cases bits <;> simp [outputBits, strip]

end IntervalSums.Machine.Multitape

namespace IntervalSums.Machine.Dot
open Multitape

/-- Use a chosen step limit on arbitrary bitstreams. The output is read
from the fourth tape when the control has halted. -/
def executeWith (fuel : Nat) (src : Tape) : Option Tape :=
  (runUntil machine fuel (setup (initial src []))).map fun r => outputBits r.2.2.dst

/-- The proved budget applies to valid encodings of interleaved pairs. -/
def execute (src : Tape) := executeWith (time src.length) src

theorem execute_eq (pairs : List Pair) :
    execute (input pairs) = some (ratField (dot pairs)) := by
  obtain ⟨t, ht, h, _⟩ := computes pairs
  have he := (runUntil_iff machine).mpr ⟨ht, h⟩
  rw [execute, executeWith, he, Option.map_some]
  exact congrArg some (outputBits_strip _)

/-- Encode, run the tape machine and decode its actual output. -/
def evaluate (pairs : List Pair) : Option Rat :=
  (execute (input pairs)).bind Codec.rat.decode?

theorem evaluate_eq (pairs : List Pair) : evaluate pairs = some (dot pairs) := by
  rw [evaluate, execute_eq, Option.bind_some]
  exact Codec.rat.decode?_encode _

end IntervalSums.Machine.Dot
