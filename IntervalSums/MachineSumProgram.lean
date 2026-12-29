/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineProduct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Composing finite controls on two streams

At a subroutine boundary the two middle stacks are empty. A program
may finish in any halting state. Sequencing redirects each such state
to the start of the next program in one step. A binary choice consumes
one bit from either stream. Both constructions keep a finite control.
-/

namespace IntervalSums.Machine.SumProgram
open Fields Multitape

structure Prog where
  State : Type
  machine : Control State
  start : State

def streams (x y : Tape) : Four Tape := ⟨x, [], [], y⟩

def Runs (p : Prog) (n : Nat) (x y u v : Tape) : Prop :=
  ∃ k ≤ n, ∃ q, p.machine.Halts k (p.start, streams x y) (q, streams u v)

variable {p q : Prog} {x y u v w z : Tape} {n m : Nat}

theorem Runs.mono (h : Runs p n x y u v) (e : n ≤ m) : Runs p m x y u v := by
  obtain ⟨k, hk, s, h⟩ := h
  exact ⟨k, Nat.le_trans hk e, s, h⟩

theorem Runs.tapes (h : Runs p n x y u v) :
    ∃ k ≤ 2*n, ∃ s, (compile p.machine).Halts k (setup (p.start, streams x y))
      (setup (s, streams u v)) := by
  obtain ⟨k, hk, s, h⟩ := h
  exact ⟨_, Nat.mul_le_mul_left 2 hk, s, simulate _ h⟩

def rev (p : Prog) : Prog := ⟨p.State, flipped p.machine, p.start⟩

theorem Runs.rev (h : Runs p n x y u v) : Runs (SumProgram.rev p) n y x v u := by
  obtain ⟨k, hk, s, h, hh⟩ := h
  refine ⟨k, hk, s, flip_run p.machine h, ?_⟩
  rw [Control.step, Option.map_eq_none_iff] at hh
  change p.machine.instruction s (heads (streams u v)) = none at hh
  rw [Control.step, Option.map_eq_none_iff]
  change (p.machine.instruction s (heads (streams u v))).map _ = none
  rw [hh]
  rfl

def lift {Q R : Type} (p : Control Q) (f : Q → R) (s : Q) (h : Four Cell) :=
  (p.instruction s h).map fun a => (f a.1, a.2)

theorem halt_lift {Q R : Type} (a : Control Q) (b : Control R) (f : Q → R)
    (e : ∀ s h, b.instruction (f s) h = lift a f s h)
    {t : Nat} {s s' : Q} {r r' : Four Tape} (h : a.Halts t (s,r) (s',r')) :
    b.Halts t (f s, r) (f s', r') := by
  refine ⟨a.lift_run b f ?_ h.1, ?_⟩
  · intro j h k ops he
    rw [e, lift, he]
    rfl
  · have hh := h.2
    rw [Control.step, Option.map_eq_none_iff] at hh ⊢
    change a.instruction s' (heads r') = none at hh
    change b.instruction (f s') (heads r') = none
    rw [e, lift, hh]
    rfl

def seq (p q : Prog) : Prog where
  State := Sum p.State q.State
  start := .inl p.start
  machine := {
    enumerate _ := p.machine.states.map Sum.inl ++ q.machine.states.map Sum.inr
    complete s := by
      cases s with
      | inl a => exact List.mem_append_left _ (List.mem_map_of_mem (p.machine.complete a))
      | inr b => exact List.mem_append_right _ (List.mem_map_of_mem (q.machine.complete b))
    instruction s h := match s with
      | .inl a => match p.machine.instruction a h with
        | some (t, ops) => some (.inl t, ops)
        | none => some (.inr q.start, Arithmetic.idle)
      | .inr b => lift q.machine Sum.inr b h
  }

theorem Runs.seq (h : Runs p n x y u v) (g : Runs q m u v w z) :
    Runs (SumProgram.seq p q) (n+1+m) x y w z := by
  obtain ⟨i, hi, a, ha, hs⟩ := h
  obtain ⟨j, hj, b, hb⟩ := g
  let c := (SumProgram.seq p q).machine
  have hn := p.machine.lift_run c Sum.inl (by
    intro s h s' ops he
    change (match p.machine.instruction s h with
      | some (t, acts) => some (Sum.inl t, acts)
      | none => some (Sum.inr q.start, Arithmetic.idle)) = _
    rw [he]) ha
  have hr : c.run 1 (Sum.inl a, streams u v) = some (Sum.inr q.start, streams u v) := by
    rw [Control.step, Option.map_eq_none_iff] at hs
    change p.machine.instruction a (heads (streams u v)) = none at hs
    rw [Control.run, Control.step]
    change ((match p.machine.instruction a (heads (streams u v)) with
      | some (t, acts) => some (Sum.inl t, acts)
      | none => some (Sum.inr q.start, Arithmetic.idle)).map
        (fun i : Sum p.State q.State × Four Op => (i.1, applyOps i.2 (streams u v)))).bind (c.run 0) = _
    rw [hs]
    rfl
  have ht := halt_lift q.machine c Sum.inr (fun _ _ => rfl) hb
  exact ⟨i+1+j, by omega, Sum.inr b, c.run_append (c.run_append hn hr) ht.1, ht.2⟩

/-- Branch on the first input bit. Wrap in `rev` to test an output bit. -/
def branch (p q : Prog) : Prog where
  State := Option (Sum p.State q.State)
  start := none
  machine := {
    enumerate _ := none ::
      (p.machine.states.map (fun v => some (.inl v)) ++
        q.machine.states.map (fun v => some (.inr v)))
    complete s := by
      cases s with
      | none => exact List.mem_cons_self
      | some ab =>
        apply List.mem_cons_of_mem
        cases ab with
        | inl a => exact List.mem_append_left _ (List.mem_map_of_mem (p.machine.complete a))
        | inr b => exact List.mem_append_right _ (List.mem_map_of_mem (q.machine.complete b))
    instruction s h := match s with
      | none => h.src.map fun b => (some (if b then .inr q.start else .inl p.start),
          ⟨.pop,.stay,.stay,.stay⟩)
      | some (.inl a) => lift p.machine (fun v => some (.inl v)) a h
      | some (.inr b) => lift q.machine (fun v => some (.inr v)) b h
  }

theorem choose (b : Bool) (h : Runs (if b then q else p) n x y u v) :
    Runs (branch p q) (n+1) (b :: x) y u v := by
  let c := (branch p q).machine
  cases b
  · obtain ⟨k, hk, s, ht⟩ := h
    have hh := halt_lift p.machine c (fun a => some (Sum.inl a)) (fun _ _ => rfl) ht
    exact ⟨k+1, by omega, some (Sum.inl s), hh.1, hh.2⟩
  · obtain ⟨k, hk, s, ht⟩ := h
    have hh := halt_lift q.machine c (fun a => some (Sum.inr a)) (fun _ _ => rfl) ht
    exact ⟨k+1, by omega, some (Sum.inr s), hh.1, hh.2⟩

def single (op : Op) : Prog where
  State := Bool
  start := false
  machine := {
    enumerate _ := [false, true]
    complete s := by cases s <;> decide
    instruction s _ := if s then none else some (true, ⟨.stay,.stay,.stay,op⟩)
  }

theorem emit (b : Bool) (x y : Tape) : Runs (single (.push b)) 1 x y x (b :: y) :=
  ⟨1, Nat.le_refl _, true, rfl, rfl⟩

theorem drop (b : Bool) (x y : Tape) : Runs (single .pop) 1 x (b :: y) x y :=
  ⟨1, Nat.le_refl _, true, rfl, rfl⟩

end IntervalSums.Machine.SumProgram
