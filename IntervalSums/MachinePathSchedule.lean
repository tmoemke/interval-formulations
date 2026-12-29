/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathLayer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Varying the transition instructions from layer to layer

The iterated program sees the schedule on its fourth stack. The
suffix after the last block remains arbitrary throughout the proof.
Thus a block for the preceding layer can be added without reading
or copying the blocks that are already present.
-/
namespace IntervalSums.Machine.Path.Schedule
open SumProgram
open Iterate (clean)

def machine := Iterate.program Layer.execute
def worker := Keep.program Layer.execute
def controller := Iterate.machine worker
def start := Iterate.State.start (Q := worker.State)

def total (s m : Nat) := m*(2*s)
def bound (s m : Nat) := 2*Layer.budget s m+1
def layerTime (s m : Nat) := Layer.time s m (Layer.budget s m)
def turn (s m : Nat) := 2*bound s m+2+
  Keep.cost (layerTime s m) (bound s m + total s m) (total s m)

structure Trace (s m n : Nat) (x : Tape) (cmd : Tape → Tape) (z : Tape) : Prop where
  initial : x.length ≤ total s m
  final : z.length ≤ total s m
  size_bound : ∀ ys, (cmd ys).length ≤ n*(2*bound s m+1) + ys.length
  run : ∀ ys, ∃ t ≤ n * turn s m, controller.run t (clean start x (cmd ys)) =
    some (clean start z ys)

variable {s m n : Nat} {x y z : Tape} {cmd : Tape → Tape}

theorem init (hx : x.length ≤ total s m) : Trace s m 0 x id x := by
  refine ⟨hx,hx,fun _ => ?_,fun ys => ⟨0,Nat.zero_le _,rfl⟩⟩
  simp

def push (cmd : Tape → Tape) (c ys : Tape) := cmd (Frame.encode c.reverse ys)

theorem Trace.push {c : Tape} (h : Trace s m n x cmd y)
    (hc : c.length ≤ bound s m) (hz : z.length ≤ total s m)
    (hr : Runs Layer.execute (layerTime s m) (c ++ y) [] z []) :
    Trace s m (n+1) x (Schedule.push cmd c) z := by
  refine ⟨h.initial,hz,fun ys => ?_,fun ys => ?_⟩
  · have := h.size_bound (Frame.encode c.reverse ys)
    rw [Frame.length_encode,List.length_reverse] at this
    rw [Schedule.push,Nat.succ_mul]
    omega
  · obtain ⟨i,hi,hu⟩ := h.run (Frame.encode c.reverse ys)
    have hv := Iterate.prepend worker c.reverse y ys
    rw [List.reverse_reverse,List.length_reverse] at hv
    obtain ⟨j,hj,hw⟩ := Iterate.invoke worker (Keep.run hr ys)
    have hm := Keep.cost_mono (Nat.le_refl (layerTime s m))
      (show (c ++ y).length ≤ bound s m + total s m from by
        rw [List.length_append]; exact Nat.add_le_add hc h.final) hz
    refine ⟨_,?_,controller.run_append (controller.run_append hu hv) hw⟩
    rw [Nat.succ_mul n]
    unfold turn at *
    omega

def size (s m n : Nat) := 2*total s m+1+n*(2*bound s m+1)
def cost (s m n : Nat) := 2*size s m n + 1 + n * turn s m

theorem Trace.finish (h : Trace s m n x cmd z) :
    (Load.input x (cmd [])).length ≤ size s m n ∧
    Runs machine (cost s m n) (Load.input x (cmd [])) [] z [] := by
  have hx : (Load.input x (cmd [])).length ≤ size s m n := by
    have he := h.size_bound []
    have := h.initial
    rw [Load.length_input,size]
    rw [List.length_nil] at he
    omega
  obtain ⟨t,ht,hr⟩ := h.run []
  have g : Runs (Iterate.loop worker) (n * turn s m) x (cmd []) z [] :=
    ⟨t,ht,start,hr,rfl⟩
  exact ⟨hx,((Load.run x (cmd [])).seq g).mono (by unfold cost; omega)⟩

end IntervalSums.Machine.Path.Schedule
