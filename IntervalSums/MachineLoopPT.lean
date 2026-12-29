/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePairPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Data-dependent iteration

Zeroes on a tape count the iterations. The proof of the step can use
an arbitrary index for each reachable state. The machine is given only
the bits of that state. Its polynomial cost also bounds the length of
every intermediate result, so no additional workspace premise is needed.
-/
namespace IntervalSums.Machine
open SumProgram

def ticks (n : Nat) : Tape := List.replicate n false

@[simp] theorem length_ticks (n : Nat) : (ticks n).length = n := List.length_replicate

theorem schedule_ticks (n : Nat) : Iterate.schedule n [] = ticks n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Iterate.schedule,ih]
    simp [ticks,Frame.encode,List.replicate_succ]

variable {ι : Type} {R n : ι → Nat} {x : ι → Tape}

theorem PT.count_bound (h : PT R x (fun i => ticks (n i))) : Bound R n := by
  simpa only [Short,length_ticks] using h.output

/-- Isochronous allowance for a family of steps. No time bound is
encoded in the program, and the actual running times may differ. -/
theorem PT.iter (hn : PT R x (fun i => ticks (n i))) (s : ι → Nat → Tape)
    (h0 : PT R x (fun i => s i 0))
    (hstep : PT (fun j : (i : ι) × Fin (n i) => R j.1)
      (fun j => s j.1 j.2.val) (fun j => s j.1 (j.2.val+1))) :
    PT R x (fun i => s i (n i)) := by
  obtain ⟨p,t,⟨d,hd⟩,hp⟩ := hstep.run
  obtain ⟨a,ha⟩ := h0.output
  obtain ⟨b,hb⟩ := hstep.output
  let l := fun i => (R i+2)^a+(R i+2)^b
  let u := fun i => (R i+2)^d
  have he := (Bound.base R).inc 2
  have hl : Bound R l := (he.pow a).add (he.pow b)
  have hu : Bound R u := he.pow d
  have hc : Bound R (fun i => Iterate.cost (n i) (u i) (l i) 0) :=
    ((hl.scale 4).inc 3).add
      (hn.count_bound.mul ((((hu.scale 4).add (hl.scale 6)).inc (9*0)).inc 10))
  have hs : PT R x (fun i => Iterate.input [] (n i) (s i 0)) := by
    simpa only [Iterate.input,Load.input,schedule_ticks] using h0.pair hn
  apply hs.comp
  refine ⟨hs.output,Iterate.program p,_,hc,fun i => ?_⟩
  apply Iterate.run p (s i) []
  · intro j hj
    exact (hp ⟨i,j,hj⟩).mono (hd ⟨i,j,hj⟩)
  · intro j hj
    cases j with
    | zero => exact Nat.le_trans (ha i) (Nat.le_add_right _ _)
    | succ j => exact Nat.le_trans (hb ⟨i,j,hj⟩) (Nat.le_add_left _ _)

end IntervalSums.Machine
