/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineBatch
public import IntervalSums.MachineTriple
public import IntervalSums.MachineAssemble

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A round of triple sums on four tapes

One input block per output entry gives the coefficient and two child
values of each summand. The machine evaluates the blocks in order and
returns a flat array of canonical fields on the source tape. Empty blocks
contribute a zero field. The batch as a whole may also be empty.

The output has at most seven bits per input bit. In particular, restoring
the order of the array takes only linear time.
-/
namespace IntervalSums.Machine.Round
open SumProgram
local infixl:60 " ⋄ " => SumProgram.seq

def input (xs : List (List Triple.Term)) := xs.flatMap Triple.input

def evaluate : Prog := ⟨_, Triple.machine, .start⟩

def one := evaluate ⋄ rev Canonical.copy ⋄ Batch.Reverse.program

def rate (s : Nat) := Triple.cost s + 60

theorem rate_mono {s t : Nat} (h : s ≤ t) : rate s ≤ rate t := by
  have hm := Canonical.stackTime_mono .mul h
  have hm' := Canonical.stackTime_mono .mul (show 4*s+6 ≤ 4*t+6 by omega)
  have ha := Canonical.stackTime_mono .add (show 4*s+6 ≤ 4*t+6 by omega)
  unfold rate Triple.cost
  omega

theorem width_fold (a : Rat) (ts : List Triple.Term) :
    Dot.width (ts.foldl Triple.step a) ≤ Dot.width a + (Triple.body ts).length := by
  induction ts generalizing a with
  | nil => exact Nat.le_refl _
  | cons p ts ih =>
    obtain ⟨x,y,z⟩ := p
    have hg := (Triple.update_spec _ a x y z [] [] (Nat.le_refl _)).1
    specialize ih (x*y*z+a)
    simp only [List.foldl_cons, Triple.step, Triple.body, List.flatMap_cons, List.length_append]
    unfold Triple.body at ih
    omega

theorem length_result (ts : List Triple.Term) :
    (ratField (Triple.total ts)).length ≤ 4*(Triple.input ts).length+3 := by
  have hw := width_fold 0 ts
  rw [Triple.fold_eq, Rat.add_zero, Dot.width_zero] at hw
  have he := Dot.encoded_upper (Triple.total ts)
  rw [Triple.input, List.length_append, length_unary]
  omega

theorem length_output (xs : List (List Triple.Term)) :
    (Lookup.cells (xs.map Triple.total)).length ≤ 7*(input xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons ts xs ih =>
    have hl := length_result ts
    have hp : 0 < (Triple.input ts).length := by
      rw [Triple.input, List.length_append, length_unary]
      omega
    rw [List.map_cons, show Lookup.cells (Triple.total ts :: xs.map Triple.total) =
        ratField (Triple.total ts) ++ Lookup.cells (xs.map Triple.total) from List.flatMap_cons,
      show input (ts::xs) = Triple.input ts ++ input xs from List.flatMap_cons,
      List.length_append, List.length_append]
    omega

theorem one_run (ts : List Triple.Term) (xs ys : Tape) :
    ∃ t, t+2 ≤ (Triple.input ts).length * rate (Triple.input ts).length ∧
      Runs one t (Triple.input ts ++ xs) ys xs ((ratField (Triple.total ts)).reverse ++ ys) := by
  obtain ⟨k,hk,h⟩ := Triple.run ts xs ys
  have he : Runs evaluate k (Triple.input ts ++ xs) ys xs (ratField (Triple.total ts) ++ ys) :=
    ⟨k,Nat.le_refl _,Dot.Loop.State.output .done,h⟩
  have hc := (Canonical.copy_run (Triple.total ts) ys xs).rev
  have hr := Batch.Reverse.run (Triple.total ts) xs ys
  refine ⟨_, ?_, (he.seq hc).seq hr⟩
  have hl := length_result ts
  have hp : 0 < (Triple.input ts).length := by
    rw [Triple.input, List.length_append, length_unary]
    omega
  unfold Dot.Loop.stackTime at hk
  unfold rate
  rw [Nat.mul_add] at hk ⊢
  omega

def program := Batch.Loop.program one ⋄ Assemble.finish

def stackTime (s : Nat) := s * rate s + 1 + 7*s

theorem stackTime_mono {s t : Nat} (h : s ≤ t) : stackTime s ≤ stackTime t := by
  have := Nat.mul_le_mul h (rate_mono h)
  unfold stackTime
  omega

theorem run (xs : List (List Triple.Term)) :
    Runs program (stackTime (input xs).length) (input xs) []
      (Lookup.cells (xs.map Triple.total)) [] := by
  have h := Batch.Loop.run one Triple.input Triple.total rate rate_mono one_run xs []
  dsimp only at h
  rw [List.append_nil] at h
  exact (h.seq (Assemble.finish_run _)).mono (Nat.add_le_add_left (length_output xs) _)

def time (s : Nat) := 2 * stackTime s

theorem time_eq (s : Nat) :
    time s = s * (32*s + 164 + (2016*s^3 + 5364*s^2 + 6464*s + 2742) +
      (2016*(4*s+6)^3 + 5364*(4*s+6)^2 + 6464*(4*s+6) + 2742) +
      (2016*(4*s+6)^3 + 5490*(4*s+6)^2 + 6970*(4*s+6) + 3530)) + 2 + 14*s := by
  have he : 2 * rate s = 32*s+164 + Canonical.time .mul s +
      Canonical.time .mul (4*s+6) + Canonical.time .add (4*s+6) := by
    unfold rate Triple.cost Canonical.time
    omega
  rw [time, stackTime, Nat.mul_add, Nat.mul_add 2, Nat.mul_left_comm 2 s,
    he, Canonical.time_eq, Canonical.time_eq, Canonical.time_eq]
  dsimp only
  omega

theorem computes (xs : List (List Triple.Term)) :
    Assemble.Computes program (time (input xs).length) (input xs)
      (Lookup.cells (xs.map Triple.total)) :=
  Assemble.realize (run xs)

end IntervalSums.Machine.Round
