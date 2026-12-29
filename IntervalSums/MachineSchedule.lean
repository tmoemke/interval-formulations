/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineIterate
public import IntervalSums.MachineTensor
public import IntervalSums.MachineRootSums

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A single four-tape machine for all table rounds and the final LP

The input contains the final list of references, the initial table and
one copy of the transition instructions per round. The round counter
is implicit in this list. No later table is part of the input.
-/
namespace IntervalSums.Machine.Schedule
open SumProgram Script
open Enumerate (Input)
local infixl:60 " ⋄ " => SumProgram.seq

def program :=
  Load.program ⋄ rev (Keep.program (Iterate.program Script.program)) ⋄
    Gather.program ⋄ RootSums.program

variable {α : Type} [DecidableEq α] (o : Input α)

def step (jobs : α → List (Tensor.Job α)) :=
  o.data.flatMap fun i => Tensor.sumCode (jobs i)

def input (s z : Code α) (n : Nat) (x : Tape) :=
  Load.input (bits o z) (Iterate.input (preamble o s) n x)

/-- If there are n rounds, m bits of update instructions and k bits of
final instructions, this quantity bounds the initial input length.
The parameter l bounds the length of every table, including the first. -/
def bodySize (n m l : Nat) := 2*l+1+n*(2*(2*m+1)+1)
def size (n m k l : Nat) := 2*k+1+bodySize n m l

theorem input_length (s z : Code α) (n : Nat) (x : Tape) :
    (input o s z n x).length = size n (bits o s).length (bits o z).length x.length := by
  simp [input, size, bodySize, preamble]

def cost (n m k l : Nat) :=
  let work := Iterate.cost n (allowance m l) l (2*m+1)
  let r := k*(3*l+3)
  2*size n m k l + 1 + Keep.cost work (bodySize n m l) l + 1 +
    Gather.cost k l + 1 + (Batch.stackTime r + 64*r + 3)

theorem one (jobs : α → List (Tensor.Job α)) (f g : α → Rat)
    (h : ∀ i, Triple.total ((jobs i).map (Tensor.args f)) = g i)
    {l : Nat} (hl : (data o f).length ≤ l) :
    Runs Script.program (allowance (bits o (step o jobs)).length l)
      (preamble o (step o jobs) ++ data o f) [] (data o g) [] := by
  let xs := o.data.map (fun i => (jobs i).map (Tensor.args f))
  have he : render f (step o jobs) = Round.input xs := by
    simp only [step, Script.render_flatMap, Tensor.render_sum, Round.input, xs, List.flatMap_map]
  have hr := update o _ _ _ he hl
  have hx : xs.map Triple.total = o.data.map g := by
    simp only [xs, List.map_map, Function.comp_def, h]
  rw [hx] at hr
  exact hr

theorem run (jobs : α → List (Tensor.Job α)) (z : Code α) (f : Nat → α → Rat)
    (n l : Nat) (h : ∀ d < n, ∀ i,
      Triple.total ((jobs i).map (Tensor.args (f d))) = f (d+1) i)
    (hl : ∀ d ≤ n, (data o (f d)).length ≤ l)
    (a : Nat) (ps : RootSums.ArrayOfPairs) (ha : ps.length = a^2)
    (hz : render (f n) z = RootSums.input a ps) :
    let s := step o jobs
    Runs program (cost n (bits o s).length (bits o z).length l)
      (input o s z n (data o (f 0))) [] (RootSums.output a ps) [] := by
  let s := step o jobs
  let c := preamble o s
  let b := bits o z
  let xs := Iterate.input c n (data o (f 0))
  have rounds := Iterate.run Script.program (fun d => data o (f d)) c
    (fun d hd => one o jobs _ _ (h d hd) (hl d hd.le)) hl
  have save := (Keep.run rounds b).rev
  obtain ⟨pick,hlen⟩ := Script.fetch o z (f n)
  rw [hz] at pick hlen
  have result := (((Load.run b xs).seq save).seq pick).seq (RootSums.run a ps ha)
  apply result.mono
  have hx : xs.length ≤ bodySize n (bits o s).length l := by
    have := hl 0 (Nat.zero_le n)
    simp only [xs, Iterate.length_input, c, preamble, Frame.length_encode, List.length_nil,
      Nat.add_zero, bodySize]
    omega
  have hn := hl n le_rfl
  have hc : c.length = 2*(bits o s).length+1 := by simp [c, preamble]
  have hk := Keep.cost_mono (Nat.le_refl (Iterate.cost n
    (allowance (bits o s).length l) l c.length)) hx hn
  have hm := Nat.mul_le_mul_left b.length (show 3*(data o (f n)).length+3 ≤ 3*l+3 by omega)
  have he := hlen.trans hm
  have hb := Batch.stackTime_mono he
  rw [hc] at hk
  rw [Load.length_input, hc]
  simp only [cost, size, Gather.cost, b, s, xs] at *
  omega

end IntervalSums.Machine.Schedule
