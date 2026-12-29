/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineFormulation
public import IntervalSums.GramEmit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The interval printer from its expanded tensor transitions

The existing work proof supplies a width for every intermediate value.
The same width controls all tape lengths throughout the Gram recurrence.
The control reads the whole expanded program, including the final root
instructions, from a single binary tape.
-/
namespace IntervalSums.Signed.Gram.Grammar
open Machine Flow Flow.TreeGram

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option quotPrecheck false

variable {n k : ℕ} {S A I Z C : Type} [Fintype I] [DecidableEq A]
    {P : Instance n A S I Z} {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    (X : C → Test (TurnRead.Choice P V k)) (Y : Z → Test (TurnRead.Choice P V k))
    {m : ℕ} [Fintype A] [Fintype Z] [Fintype C] [DecidableEq C] [DecidableEq Z]
    [Fintype (TurnRead.Choice P V k)]
    [Fintype (Nodes n V.H (Scale.digits ε) k S)]
    [DecidableEq (Nodes n V.H (Scale.digits ε) k S)]
    [DecidablePred (TurnRead.base P V k).root]

local notation "K" => Full.cap m
local notation "G" => TurnRead.base P V k
local notation "N₀" => Nodes n V.H (Scale.digits ε) k S
local notation "Key" => Index C A Z n V.H K
local notation "Q₀" => fun i : Key => (tests id X Y i).State
local notation "D₀" => fun i : Key => (tests id X Y i).read

theorem Work.tapes {R : ℝ} {r L : ℕ} (h : Work X Y m R r L)
    (ts : Enumerate.Input (TurnRead.Choice P V k))
    (ss : Enumerate.Input N₀) (qs : ∀ i j, Enumerate.Input ((Q₀) i × (Q₀) j))
    (keys : Enumerate.Input Key) (o : Enumerate.Input (AllGram.Index N₀ Q₀)) :
    let x := AllGram.input G D₀ ts ss qs keys.data o
    let B := emit X Y K
    ∃ w : ℕ, Precision X Y (m := m) w ∧
      (((program X Y K).ops * (L + stepBits w)^r : ℕ) : ℝ) ≤ R ∧
      let t := AllGram.time G D₀ ts ss qs keys.data o w
      ∃ y, Assemble.Computes Schedule.program t x y ∧
        Schedule.execute t x = some y ∧ Blocks.coefficient keys.data y = B.row := by
  obtain ⟨w, hw, hr⟩ := h
  have ht := AllGram.computes_of_width G D₀ ts ss qs keys.data o (w := w) hw.2 keys.nodup
  refine ⟨w, hw, hr, _, ht, Schedule.execute_of_computes ht, ?_⟩
  rw [Blocks.decode keys.data _ keys.complete]
  funext i j
  exact (output_eq G D₀ i j).symm

end IntervalSums.Signed.Gram.Grammar
