/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineReaderLP
public import IntervalSums.MachineGrammarWork

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The scalar printer from its separate grammar and reader tables

The entry point has no input for product states, tensor coefficients,
addresses or schedules. The width is the one in the operation bound.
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

theorem Work.readerTapes {R : ℝ} {r L : ℕ} (h : Work X Y m R r L)
    {p : SumProgram.Prog} {degree : Nat} (hp : ReaderData.Universal p degree)
    [DecidableEq (TurnRead.Choice P V k)]
    (ts : Enumerate.Input (TurnRead.Choice P V k))
    (ss : Enumerate.Input N₀) (qs : ∀ i, Enumerate.Input ((Q₀) i))
    (keys : Enumerate.Input Key) :
    let x := ReaderData.input (ReaderData.data G D₀ ts ss qs keys)
    let B := emit X Y K
    ∃ w : ℕ, Precision X Y (m := m) w ∧
      (((program X Y K).ops * (L + stepBits w)^r : ℕ) : ℝ) ≤ R ∧
      ∃ y, Assemble.Computes p (2*(x.length+w+2)^degree) x y ∧
        Blocks.coefficient keys.data y = B.row := by
  obtain ⟨w, hw, hr⟩ := h
  refine ⟨w, hw, hr, _, hp G D₀ ts ss qs keys w hw.2, ?_⟩
  rw [Blocks.decode keys.data _ keys.complete]
  funext i j
  exact (output_eq G D₀ i j).symm

end IntervalSums.Signed.Gram.Grammar
