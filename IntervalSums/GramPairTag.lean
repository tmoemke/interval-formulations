/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramCandidate
public import IntervalSums.GramConjunction
public import IntervalSums.GramOutputValue
public import IntervalSums.UniformPairRecords

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading the enlarged tag for the compressed table

All four possible sites and all nine choices of the rank bucket
are checked simultaneously.
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow.TreeGram.Automaton TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (t : Fin (n+1)) (h : ℕ)
    (u : Bool → Fin (n+1)) (T : ℕ → ℚ) (M : ℕ) (τ : PairTag n H m)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

def optionsTest : Test Tuple :=
  pair fun b => pair fun c => candidate t h b c (τ.2.1 b c)

def bucketsTest : Test Tuple :=
  Test.allOf fun s => bucketTest t h (Raw.bands H m h τ.1.2.1 s) (τ.2.2 s).val

def pairReader : Test Tuple :=
  (reader t h u T M τ.1).both ((optionsTest t h τ).both (bucketsTest t h τ))

theorem pairReader_signs : Signs (pairReader t h u T M τ : Test Tuple) := by
  apply Signs.both (reader_signs ..)
  apply Signs.both
  · apply pair_signs
    intro b
    apply pair_signs
    intro c
    exact candidate_signs ..
  apply Test.signs_all
  intro s
  apply Flow.TreeGram.Weights.readAt (by decide) le_rfl
  exact fun _ => (Flow.TreeGram.Bit.indicator _).bound (by decide) le_rfl

end IntervalSums.Signed.Gram.Literal

