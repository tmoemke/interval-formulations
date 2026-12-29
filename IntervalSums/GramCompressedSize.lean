/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramCompressed
public import IntervalSums.GramPairSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# State count for one joint measurement on the compressed table
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram.Automaton Upper Upper.NamedKey Upper.NamedKey.GridFit
  TurnRead.Physical TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n m M : ℕ} {S A I Z Ω J : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (R : Ω → RankData n V.H)
    (z : Z) (seed : PhysicalSeeds m M) (τ : PairTag n V.H m) (b : Bool)
    (e : PairSlice M P V μ hμ z τ)

local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "E₀" => heights P V μ hμ false
local notation "u₀" => endpointCut P z
local notation "key₀" => pairKey m M P V μ hμ R z

variable {X : Fin n → A → ℕ} {δ : ℝ} {D k : ℕ} (T : ℕ → ℚ)
local notation "Tuple" => Decor P X δ V.H D (TurnRead.rules k)

def compressedLimit (n H m : ℕ) := pairLimit n H m * (2^(6*2^m+12))^4

theorem compressed_states (ht : ∀ i, (T i : ℝ) = (E₀).T h₀ i) (hn : 0 < n) :
    (compressed P V μ hμ z seed τ e T : Test Tuple).states ≤ compressedLimit n V.H m := by
  rw [compressed,Test.states_both]
  refine Nat.mul_le_mul (pairReader_states _ _ _ _ _ _ E₀ ht hn) ?_
  have h := joint_states (P:=P) (X:=X) (δ:=δ) (D:=D) (k:=k) E₀ seed (pairSites P V z τ e.1) e.2
  rw [show Fintype.card (Bool × Bool) = 4 by simp] at h
  exact h

end IntervalSums.Signed.Gram.Literal

