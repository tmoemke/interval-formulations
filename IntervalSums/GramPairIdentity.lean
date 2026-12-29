/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformPairRecords
public import IntervalSums.GramTurns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Restricting a pair column to its own tag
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

open Classical

theorem pair_formula (ω : Ω) (x y : ℚ) [Decidable (key₀ ω = τ)]
    (hx : x = if key₀ ω = τ then 1 else 0)
    (hy : ∀ h : key₀ ω = τ, (y : ℝ) = pairEntries P V μ hμ R seed z τ ⟨ω,h⟩ e) :
    ((x*y:ℚ):ℝ) = pairRecords m M P V μ hμ R ω ⟨z,seed,τ,e⟩ := by
  rw [hx,pairRecords]
  change _ = tagged key₀ (fun t => pairEntries P V μ hμ R seed z t) ω ⟨τ,e⟩
  unfold tagged
  dsimp only
  by_cases h : key₀ ω = τ
  · rw [if_pos h,dif_pos h,one_mul,hy h]
  rw [if_neg h,dif_neg h,zero_mul,Rat.cast_zero]

end IntervalSums.Signed.Gram.Literal

