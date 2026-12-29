/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReaderValue
public import IntervalSums.PacketSignedColumns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Multiplying the two record columns on the same input

The two mark tests need to agree with the record only on the fibre
of the proposed tag. A zero from the first test discards both.
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram.Automaton Upper Upper.NamedKey Upper.NamedKey.GridFit
  TurnRead.Physical TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n m M : ℕ} {S A I Z Ω J : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (R : Ω → RankData n V.H)
    (z : Z) (seed : PhysicalSeeds m M) (τ : Tag n m) (b : Bool)
    (e : PairRows M P V μ hμ weighted z τ)

local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "E₀" => heights P V μ hμ weighted
local notation "u₀" => endpointCut P z
local notation "key₀" => key m M P V μ hμ weighted z R
local notation "srcAt" => fun a => source P V μ hμ weighted seed z a τ R

theorem source_positions (j : {ω // key₀ ω = τ}) :
    ((srcAt) b).z j = Anchor.Subdivision.coords
      ((R j.val).block h₀ ((R j.val).index h₀ (u₀ b)))
      (m - (offset P V z b τ).val/2) ((E₀).T h₀) := by
  have he := point_source P V μ hμ weighted seed z b τ R j
  exact congrArg (fun A => A.z ()) he

theorem column_value (x : Flow.Tree J) (ω : Ω) (a : Test J) (f : Bool → Test J)
    (ha : a.eval x = if key₀ ω = τ then 1 else 0)
    (hf : ∀ (h : key₀ ω = τ) (b : Bool),
      ((f b).eval x : ℝ) = ((srcAt) b).rawRecord ⟨ω,h⟩ (e b)) :
    ((a.both (pair f)).eval x : ℝ) =
      records m M P V μ hμ weighted R ω ⟨z,seed,τ,e⟩ := by
  rw [Test.eval_both,ha,records,tagged]
  dsimp only
  by_cases h : key₀ ω = τ
  · rw [if_pos h,dif_pos h,one_mul,pair,Test.eval_both,Rat.cast_mul,hf h,hf h,
      Direct.entries,Origin.rawProduct,Fintype.prod_bool]
    exact mul_comm _ _
  rw [if_neg h,dif_neg h,zero_mul,Rat.cast_zero]

end IntervalSums.Signed.Gram.Literal

