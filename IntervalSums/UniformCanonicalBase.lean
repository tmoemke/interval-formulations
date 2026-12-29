/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierPayoff
public import IntervalSums.PacketRawPayoff

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing physical data before and after endpoint replacement

Coded headers still use the ordinary cut coordinate system. Only the
endpoints used for choosing a search policy are changed.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (r : EndpointRule) (h : ℕ)
    (B C : Marks.Block) (d : Fin (Full.cap m)) (seed : PhysicalSeeds m M)

local notation "D₀" => heights P V μ hμ false
local notation "D₁" => heights P V μ hμ (EndpointMode.coded r)

theorem coded_coordinates : (D₁).T h = (D₀).T h := by
  have hc : (D₁).weighted ≠ true := by intro e; cases e
  have ho : (D₀).weighted ≠ true := by intro e; cases e
  funext t
  simp only [Heights.T,hc,ho,false_and,if_false]

theorem coded_origin :
    (D₁).pairOrigin h B C d seed = (D₀).pairOrigin h B C d seed := by
  unfold Heights.pairOrigin
  congr 1 <;> rw [coded_coordinates]

theorem coded_pair_policy (M : ℕ) (α : I → ℝ) (dir : Option Bool) :
    (D₁).pairPolicy h B C d M α dir =
      (D₀).policy h α dir (some ((EndpointMode.coded r).bounds M h
        ((D₀).rawView h B C d M))) := by
  rw [Heights.pairPolicy,Heights.policy,Heights.policy,coded_coordinates]
  rfl

end
end IntervalSums.TurnRead.Physical.Direct
