/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedMean
public import IntervalSums.PacketSignedSiteRecords
public import IntervalSums.PacketSignedEstimate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Supplemental columns fixed independently of the objective

Only the shift averages are recorded. The positions of the raw
pivots, the chosen pattern and the two physical block intervals
suffice for all signed tests used in the comparison.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z : Type} [Fintype I]



variable (m M : ℕ) (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool)

local notation "ranksAt" => shifted P V
local notation "w₀" => ShiftRows.weights (Ω := AcceptedWord P) V.H

local notation "D₀" => heights P V μ hμ weighted
abbrev Extra :=
  Column m M P V μ hμ weighted ⊕ SiteColumns m M D₀ ⊕ ((I × Bool) ⊕ Z)

local notation "extraAt" => Extra m M P V μ hμ weighted
local notation "readAt" => records m M P V μ hμ weighted ranksAt
local notation "siteAt" => siteRecords m M D₀ ranksAt
local notation "fresh" => Law.uniform (PhysicalSeeds m M)
local notation "scores" => rawPayoff P V μ hμ weighted m M
local notation "mask" => rankSelection P V μ hμ weighted m M

def supplement (x : AcceptedWord P) : extraAt → ℝ
  | .inl e => averaged w₀ readAt x e
  | .inr (.inl e) => averaged w₀ siteAt x e
  | .inr (.inr e) => shiftSlack m M P V D₀ x e

local notation "dataAt" => supplement m M P V μ hμ weighted
theorem supplement_nonneg (x : AcceptedWord P) (e : extraAt) :
    0 ≤ dataAt x e := by
  rcases e with e|e|e
  · exact averaged_nonneg w₀ readAt (ShiftRows.nonneg _) (records_nonneg _ _ _ _ _ _) x e
  · exact averaged_nonneg w₀ siteAt (ShiftRows.nonneg _) (siteRecords_nonneg _ _ _ _) x e
  · exact shiftSlack_nonneg m M P V D₀ x e

/-- The output coordinates are fixed before the objective and its policy. -/
def projection (x : AcceptedWord P) (z : Z) :=
  average w₀ (fun ω => scores (ranksAt ω) z (mask (ranksAt ω) z)) x

variable [Fintype A] (s : AcceptedWord P → ℝ) (hp : Positive s (supplement m M P V μ hμ weighted))
local notation "p₀" => spread w₀ s
include hp

theorem address_positive : Positive p₀ readAt :=
  spread_positive w₀ s readAt (fun e => hp (.inl e))

theorem site_positive : Positive p₀ siteAt :=
  spread_positive w₀ s siteAt (fun e => hp (.inr (.inl e)))

theorem slack_positive : Positive s (shiftSlack m M P V D₀) :=
  fun e => hp (.inr (.inr e))

end
end IntervalSums.TurnRead.Physical.Direct
