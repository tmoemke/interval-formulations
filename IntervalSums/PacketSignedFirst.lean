/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedObjective
public import IntervalSums.PacketSignedSitesSum
public import IntervalSums.PacketChargeSplit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The signed comparison from projected scores to truthful scores

The rounding of raw counts costs 18 units and comparison errors
cost at most 4 times the 36 units for the physical sites. All units
are multiples of the absolute address mass divided by the resolution.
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
local notation "extraAt" => Extra m M P V μ hμ weighted
local notation "dataAt" => supplement m M P V μ hμ weighted
local notation "readAt" => records m M P V μ hμ weighted ranksAt
local notation "siteAt" => siteRecords m M D₀ ranksAt
local notation "fresh" => Law.uniform (PhysicalSeeds m M)
local notation "scores" => rawPayoff P V μ hμ weighted m M
local notation "mask" => rankSelection P V μ hμ weighted m M

variable [Fintype A] [Fintype Z] (s : AcceptedWord P → ℝ) (ht : ∑ x, s x = 1)
    (hp : Positive s (supplement m M P V μ hμ weighted)) (w : Z → ℝ) (α : I → ℝ)

local notation "p₀" => spread w₀ s
local notation "pred" => rankValue P V μ hμ weighted α
local notation "cost" => charge P V μ hμ weighted α

variable (ha : ∀ i, α i = ∑ z with (P.addr z).index = i, |w z|)
include hp ht ha

theorem signed_loss :
    eval p₀ (errors m M P V μ hμ weighted w α) ≤
      162 / (2:ℝ)^m * IntervalSums.mass w := by
  have hc := charges_bound P V μ hμ weighted M ranksAt α w p₀
    (site_positive m M P V μ hμ weighted s hp) ha
  have hg := signed_budget m M P V D₀ s ht (slack_positive m M P V μ hμ weighted s hp) α
  have hw (ω : Samples P V) :=
    Law.avg_weighted_sum (fresh) univ (fun z => |w z|)
      (fun z u => ∑ b, cost (ranksAt ω) u z b)
  simp_rw [hw] at hc
  rw [mass_total P w α ha] at hg
  refine (error_bound m M P V μ hμ weighted s ht hp w α).trans ?_
  refine (add_le_add_right (hc.trans (mul_le_mul_of_nonneg_left hg
    (by norm_num : (0:ℝ) ≤ 4))) _).trans_eq ?_
  unfold IntervalSums.mass
  ring

theorem signed_first [Nonempty I] {ν : I → ℝ} {p : Mixed.Exponent}
    (hμ' : ∀ i, 0 < ν i) (hs : ∑ i, ν i = 1) (hm : 96192 ≤ (2:ℝ)^m * ε) :
    0 ≤ eval s (fun x => proxyMean m M P V μ hμ weighted w α x +
      ε / 2 * Mixed.dual (fun z => (P.addr z).index) ν p w -
      ∑ z, w z * projection m M P V μ hμ weighted x z) := by
  refine objective_slack m M P V μ hμ weighted s ht w α ?_
  refine (signed_loss m M P V μ hμ weighted s ht hp w α ha).trans ?_
  have hd : 162 / (2:ℝ)^m ≤ ε / 2 := by
    field_simp
    nlinarith
  exact mul_le_mul hd (Mixed.mass_le_dual (fun z => (P.addr z).index) w hμ' hs p)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) ((by positivity : 0 ≤ 162 / (2:ℝ)^m).trans hd)

end
end IntervalSums.TurnRead.Physical.Direct
