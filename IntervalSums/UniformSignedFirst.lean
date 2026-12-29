/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformSignedCharge
public import IntervalSums.UniformPaymentEstimate
public import IntervalSums.UniformSelectCost
public import IntervalSums.PacketChargeSplit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed score cost at the chosen endpoint seed

On one and the same choice of comparison replies we retain the endpoint
and mark estimates. The scalar discrepancy adds the fee for taking a
common resolution on the two sides of each address.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z Ω : Type} [Fintype I]
variable [Fintype A] [Fintype Z]
    (m M : ℕ) (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (α : I → ℝ) (w : Z → ℝ)
    (p : AcceptedWord P → ℝ)

local notation "D₀" => heights P V μ hμ false
local notation "ranksAt" => shifted P V
local notation "w₀" => ShiftRows.weights (Ω := AcceptedWord P) V.H
local notation "p₀" => spread w₀ p
local notation "fresh" => Law.uniform (PhysicalSeeds m M)
local notation "rawAt" => rawPayoff P V μ hμ false m M
local notation "sel" => rankSelection P V μ hμ false m M

theorem signed_coded_first (ht : ∑ x, p x = 1)
    (hp : Positive p (shiftSlack m M P V D₀))
    (hc : Positive p₀ (Site.coverRows m D₀ ranksAt))
    (hs : Positive p₀ (siteRecords m M D₀ ranksAt))
    (hk : Positive p₀ (pairRecords m M P V μ hμ ranksAt))
    (ha : ∀ i, α i = ∑ z with (P.addr z).index = i, |w z|)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) :
    ∃ s : Site.CoverSeed n m,
      eval p₀ (fun ω => ∑ G : Site n V.H m, if G.Realized (ranksAt ω)
        then G.codedLoss D₀ α s M else 0) ≤ 480 / (2:ℝ)^m * Grid.total α ∧
      eval p₀ (fun ω => ∑ G : Site n V.H m, G.codedBudget (ranksAt ω) D₀ α s M) ≤
        516 / (2:ℝ)^m * Grid.total α ∧
      eval p₀ (fun ω => ∑ z, w z * (rawAt (ranksAt ω) z (sel (ranksAt ω) z) -
        (fresh).avg (fun seed => codedValue P V μ hμ α s (ranksAt ω) seed z))) ≤
        2562 / (2:ℝ)^m * IntervalSums.mass w := by
  obtain ⟨s,hl,hb⟩ := signed_coded_budget m M P V D₀ α p ht hp hc rfl hn hu hm
  refine ⟨s,hl,hb,(signed_coded_total P V μ hμ α s M ranksAt p₀ w hk).trans ?_⟩
  have he := (signed_selection_le P V μ hμ α s M w ranksAt p₀ hn hu hm ha
    (fun G => hc (.inl G)) (coded_candidates_nonneg P V μ hμ α s M ranksAt p₀ hk)).trans hl
  have hf := signed_fee m M P V D₀ p ht hp w
  refine (add_le_add (add_le_add hf he) ((coded_charges_bound P V μ hμ M α s w ranksAt p₀ hs ha).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)))).trans_eq ?_
  rw [mass_total P w α ha]
  unfold IntervalSums.mass
  ring

end
end IntervalSums.TurnRead.Physical.Direct

