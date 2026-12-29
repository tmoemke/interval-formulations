/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformPaymentBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One common seed for both endpoint and mark errors

The same signed combination controls the true endpoint loss and the
conditional expectation of all mark disagreements. The latter uses
the original site columns, with the seed fixing the new search policy.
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

theorem signed_coded_payment (ht : ∑ x, p x = 1)
    (hp : Positive p (shiftSlack m M P V D₀))
    (hc : Positive p₀ (Site.coverRows m D₀ ranksAt))
    (hs : Positive p₀ (siteRecords m M D₀ ranksAt))
    (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |w z|)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) :
    ∃ s : Site.CoverSeed n m,
      eval p₀ (fun ω => ∑ G : Site n V.H m, if G.Realized (ranksAt ω)
        then G.codedLoss D₀ α s M else 0) ≤ 480 / (2:ℝ)^m * Grid.total α ∧
      eval p₀ (fun ω => (fresh).avg (fun seed => ∑ G : Site n V.H m,
        ∑ z, |w z| * ∑ b, codedChargeAt P V μ hμ M G (ranksAt ω) z b α s seed)) ≤
        2064 / (2:ℝ)^m * Grid.total α := by
  obtain ⟨s,hl,hb⟩ := signed_coded_budget m M P V D₀ α p ht hp hc rfl hn hu hm
  refine ⟨s,hl,(coded_charges_bound P V μ hμ M α s w ranksAt p₀ hs hα).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end
end IntervalSums.TurnRead.Physical.Direct

