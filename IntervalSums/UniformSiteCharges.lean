/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformSite
public import IntervalSums.UniformSelectCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Viewing selection errors and policy mass as packet site fees
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m : ℕ} {S A I Z : Type} [Fintype I]

def mismatchFee (D : Heights n I H) (α : I → ℝ) : Fee n m :=
  fun h _ _ lo hi cells => ∑ j : I × Bool,
    if D.levels.height j.1 = h ∧ ¬ (Anchor.Certified (D.T h) cells.1 cells.2 (D.anchor j) ↔
      lo.val ≤ D.anchor j ∧ D.anchor j ≤ hi.val) then |α j.1| else 0

def budgetFee (D : Heights n I H) (α : I → ℝ) : Fee n m :=
  fun h dir d _ _ cells =>
    Grid.total (D.policy h α dir (some cells)).α / (2:ℝ)^(m-d.val/2)

variable (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (α : I → ℝ) (s : Site.CoverSeed n m) (M : ℕ)
    (R : RankData n V.H)

local notation "D₀" => heights P V μ hμ false
local notation "D₁" => heights P V μ hμ (EndpointMode.coded (Site.rule D₀ α s))

theorem siteView_eq (G : Site n V.H m) : G.view D₁ M = G.view D₀ M := by
  simp [Site.view,Site.span,Heights.T,heights]


theorem tally_loss :
    Site.tally R D₁ M (mismatchFee (m := m) D₀ α) =
      ∑ G : Site n V.H m, if G.Realized R then G.codedLoss D₀ α s M else 0 := by
  refine sum_congr rfl fun G _ => if_congr Iff.rfl ?_ rfl
  rw [Site.fee,siteView_eq P V μ hμ α s M]
  exact sum_congr rfl fun j _ => if_congr Iff.rfl rfl rfl

theorem tally_budget :
    Site.tally R D₁ M (budgetFee (m := m) D₀ α) =
      ∑ G : Site n V.H m, G.codedBudget R D₀ α s M := by
  refine sum_congr rfl fun G _ => if_congr Iff.rfl ?_ rfl
  rw [Site.fee,siteView_eq P V μ hμ α s M]
  rfl

theorem selection_charged [Fintype Z] (w : Z → ℝ)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m)
    (ha : ∀ i, α i = ∑ z with (P.addr z).index = i, |w z|) :
    (∑ z, |w z| * selectionLoss P V μ hμ α s M R z) ≤
      Site.tally R D₁ M (mismatchFee (m := m) D₀ α) := by
  rw [tally_loss P V μ hμ α s M R]
  refine le_trans (b := ∑ z, |w z| * candidateCount P V μ hμ α s M R z) ?_ ?_
  · exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (candidate_count_le P V μ hμ α s M R z hn hu) (abs_nonneg _)
  rw [candidate_total P V μ hμ α s M R w hm]
  exact sum_le_sum fun G _ => by
    split
    · exact site_cost_le P V μ hμ α s M G w ha
    exact le_rfl

end
end IntervalSums.TurnRead.Physical.Direct
