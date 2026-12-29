/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformScalarBound
public import IntervalSums.UniformSelectCost
public import IntervalSums.UniformRisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The cost of comparing the two proxy values for fixed ranks

A disagreement of masks is charged to a physical site. All other
errors are charged to the shift penalty and the two mark searches.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z Ω : Type} [Fintype I]
variable [Fintype Z] (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (α : I → ℝ) (s : Site.CoverSeed n m)
    (R : RankData n V.H) (seed : PhysicalSeeds m M) (w : Z → ℝ)

local notation "D₀" => heights P V μ hμ false
local notation "rawAt" => rawPayoff P V μ hμ false m M R
local notation "sel" => rankSelection P V μ hμ false m M R

theorem physical_diff_le
    (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |w z|)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) :
    |(∑ z, w z * codedValue P V μ hμ α s R seed z) -
     (∑ z, w z * rawAt z (sel z))| ≤
      (∑ z, |w z| * (fee P V R z m / 18)) +
      (∑ G : Site n V.H m, if G.Realized R then G.codedLoss D₀ α s M else 0) +
      markCharges P V μ hμ α s R seed w := by
  have he : (∑ z, |w z| * selectionLoss P V μ hμ α s M R z) ≤
      ∑ G : Site n V.H m, if G.Realized R then G.codedLoss D₀ α s M else 0 := by
    refine le_trans (sum_le_sum (s := (univ : Finset Z)) (fun z _ =>
      mul_le_mul_of_nonneg_left (candidate_count_le P V μ hμ α s M R z hn hu) (abs_nonneg (w z)))) ?_
    rw [candidate_total P V μ hμ α s M R w hm]
    refine sum_le_sum fun G _ => ?_
    split
    · exact site_cost_le P V μ hμ α s M G w hα
    exact le_rfl
  rw [abs_sub_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ z, |w z| * codedBill P V μ hμ α s R seed z) ?_ ?_
  · refine sum_le_sum fun z _ => ?_
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (coded_diff_le ..) (abs_nonneg _)
  simp only [codedBill,mul_add,sum_add_distrib,markCharges]
  exact add_le_add (add_le_add le_rfl he) le_rfl

end
end IntervalSums.TurnRead.Physical.Direct

