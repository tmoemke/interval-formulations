/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformPayment
public import IntervalSums.UniformPaymentPolicy

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Summing the coded mark payments

The endpoint seed is held fixed. Averaging the physical mark seeds and
then applying the signed functional charges four times the coded budget.
All sums here range over the original site records.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z Ω : Type} [Fintype I]
variable (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (M : ℕ)
    (G : Site n V.H m) (R : RankData n V.H) (z : Z) (b : Bool)
    (α : I → ℝ) (s : Site.CoverSeed n m) (w : Z → ℝ)

local notation "D₀" => heights P V μ hμ false
local notation "endpt" => endpointCut P z b
local notation "policyAt" => G.codedPolicy D₀ α s M

open Comparison

variable [Fintype Z] (X : Ω → RankData n V.H)

local notation "pay" => G.paymentFor D₀ M X policyAt (codedTest P V μ hμ M G α s w)
local notation "fresh" => Law.uniform (PhysicalSeeds m M)

theorem coded_site_payment (ω : Ω) (seed : PhysicalSeeds m M) :
    pay ω seed =
      ∑ z, |w z| * ∑ b, codedChargeAt P V μ hμ M G (X ω) z b α s seed := by
  by_cases hr : G.Realized (X ω)
  · rw [Site.paymentFor,if_pos hr]
    simp_rw [fun z b => coded_charge_test P V μ hμ M G (X ω) z b α s seed hr]
    unfold Site.scoreFor codedTest
    dsimp only
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum,← mul_sum,mul_left_comm]
    exact congrArg (|w z| * ·) (congrArg (2 / (2:ℝ)^(m-G.d.val/2) * ·) sum_comm)
  simp only [Site.paymentFor,hr,if_false,codedChargeAt,false_and,sum_const_zero,mul_zero]

variable [Fintype Ω] (p : Ω → ℝ)

theorem coded_site_bound (hp : Positive p (siteRecords m M D₀ X))
    (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |w z|) :
    eval p (fun ω => (fresh).avg (fun seed =>
      ∑ z, |w z| * ∑ b, codedChargeAt P V μ hμ M G (X ω) z b α s seed)) ≤
      4 * eval p (fun ω => G.codedBudget (X ω) D₀ α s M) := by
  simp_rw [← coded_site_payment P V μ hμ M G α s w X]
  exact G.paymentFor_bound D₀ M X p policyAt (codedTest P V μ hμ M G α s w)
    hp (codedTest_le P V μ hμ M G α s w hα)

theorem coded_charges_bound (hp : Positive p (siteRecords m M D₀ X))
    (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |w z|) :
    eval p (fun ω => (fresh).avg (fun seed =>
      ∑ G : Site n V.H m, ∑ z, |w z| * ∑ b, codedChargeAt P V μ hμ M G (X ω) z b α s seed)) ≤
      4 * eval p (fun ω => ∑ G : Site n V.H m, G.codedBudget (X ω) D₀ α s M) := by
  let f (G : Site n V.H m) (ω : Ω) (seed : PhysicalSeeds m M) :=
    ∑ z, |w z| * ∑ b, codedChargeAt P V μ hμ M G (X ω) z b α s seed
  have swap (v : Site n V.H m → Ω → ℝ) :
      eval p (fun ω => ∑ G, v G ω) = ∑ G, eval p (v G) := by
    simp only [eval,mul_sum]
    exact sum_comm
  have he (ω : Ω) : (fresh).avg (fun seed => ∑ G, f G ω seed) =
      ∑ G, (fresh).avg (f G ω) := Law.avg_sum _ (fun G => f G ω)
  change eval p (fun ω => (fresh).avg (fun seed => ∑ G, f G ω seed)) ≤ _
  simp_rw [he]
  rw [swap (fun G ω => (fresh).avg (f G ω)),
    swap (fun G ω => G.codedBudget (X ω) D₀ α s M),mul_sum]
  exact sum_le_sum fun G _ => coded_site_bound P V μ hμ M G α s w X p hp hα

end
end IntervalSums.TurnRead.Physical.Direct

