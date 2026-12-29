/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformScalarTag
public import IntervalSums.UniformPairCounts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed averaging of the coded scalar comparison

Observability applies to the actual slack before averaging. No
pointwise order on functions is transported across signed sums.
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
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (α : I → ℝ) (s : Site.CoverSeed n m)
    (M : ℕ) (X : Ω → RankData n V.H) [Fintype Ω] (p : Ω → ℝ)

local notation "D₀" => heights P V μ hμ false
local notation "fresh" => Law.uniform (PhysicalSeeds m M)
local notation "rawAt" => rawPayoff P V μ hμ false m M
local notation "sel" => rankSelection P V μ hμ false m M
local notation "picked" => codedSelection P V μ hμ α s M
local notation "proxy" => codedValue P V μ hμ α s

include α s in
theorem coded_candidates_nonneg
    (hk : Positive p (pairRecords m M P V μ hμ X)) (z : Z) (i : Ω) :
    0 ≤ eval p (fun ω => if candidates P V (X ω) m z =
      candidates P V (X i) m z then 1 else 0) := by
  let seed : PhysicalSeeds m M := Classical.choice inferInstance
  refine counts_observable P V μ hμ α s X seed z _ (fun _ => ite_nonneg zero_le_one le_rfl)
    (fun j k h _ _ => ?_) p hk
  have he : candidates P V (X j) m z = candidates P V (X k) m z :=
    congrArg (fun t => t.2.1) h
  rw [he]

theorem coded_slack_observable (z : Z) (w : ℝ) :
    Observable (pairRecords m M P V μ hμ X) (fun ω =>
      (fresh).avg (fun seed => codedSlack P V μ hμ α s (X ω) seed z w)) := by
  apply Observable.average (fresh) (fun t i => codedSlack P V μ hμ α s (X i) t z w)
  intro t
  exact counts_observable P V μ hμ α s X t z _ (fun i => codedSlack_nonneg ..)
    (fun i j h hc hs => codedSlack_congr P V μ hμ α s (X i) (X j) t z h w hc hs)

variable [Fintype Z] (w : Z → ℝ)

omit [Fintype Ω] in
theorem coded_slack_sum (R : RankData n V.H) :
    (∑ z, (fresh).avg (fun seed => codedSlack P V μ hμ α s R seed z (w z))) =
      (∑ z, |w z| * (fee P V R z m / 18)) +
      (∑ z, |w z| * selectionLoss P V μ hμ α s M R z) +
      (fresh).avg (fun seed => ∑ G : Site n V.H m, ∑ z, |w z| *
        ∑ b, codedChargeAt P V μ hμ M G R z b α s seed) -
      ∑ z, w z * (rawAt R z (sel R z) - (fresh).avg (fun seed => proxy R seed z)) := by
  have he (seed : PhysicalSeeds m M) :
      (∑ G : Site n V.H m, ∑ z, |w z| * ∑ b, codedChargeAt P V μ hμ M G R z b α s seed) =
      ∑ z, |w z| * ∑ b, ∑ G : Site n V.H m, codedChargeAt P V μ hμ M G R z b α s seed := by
    rw [sum_comm]
    exact sum_congr rfl fun z _ => by rw [← mul_sum,sum_comm]
  simp_rw [he]
  simp only [codedSlack,codedBill,Law.avg_sub,Law.avg_scale,Law.avg_add,
    Law.avg_const _ (Law.uniform_normal _),Law.avg_sum,mul_add,sum_add_distrib,sum_sub_distrib]

theorem signed_coded_total
    (hk : Positive p (pairRecords m M P V μ hμ X)) :
    eval p (fun ω => ∑ z, w z * (rawAt (X ω) z (sel (X ω) z) -
        (fresh).avg (fun seed => proxy (X ω) seed z))) ≤
      eval p (fun ω => ∑ z, |w z| * (fee P V (X ω) z m / 18)) +
      eval p (fun ω => ∑ z, |w z| * selectionLoss P V μ hμ α s M (X ω) z) +
      eval p (fun ω => (fresh).avg (fun seed => ∑ G : Site n V.H m, ∑ z,
        |w z| * ∑ b, codedChargeAt P V μ hμ M G (X ω) z b α s seed)) := by
  have he := Observable.sum (fun z ω => (fresh).avg (fun seed =>
      codedSlack P V μ hμ α s (X ω) seed z (w z)))
    (fun z => coded_slack_observable P V μ hμ α s M X z (w z)) p hk
  simp_rw [coded_slack_sum P V μ hμ α s M w] at he
  simpa only [eval,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,sub_nonneg] using he

end
end IntervalSums.TurnRead.Physical.Direct

