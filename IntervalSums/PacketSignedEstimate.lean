/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedColumns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed weighted comparison with the raw address scores

After a signed combination, an inequality is used only via its
nonnegative tagged-record test. The uniform seed and the sum over
addresses commute with the signed functional by linearity.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (α : I → ℝ)
    (R : RankData n V.H) (seed : PhysicalSeeds m M) (z : Z) (b : Bool)

local notation "D₀" => heights P V μ hμ weighted
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "sel" => rankSelection P V μ hμ weighted m M R z
local notation "endpt" => endpointCut P z b

variable {Ω : Type} [Fintype Ω] (X : Ω → RankData n V.H) (p : Ω → ℝ)
  (hp : Positive p (records m M P V μ hμ weighted X))

local notation "fresh" => Law.uniform (PhysicalSeeds m M)
local notation "scores" => rawPayoff P V μ hμ weighted m M
local notation "mask" => rankSelection P V μ hμ weighted m M
local notation "rankAt" => rankValue P V μ hμ weighted α
local notation "cost" => charge P V μ hμ weighted α

include hp

theorem signed_address (w : ℝ) :
    eval p (fun ω => w * (scores (X ω) z (mask (X ω) z) -
        (fresh).avg (fun s => rankAt (X ω) s z))) ≤
      eval p (fun ω => |w| * (fee P V (X ω) z m / 18 +
        (fresh).avg (fun s => ∑ b, cost (X ω) s z b))) := by
  have he := Observable.average (fresh)
    (fun s ω => slack P V μ hμ weighted α (X ω) s z w)
    (fun s => observable P V μ hμ weighted α s z X w) p hp
  simp only [slack,Law.avg_sub,Law.avg_scale,Law.avg_add,Law.avg_const _ (Law.uniform_normal _)]
    at he
  rw [← sub_nonneg]
  simpa only [eval,mul_sub,sum_sub_distrib] using he

omit hp in
private theorem eval_total [Fintype Z] (g : Z → Ω → ℝ) :
    eval p (fun ω => ∑ z, g z ω) = ∑ z, eval p (g z) := by
  simp only [eval,mul_sum]
  exact sum_comm

theorem signed_total [Fintype Z] (w : Z → ℝ) :
    eval p (fun ω => ∑ z, w z * (scores (X ω) z (mask (X ω) z) -
        (fresh).avg (fun s => rankAt (X ω) s z))) ≤
      eval p (fun ω => ∑ z, |w z| * (fee P V (X ω) z m / 18 +
        (fresh).avg (fun s => ∑ b, cost (X ω) s z b))) := by
  rw [eval_total p (fun z ω => w z * (scores (X ω) z (mask (X ω) z) -
        (fresh).avg (fun s => rankAt (X ω) s z))),
    eval_total p (fun z ω => |w z| * (fee P V (X ω) z m / 18 +
        (fresh).avg (fun s => ∑ b, cost (X ω) s z b)))]
  exact sum_le_sum fun z _ => signed_address P V μ hμ weighted α z X p hp (w z)

end
end IntervalSums.TurnRead.Physical.Direct
