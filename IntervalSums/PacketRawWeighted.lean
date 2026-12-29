/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRawTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Weighted comparison estimates

Absolute values enter the local charges after subtracting the two
signed score totals. Addresses of zero weight require no comparison
certificate.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : Bool} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}

namespace VerifierTree

variable (H : VerifierTree weight hk probe T)

include H

local notation "scoreRaw" => rawPayoff P V μ hμ weighted m M (VerifierTree.ranks H)

private theorem total_charge (w f g e : Z → ℝ)
    (h : ∀ z, w z ≠ 0 → |f z - g z| ≤ H.charge z / 18 + e z) :
    |(∑ z, w z * f z) - (∑ z, w z * g z)| ≤
      H.ranks.penalty P (Scale.levels P V) w m / 18 + ∑ z, |w z| * e z := by
  rw [← sum_sub_distrib,RankData.penalty,budget,sum_div,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [← mul_sub,abs_mul,mul_div_assoc,← mul_add]
  by_cases hz : w z = 0
  · rw [hz,abs_zero,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h z hz) (abs_nonneg _)

theorem proxy_raw_weighted :
    |(∑ z, weight z * (H.targetPacket z).proxyPayoff H.ranks z) -
     (∑ z, weight z * scoreRaw z ((H.targetPacket z).selection z))| ≤
      H.ranks.penalty P (Scale.levels P V) weight m / 18 +
        ∑ z, |weight z| * ∑ b, (H.targetPacket z).rawCharge H.ranks z b :=
  H.total_charge weight _ _ _ H.target_proxy_raw

theorem raw_exact_weighted (w : Z → ℝ) :
    |(∑ z, w z * scoreRaw z ((H.targetPacket z).selection z)) -
     (∑ z, w z * (H.targetPacket z).exactPayoff H.ranks z)| ≤
      H.ranks.penalty P (Scale.levels P V) w m / 18 +
        ∑ z, |w z| * ∑ b, (H.targetPacket z).ambiguityCharge H.ranks z b :=
  H.total_charge w _ _ _ fun z _ => H.target_raw_exact z

end VerifierTree
end
end IntervalSums.TurnRead.Physical
