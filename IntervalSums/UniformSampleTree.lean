/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformSampleBill
public import IntervalSums.UniformTree
public import IntervalSums.UniformRanks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Cost of the sampled value on a single realized derivation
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
    {s : Direct.Site.CoverSeed n m} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α raw W

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α raw W)}

open RankData

namespace VerifierTree
variable (H : VerifierTree weight hk probe T)
    {t : PacketTuple P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α raw W}
local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))

open Direct
local notation "mode" => EndpointMode.coded (Site.rule (heights P V μ hμ false) α s)

include H in
theorem sampled_physical
    (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|)
    (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) :
    |sampledValue weight T - physicalValue weight T| ≤
      (∑ z, |weight z| * (fee P V (physicalRanks T) z m / 18)) +
      (∑ G : Site n V.H m, if G.Realized (physicalRanks T)
        then G.codedLoss (heights P V μ hμ false) α s M else 0) +
      markCharges P V μ hμ α s (physicalRanks T) T.top.2.2.2.2.seed weight := by
  rw [H.sampled_coded,physicalValue,H.physicalRanks_eq]
  exact physical_diff_le P V μ hμ α s H.ranks T.top.2.2.2.2.seed weight hα hn hu hm

end VerifierTree
end
end IntervalSums.TurnRead.Physical
