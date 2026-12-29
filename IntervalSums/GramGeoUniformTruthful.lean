/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramGeoUniformTree
public import IntervalSums.GramGeoPacketTrueScore
public import IntervalSums.GramGeoPacketTruthful

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Truthful score for a fixed choice of the endpoint seed
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] [NeZero (Scale.digits ε)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (s : Direct.Site.CoverSeed n m) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)

local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α W

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α v w z W)


variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype W]

local notation "planAt" => packetAssignment (k := k) (m := m) (M := M) P V μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn weight α hk probe

theorem coded_score_avg (ω : Legal (TurnRead.base P V k)) :
    (((planAt).edges.feasible ω).law).avg (Tree.total (packetScore weight)) =
      (Law.uniform (PhysicalSeeds m M)).avg (fun b =>
        ∑ z, weight z * Direct.codedValue P V μ hμ α s (legalRanks P V ω) b z) :=
  score_of_sampled (k := k) (m := m) (M := M) P V μ hμ
    (.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn weight α hk probe
    (Direct.codedValue P V μ hμ α s) (fun H => H.sampled_coded) ω

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
