/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformTree
public import IntervalSums.GramGeoUniformOffers
public import IntervalSums.GramGeoPacketVerifierPayoff

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The scalar value on every tree with coded endpoints
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] [NeZero (Scale.digits ε)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {s : Direct.Site.CoverSeed n m} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α W
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α W

variable {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α v w z W}
    {T : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α W)}

open RankData

namespace VerifierTree
variable (H : VerifierTree weight hk probe T)
    {t : PacketTuple (k := k) (m := m) (M := M) P V μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α W}
local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))

open Direct
local notation "mode" => EndpointMode.coded (Site.rule (heights P V μ hμ false) α s)

theorem coded_selection (ht : 0 < T.count t) {z : Z} (hz : (pkg).targets z) :
    (pkg).selection z = codedSelection P V μ hμ α s M H.ranks z := by
  funext b
  have he := admits_self P V μ hμ α s M H.ranks z b
  have hf := admits_near P V μ hμ α s M H.ranks z b
  rw [hz.2.1,H.cut_index ht hz] at he hf
  rw [← H.forecast_lookup t ht hz.1 b] at hf
  rw [← H.own_offer ht hz.1 b] at he
  have hk := hf.trans (H.near_test ht hz b).symm
  rw [packet_test z hz b,codedSelection,if_congr he.symm rfl rfl,if_congr hk.symm rfl rfl]

theorem sampled_coded :
    sampledValue weight T =
      ∑ z, weight z * codedValue P V μ hμ α s H.ranks T.top.2.2.2.2.seed z := by
  rw [H.sampled_canonical,H.sum_targets (fun p z => weight z *
    canonicalPayoff P V μ hμ mode α H.ranks T.top.2.2.2.2.seed z (p.selection z))]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : (H.targetPacket z).selection z = _ := H.coded_selection (t := H.targetTuple z)
    (node_count (T := T) (H.targetNode z)) (H.target_spec z)
  rw [he,canonical_coded]
  rfl

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
