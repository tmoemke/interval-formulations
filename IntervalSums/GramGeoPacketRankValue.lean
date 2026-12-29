/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRankValue
public import IntervalSums.GramGeoPacketExactSelection
public import IntervalSums.GramGeoPacketVerifierPayoff

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Selection from the rank vector alone
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Comparison Comparison.Pivot
  Anchor.Subdivision.Witness Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] [NeZero (Scale.digits ε)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : Bool} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "G₀" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z
local notation "systemAt" => Ports.system G₀ (envAt) (saved)

namespace VerifierTree
variable {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {T x y : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (H : VerifierTree weight hk probe T)

set_option quotPrecheck false
local notation "pkt" => x.top.2.2.2.2
local notation "kid" => y.top.2.2.2.2
set_option quotPrecheck true

variable {t : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}
local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))

theorem rank_selection (ht : 0 < T.count t) {z : Z} (hz : (pkg).targets z) :
    (pkg).selection z = rankSelection P V μ hμ weighted m M H.ranks z := by
  funext b
  have hs := H.self_iff ht hz b
  have hr := H.neighbor_iff ht hz b
  rw [H.forecast_lookup t ht hz.1 b] at hr
  unfold rankSelection
  dsimp only
  rw [hz.2.1,H.actual_index ht hz]
  rw [if_congr hs.symm rfl rfl,if_congr hr.symm rfl rfl]
  cases (pkg).selection z b with
  | none => simp
  | some a => cases a <;> simp

theorem sampled_rank_value :
    sampledValue weight T =
      ∑ z, weight z * rankValue P V μ hμ weighted α H.ranks T.top.2.2.2.2.seed z := by
  rw [H.sampled_canonical,H.sum_targets (fun p z => weight z *
    canonicalPayoff P V μ hμ weighted α H.ranks T.top.2.2.2.2.seed z (p.selection z))]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : (H.targetPacket z).selection z = _ := H.rank_selection (t := H.targetTuple z)
    (node_count (T := T) (H.targetNode z)) (H.target_spec z)
  rw [he]
  rfl

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
