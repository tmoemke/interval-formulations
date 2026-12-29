/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPayoffPartition
public import IntervalSums.PacketVerifierTree
public import IntervalSums.GramBuildPacketGroup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Occupied verification edges in the legal derivation
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {α : I → ℝ}

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

structure VerifierTree (weight : Z → ℝ) (hk : m + Full.cap m ≤ k)
    (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W)
    (T : Flow.Tree fullTuple) : Prop where
  accepted : (Ports.system G₀ envAt saved).Accepted T
  witness : ∀ t, 0 < T.count t → ∃ x,
    PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe x t

namespace VerifierTree
variable {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {T : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (H : VerifierTree weight hk probe T)

include H

theorem projected : (G₀).Accepted (T.map Prod.fst) :=
  (Ports.erase G₀ envAt saved).accepted H.accepted

def ranks : RankData n V.H :=
  Scale.decoded (Decorated.decode H.projected).choose_spec.2.1

theorem ranks_eq (j : Fin (n+1)) : H.ranks.r j = rank (T.map Prod.fst) j := rfl

theorem occupied (t : fullTuple) (ht : 0 < T.count t) :
    0 < (T.map Prod.fst).count t.2.2.2.2.tuple := by
  obtain ⟨_,hw⟩ := H.witness t ht
  rw [← hw.tuple]
  exact Flow.Tree.positive_map Prod.fst ht

theorem follow (t : fullTuple) (ht : 0 < T.count t) (b : Bool) (v : NodeState P V k)
    (he : (G₀).port t.2.2.2.2.tuple (Wire.side b) = some v) :
    ∃ u, 0 < T.count u ∧ t.port (Wire.side b) = u.port .source ∧
      src u.2.2.2.2.tuple = v := by
  obtain ⟨_,hw⟩ := H.witness t ht
  rw [← hw.tuple] at he
  obtain ⟨u,hu,hp,hs⟩ := Ports.follow H.accepted ht he
  obtain ⟨_,hc⟩ := H.witness u hu
  exact ⟨u,hu,hp,by rw [← hc.tuple]; exact hs⟩

theorem seed_source : T.top.2.2.2.2.seed = T.top.2.1.1.1 := by
  obtain ⟨_,hw⟩ := H.witness T.top T.count_top_pos
  exact (congrArg (fun z => z.2.1.1) (Option.some.inj (hw.port .source _ rfl))).symm

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
