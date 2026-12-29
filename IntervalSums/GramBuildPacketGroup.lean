/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBuildJoinedGroup
public import IntervalSums.GramBuildJoin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Address groups and search policies of joined packets
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets.PacketWitness
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {x y : Legal (TurnRead.base P V k)} {t u : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}
    (ht : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe x t)
    (hu : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe y u)
    (b : Bool)
    (he : (Ports.system (TurnRead.base P V k) (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z)
      (Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)).port t (Wire.side b) =
      (Ports.system (TurnRead.base P V k) (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z)
      (Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)).port u .source)

local notation "plant" => installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "cat" => Installation.catalogue (plant)
local notation "upperPacket" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "lowerPacket" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "stateAt" => Decorated.src (Packet.tuple (lowerPacket))
local notation "sched" => localSchedule P V μ hμ weighted hn weight

include ht hu he

theorem join_child : (kids (upperPacket).tuple).Has stateAt :=
  outgoing_kid (ht.join_port hu b he) (by intro h; cases b <;> cases h)

theorem join_certified (hl : (stateAt).2 ≠ none) (j : Linked m) :
    let a := upperPacket
    let d := lowerPacket
    (sched a.tuple a.context).group (src a.tuple) (parent j) =
      (sched d.tuple d.context).group (src d.tuple) j.val ∧
    search P V μ hμ weighted hn α a.tuple a.context (parent j) =
      search P V μ hμ weighted hn α d.tuple d.context j.val := by
  have g := data_joined P V μ hμ weighted hn α (lowerPacket).seed weight hk
    ht.occurs hu.occurs (ht.join_child hu b he) hl (ht.join_token hu b he) j
  let a := upperPacket
  let d := lowerPacket
  have h₁ : a.context = (((cat).pick x a.tuple d.seed).1,d.seed) := by
    change (a.key.1,a.seed) = _
    rw [show a.key = (cat).pick x a.tuple a.seed from ht.key,
      show a.seed = d.seed from ht.join_seed hu b he]
  have h₂ : d.context = (((cat).pick y d.tuple d.seed).1,d.seed) := by
    change (d.key.1,d.seed) = _
    rw [show d.key = (cat).pick y d.tuple d.seed from hu.key]
  dsimp only
  rw [h₁,h₂]
  exact Prod.mk.inj g

theorem join_address (hl : (stateAt).2 ≠ none) (j : Linked m) :
    let a := upperPacket
    let d := lowerPacket
    ((sched a.tuple a.context).group (src a.tuple) (parent j)).law
      (stateAt).1.lo.val ((stateAt).1.hi.val+1) =
      (sched d.tuple d.context).address stateAt j.val := by
  dsimp only
  rw [(ht.join_certified hu b he hl j).1]
  rfl

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets.PacketWitness
