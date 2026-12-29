/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketJoin
public import IntervalSums.JoinedGroup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The certified groups in the reconstructed tree

A tuple witness need only hold at that tuple. Equality of the state
at an incidence recovers the group on the full address space even
if none of its members happen to be drawn on this occasion.
-/
namespace IntervalSums.TurnRead.Physical.PacketWitness
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {x y : Samples P V} {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
    (ht : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe x t)
    (hu : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe y u)
    (b : Bool)
    (he : (Ports.system (TurnRead.base P V k) (CatalogueData.Note m M (Samples P V) × Sheet m Z)
      (Packet P V hε hε' μ hμ weighted hn α raw W)).port t (Wire.side b) =
      (Ports.system (TurnRead.base P V k) (CatalogueData.Note m M (Samples P V) × Sheet m Z)
      (Packet P V hε hε' μ hμ weighted hn α raw W)).port u .source)

local notation "plant" => installed P V hε hε' μ hμ weighted hn α raw
local notation "cat" => Installation.catalogue (plant)
local notation "trees" => pick P V k hε hε'
local notation "G₀" => TurnRead.base P V k
local notation "upperPacket" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "lowerPacket" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "stateAt" => Decorated.src (Packet.tuple (lowerPacket))
local notation "note" => CatalogueData.stateNote (cat) trees G₀
local notation "sheet" => listSheet P V hε hε' μ hμ weighted hn weight α hk
local notation "sched" => localSchedule P V hε hε' μ hμ weighted hn weight

include ht hu he


theorem join_child : (kids (upperPacket).tuple).Has stateAt :=
  outgoing_kid (ht.join_port hu b he) (by intro h; cases b <;> cases h)

theorem join_certified (hl : (stateAt).2 ≠ none) (j : Linked m) :
    let a := upperPacket
    let d := lowerPacket
    (sched a.tuple a.context).group (src a.tuple) (parent j) =
      (sched d.tuple d.context).group (src d.tuple) j.val ∧
    search P V hε hε' μ hμ weighted hn α a.tuple a.context (parent j) =
      search P V hε hε' μ hμ weighted hn α d.tuple d.context j.val := by
  have g := data_joined P V hε hε' μ hμ weighted hn α raw (lowerPacket).seed weight hk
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
end IntervalSums.TurnRead.Physical.PacketWitness
