/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketOwn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Empirical and population scores at a packet

Reading a list at its own location turns both statistical errors into
differences of scores. These are pointwise identities before averaging.
-/
namespace IntervalSums.TurnRead.Physical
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

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W
local notation "G₀" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "systemAt" => Ports.system G₀ (envAt) (saved)


local notation "curvesAt" => Curves P V hε hε' μ hμ weighted hn α raw (D := W)
local notation "paymentsAt" => Payments P V hε hε' μ hμ weighted hn α raw (D := W)
local notation "errAt" => samplingError P V hε hε' μ hμ weighted hn weight α raw (D := W)
local notation "copiesAt" => copying P V hε hε' μ hμ weighted hn weight α raw (D := W)
local notation "scoreAt" => bandScore P V hε hε' μ hμ weighted hn weight α raw
local notation "addressAt" => initialAddress P V hε hε' μ hμ weighted hn weight α raw
local notation "startAt" => packetStart P V hε hε' μ hμ weighted hn α raw (W := W)
local notation "selectAt" => packetSelector P V hε hε' μ hμ weighted hn α raw (D := W)
local notation "gapAt" => bandGap P V hε hε' μ hμ weighted hn weight α raw (D := W)
local notation "copyGapAt" => copyAt P V hε hε' μ hμ weighted hn weight α raw (D := W)
local notation "keepAt" => packetKeep P V hε hε' μ hμ weighted hn α raw (D := W)
local notation "look" => fun t : fullTuple => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))

variable (weight)
variable (C : Curves P V hε hε' μ hμ weighted hn α raw (D := W))
    (pay : Payments P V hε hε' μ hμ weighted hn α raw (D := W))
    (x : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W))
    (r : x.top.2.2.2.2.Roles)

set_option quotPrecheck false
local notation "pkt" => look x.top
local notation "addr" => (pkt).location
local notation "funAt" => scoreAt addr r (C addr r x)
local notation "slotsAt" => pay addr (x.top.2.2.1,x.top.2.2.2.1) r x.branches
local notation "topOn" => (src (pkt).tuple).2 ≠ none
local notation "goOn" => 0 < level P V (pkt).tuple ∧ (pkt).More r
set_option quotPrecheck true

theorem band_value :
    gapAt addr r (C addr r) x =
      if topOn then
        (if r.val.1.val = 0 then
          (pkt).sourcePay weight r funAt - (pkt).population weight r funAt else 0) +
        (if goOn then (pkt).keptPay weight r funAt - (pkt).sourcePay weight r funAt else 0)
      else 0 := by
  have he := PacketTuple.own_mean x.top r weight funAt
  have hl := PacketTuple.own_list x.top r
  unfold bandGap Lengths.initialGap Lengths.shortenGap
  simp only [mul_sub]
  rw [← he]
  simp only [hl,Function.comp_apply]
  unfold Packet.keptPay Packet.population
  simp only [Packet.location,Packet.order,Packet.resolution,Equiv.symm_apply_apply]

theorem copy_value :
    copyGapAt pay (keepAt x.top) r x.branches x.top =
      if topOn ∧ goOn then
        (pkt).sidePay weight r slotsAt - (pkt).selectedPay weight r slotsAt else 0 := by
  unfold copyAt copyGap
  simp only [packetKeep,mul_sub]
  rw [PacketTuple.own_selector x.top r]
  rfl
end
end IntervalSums.TurnRead.Physical
