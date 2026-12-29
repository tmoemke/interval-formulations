/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketErrors
public import IntervalSums.PacketCancellation
public import IntervalSums.PacketTransfer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a role at its own packet

The attached record is in the order of the copied and fresh positions.
The list estimates use the order on the edge. Their means agree, and
the copied part always reads the selected child slot.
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

namespace Packet
variable (a : Packet P V hε hε' μ hμ weighted hn α raw W) (w : Z → ℝ) (r : a.Roles)

abbrev Chosen := Lengths.Chosen (a.resolution r) r.val.1.val r.val.2.2.val

def keptPay (f : a.Mark r → ℝ) :=
  a.total w r.val * (Law.uniform (a.Chosen r)).avg (fun i => f ((a.records r).source (.inl i)))

def selectedPay (g : a.Places r → ℝ) :=
  a.total w r.val * (Law.uniform (a.Chosen r)).avg (fun i => g ((a.draw r).sel i))

def population (f : a.Mark r → ℝ) :=
  a.total w r.val * (initialAddress P V hε hε' μ hμ weighted hn w α raw a.location r).avg f

end Packet

namespace PacketTuple
variable (t : PacketTuple P V hε hε' μ hμ weighted hn α raw W)
    (r : t.2.2.2.2.Roles)

local notation "a" => look t

omit [Fintype Z] in
theorem own_list :
    startAt (a).location r t = ((a).records r).source ∘ ((a).order r).symm :=
  readStart_save P V hε hε' μ hμ weighted hn α raw (a).tuple (a).context
    (a).transcript r (a).draw (a).records (a).extra

omit [Fintype Z] in
theorem own_selector : selectAt (a).location r t = ((a).draw r).sel :=
  readSelector_save P V hε hε' μ hμ weighted hn α raw (a).tuple (a).context
    (a).transcript r (a).draw (a).records (a).extra

theorem own_mean (w : Z → ℝ) (f : (a).Mark r → ℝ) :
    (a).total w r.val * (Law.uniform (Fin (slots ((a).resolution r) r.val.1.val r.val.2.2.val))).avg
      (fun i => f (startAt (a).location r t i)) = (a).sourcePay w r f := by
  rw [own_list,Packet.sourcePay,Law.uniform_avg,Law.uniform_avg,
    Fintype.card_congr ((a).order r).symm]
  congr 2
  exact Fintype.sum_equiv ((a).order r).symm _ _ fun _ => rfl

end PacketTuple
end
end IntervalSums.TurnRead.Physical
