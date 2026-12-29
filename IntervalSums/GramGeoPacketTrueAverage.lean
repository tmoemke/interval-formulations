/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTrueAverage
public import IntervalSums.GramGeoPacketTruePrice
public import IntervalSums.GramPayoffLabelsExit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Unbiased terminal prices at a fixed input
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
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

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "scoreAt" => bandScore (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α
local notation "curveAt" => packetCurve (k := k) (m := m) (M := M) P V μ hμ weighted hn α (W := W)

def trueExit (ω : Legal (TurnRead.base P V k)) (weight : Z → ℝ) (t : fullTuple) : ℝ :=
  let a := t.2.2.2.2
  ∑ r : a.Roles,
    if (src a.tuple).2 ≠ none ∧ ¬(0 < level P V a.tuple ∧ a.More r) then
      a.truePay weight ω r
        (bandScore (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α a.location r (a.exitCurve r))
    else 0

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
