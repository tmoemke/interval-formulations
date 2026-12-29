/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPayoffPayments
public import IntervalSums.GramPayoffLabelsLocal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Population score at entry to a target
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}

local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

local notation "curveOf" => packetCurve (k := k) (m := m) (M := M) P V μ hμ weighted hn α (W := W)

def startScore (weight : Z → ℝ) (x : Flow.Tree fullTuple) :=
  let a := x.top.2.2.2.2
  ∑ r : a.Roles, if (src a.tuple).2 ≠ none ∧ r.val.1.val = 0 then
    a.population weight r (paymentScore weight curveOf x r)
  else 0

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
