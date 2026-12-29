/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBuildExperiment
public import IntervalSums.GramPayoffListPlanFixed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The local score on a single legal input

Only the tuple counts enter the signed combination. The plan and the
assignment give the same total, independently of the enumeration used
to join their finite distributions.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option quotPrecheck false

noncomputable section

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

variable {n k m M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}
    [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype Z] [Fintype W]
    (w : Z → ℝ)


variable (α : I → ℝ) (hk : m + Full.cap m ≤ k)
    (probe : ∀ v u z, probeAt (k := k) (m := m) (M := M) P V μ hμ mode hn α v u z W)

local notation "e₀" => experiment (k := k) (m := m) (M := M) P V μ hμ mode hn w α hk probe
local notation "L₀" => (e₀).plan
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ mode hn α W
local notation "inputAt" => packetAssignment (k := k) (m := m) (M := M) P V μ hμ mode hn w α hk probe

theorem input_score (ω : Legal (TurnRead.base P V k)) (f : fullTuple → ℝ) :
    (∑ v, ((L₀).draws v).test ω f) = ((inputAt).edges.feasible ω).law.avg (Tree.total f) :=
  ((inputAt).edges.occurrence ω f).symm

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
