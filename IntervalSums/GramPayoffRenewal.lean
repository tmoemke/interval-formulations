/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRenewal
public import IntervalSums.GramPayoffErrors
public import IntervalSums.GramPayoffBudget
public import IntervalSums.GramPayoffCancellation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Error of the three list operations under the signed sampler
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z
local notation "G₀" => TurnRead.base P V k

local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W)

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype W]
    (s : Legal (TurnRead.base P V k) → ℝ)
    {ρ : NodeState P V k × (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z) → ℝ}

variable (F₀ : (Ports.system (TurnRead.base P V k)
      (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z)
      (Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)).Feasible ρ
    (signedTuples (T := PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)
      s (fun ω => ((packetAssignment (k := k) (m := m) (M := M)
        P V μ hμ weighted hn weight α hk probe).edges.feasible ω).law)))

local notation "curvesAt" => Curves (k := k) (m := m) (M := M) P V μ hμ weighted hn α (D := W)
local notation "paymentsAt" => Payments (k := k) (m := m) (M := M) P V μ hμ weighted hn α (D := W)
local notation "errAt" => samplingError (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α (D := W)
local notation "copiesAt" => copying (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α (D := W)

theorem packet_renewal (C : curvesAt) (pay : paymentsAt) :
    |(F₀).law.avg (Tree.accumulate (fun x => errAt C x + copiesAt pay x))| ≤
      (F₀).law.avg (Tree.total (fun t : fullTuple => t.2.2.2.2.budget weight)) := by
  refine le_trans ?_
    (packet_budget_avg (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe s F₀)
  have hc := packet_cancellation (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe s F₀ pay
  have he := packet_errors (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe s F₀ C
  rw [Tree.accumulate_add,Law.avg_add,hc,add_zero]
  exact he

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
