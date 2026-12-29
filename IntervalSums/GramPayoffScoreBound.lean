/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPayoffScore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sampling estimate including the baseline and both source counts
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

theorem packet_score_bound :
    |(F₀).law.avg (Tree.total (packetScore weight)) -
        (F₀).law.avg (sampledValue weight)| ≤
      F₀.law.avg (Tree.total (fun t : fullTuple => t.2.2.2.2.budget weight)) := by
  have he : (F₀).law.avg (fun x => x.total (fixedScore weight) + sampledDifference weight x) =
      (F₀).law.avg (sampledValue weight) := by
    refine Law.avg_congr _ fun i hi => ?_
    exact (packet_derivation (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe s F₀ i hi).value_eq
  have hs : (F₀).law.avg (Tree.total (packetScore weight)) =
      (F₀).law.avg (fun x => x.total (fixedScore weight) + x.total (exitScore weight)) :=
    Law.avg_congr _ fun i _ => Tree.total_add _ _ _
  rw [← he,hs,Law.avg_add,Law.avg_add,add_sub_add_left_eq_sub]
  exact packet_proxy_bound (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe s F₀

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
