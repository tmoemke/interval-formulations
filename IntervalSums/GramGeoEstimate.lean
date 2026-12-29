/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramGeoUniformTruthful
public import IntervalSums.GramPayoffEstimate
public import IntervalSums.GramLegalPayment
public import IntervalSums.GramGeoInputScore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing the signed and sampled values of a fixed objective

On each legal input the expected tuple score is exact. We average this
identity with signed coefficients. The error bound then applies to
the nonnegative flow, using the ranks and seed of the projected sample.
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

variable {n k m M : ℕ} {S A I Z W C : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}
    [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype Z] [Fintype W]
    {B : C → Test (Choice P V k)} {s : Legal (TurnRead.base P V k) → ℝ}
    (h : Admissible P V m B s) (w : Z → ℝ)


variable (α : I → ℝ) (hk : m + Full.cap m ≤ k)
    (probe : ∀ v u z, probeAt (k := k) (m := m) (M := M) P V μ hμ mode hn α v u z W)

local notation "X₀" => legalRanks (k := k) P V
local notation "e₀" => experiment (k := k) (m := m) (M := M) P V μ hμ mode hn w α hk probe
local notation "L₀" => (e₀).plan
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ mode hn α W
local notation "inputAt" => packetAssignment (k := k) (m := m) (M := M) P V μ hμ mode hn w α hk probe

local notation "R₀" => projectedRanks (L₀).proj

variable (ho : ∀ j, Observable (measurements P V B) (fun ω =>
    ((installed (k := k) (m := m) (M := M) P V μ hμ mode hn α).catalogue.layout
      (fun x : Legal (TurnRead.base P V k) => x.val)).records ω j))

local notation "F₀" => Enlarged.feasible (L₀).edges ho h

theorem estimate (f : RankData n V.H → PhysicalSeeds m M → Z → ℝ)
    (ht : ∀ ω, ((inputAt).edges.feasible ω).law.avg (Tree.total (packetScore w)) =
      (Law.uniform (PhysicalSeeds m M)).avg (fun b => ∑ z, w z * f (X₀ ω) b z))
    (hv : ∀ {T : Flow.Tree fullTuple} (H : VerifierTree w hk probe T),
      sampledValue w T = ∑ z, w z * f H.ranks T.top.2.2.2.2.seed z) :
    ScoreEstimate h w (L₀) ho (e₀).seed f := by
  have he := Enlarged.score (L₀).edges ho h (packetScore w)
  have he' (ω : Legal (TurnRead.base P V k)) :=
    (input_score (M := M) w α hk probe ω (packetScore w)).trans (ht ω)
  rw [funext he'] at he
  have hr : (F₀).law.avg (fun x => ∑ z, w z * f (R₀ x) ((e₀).seed x) z) =
      (F₀).law.avg (sampledValue w) := by
    refine Law.avg_congr _ fun i hi => ?_
    let H := packet_supports (M := M) h w α hk probe ho i hi
    have hx : R₀ ((F₀).law.draw i) = H.ranks := by
      rw [projectedRanks, dif_pos ((L₀).proj.accepted ((F₀).supports i hi))]
      rfl
    rw [hv H, H.seed_source, hx]
    rfl
  unfold ScoreEstimate
  rw [← he,hr]
  exact packet_score_estimate (M := M) h w α hk probe ho

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
