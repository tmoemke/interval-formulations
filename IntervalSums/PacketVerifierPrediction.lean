/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierDistance
public import IntervalSums.PacketVerifierCells
public import IntervalSums.PacketArmCross

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Predictions on the sampled canonical geometry

For either requested argument the actual installed prediction is the
comparison vector of the true sampled block pair. Its two endpoint
cells have the sampled coordinates even if the request is inactive.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Comparison Comparison.Pivot
  Anchor.Subdivision.Witness Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W


attribute [local instance] Policy.fin

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace VerifierTree
variable
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

variable (t : PacketTuple P V hε hε' μ hμ weighted hn α raw W)
    (ht : 0 < T.count t) {b : Fin 16} {d : Fin (Full.cap m)}
    (hen : t.2.2.2.2.descent t.2.2.2.2.height b d)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "levelAt" => Packet.height topP
local notation "depth" => m-d.val/2



local notation "coords" => heights P V μ hμ weighted
local notation "owner" => src (Packet.tuple (topP))

include ht

local notation "site" => placement P V hε hε' (Packet.tuple (topP)) μ hμ weighted hn m

theorem receiving_cells (d : Fin (Full.cap m)) (a : Bool)
    (hen : Placement.enabled (topP).context.1 (Cuts.receiving d a)) :
    Cuts.pathCells site (topP).context (Cuts.receiving d a) =
      some (Cuts.mappedCells weighted H.ranks levelAt
        (if a then H.blockIndex t + 1 else H.blockIndex t - 1) (H.blockIndex t)
        ((coords).T levelAt) d M) := by
  obtain ⟨v,hv,hve,hh,hi,hf⟩ := H.arm_cross ht d a 0 (Nat.zero_le _) hen
  obtain ⟨_,hw⟩ := H.witness v hv
  obtain ⟨hen',h₀⟩ := hw.arm_switch d a hve
  have hd : 0 < d.val := hw.arm_distance rfl hve
  rw [if_neg hd.ne] at hi
  have he := hf.trans h₀
  have hb : H.block v = H.ranks.block levelAt
      (if a then H.blockIndex t + 1 else H.blockIndex t - 1) := by
    change H.ranks.block v.2.2.2.2.height (H.blockIndex v) = _
    rw [hh]
    congr 1
    split_ifs at * <;> omega
  have h := H.adjacent_cells t ht v hv d a hen hen' hh (congrArg (fun z => z.2.2.1) he)
    (congrArg (fun z => z.2.1) he)
  rw [hb] at h
  exact h

theorem predicted_true {p : Pattern} {z : Z} (hz : (topP).startsAt weight p z)
    (hd : 0 < (topP).bandCount p) (a : Bool) :
    (topP).predicted p a =
      (coords).pairVector levelAt
        (H.ranks.block levelAt (Cuts.requestIndex (H.blockIndex t) p a)) (H.block t)
        ((topP).forecastDistance p a) (topP).seed α (Packet.forecastDir p a) := by
  by_cases ha : p.val a = some true
  · obtain ⟨_,hw⟩ := H.witness t ht
    have hen := hw.predicted_enabled hz hd a ha
    obtain ⟨u,hu,hh,hi,hs,hen',hsc,hf⟩ := H.crossing t ht _ a hen
    have hb : H.block u = H.ranks.block levelAt (Cuts.requestIndex (H.blockIndex t) p a) := by
      change H.ranks.block u.2.2.2.2.height (H.blockIndex u) = _
      rw [hh,Cuts.requested (i:=H.blockIndex u) (by rwa [Cuts.indicates,if_pos ha])]
    rw [(topP).predicted_receiving p a ha,Packet.forecastDir,if_pos ha,← hb]
    exact H.adjacent_forecast t ht u hu _ a hen hen' hh hs hsc hf
  rw [Cuts.requestIndex,if_neg ha,Packet.forecastDir,if_neg ha]
  exact H.singleton_predicted t ht hz.1 p a ha

end VerifierTree
end
end IntervalSums.TurnRead.Physical
