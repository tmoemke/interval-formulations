/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketArmEdge
public import IntervalSums.GramGeoPacketArmRoute
public import IntervalSums.GramGeoPacketVerifierScaleEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The data carried by an occupied arm
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} {α : I → ℝ}

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

open Comparison.Pivot.Band

namespace Packet

variable (p : Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)

def armReport (d : Fin (Full.cap m)) (s : Fin 16 × Route m) :
    PhysicalSeeds m M × Option (Anchor.Cell × Anchor.Cell) × Option (ℕ × ℕ) ×
      (Fin (perfect (m-d.val/2)).size → ℝ) :=
  let loc := placement P V p.tuple μ hμ weighted hn m
  (p.seed, Cuts.pathCells loc p.context s, Cuts.pathScales loc p.context s,
   p.monitor.forecastAt s d p.transcript)

end Packet

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}

namespace PacketWitness
variable {x : Legal (TurnRead.base P V k)} {t : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}
    (ht : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe x t)
local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "site" => placement P V (Packet.tuple (pkg)) μ hμ weighted hn m
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)

include ht

theorem arm_meeting {s : Fin 16 × Route m} (hs : Cuts.atMeeting s)
    (he : Placement.enabled (pkg).context.1 s) :
    Placement.enabled (pkg).context.1 (Cuts.otherSlot s) ∧
      (pkg).armReport s.2.1 s = (pkg).armReport s.2.1 (Cuts.otherSlot s) := by
  obtain ⟨r,hr,_⟩ := legal_selected P V m (pkg).tuple x ⟨ht.occurs,ht.arm_label he⟩
  let f := fun y => legalNode P V m (pkg).tuple y
  let d := heights P V μ hμ weighted
  obtain ⟨hen,hf,_⟩ := Cuts.meeting_all f d hn r hr (pkg).context ht.actual_monitor.1 α id
    ((src (pkg).tuple).2.getD (Turns.memory k 0)) ⟨s,he⟩ hs
  refine ⟨hen,Prod.ext rfl (Prod.ext (Cuts.meeting_cells f d hn r hr (pkg).context
    ht.actual_monitor.1 s hs he) (Prod.ext (ht.meeting_scales s hs he) ?_))⟩
  change (pkg).monitor.forecastAt s s.2.1 (pkg).transcript =
    (pkg).monitor.forecastAt (Cuts.otherSlot s) s.2.1 (pkg).transcript
  rw [ht.actual_monitor.2]
  exact hf

theorem arm_switch (d : Fin (Full.cap m)) (b : Bool)
    (he : Placement.enabled (pkg).context.1 (Cuts.switchUpSlot d b)) :
    Placement.enabled (pkg).context.1 (Cuts.switchDownSlot d b) ∧
      (pkg).armReport d (Cuts.switchUpSlot d b) = (pkg).armReport d (Cuts.switchDownSlot d b) := by
  obtain ⟨r,hr,_⟩ := legal_selected P V m (pkg).tuple x ⟨ht.occurs,ht.arm_label he⟩
  let f := fun y => legalNode P V m (pkg).tuple y
  let h := heights P V μ hμ weighted
  obtain ⟨hen,hf,_⟩ := Cuts.switch_all f h hn r hr (pkg).context ht.actual_monitor.1 α id
    ((src (pkg).tuple).2.getD (Turns.memory k 0)) d b he
  refine ⟨hen,Prod.ext rfl (Prod.ext (Cuts.switch_cells f h hn r hr (pkg).context
    ht.actual_monitor.1 d b he) (Prod.ext (ht.switch_scales d b he) ?_))⟩
  change (pkg).monitor.forecastAt (Cuts.switchUpSlot d b) d (pkg).transcript =
    (pkg).monitor.forecastAt (Cuts.switchDownSlot d b) d (pkg).transcript
  rw [ht.actual_monitor.2]
  exact hf

end PacketWitness

namespace VerifierTree
variable {T : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (H : VerifierTree weight hk probe T)
    {t u : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}

local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kid" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "site" => placement P V (Packet.tuple (pkg)) μ hμ weighted hn m

include H

/-- Read an occupied arm from the parent, including its position in
the sampled tree. -/
theorem arm_edge (ht : 0 < T.count t) (hu : 0 < T.count u) (b : Bool)
    (he : t.port (Wire.side b) = u.port .source) {s : Fin 16 × Route m}
    (hs : Cuts.beforeMeeting s) (hen : Placement.enabled (kid).context.1 s) :
    Placement.enabled (pkg).context.1 (Cuts.upSlot s) ∧
    (pkg).height = (kid).height + 1 ∧ H.blockIndex t = H.blockIndex u / 2 ∧
    H.blockIndex u % 2 = Cuts.armBit (Cuts.upSlot s) ∧
    (kid).armReport s.2.1 s = (pkg).armReport s.2.1 (Cuts.upSlot s) ∧
    (pkg).monitor.readAt (kid).monitor (Cuts.upSlot s) ⟨s,hen⟩ (pkg).transcript =
      some ((kid).transcript ⟨s,hen⟩) := by
  obtain ⟨_,hw⟩ := H.witness t ht
  obtain ⟨_,hw'⟩ := H.witness u hu
  have hl := hw'.arm_label hen
  have hv := hw.join_verifier hw' b he hl
  obtain ⟨hh,hx⟩ := H.index_parent ht hu b he hl
  obtain ⟨hp,hc,hf,hr⟩ := hv.arm_step hs hen
  have hb := ((hv.arm.parent s hs).mp hen).2
  exact ⟨hp,hh,hx,(H.index_bit hu hl).symm.trans hb,
    Prod.ext (hw.join_seed hw' b he).symm
      (Prod.ext hc (Prod.ext (hw.join_scales hw' b he hl s hs hen) hf)),hr⟩

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
