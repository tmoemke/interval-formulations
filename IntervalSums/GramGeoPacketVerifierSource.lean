/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierSource
public import IntervalSums.GramGeoPacketVerifierTruth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The source forecast on the sampled rank block
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Comparison Comparison.Pivot
  Anchor.Subdivision.Witness Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute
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

attribute [local instance] Policy.fin

namespace Packet
variable (p : Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)
    (b : Fin 16) (d : Fin (Full.cap m)) (he : p.descent p.height b d)

abbrev sourceIndex := p.routeIndex p.height b d he
abbrev sourceData := p.monitor.data (p.sourceIndex b d he)
abbrev sourcePolicy := p.monitor.policy (p.sourceIndex b d he)

def sourceForecast := p.monitor.forecastAt (p.downSlot p.height b d) d p.transcript

theorem source_full :
    (p.monitor.scope (p.sourceIndex b d he)).K = Finset.univ := by
  change verificationSet id (p.height + min (p.height-p.height) m) (m-d.val/2)
    p.height ((src p.tuple).2.getD (Turns.memory k 0)) = _
  rw [Nat.sub_self,min_eq_left (Nat.zero_le _),Nat.add_zero,verification_start]

end Packet

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}

namespace VerifierTree
variable
    {T : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (H : VerifierTree weight hk probe T)

variable (t : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)
    (ht : 0 < T.count t) {b : Fin 16} {d : Fin (Full.cap m)}
    (hen : t.2.2.2.2.descent t.2.2.2.2.height b d)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "levelAt" => Packet.height topP
local notation "depth" => m-d.val/2

def sourceCoords (d : Fin (Full.cap m)) :=
  Anchor.Subdivision.coords (H.block t) (m-d.val/2) ((heights P V μ hμ weighted).T levelAt)

theorem coords_mono (d : Fin (Full.cap m)) : Monotone (H.sourceCoords t d) :=
  Anchor.Subdivision.coords_mono _ _ ((heights P V μ hμ weighted).separated levelAt)

include ht hen

set_option maxHeartbeats 600000 in
theorem source_forecast :
    let A₀ := (topP).sourceData b d hen
    let p := (topP).sourcePolicy b d hen
    let s := (topP).seed d
    ∃ F : A₀.On (H.sourceCoords t d),
      (topP).sourceForecast b d =
        F.decoded (H.coords_mono t d) p.α p.u s (F.reply (H.coords_mono t d) p.α p.u s) := by
  intro A₀ p s
  obtain ⟨x,hw⟩ := H.witness t ht
  let j := (topP).sourceIndex b d hen
  have hf := (topP).source_full b d hen
  have h (i) := H.confirmed t ht hen i
  unfold Packet.confirmed at h
  rw [hw.actual_monitor.2] at h
  obtain ⟨F,_,_,hv⟩ := A₀.replay_vector p x ((topP).monitor.scope j) hf (H.coords_mono t d) h
  refine ⟨F,?_⟩
  have hs : A₀.seed = s := (topP).down_seed levelAt b d hen
  rw [← hs,← hv,Packet.sourceForecast,hw.actual_monitor.2]
  exact (topP).monitor.forecastAt_actual _ d A₀ p x j rfl rfl hf (HEq.refl _) rfl

theorem source_forecast_eq (F : ((topP).sourceData b d hen).On (H.sourceCoords t d)) :
    let p := (topP).sourcePolicy b d hen
    let s := (topP).seed d
    (topP).sourceForecast b d =
      F.decoded (H.coords_mono t d) p.α p.u s (F.reply (H.coords_mono t d) p.α p.u s) := by
  obtain ⟨F',he⟩ := H.source_forecast t ht hen
  rw [Anchor.Subdivision.Witness.unique F F']
  exact he

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
