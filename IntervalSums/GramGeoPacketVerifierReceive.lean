/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierReceive
public import IntervalSums.GramGeoPacketVerifierAdjacent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The receiving arm for an actual prediction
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

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}

namespace Packet
variable (p : Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W) (u : Pattern) (a : Bool)

abbrev forecastDistance := distance (distances P V m p.tuple) p.height (0,u,0) a

def forecastDir := if u.val a = some true then some a else none

omit [Fintype Z] in
theorem predicted_receiving (ha : u.val a = some true) :
    p.predicted u a =
      p.monitor.forecastAt (Cuts.receiving (p.forecastDistance u a) a)
        (p.forecastDistance u a) p.transcript := by
  rw [predicted,forecast]
  dsimp only
  rw [Cuts.startSlot,if_pos ha]
  rfl

end Packet

namespace PacketWitness
variable {x : Legal (TurnRead.base P V k)} {t : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}
    (ht : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe x t)
local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "coords" => heights P V μ hμ weighted

include ht

theorem predicted_enabled {p : Pattern} {z : Z} (hz : (pkg).startsAt weight p z)
    (hd : 0 < (pkg).bandCount p) (a : Bool) (ha : p.val a = some true) :
    Placement.enabled (pkg).context.1 (Cuts.receiving ((pkg).forecastDistance p a) a) := by
  have hv : labelled P V (pkg).tuple x := ⟨ht.occurs,hz.1⟩
  have hw := ht.actual_monitor.1
  obtain ⟨r,hr,hX⟩ := legal_selected P V m (pkg).tuple x hv
  have hl : ((pkg).schedule weight).live (src (pkg).tuple) (0,p,0) := ⟨⟨Nat.zero_le _,hd⟩,z,hz⟩
  obtain ⟨i,hi,he,hm⟩ := live_source P V μ hμ weighted hn (pkg).tuple (pkg).context x hv hw
    hk weight r hr hX (0,p,0) hl a
  change i ≠ r.x / 2^0 → _ at hm
  simp only [Fin.val_zero,pow_zero,Nat.div_one] at hm
  obtain ⟨j,hj⟩ := Cuts.start_path r ((pkg).forecastDistance p a) (0,p,0) a rfl i hi he hm
  have hs := hj.slot
  rw [Cuts.startSlot,if_pos ha] at hs
  have hen := Cuts.enabled (fun y => legalNode P V m (pkg).tuple y) coords hn r hr
    (pkg).context hw j
  rw [hs] at hen
  exact hen

end PacketWitness
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
