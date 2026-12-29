/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierAdjacent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The receiving arm for an actual prediction

A served pattern with positive band count has a live first band.
The occupied target therefore contains the returning verification slot
for every neighbor used in this prediction.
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


namespace Packet
variable (p : Packet P V hε hε' μ hμ weighted hn α raw W) (u : Pattern) (a : Bool)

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
variable {x : Samples P V} {t : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
    (ht : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe x t)
local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "coords" => heights P V μ hμ weighted

include ht

theorem predicted_enabled {p : Pattern} {z : Z} (hz : (pkg).startsAt weight p z)
    (hd : 0 < (pkg).bandCount p) (a : Bool) (ha : p.val a = some true) :
    Placement.enabled (pkg).context.1 (Cuts.receiving ((pkg).forecastDistance p a) a) := by
  have hv : here P V hε hε' (pkg).tuple x := ⟨ht.occurs,hz.1⟩
  have hw := ht.actual_monitor.1
  obtain ⟨r,hr,hX⟩ := selected P V hε hε' (pkg).tuple x m hv
  have hl : ((pkg).schedule weight).live (src (pkg).tuple) (0,p,0) := ⟨⟨Nat.zero_le _,hd⟩,z,hz⟩
  obtain ⟨i,hi,he,hm⟩ := live_source P V hε hε' μ hμ weighted hn (pkg).tuple (pkg).context x hv hw
    hk weight r hr hX (0,p,0) hl a
  change i ≠ r.x / 2^0 → _ at hm
  simp only [Fin.val_zero,pow_zero,Nat.div_one] at hm
  obtain ⟨j,hj⟩ := Cuts.start_path r ((pkg).forecastDistance p a) (0,p,0) a rfl i hi he hm
  have hs := hj.slot
  rw [Cuts.startSlot,if_pos ha] at hs
  have hen := Cuts.enabled (fun y => node P V hε hε' (pkg).tuple y m) coords hn r hr
    (pkg).context hw j
  rw [hs] at hen
  exact hen

end PacketWitness
end
end IntervalSums.TurnRead.Physical
