/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierScaleFit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical predictions across a neighboring pair

The two endpoint packets are in one sampled tree, but their local
witnesses may use different words and shifts. Matching the two scale
exponents identifies the search on the actual pair of sampled blocks.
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


local notation "placeAt" => fun v : Choice P V k => placement P V hε hε' v μ hμ weighted hn m
local notation "site" => placement P V hε hε' (Packet.tuple (topP)) μ hμ weighted hn m

theorem target_slot (d : Fin (Full.cap m)) (a : Bool)
    (hen : Placement.enabled (topP).context.1 (Cuts.receiving d a)) :
    ∃ B, Cuts.pathScales site (topP).context (Cuts.receiving d a) =
      some (Cuts.blockScales B (H.block t) ((coords).T levelAt)) := by
  obtain ⟨x,hw⟩ := H.witness t ht
  have hv := here_of_slot P V hε hε' μ hμ weighted hn (topP).tuple (topP).context x
    hw.actual_monitor.1 ⟨_,hen⟩
  obtain ⟨r,hr,_⟩ := selected P V hε hε' (topP).tuple x m hv
  obtain ⟨h₁,h₂⟩ := H.block_bounds t ht hv.2
  exact Cuts.target_scales (fun y => node P V hε hε' (topP).tuple y m) coords hn
    r hr (topP).context hw.actual_monitor.1 d a hen _ h₁ h₂

theorem source_down_slot (d : Fin (Full.cap m)) (a : Bool)
    (hen : Placement.enabled (topP).context.1 (Cuts.switchDownSlot d a)) :
    ∃ B, Cuts.pathScales site (topP).context (Cuts.switchDownSlot d a) =
      some (Cuts.blockScales (H.block t) B ((coords).T levelAt)) ∧
      (topP).sourceForecast (Cuts.sourceColor (some a)) d =
        (coords).pairVector levelAt (H.block t) B d (topP).seed α (some a) := by
  obtain ⟨x,hw⟩ := H.witness t ht
  have hv := here_of_slot P V hε hε' μ hμ weighted hn (topP).tuple (topP).context x
    hw.actual_monitor.1 ⟨_,hen⟩
  obtain ⟨r,hr,_⟩ := selected P V hε hε' (topP).tuple x m hv
  obtain ⟨h₁,h₂⟩ := H.block_bounds t ht hv.2
  obtain ⟨y,hy,hne,hd,hsc⟩ := Cuts.source_scales (fun y => node P V hε hε' (topP).tuple y m) coords hn
    r hr (topP).context hw.actual_monitor.1 d a hen (H.block t) h₁ h₂
  have hp := H.source_pair t ht hw r hr y hy hne (r.X.block levelAt y) rfl rfl d
  dsimp only at hp
  rw [hd] at hp
  exact ⟨_,hsc,hp.2⟩

variable (u : PacketTuple P V hε hε' μ hμ weighted hn α raw W) (hu : 0 < T.count u)
local notation "srcP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "sourceSite" => placement P V hε hε' (Packet.tuple (srcP)) μ hμ weighted hn m
include hu

theorem adjacent_forecast (d : Fin (Full.cap m)) (a : Bool)
    (hen : Placement.enabled (topP).context.1 (Cuts.receiving d a))
    (hsource : Placement.enabled (srcP).context.1 (Cuts.switchDownSlot d a))
    (hlevel : (srcP).height = levelAt) (hseed : (srcP).seed = (topP).seed)
    (hsc : Cuts.pathScales site (topP).context (Cuts.receiving d a) =
      Cuts.pathScales sourceSite (srcP).context (Cuts.switchDownSlot d a))
    (hf : (topP).monitor.forecastAt (Cuts.receiving d a) d (topP).transcript =
      (srcP).sourceForecast (Cuts.sourceColor (some a)) d) :
    (topP).monitor.forecastAt (Cuts.receiving d a) d (topP).transcript =
      (coords).pairVector levelAt (H.block u) (H.block t) d (topP).seed α (some a) := by
  obtain ⟨B,hb⟩ := H.target_slot t ht d a hen
  obtain ⟨C,hc,hv⟩ := H.source_down_slot u hu d a hsource
  rw [hlevel] at hc hv
  rw [hf,hv,hseed]
  exact (coords).pairVector_same levelAt d (topP).seed α (some a)
    (Cuts.join_scales (Option.some.inj (hc.symm.trans (hsc.symm.trans hb))))

end VerifierTree
end
end IntervalSums.TurnRead.Physical
