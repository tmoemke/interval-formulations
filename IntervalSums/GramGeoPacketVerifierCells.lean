/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierCells
public import IntervalSums.GramGeoPacketVerifierAdjacent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Both endpoint cells from the verified pair of scales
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

local notation "coords" => heights P V μ hμ weighted
local notation "owner" => src (Packet.tuple (topP))

include ht

local notation "placeAt" => fun v : Choice P V k => placement P V v μ hμ weighted hn m
local notation "site" => placement P V (Packet.tuple (topP)) μ hμ weighted hn m

theorem singleton_cells (hl : (owner).2 ≠ none) (d : Fin (Full.cap m)) :
    Cuts.pathCells site (topP).context (Cuts.sourceSlot d none) =
      some (Cuts.blockCells weighted levelAt (H.block t) (H.block t) ((coords).T levelAt) d M) := by
  obtain ⟨x,hw⟩ := H.witness t ht
  obtain ⟨r,hr,_⟩ := legal_selected P V m (topP).tuple x ⟨hw.occurs,hl⟩
  obtain ⟨ha,hb⟩ := H.block_bounds t ht hl
  have h := Cuts.pair_cells (fun y => legalNode P V m (topP).tuple y) coords hn
    r hr (topP).context hw.actual_monitor.1 d r.x r.occ (Or.inl rfl) (H.block t) (H.block t)
    ha hb (ha.trans r.cuts.left) (Nat.succ.inj (hb.trans r.cuts.right))
  rw [Cuts.direction,if_pos rfl] at h
  exact h

theorem source_down_cells (d : Fin (Full.cap m)) (a : Bool)
    (hen : Placement.enabled (topP).context.1 (Cuts.switchDownSlot d a)) :
    ∃ B, Cuts.pathScales site (topP).context (Cuts.switchDownSlot d a) =
      some (Cuts.blockScales (H.block t) B ((coords).T levelAt)) ∧

      Cuts.pathCells site (topP).context (Cuts.switchDownSlot d a) =
        some (Cuts.blockCells weighted levelAt (H.block t) B ((coords).T levelAt) d M) := by
  obtain ⟨x,hw⟩ := H.witness t ht
  have hv := here_of_slot P V μ hμ weighted hn (topP).tuple (topP).context x
    hw.actual_monitor.1 ⟨_,hen⟩
  obtain ⟨r,hr,_⟩ := legal_selected P V m (topP).tuple x hv
  obtain ⟨h₁,h₂⟩ := H.block_bounds t ht hv.2
  obtain ⟨y,hy,hne,hd,hsc⟩ := Cuts.source_scales (fun y => legalNode P V m (topP).tuple y) coords hn
    r hr (topP).context hw.actual_monitor.1 d a hen (H.block t) h₁ h₂

  have h := Cuts.pair_cells (fun y => legalNode P V m (topP).tuple y) coords hn
    r hr (topP).context hw.actual_monitor.1 d y hy hne (H.block t) (r.X.block levelAt y)
    h₁ h₂ rfl rfl
  rw [hd] at h
  have hs : Cuts.sourceSlot d (some a) = Cuts.switchDownSlot d a := by cases a <;> rfl
  rw [hs] at h
  exact ⟨_,hsc,h⟩

variable (u : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W) (hu : 0 < T.count u)
local notation "srcP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "sourceSite" => placement P V (Packet.tuple (srcP)) μ hμ weighted hn m
include hu

theorem adjacent_cells (d : Fin (Full.cap m)) (a : Bool)
    (hen : Placement.enabled (topP).context.1 (Cuts.receiving d a))
    (hsource : Placement.enabled (srcP).context.1 (Cuts.switchDownSlot d a))
    (hlevel : (srcP).height = levelAt)
    (hsc : Cuts.pathScales site (topP).context (Cuts.receiving d a) =
      Cuts.pathScales sourceSite (srcP).context (Cuts.switchDownSlot d a))

    (hc : Cuts.pathCells site (topP).context (Cuts.receiving d a) =
      Cuts.pathCells sourceSite (srcP).context (Cuts.switchDownSlot d a)) :
    Cuts.pathCells site (topP).context (Cuts.receiving d a) =
      some (Cuts.blockCells weighted levelAt (H.block u) (H.block t) ((coords).T levelAt) d M) := by
  obtain ⟨B,hb⟩ := H.target_slot t ht d a hen
  obtain ⟨C,hc',hv⟩ := H.source_down_cells u hu d a hsource
  rw [hlevel] at hc' hv
  rw [hc,hv,Cuts.blockCells_same d M
    (Cuts.join_scales (Option.some.inj (hc'.symm.trans (hsc.symm.trans hb))))]

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
