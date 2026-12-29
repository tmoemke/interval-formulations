/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketMarkOrigin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical descriptions of singleton and adjacent source slots

The source has the sampled block's own endpoint cuts. The other
block contributes only its width exponent to the header and cells.
-/
namespace IntervalSums.Upper.NamedKey.ExpandedPositions.Heights
open Classical GridFit Comparison.Pivot.Band RankData
noncomputable section

variable {n H m M : ℕ} {I : Type} [Fintype I] (d : Heights n I H)
  (h : ℕ) {B C E : Marks.Block} (k : Fin (Full.cap m))

theorem pairHeader_same (seed : PhysicalSeeds m M)
    (he : Cuts.blockScales B C (d.T h) = Cuts.blockScales B E (d.T h)) :
    (d.pairOrigin h B C k seed).H = (d.pairOrigin h B E k seed).H := by
  have hs := congrArg Prod.snd he
  simp only [Cuts.blockScales] at hs
  change (ShortHeader.absolute M (k,0,0) (d.T h B.lo) (d.T h (B.hi+1))
      (max (d.T h (B.hi+1) - d.T h B.lo) (d.T h (C.hi+1) - d.T h C.lo))).physical M =
    (ShortHeader.absolute M (k,0,0) (d.T h B.lo) (d.T h (B.hi+1))
      (max (d.T h (B.hi+1) - d.T h B.lo) (d.T h (E.hi+1) - d.T h E.lo))).physical M
  simp only [ShortHeader.View.physical,ShortHeader.absolute,IntervalSums.Grid.width,hs]

end
end IntervalSums.Upper.NamedKey.ExpandedPositions.Heights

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

theorem singleton_site (hl : (owner).2 ≠ none) (d : Fin (Full.cap m)) :
    Placement.enabled (topP).context.1 (Cuts.sourceSlot d none) ∧
    Cuts.pathHeader site (topP).context (Cuts.sourceSlot d none) =
      ((coords).pairOrigin levelAt (H.block t) (H.block t) d (topP).seed).H ∧
    Cuts.pathCells site (topP).context (Cuts.sourceSlot d none) =
      some (Cuts.blockCells weighted levelAt (H.block t) (H.block t) ((coords).T levelAt) d M) := by
  obtain ⟨x,hw⟩ := H.witness t ht
  obtain ⟨r,hr,_⟩ := selected P V hε hε' (topP).tuple x m ⟨hw.occurs,hl⟩
  obtain ⟨ha,hb⟩ := H.block_bounds t ht hl
  have h := Cuts.pair_at (fun y => node P V hε hε' (topP).tuple y m) coords hn
    r hr (topP).context hw.actual_monitor.1 α d r.x r.occ (Or.inl rfl) (H.block t) (H.block t)
    ha hb (ha.trans r.cuts.left) (Nat.succ.inj (hb.trans r.cuts.right))
  rw [Cuts.direction,if_pos rfl] at h
  exact ⟨h.1,h.2.1,H.singleton_cells t ht hl d⟩

theorem adjacent_site (d : Fin (Full.cap m)) (a : Bool)
    (hen : Placement.enabled (topP).context.1 (Cuts.switchDownSlot d a)) :
    ∃ B, Cuts.pathScales site (topP).context (Cuts.switchDownSlot d a) =
      some (Cuts.blockScales (H.block t) B ((coords).T levelAt)) ∧
      Cuts.pathHeader site (topP).context (Cuts.sourceSlot d (some a)) =
        ((coords).pairOrigin levelAt (H.block t) B d (topP).seed).H ∧
      Cuts.pathCells site (topP).context (Cuts.sourceSlot d (some a)) =
        some (Cuts.blockCells weighted levelAt (H.block t) B ((coords).T levelAt) d M) := by
  obtain ⟨x,hw⟩ := H.witness t ht
  have hv := here_of_slot P V hε hε' μ hμ weighted hn (topP).tuple (topP).context x
    hw.actual_monitor.1 ⟨_,hen⟩
  obtain ⟨r,hr,_⟩ := selected P V hε hε' (topP).tuple x m hv
  obtain ⟨h₁,h₂⟩ := H.block_bounds t ht hv.2
  obtain ⟨y,hy,hne,hd,hsc⟩ := Cuts.source_scales (fun y => node P V hε hε' (topP).tuple y m) coords hn
    r hr (topP).context hw.actual_monitor.1 d a hen (H.block t) h₁ h₂

  have h := Cuts.pair_cells (fun y => node P V hε hε' (topP).tuple y m) coords hn
    r hr (topP).context hw.actual_monitor.1 d y hy hne (H.block t) (r.X.block levelAt y)
    h₁ h₂ rfl rfl
  rw [hd] at h
  have hp := Cuts.pair_at (fun y => node P V hε hε' (topP).tuple y m) coords hn
    r hr (topP).context hw.actual_monitor.1 α d y hy hne (H.block t) (r.X.block levelAt y)
    h₁ h₂ rfl rfl
  rw [hd] at hp
  exact ⟨_,hsc,hp.2.1,h⟩

end VerifierTree
end
end IntervalSums.TurnRead.Physical
