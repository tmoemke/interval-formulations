/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierAdjacent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Both endpoint cells from the verified pair of scales

The target decodes the same two cells as the sampled source using the
true common width. This equality is independent of which patterns were
active on the local words.
-/
namespace IntervalSums.RankData.Cuts
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Comparison.Pivot.Band
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u P : ℕ} {C : Cuts} {Ω I : Type}
    (node : Ω → Option (Realized n H m u C))
    [Fintype I] (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (hr : node ω = some r)
    (w : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)


theorem blockCells_same {mode : EndpointMode} {h₀ : ℕ} {B D E : Marks.Block} {T : ℕ → ℝ}
    (k : Fin (Full.cap m)) (P : ℕ) (h : blockScales B D T = blockScales B E T) :
    blockCells mode h₀ B D T k P = blockCells mode h₀ B E T k P := by
  have hs := congrArg Prod.snd h
  simp only [blockScales] at hs
  simp only [blockCells,ShortHeader.absolute,IntervalSums.Grid.width,hs]

include hr hw in
theorem pair_cells (k : Fin (Full.cap m)) (y : ℕ) (hy : y ∈ r.X.occupied u)
    (hne : y = r.x ∨ y+1 = r.x ∨ r.x+1 = y)
    (B E : Marks.Block) (hlo : B.lo = C.lo) (hhi : B.hi + 1 = C.hi)
    (hl : E.lo = (r.X.block u y).lo) (hh : E.hi = (r.X.block u y).hi) :
    let j := sourceSlot k (direction r.x y)

    pathCells (placement node d hn) w j = some (blockCells d.weighted u B E (d.T u) k P) := by
  intro j
  let v : r.X.Down m u r.x := ⟨k,0,r.x,y,r.occ,Nat.zero_le _,by simp,hy,hne⟩
  have he : j = Paths.slot colors (.inr v) := by
    change (sourceColor (direction r.x y),(⟨k,.inr 0⟩ : Route m)) =
      (firstThree colors v.color,v.route)
    unfold sourceColor direction Visit.color
    dsimp only [v]
    by_cases h : y = r.x
    · rw [if_pos h,if_pos h]; rfl
    rw [if_neg h,if_neg h]
    by_cases ht : y < r.x
    · rw [if_pos ht,decide_eq_true ht]; rfl
    rw [if_neg ht,decide_eq_false ht]; rfl
  rw [he]

  have hb : B.hi = (r.X.block u r.x).hi := Nat.succ.inj (hhi.trans r.cuts.right)
  rw [pathCells_down node d hn r hr w hw v]
  unfold blockCells
  rw [hb,hlo,r.cuts.left,hl,hh]
  rfl

end
end IntervalSums.RankData.Cuts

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


theorem singleton_cells (hl : (owner).2 ≠ none) (d : Fin (Full.cap m)) :
    Cuts.pathCells site (topP).context (Cuts.sourceSlot d none) =
      some (Cuts.blockCells weighted levelAt (H.block t) (H.block t) ((coords).T levelAt) d M) := by
  obtain ⟨x,hw⟩ := H.witness t ht
  obtain ⟨r,hr,_⟩ := selected P V hε hε' (topP).tuple x m ⟨hw.occurs,hl⟩
  obtain ⟨ha,hb⟩ := H.block_bounds t ht hl
  have h := Cuts.pair_cells (fun y => node P V hε hε' (topP).tuple y m) coords hn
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
  have hs : Cuts.sourceSlot d (some a) = Cuts.switchDownSlot d a := by cases a <;> rfl
  rw [hs] at h
  exact ⟨_,hsc,h⟩

variable (u : PacketTuple P V hε hε' μ hμ weighted hn α raw W) (hu : 0 < T.count u)
local notation "srcP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "sourceSite" => placement P V hε hε' (Packet.tuple (srcP)) μ hμ weighted hn m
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
end IntervalSums.TurnRead.Physical
