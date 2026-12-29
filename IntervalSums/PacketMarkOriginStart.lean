/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketMarkOriginSite
public import IntervalSums.PacketMarkOriginArms
public import IntervalSums.PacketMarkOriginCross

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The complete starting observation of a charged mark

The observed cells, absolute leaf name and absolute cut are computed
on the genuine sampled pair. An unoccupied neighbor contributes no
observation. Both statements use the same local gate.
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

theorem switch_iff (hl : (owner).2 ≠ none) (d : Fin (Full.cap m)) (a : Bool)
    (hd : sourceDistance P V m (topP).tuple levelAt (some a) = d) (hp : 0 < d.val) :
    Placement.enabled (topP).context.1 (Cuts.switchDownSlot d a) ↔
      Cuts.present H.ranks levelAt (H.blockIndex t) (some a) := by
  subst d
  constructor
  · intro hen
    obtain ⟨u,_,hh,hne,_⟩ := H.outgoing ht _ a (H.up_from_down t ht hl a hp hen)
    refine ⟨H.blockIndex u,?_,hne⟩
    rw [← hh]
    exact H.ranks.index_mem _ _
  intro h
  obtain ⟨_,hw⟩ := H.witness t ht
  exact (hw.arm_switch _ a (H.up_present t ht hl a hp h)).1

theorem down_iff (hl : (owner).2 ≠ none) (dir : Option Bool) (d : Fin (Full.cap m))
    (hd : sourceDistance P V m (topP).tuple levelAt dir = d ∧ (dir = none ∨ 0 < d.val)) :
    (topP).descent levelAt (Cuts.sourceColor dir) d ↔
      Cuts.present H.ranks levelAt (H.blockIndex t) dir := by
  unfold Packet.descent
  rw [(topP).source_slot]
  cases dir with
  | none => exact iff_of_true (H.singleton_site t ht hl d).1 trivial
  | some a =>
    rw [← Cuts.switch_source]
    exact H.switch_iff t ht hl d a hd.1 (hd.2.resolve_left (by simp))

set_option maxHeartbeats 600000 in
theorem down_site (hl : (owner).2 ≠ none) (dir : Option Bool) (d : Fin (Full.cap m))
    (hd : sourceDistance P V m (topP).tuple levelAt dir = d ∧ (dir = none ∨ 0 < d.val))
    (he : (topP).descent levelAt (Cuts.sourceColor dir) d) :
    let B := H.ranks.block levelAt (Cuts.dest (H.blockIndex t) dir)
    Cuts.pathHeader site (topP).context (Cuts.sourceSlot d dir) =
      ((coords).pairOrigin levelAt (H.block t) B d (topP).seed).H ∧
    Cuts.pathCells site (topP).context (Cuts.sourceSlot d dir) =
      some (Cuts.blockCells weighted levelAt (H.block t) B ((coords).T levelAt) d M) := by
  intro B
  cases dir with
  | none => exact (H.singleton_site t ht hl d).2
  | some a =>
    have h := (H.down_iff t ht hl (some a) d hd).mp he
    have hu : Placement.enabled (topP).context.1 (Cuts.switchUpSlot d a) := by
      rw [← hd.1]
      exact H.up_present t ht hl a (by rw [hd.1]; exact hd.2.resolve_left (by simp)) h
    obtain ⟨v,hv,hh,hi,hve,hsc⟩ := H.outgoing ht d a hu
    obtain ⟨D,hd'⟩ := H.target_slot v hv d a hve
    unfold Packet.descent at he
    rw [(topP).source_slot,← Cuts.switch_source] at he
    obtain ⟨C,hc,hh',hv'⟩ := H.adjacent_site t ht d a he
    rw [hh] at hd'
    have hB : B = H.block v := by
      unfold block
      change H.ranks.block _ _ = H.ranks.block _ (H.blockIndex v)
      rw [hh,← Cuts.dest_eq hi]
    have hs := Cuts.join_scales (Option.some.inj (hc.symm.trans (hsc.trans hd')))
    rw [hB,hh',hv']
    exact ⟨(coords).pairHeader_same _ _ _ hs,congrArg some (Cuts.blockCells_same _ _ hs)⟩

set_option maxHeartbeats 600000 in
theorem mark_start (h : ℕ) (dir : Option Bool) (d : Fin (Full.cap m))
    (hs : source h (owner))
    (hd : sourceDistance P V m (topP).tuple h dir = d ∧ (dir = none ∨ 0 < d.val)) :
    let x := H.ranks.index h (owner).1.lo
    let B := H.ranks.block h x
    let C := H.ranks.block h (Cuts.dest x dir)
    ((topP).descent h (Cuts.sourceColor dir) d ↔ Cuts.present H.ranks h x dir) ∧
    ((topP).descent h (Cuts.sourceColor dir) d →
      (topP).endpoints h (Cuts.sourceColor dir) d =
        some (Cuts.blockCells weighted h B C ((coords).T h) d M)) ∧
    ∀ i, markStart h (Cuts.sourceColor dir) d i H.ranks (topP).location =
      if Cuts.present H.ranks h x dir then some (blockMark B C h (topP).seed d i coords)
      else none := by
  have hh : levelAt = h := hs.1
  subst h
  intro x B C
  have hl := Option.isSome_iff_ne_none.mp hs.2
  have hp := H.down_iff t ht hl dir d hd
  refine ⟨hp,?_,?_⟩
  · intro he
    rw [Packet.endpoints,(topP).source_slot]
    exact (H.down_site t ht hl dir d hd he).2
  intro i
  split
  · rename_i hpr
    have he := hp.mpr hpr
    obtain ⟨hh,hc⟩ := H.down_site t ht hl dir d hd he
    unfold Packet.descent at he
    rw [(topP).source_slot] at he
    exact H.mark_start_pair t ht hl d dir he C hh hc i
  rename_i hpr
  rw [markStart,if_pos (show source levelAt (src (topP).location.1) from hs),
    Packet.markRead_eq,dif_neg (mt hp.mp hpr)]

end VerifierTree
end
end IntervalSums.TurnRead.Physical
