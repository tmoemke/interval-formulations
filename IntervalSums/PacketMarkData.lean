/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketProxyBound
public import IntervalSums.PacketMarkEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Single-mark marginals at the source and verifier

A test at the source may inspect the mark of the sampled rank block.
At the verifier the same test needs only the local tuple and its
recorded header and transcript.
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
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W
local notation "G₀" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "systemAt" => Ports.system G₀ (envAt) (saved)




abbrev MarkData (M : ℕ) (d : Fin (Full.cap m)) :=
  Option (Anchor.Cell × Anchor.Cell) × Origin.MarkName M d × ℕ

variable (h : ℕ) (b : Fin 16) (d : Fin (Full.cap m)) (i : Fin (perfect (m-d.val/2)).size)

local notation "location" => PacketKey P V hε hε' μ hμ weighted hn α raw
local notation "depth" => m-d.val/2
local notation "thresholdAt" => rankTest (depth) h i

def markSlot (v : Choice P V k) : Fin 16 × PatternRoles.Route m :=
  (b,⟨d,.inr ⟨min (h-level P V v) m, by omega⟩⟩)

def markRead (c : location) (j : ℕ) : Option (MarkData M d) :=
  let p := placement P V hε hε' c.1 μ hμ weighted hn m
  let w := (c.2.2.1,c.2.1)
  let s := markSlot h b d c.1
  let D := watch P V hε hε' μ hμ weighted hn α c.1 w
  if he : Placement.enabled c.2.2.1 s then
    let l := (⟨s,he⟩ : {u // Placement.enabled c.2.2.1 u})
    some (Cuts.pathCells p w s,(D.data l).nameAt (D.scope l) (c.2.2.2 l) i,j)
  else none

omit [Fintype Z] in
theorem Packet.markRead_eq (p : saved) (j : ℕ) :
    markRead h b d i p.location j =
      if he : p.descent h b d then some (p.endpoints h b d,p.leafName h b d i he,j)
      else none := rfl

def markEnd (c : location) : Option (MarkData M d) :=
  if verifies id h thresholdAt c.1 then markRead h b d i c (cut id h thresholdAt c.1)
  else none

def markStart (R : RankData n V.H) (c : location) : Option (MarkData M d) :=
  if source h (src c.1) then markRead h b d i c
    ((R.block h (R.index h (src c.1).1.lo)).mark (2^depth) ((perfect depth).orderAt 0 i + 1))
  else none

namespace VerifierTree
variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T x y : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

set_option quotPrecheck false
local notation "pkt" => x.top.2.2.2.2
local notation "kid" => y.top.2.2.2.2
set_option quotPrecheck true

variable (F : MarkData M d → PhysicalSeeds m M → ℝ)

def markTest (R : RankData n V.H) (t : fullTuple) : ℝ :=
  let p := t.2.2.2.2
  let j := (R.block h (R.index h (src p.tuple).1.lo)).mark (2^depth) ((perfect depth).orderAt 0 i + 1)
  (markRead h b d i p.location j).elim 0 (fun u => F u p.seed)

theorem mark_stable :
    StableTest h thresholdAt (markTest h b d i F H.ranks) T := by
  intro x y a hx hc hp
  obtain ⟨hen,hs,he⟩ := H.mark_edge b hx hc hp
  have hj := (H.mark_geometry hx hc hp).2
  unfold markTest
  dsimp only
  rw [hj,Packet.markRead_eq,Packet.markRead_eq]
  by_cases hu : x.top.2.2.2.2.descent h b d
  · have hv := hen.mp hu
    obtain ⟨hf,hg⟩ := he hu hv
    rw [dif_pos hu,dif_pos hv,hf,hg,hs]
  rw [dif_neg hu,dif_neg (mt hen.mpr hu)]
  rfl

theorem mark_total (hh : h ≤ V.H+1) :
    T.total (fun t => (markStart h b d i H.ranks t.2.2.2.2.location).elim 0
      (fun z => F z t.2.2.2.2.seed)) =
    T.total (fun t => (markEnd h b d i t.2.2.2.2.location).elim 0
      (fun z => F z t.2.2.2.2.seed)) := by
  refine Eq.trans ?_ ((H.test_total h thresholdAt (markTest h b d i F H.ranks)
    (H.mark_stable h b d i F) hh).trans ?_)
  · refine congrArg (fun f => T.total f) (funext fun t => ?_)
    unfold markStart
    by_cases hs : source h (src t.2.2.2.2.tuple)
    · rw [if_pos (show source h (src t.2.2.2.2.location.1) from hs),if_pos hs]
      rfl
    rw [if_neg (show ¬ source h (src t.2.2.2.2.location.1) from hs),if_neg hs]
    rfl
  rw [← Tree.accumulate_top]
  refine Tree.accumulate_eq_total T _ _ fun y hy => ?_
  unfold markEnd
  split
  · rename_i hv
    have hu := H.occupied _ (Tree.count_top_of_mem_subtrees hy)
    have hmark := site_mark (canonical_site H.projected H.ranks_eq hu hv)
      (show depth ≤ k from (Nat.sub_le _ _).trans ((Nat.le_add_right _ _).trans hk))
    rw [if_pos (show verifies id h thresholdAt y.top.2.2.2.2.location.1 from hv)]
    unfold markTest
    dsimp only
    rw [← hmark]
    rfl
  · rename_i hv
    rw [if_neg (show ¬ verifies id h thresholdAt y.top.2.2.2.2.location.1 from hv)]
    rfl
end VerifierTree
end
end IntervalSums.TurnRead.Physical
