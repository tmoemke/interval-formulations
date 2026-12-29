/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketMarkData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Restricting the mark identity to a selected distance

A multiplier computed from the turns can restrict the sum to a
specified family of sources. It suffices to check equality along
the edges on which the mark continues.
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



variable (h : ℕ) (b : Fin 16) (d : Fin (Full.cap m)) (i : Fin (perfect (m-d.val/2)).size)

local notation "depth" => m-d.val/2
local notation "thresholdAt" => rankTest (depth) h i

namespace VerifierTree
variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T x y : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

set_option quotPrecheck false
local notation "pkt" => x.top.2.2.2.2
local notation "kid" => y.top.2.2.2.2
set_option quotPrecheck true

variable (F : MarkData M d → PhysicalSeeds m M → ℝ) (gate : Choice P V k → ℝ)
    (hg : StableTest h (rankTest (m-d.val/2) h i) (fun t => gate t.2.2.2.2.tuple) T)

include hg

theorem weighted_mark_total (hh : h ≤ V.H+1) :
    T.total (fun t => gate t.2.2.2.2.tuple *
      (markStart h b d i H.ranks t.2.2.2.2.location).elim 0 (fun z => F z t.2.2.2.2.seed)) =
    T.total (fun t => gate t.2.2.2.2.tuple *
      (markEnd h b d i t.2.2.2.2.location).elim 0 (fun z => F z t.2.2.2.2.seed)) := by
  let f := fun t : fullTuple => gate t.2.2.2.2.tuple * markTest h b d i F H.ranks t
  have hf : StableTest h thresholdAt f T :=
    fun x y a hx hc hp => congrArg₂ (· * ·) (hg x y a hx hc hp)
      (H.mark_stable h b d i F x y a hx hc hp)
  refine Eq.trans ?_ ((H.test_total h thresholdAt f hf hh).trans ?_)
  · refine congrArg (fun f => T.total f) (funext fun t => ?_)
    unfold markStart
    by_cases hs : source h (src t.2.2.2.2.tuple)
    · rw [if_pos (show source h (src t.2.2.2.2.location.1) from hs),if_pos hs]
      rfl
    rw [if_neg (show ¬ source h (src t.2.2.2.2.location.1) from hs),if_neg hs]
    exact mul_zero _
  rw [← Tree.accumulate_top]
  refine Tree.accumulate_eq_total T _ _ fun y hy => ?_
  unfold markEnd
  split
  · rename_i hv
    have hu := H.occupied _ (Tree.count_top_of_mem_subtrees hy)
    have hmark := site_mark (canonical_site H.projected H.ranks_eq hu hv)
      (show depth ≤ k from (Nat.sub_le _ _).trans ((Nat.le_add_right _ _).trans hk))
    rw [if_pos (show verifies id h thresholdAt y.top.2.2.2.2.location.1 from hv)]
    unfold f markTest
    dsimp only
    rw [← hmark]
    rfl
  · rename_i hv
    rw [if_neg (show ¬ verifies id h thresholdAt y.top.2.2.2.2.location.1 from hv)]
    exact (mul_zero _).symm
end VerifierTree
end
end IntervalSums.TurnRead.Physical
