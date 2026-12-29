/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketMarkEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The comparison distance at a source

Only one distance is charged for each orientation of the source.
The target lies in the opposite direction. The retained turns on a
verification edge suffice to decide this condition at either end.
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

def sourceDistance (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
    (m : ℕ) (v : Choice P V k) (h : ℕ) (dir : Option Bool) : Fin (Full.cap m) :=
  match dir with
  | none => singleton m
  | some a => distances P V m v h (!a)

namespace VerifierTree
variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T x y : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

set_option quotPrecheck false
local notation "pkt" => x.top.2.2.2.2
local notation "kid" => y.top.2.2.2.2
set_option quotPrecheck true

variable {h : ℕ} (dir : Option Bool) {d : Fin (Full.cap m)}
  {i : Fin (perfect (m-d.val/2)).size} {a : Bool}
  (hx : x ∈ T.subtrees) (hc : paymentChild x.branches a = some y)
  (hp : MarkRoute.active id h (rankTest (m-d.val/2) h i) (src y.top.2.2.2.2.tuple))

include H hx hc hp

theorem mark_distance :
    sourceDistance P V m (pkt).tuple h dir = sourceDistance P V m (kid).tuple h dir := by
  obtain ⟨_,ht⟩ := H.witness _ (Flow.Tree.count_top_of_mem_subtrees hx)
  obtain ⟨_,hu⟩ := H.witness _ (Flow.Tree.count_top_of_mem_subtrees (payment_mem hx hc))
  have hl : (src (kid).tuple).2 ≠ none := by
    obtain ⟨_,he,_⟩ := hp
    rw [he]; simp
  have hedge := H.pay_edge hx hc
  have hgeom := Schedule.occupied (carries k) H.projected.2
    (H.occupied _ (Flow.Tree.count_top_of_mem_subtrees hx)) (ht.join_child hu a hedge)
  have he := inherited hk hgeom.1 hgeom.2 hl
  have hh := (H.mark_geometry hx hc hp).1
  have h₁ := ((pkt).carries_depth (H.mark_parent hx hc hp)).1
  have h₂ := ((kid).carries_depth (h := h) (d := d) (i := i) (Or.inr hp)).2
  have h₀ : (kid).height < h := by omega
  have h₃ : h ≤ (kid).height + m := by omega
  cases dir with
  | none => rfl
  | some b => exact congrFun (he h h₀ h₃).symm (!b)

end VerifierTree
end
end IntervalSums.TurnRead.Physical
