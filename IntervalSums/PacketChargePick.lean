/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRawPair
public import IntervalSums.PacketPairPick
public import IntervalSums.PacketPolicyOpposite
public import IntervalSums.PacketArmCross
public import IntervalSums.PacketExactTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Locating the charge for each chosen physical argument

The singleton policy is at the target itself. For the other policy the
returning arm gives a source at the indicated adjacent block, with the
same seed and with the distance computed in the opposite direction.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : Bool} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

open Finset Comparison.Pivot.Band.MarkRoute
attribute [local instance] Policy.fin

local notation "coords" => heights P V μ hμ weighted

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace VerifierTree
variable {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)
    {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}

local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kid" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "site" => placement P V hε hε' (Packet.tuple (pkg)) μ hμ weighted hn m

include H

local notation "h₀" => Packet.height (pkg)
local notation "dist" => distances P V m (Packet.tuple (pkg)) h₀

theorem pair_at {dir : Option Bool} {d : Fin (Full.cap m)}
    (hl : (src (pkg).tuple).2 ≠ none)
    (hd : sourceDistance P V m (pkg).tuple h₀ dir = d)
    (hp : dir = none ∨ 0 < d.val) (hx : Cuts.present H.ranks h₀ (H.blockIndex t) dir) :
    sampledPair h₀ dir d T t =
      some ⟨H.ranks.block h₀ (H.blockIndex t),
        H.ranks.block h₀ (Cuts.dest (H.blockIndex t) dir),(pkg).seed⟩ := by
  rw [sampledPair,dif_pos H.projected]
  change selectPair _ _ _ H.ranks (pkg) = _
  have hs : source h₀ (src (pkg).tuple) := ⟨rfl,Option.isSome_iff_ne_none.mpr hl⟩
  exact if_pos ⟨hs,hd,hp,hx⟩

set_option maxHeartbeats 800000 in
theorem pair_selected (ht : 0 < T.count t) {z : Z} (hz : (pkg).targets z) (b c : Bool)
    (hs : (pkg).selection z b = some c) :
    let dir := if c then some b else none
    let d := if c then (dist) b else PatternRoles.singleton m
    (∃ u, 0 < T.count u ∧ sampledPair h₀ dir d T u = some ((pkg).rawPair H.ranks z b)) ∧
    certAt H.ranks coords h₀ (H.blockIndex t) (endpointCut P z b) d M := by
  cases c
  · obtain ⟨_,hi,hc⟩ := (H.self_iff ht hz b).mp hs
    refine ⟨⟨t,ht,?_⟩,hc⟩
    change sampledPair h₀ none (PatternRoles.singleton m) T t = _
    rw [H.pair_at (d := PatternRoles.singleton m) hz.1 rfl (Or.inl rfl) trivial,Packet.rawPair,hi,H.actual_index ht hz]
    rfl
  · obtain ⟨hp,_,hi,hc⟩ := (H.neighbor_iff ht hz b).mp hs
    have he := H.near_enabled ht hz.1 b hp _ (H.ranks.index_mem _ _) hi
    obtain ⟨v,hv,hh,hnv,hseed,hsrc,_,_⟩ := H.crossing t ht _ b he
    obtain ⟨_,hw⟩ := H.witness v hv
    have hl := hw.arm_label hsrc
    have hd := H.source_opposite ht hv hz.1 hl hh hnv
    have hn' : if !b then H.blockIndex v + 1 = H.blockIndex t
        else H.blockIndex t + 1 = H.blockIndex v := by
      cases b <;> simpa using hnv
    have hi' : H.blockIndex v = H.ranks.index h₀ (endpointCut P z b) := by
      cases b <;> simp at hi hnv <;> omega

    have hm : H.blockIndex t ∈ H.ranks.occupied v.2.2.2.2.height := by
      rw [hh]
      exact H.ranks.index_mem _ _
    have hpair := H.pair_at hl hd (Or.inr hp) ⟨_,hm,hn'⟩
    rw [Cuts.dest_eq hn',hh,hi',hseed] at hpair
    refine ⟨⟨v,hv,?_⟩,hc⟩
    rw [Packet.rawPair,H.actual_index ht hz]
    exact hpair

end VerifierTree
end
end IntervalSums.TurnRead.Physical
