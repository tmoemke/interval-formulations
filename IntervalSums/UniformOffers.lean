/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactSelection
public import IntervalSums.PacketExactTargets
public import IntervalSums.PacketArmCross

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Offers at a target for arbitrary endpoint tests

The target index and the presence of the adjacent block are assertions
about the physical derivation. They are independent of membership tests.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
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

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}

open RankData

namespace VerifierTree
variable (H : VerifierTree weight hk probe T)
    {t : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "coords" => heights P V μ hμ weighted
local notation "tab" => table P V hε hε' μ hμ weighted hn (Packet.tuple (pkg)) (Packet.context (pkg))
local notation "dist" => distances P V m (Packet.tuple (pkg))



local notation "u" => Packet.height (pkg)

omit [Fintype Z] in
theorem packet_test (z : Z) (hz : (pkg).targets z) (b : Bool) :
    (pkg).selection z b =
      if 0 < m ∧ Cuts.certifies ((coords).T u) ((tab) 0 b false) (endpointCut P z b).val
      then some false
      else if 0 < ((dist) u b).val ∧ ((dist) u b).val / 2 < m ∧
        Cuts.certifies ((coords).T u) ((tab) 0 b true) (endpointCut P z b).val
      then some true else none := by
  change Cuts.decideSide coords u dist tab (RankData.level P (Scale.levels P V) z) b
    ((coords).anchor ((P.addr z).index,b)) = _
  have he : (coords).anchor ((P.addr z).index,b) = (endpointCut P z b).val := by cases b <;> rfl
  rw [he,hz.2.1,Cuts.decideSide,show Cuts.offset m u (level P V (pkg).tuple) = 0 by
    apply Fin.ext; simp [Cuts.offset,Packet.height]]

include H

theorem cut_index (ht : 0 < T.count t) {z : Z} (hz : (pkg).targets z) :
    H.ranks.index u (P.addr z).cut = H.blockIndex t := by
  obtain ⟨hl,_,ha,hb⟩ := hz
  obtain ⟨h₁,h₂⟩ := H.block_bounds t ht hl
  exact (H.ranks.mem_block (H.ranks.index_mem _ _) _).mp
    ⟨h₁.le.trans ha,hb.trans (Nat.succ.inj h₂).ge⟩


theorem near_test (ht : 0 < T.count t) {z : Z} (hz : (pkg).targets z) (b : Bool) :
    let i := if b then H.blockIndex t + 1 else H.blockIndex t - 1
    let d := (dist) u b
    (0 < d.val ∧ d.val / 2 < m ∧
        Cuts.certifies ((coords).T u) ((tab) 0 b true) (endpointCut P z b).val) ↔
      0 < d.val ∧ d.val / 2 < m ∧ i ∈ H.ranks.occupied u ∧
        (if b then H.blockIndex t + 1 = i else i + 1 = H.blockIndex t) ∧
        Cuts.certifies ((coords).T u)
          (some (Cuts.mappedCells weighted H.ranks u i (H.blockIndex t) ((coords).T u) d M))
          (endpointCut P z b).val := by
  dsimp only
  constructor
  · rintro ⟨hp,hm,hc⟩
    have hen := H.offer_enabled ht hz.1 b hp (by
      obtain ⟨_,he,_⟩ := hc
      rw [he]; exact Option.some_ne_none _)
    obtain ⟨v,_,hh,hne,_⟩ := H.crossing t ht _ b hen
    have hi : (if b then H.blockIndex t + 1 else H.blockIndex t - 1) = H.blockIndex v := by
      split_ifs at hne ⊢ <;> omega
    rw [H.near_offer ht b hen] at hc
    refine ⟨hp,hm,?_,?_,hc⟩
    · rw [hi,← hh]
      exact H.ranks.index_mem _ _
    · rw [hi]; exact hne
  · rintro ⟨hp,hm,hi,he,hc⟩
    have hen := H.near_enabled ht hz.1 b hp _ hi he
    rw [H.near_offer ht b hen]
    exact ⟨hp,hm,hc⟩

end VerifierTree
end
end IntervalSums.TurnRead.Physical
