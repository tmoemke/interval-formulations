/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTruthfulRank
public import IntervalSums.GramGeoPacketVerifierTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Ranks at a fixed truthful input
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} {α : I → ℝ}

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}

namespace VerifierTree
variable {T : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (H : VerifierTree weight hk probe T)

include H

local notation "truth" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
local notation "witness" => PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe

theorem truthful_tree (ω : Legal (TurnRead.base P V k)) (hw : ∀ t, 0 < T.count t → witness ω t) :
    T.map Prod.fst = truth ω := by
  refine H.projected.eq_of_fixed_choices
    ω.property
    ((eraseProjection (rules k)).rootsSeparate (ordinary_rootsSeparate P _ _ _ _)) ?_
    (fun _ _ => source_unique P V k ω)
  intro v hv
  by_contra hp
  apply hv.ne'
  unfold Flow.Tree.count
  rw [Flow.Tree.map_total,← T.sum_nodes]
  refine Finset.sum_eq_zero fun j _ => if_neg ?_
  intro he
  have hj : 0 < T.count (T.tupleAt j) := by
    rw [← T.count_nodes]
    exact Finset.sum_pos (fun _ _ => one_pos)
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have hw' := hw (T.tupleAt j) hj
  exact hp (by rw [← he,hw'.tuple]; exact hw'.occurs)

theorem truthful_ranks (ω : Legal (TurnRead.base P V k)) (hw : ∀ t, 0 < T.count t → witness ω t) :
    H.ranks = legalRanks P V ω := by
  have he : H.ranks.r = (legalRanks P V ω).r := by
    funext j
    rw [H.ranks_eq,H.truthful_tree ω hw]
    exact rfl
  suffices ∀ X Y : RankData n V.H, X.r = Y.r → X = Y from this _ _ he
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
  cases h
  rfl

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
