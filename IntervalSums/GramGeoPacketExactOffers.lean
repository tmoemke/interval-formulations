/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactOffers
public import IntervalSums.GramGeoPacketExactArms

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From a realized candidate grid to the receiving path
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] [NeZero (Scale.digits ε)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

variable {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {T : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}

open RankData

namespace VerifierTree
variable (H : VerifierTree weight hk probe T)
    {t : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}
local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "coords" => heights P V μ hμ weighted
local notation "tab" => table P V μ hμ weighted hn (Packet.tuple (pkg)) (Packet.context (pkg))
local notation "dist" => distances P V m (Packet.tuple (pkg))

include H

omit [NeZero (Scale.digits ε)] in
theorem own_offer (ht : 0 < T.count t) (hl : (src (pkg).tuple).2 ≠ none) (b : Bool) :
    (tab) 0 b false = some (Cuts.mappedCells weighted H.ranks (pkg).height (H.blockIndex t) (H.blockIndex t)
      ((coords).T (pkg).height) (PatternRoles.singleton m) M) := by
  obtain ⟨x,hw⟩ := H.witness t ht
  obtain ⟨r,hr,_⟩ := legal_selected P V m (pkg).tuple x ⟨hw.occurs,hl⟩
  refine (Cuts.own_offer (fun y => legalNode P V m (pkg).tuple y) coords hn r hr
    (pkg).context hw.actual_monitor.1 dist b).trans ?_
  obtain ⟨ha,hb⟩ := H.block_bounds t ht hl
  have he : (H.ranks.block (pkg).height (H.blockIndex t)).lo =
      (r.X.block (pkg).height r.x).lo := ha.trans r.cuts.left
  have hf : (H.ranks.block (pkg).height (H.blockIndex t)).hi =
      (r.X.block (pkg).height r.x).hi := Nat.succ.inj (hb.trans r.cuts.right)
  change some (Cuts.mappedCells weighted r.X (pkg).height _ _ _ _ _) = _
  dsimp only [Cuts.mappedCells]
  rw [he,hf]
  rfl

omit [NeZero (Scale.digits ε)] in
theorem near_offer (ht : 0 < T.count t) (b : Bool)
    (hen : Placement.enabled (pkg).context.1 (Cuts.receiving ((dist) (pkg).height b) b)) :
    (tab) 0 b true =
      some (Cuts.mappedCells weighted H.ranks (pkg).height
        (if b then H.blockIndex t + 1 else H.blockIndex t - 1) (H.blockIndex t)
        ((coords).T (pkg).height) ((dist) (pkg).height b) M) := by
  obtain ⟨x,hw⟩ := H.witness t ht
  obtain ⟨r,hr,_⟩ := legal_selected P V m (pkg).tuple x ⟨hw.occurs,hw.arm_label hen⟩
  exact (Cuts.near_offer (fun y => legalNode P V m (pkg).tuple y) coords hn r hr
    (pkg).context hw.actual_monitor.1 dist b hen).trans (H.receiving_cells t ht _ b hen)

end VerifierTree

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
