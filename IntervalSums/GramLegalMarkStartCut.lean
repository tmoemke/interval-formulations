/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalMarkStartName
public import IntervalSums.GramLegalVerifierPath

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Membership of the verified cut in the recorded leaf

The verifying tuple gives the same absolute mark cut in every legal
tree where the tuple occurs. Its retained leaf therefore contains the
projected coordinate even if it came from a different local tree.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Decorated Flow Flow.System Finset Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
  Upper.Uniform Anchor.Subdivision.Witness Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

variable {n k m M : ℕ} {S A I Z D Y : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i} {mode : EndpointMode}
    {hn : 0 < n}

namespace PacketExperiment

variable (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

local notation "book" => (legalInstall P V μ hμ mode hn m M e.verify e.search).catalogue
local notation "D₀" => heights P V μ hμ mode

variable (v : Choice P V k) (b : PhysicalSeeds m M)


variable (j : (legalInstall P V μ hμ mode hn m M e.verify e.search).catalogue.Key v b)
    (ξ : Legal (base P V k))
    (hj : j = (legalInstall P V μ hμ mode hn m M e.verify e.search).catalogue.pick ξ v b)
    (hξ : 0 < ξ.val.count v)
    (h : ℕ) (c : Fin 16) (d : Fin (Full.cap m)) (he : Placement.enabled j.1 (markSlot h c d v))
    (i : Fin (perfect (m-d.val/2)).size) (hv : verifies id h (rankTest (m-d.val/2) h i) v)
    (hk : m ≤ k)

include hj hξ hv hk

theorem downName_verifies :
    Tally.contains (e.downName v b j (markSlot h c d v) he i)
      ((D₀).T h (cut id h (rankTest (m-d.val/2) h i) v)) := by
  obtain ⟨hl,hu,hd⟩ := Tally.verifier_geometry hv
  let t : Fin (m+1) := ⟨min (h-level P V v) m, by omega⟩
  have ht : level P V v + t.val = h := by
    change level P V v + min (h-level P V v) m = h
    omega
  have hc := e.downName_terminal v b j ξ hj ⟨hξ,hl⟩ (markSlot h c d v) he t rfl i
    (Tally.carry_mem (v := v) hv.1 c (j.1,b) he)
  dsimp only at hc
  rw [ht] at hc
  have hr (a) : (legalRanks P V ξ).r a = TurnRead.rank ξ.val a := rfl
  rw [site_mark (canonical_site ξ.property hr hξ hv) ((Nat.sub_le _ _).trans hk)]
  exact hc

theorem downName_projected (R : RankData n V.H) {ω : Legal (base P V k)}
    (hω : 0 < ω.val.count v) (hr : ∀ t, R.r t = TurnRead.rank ω.val t) :
    Tally.contains (e.downName v b j (markSlot h c d v) he i)
      (Anchor.Subdivision.coords (R.block h (R.index h (src v).1.lo)) (m-d.val/2) ((D₀).T h)
        ((perfect (m-d.val/2)).orderAt 0 i)) := by
  have hc := e.downName_verifies v b j ξ hj hξ h c d he i hv hk
  rw [site_mark (canonical_site ω.property hr hω hv) ((Nat.sub_le _ _).trans hk)] at hc
  exact hc

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
