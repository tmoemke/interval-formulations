/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.InheritedNotes
public import IntervalSums.GramGeoVerificationNote
public import IntervalSums.GramGeoArmPresenceTrace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Inherited verification entries across arbitrary joins
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)

variable (α : I → ℝ)
    (b : PhysicalSeeds m M)
local notation "cat" => Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
local notation "monitorAt" => watch P V μ hμ weighted hn α
local notation "siteAt" => (fun v : Choice P V k => placement P V v μ hμ weighted hn m)

local notation "sameAt" => AgreeAt P V μ hμ weighted hn α b

theorem down_parent_note (u : NodeState P V k) (hl : u.2 ≠ none) :
    fromParent P V (cat) b (sameAt Cuts.inherited) u := by
  intro p hchild x y hx hy he v t hv sv ht st
  have hp := at_pick P V μ hμ weighted hn α b x p hx
  have hp' := at_pick P V μ hμ weighted hn α b y p hy
  rw [← he] at hp'
  let j := (cat).pick x v b
  let j' := (cat).pick x p b
  let l := (cat).pick y t b
  have h := down_contexts P V μ hμ weighted hn α v p t (j.1,b) (j'.1,b) (l.1,b)
    x y j.2 j'.2 l.2
    (at_pick P V μ hμ weighted hn α b x v hv) hp
    (at_pick P V μ hμ weighted hn α b y t ht) hp'
    (st.trans sv.symm) (by rwa [sv]) (by rwa [sv]) rfl rfl
  exact fun s hs => ⟨h.1.enabled s hs,h.1.cells s hs,h.2 s hs⟩

theorem down_note (u : NodeState P V k) (hl : u.2 ≠ none)
    {x y : Legal (TurnRead.base P V k)} {v w : Choice P V k}
    (hv : 0 < (trees x).count v) (sv : src v = u)
    (hw : 0 < (trees y).count w) (sw : src w = u)
    (he : (obs P V (cat) b).token u x = (obs P V (cat) b).token u y) :
    sameAt Cuts.inherited v ((cat).pick x v b) w ((cat).pick y w b) :=
  inherit_edge P V (cat) b (sameAt Cuts.inherited)
    (agree_refl P V μ hμ weighted hn α b _)
    (agree_trans P V μ hμ weighted hn α b _) u
    (down_parent_note P V μ hμ weighted hn α b u hl) hv sv hw sw he

theorem arm_parent_note (hk : m + Full.cap m ≤ k) (u : NodeState P V k) (hl : u.2 ≠ none) :
    fromParent P V (cat) b (sameAt Cuts.beforeMeeting) u := by
  intro p hchild x y hx hy he v t hv sv ht st
  have hp := at_pick P V μ hμ weighted hn α b x p hx
  have hp' := at_pick P V μ hμ weighted hn α b y p hy
  rw [← he] at hp'
  let j := (cat).pick x v b
  let j' := (cat).pick x p b
  let l := (cat).pick y t b
  have h := arm_contexts P V μ hμ weighted hn α v p t (j.1,b) (j'.1,b) (l.1,b)
    x y j.2 j'.2 l.2
    (at_pick P V μ hμ weighted hn α b x v hv) hp
    (at_pick P V μ hμ weighted hn α b y t ht) hp' hk
    (st.trans sv.symm) (by rwa [sv]) (by rwa [sv]) rfl rfl
  exact fun s hs => ⟨h.1.enabled s hs,h.1.cells s hs,h.2 s hs⟩

theorem arm_note (hk : m + Full.cap m ≤ k) (u : NodeState P V k) (hl : u.2 ≠ none)
    {x y : Legal (TurnRead.base P V k)} {v w : Choice P V k}
    (hv : 0 < (trees x).count v) (sv : src v = u)
    (hw : 0 < (trees y).count w) (sw : src w = u)
    (he : (obs P V (cat) b).token u x = (obs P V (cat) b).token u y) :
    sameAt Cuts.beforeMeeting v ((cat).pick x v b) w ((cat).pick y w b) :=
  inherit_edge P V (cat) b (sameAt Cuts.beforeMeeting)
    (agree_refl P V μ hμ weighted hn α b _)
    (agree_trans P V μ hμ weighted hn α b _) u
    (arm_parent_note P V μ hμ weighted hn α b hk u hl) hv sv hw sw he

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
