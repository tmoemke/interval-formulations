/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.VerificationNote
public import IntervalSums.ArmPresenceTrace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Inherited verification entries across arbitrary joins

The two occupied sources can have different encodings, different local
contexts and different words. Only the common observation has to match.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)

variable (α : I → ℝ)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (AcceptedWord P × Fin (2^V.H)))
    (b : PhysicalSeeds m M)
local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)
local notation "trees" => pick P V k hε hε'
local notation "monitorAt" => watch P V hε hε' μ hμ weighted hn α
local notation "siteAt" => (fun v : Choice P V k => placement P V hε hε' v μ hμ weighted hn m)

local notation "sameAt" => AgreeAt P V hε hε' μ hμ weighted hn α raw b

theorem down_parent_note (u : NodeState P V k) (hl : u.2 ≠ none) :
    fromParent P V hε hε' (cat) b (sameAt Cuts.inherited) u := by
  intro p hchild x y hx hy he v t hv sv ht st
  have hp := at_pick P V hε hε' μ hμ weighted hn α raw b x p hx
  have hp' := at_pick P V hε hε' μ hμ weighted hn α raw b y p hy
  rw [← he] at hp'
  let j := (cat).pick x v b
  let j' := (cat).pick x p b
  let l := (cat).pick y t b
  have h := down_contexts P V hε hε' μ hμ weighted hn α v p t (j.1,b) (j'.1,b) (l.1,b)
    x y raw j.2 j'.2 l.2
    (at_pick P V hε hε' μ hμ weighted hn α raw b x v hv) hp
    (at_pick P V hε hε' μ hμ weighted hn α raw b y t ht) hp'
    (st.trans sv.symm) (by rwa [sv]) (by rwa [sv]) rfl rfl
  exact fun s hs => ⟨h.1.enabled s hs,h.1.cells s hs,h.2 s hs⟩

theorem down_note (u : NodeState P V k) (hl : u.2 ≠ none)
    {x y : Samples P V} {v w : Choice P V k}
    (hv : 0 < (trees x).count v) (sv : src v = u)
    (hw : 0 < (trees y).count w) (sw : src w = u)
    (he : (obs P V hε hε' (cat) b).token u x = (obs P V hε hε' (cat) b).token u y) :
    sameAt Cuts.inherited v ((cat).pick x v b) w ((cat).pick y w b) :=
  inherit_edge P V hε hε' (cat) b (sameAt Cuts.inherited)
    (agree_refl P V hε hε' μ hμ weighted hn α raw b _)
    (agree_trans P V hε hε' μ hμ weighted hn α raw b _) u
    (down_parent_note P V hε hε' μ hμ weighted hn α raw b u hl) hv sv hw sw he

theorem arm_parent_note (hk : m + Full.cap m ≤ k) (u : NodeState P V k) (hl : u.2 ≠ none) :
    fromParent P V hε hε' (cat) b (sameAt Cuts.beforeMeeting) u := by
  intro p hchild x y hx hy he v t hv sv ht st
  have hp := at_pick P V hε hε' μ hμ weighted hn α raw b x p hx
  have hp' := at_pick P V hε hε' μ hμ weighted hn α raw b y p hy
  rw [← he] at hp'
  let j := (cat).pick x v b
  let j' := (cat).pick x p b
  let l := (cat).pick y t b
  have h := arm_contexts P V hε hε' μ hμ weighted hn α v p t (j.1,b) (j'.1,b) (l.1,b)
    x y raw j.2 j'.2 l.2
    (at_pick P V hε hε' μ hμ weighted hn α raw b x v hv) hp
    (at_pick P V hε hε' μ hμ weighted hn α raw b y t ht) hp' hk
    (st.trans sv.symm) (by rwa [sv]) (by rwa [sv]) rfl rfl
  exact fun s hs => ⟨h.1.enabled s hs,h.1.cells s hs,h.2 s hs⟩

theorem arm_note (hk : m + Full.cap m ≤ k) (u : NodeState P V k) (hl : u.2 ≠ none)
    {x y : Samples P V} {v w : Choice P V k}
    (hv : 0 < (trees x).count v) (sv : src v = u)
    (hw : 0 < (trees y).count w) (sw : src w = u)
    (he : (obs P V hε hε' (cat) b).token u x = (obs P V hε hε' (cat) b).token u y) :
    sameAt Cuts.beforeMeeting v ((cat).pick x v b) w ((cat).pick y w b) :=
  inherit_edge P V hε hε' (cat) b (sameAt Cuts.beforeMeeting)
    (agree_refl P V hε hε' μ hμ weighted hn α raw b _)
    (agree_trans P V hε hε' μ hμ weighted hn α raw b _) u
    (arm_parent_note P V hε hε' μ hμ weighted hn α raw b hk u hl) hv sv hw sw he

end
end IntervalSums.TurnRead.Physical
