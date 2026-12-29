/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketArmRoute
public import IntervalSums.GramGeoPacketVerifierSingleton

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Required arm edges in the sampled packet tree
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

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}

namespace PacketWitness
variable {x : Legal (TurnRead.base P V k)} {t : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}
    (ht : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe x t)
local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "site" => placement P V (Packet.tuple (pkg)) μ hμ weighted hn m
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)

include ht

theorem arm_label {s : Fin 16 × Route m} (he : Placement.enabled (pkg).context.1 s) :
    (src (pkg).tuple).2 ≠ none :=
  (here_of_slot P V μ hμ weighted hn (pkg).tuple (pkg).context x
    ht.actual_monitor.1 ⟨s,he⟩).2

theorem arm_below_root {s : Fin 16 × Route m} (hs : Cuts.beforeMeeting s)
    (he : Placement.enabled (pkg).context.1 s) : (pkg).height ≠ V.H+1 := by
  obtain ⟨r,hr,_⟩ := legal_selected P V m (pkg).tuple x ⟨ht.occurs,ht.arm_label he⟩
  obtain ⟨z,rfl⟩ := Cuts.enabled_path (fun y => legalNode P V m (pkg).tuple y)
    (heights P V μ hμ weighted) hn r hr (pkg).context ht.actual_monitor.1 s he
  cases z with
  | inl a => exact Cuts.below_root a hs
  | inr _ => exact False.elim hs

theorem arm_distance {s : Fin 16 × Route m} (hs : Route.level s.2 = none)
    (he : Placement.enabled (pkg).context.1 s) : 0 < s.2.1.val := by
  obtain ⟨r,hr,_⟩ := legal_selected P V m (pkg).tuple x ⟨ht.occurs,ht.arm_label he⟩
  obtain ⟨z,rfl⟩ := Cuts.enabled_path (fun y => legalNode P V m (pkg).tuple y)
    (heights P V μ hμ weighted) hn r hr (pkg).context ht.actual_monitor.1 s he
  cases z with
  | inl a => exact a.distance_pos
  | inr _ => cases hs

set_option maxHeartbeats 600000 in
theorem arm_child {s : Fin 16 × Route m} (hs : Cuts.positiveArm s)
    (he : Placement.enabled (pkg).context.1 s) :
    ∃ b : Bool, ∃ v, (G₀).port (pkg).tuple (Wire.side b) = some v ∧
      v.2 ≠ none ∧ (v.2.getD (Turns.memory k 0)).val % 2 = Cuts.armBit s := by
  obtain ⟨r,hr,hX⟩ := legal_selected P V m (pkg).tuple x ⟨ht.occurs,ht.arm_label he⟩
  obtain ⟨z,rfl⟩ := Cuts.enabled_path (fun y => legalNode P V m (pkg).tuple y)
    (heights P V μ hμ weighted) hn r hr (pkg).context ht.actual_monitor.1 s he
  cases z with
  | inr _ => exact False.elim hs
  | inl a =>
    have ha : 0 < a.t := hs
    have hh : 0 < (src (pkg).tuple).1.level.val := by have := a.height; omega
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Cuts.lower_mem a ha)
    have h₀ : r.X.index (src (pkg).tuple).1.level.val i = r.x := by
      have hh' := r.X.index_add ((src (pkg).tuple).1.level.val-1) 1 i
      rw [Nat.sub_add_cancel hh,hi,pow_one,a.lower_parent ha] at hh'
      exact hh'
    have h₁ := (r.X.mem_block r.occ i).mpr h₀
    rw [← r.cuts.left] at h₁
    have hi' : (src (pkg).tuple).1.lo.val ≤ i.val ∧ i.val ≤ (src (pkg).tuple).1.hi.val :=
      ⟨h₁.1,Nat.le_of_lt_succ ((Nat.lt_succ_of_le h₁.2).trans_eq r.cuts.right.symm)⟩
    obtain ⟨b,v,hv,hl,hu⟩ := child_at_cut (pkg).tuple hh i hi'
    obtain ⟨c,⟨hc,rfl⟩,_⟩ := port_unique P V k x ht.occurs hv
    have hk' : (kids (pkg).tuple).Has (src c) := by
      cases b <;> simp only [Wire.side,Bool.false_eq_true,if_false,if_true,System.port,grammar] at hv <;>
        cases e : kids (pkg).tuple <;> simp [e,Branch.Has] at hv ⊢ <;> simp [hv]
    have hlabel := labeled_child hh hk'
    have he := ((Schedule.occupied (carries k) x.property.2 ht.occurs hk').1 hlabel).2.1
    obtain ⟨q,_,hX'⟩ := legal_selected P V m c x ⟨hc,hlabel⟩
    have hid := q.read i hl (Nat.lt_succ_of_le hu)
    rw [hX',← hX] at hid
    rw [show (src (pkg).tuple).1.level.val-1 = (src c).1.level.val by omega] at hi
    have hid' := hi.symm.trans hid
    refine ⟨b,src c,hv,hlabel,?_⟩
    rw [legal_memory P V c x ⟨hc,hlabel⟩ q hX',← hid',Cuts.arm_bit _ ha]
    have hk' : 1 ≤ k := by unfold Full.cap at hk; omega
    simpa using Turns.suffix (K := k) (k := 1) hk' a.lower

end PacketWitness

namespace VerifierTree
variable {T : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (H : VerifierTree weight hk probe T)
    {t u : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}

local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kid" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "site" => placement P V (Packet.tuple (pkg)) μ hμ weighted hn m

include H

def blockIndex (t : fullTuple) : ℕ :=
  H.ranks.index t.2.2.2.2.height (src t.2.2.2.2.tuple).1.lo

theorem index_bit (ht : 0 < T.count t) (hl : (src (pkg).tuple).2 ≠ none) :
    childBit P V (pkg).tuple = H.blockIndex t % 2 := by
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hl
  have he := occupied_memory H.projected (H.occupied t ht) hc
  rw [← H.ranks_eq] at he
  rw [childBit,hc,he]
  have hk' : 1 ≤ k := by unfold Full.cap at hk; omega
  simpa using! Turns.suffix (K := k) (k := 1) hk' (H.blockIndex t)

theorem index_parent (ht : 0 < T.count t) (hu : 0 < T.count u)
    (b : Bool) (he : t.port (Wire.side b) = u.port .source) (hl : (src (kid).tuple).2 ≠ none) :
    (pkg).height = (kid).height + 1 ∧ H.blockIndex t = H.blockIndex u / 2 := by
  obtain ⟨_,hw⟩ := H.witness t ht
  obtain ⟨_,hw'⟩ := H.witness u hu
  obtain ⟨hl',hh,hlo,hhi⟩ := (Schedule.occupied (carries k) H.projected.2 (H.occupied t ht)
    (hw.join_child hw' b he)).1 hl
  obtain ⟨_,_,_,hc⟩ := canonical_subtree H.projected H.ranks_eq (H.occupied t ht) hl'
  obtain ⟨_,_,_,hd⟩ := canonical_subtree H.projected H.ranks_eq (H.occupied u hu) hl
  have hne := hd.occupied.mp (H.ranks.index_mem _ _)
  have hlo' := (hc.fibre (src (kid).tuple).1.lo).mpr
    ⟨hlo,hne.trans_le (Nat.succ_le_succ hhi)⟩
  refine ⟨hh,hlo'.symm.trans ?_⟩
  rw [hh,RankData.index_add,pow_one]
  rfl

theorem arm_parent (ht : 0 < T.count t) {s : Fin 16 × Route m}
    (hs : Cuts.beforeMeeting s) (he : Placement.enabled (pkg).context.1 s) :
    ∃ u, 0 < T.count u ∧ ∃ b : Bool, u.port (Wire.side b) = t.port .source := by
  rcases H.accepted.2.incoming ht with rfl|h
  · obtain ⟨_,hw⟩ := H.witness _ ht
    apply False.elim
    apply hw.arm_below_root hs he
    unfold Packet.height level
    rw [← hw.tuple]
    exact H.accepted.1.1.1
  exact h

theorem arm_lower (ht : 0 < T.count t) {s : Fin 16 × Route m}
    (hs : Cuts.positiveArm s) (he : Placement.enabled (pkg).context.1 s) :
    ∃ u, 0 < T.count u ∧ (∃ b : Bool, t.port (Wire.side b) = u.port .source) ∧
      (src u.2.2.2.2.tuple).2 ≠ none ∧ childBit P V u.2.2.2.2.tuple = Cuts.armBit s := by
  obtain ⟨_,hw⟩ := H.witness _ ht
  obtain ⟨b,v,hv,hl,hb⟩ := hw.arm_child hs he
  obtain ⟨u,hu,hp,rfl⟩ := H.follow t ht b v hv
  exact ⟨u,hu,⟨b,hp⟩,hl,hb⟩

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
