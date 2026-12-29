/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactArms
public import IntervalSums.GramGeoPacketVerifierPrediction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Every actual neighboring pair has an enabled arm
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

include H

theorem meeting_enabled (ht : 0 < T.count t) (hl : (src (pkg).tuple).2 ≠ none)
    (a : H.ranks.Arm m (pkg).height (H.blockIndex t)) (ha : a.t = a.k.val) :
    Placement.enabled (pkg).context.1 (Paths.slot Cuts.colors (.inl a)) := by
  obtain ⟨x,hw⟩ := H.witness t ht
  obtain ⟨r,hr,hX⟩ := legal_selected P V m (pkg).tuple x ⟨hw.occurs,hl⟩
  let j := a.t-1
  have hj : a.t = j+1 := by have := a.distance_pos; unfold j; omega
  have hh : (src (pkg).tuple).1.level.val = a.h+j+1 := by
    change (pkg).height = _
    exact a.height.symm.trans (congrArg (a.h + ·) hj)
  have hD := Nat.pos_of_ne_zero (NeZero.ne (Scale.digits ε))
  have hg := (cross_at hD H.projected H.ranks_eq (H.occupied t ht) hl hh).mpr (a.cross hj ha)
  have h' := (cross_at (R := r.X) (y := (fun ω : Legal (TurnRead.base P V k) => ω.val) x) hD x.property
    (by rw [hX]; exact fun _ => rfl) hw.occurs hl hh).mp hg
  rw [r.read _ le_rfl r.nonempty] at h'
  obtain ⟨b,hk,ht,hr',hb⟩ := h'.arm (show a.h+(j+1) = (pkg).height from hh.symm)
    a.k (ha.symm.trans hj) a.right a.sourceRight
  have he := Cuts.enabled (fun y => legalNode P V m (pkg).tuple y)
    coords hn r hr (pkg).context hw.actual_monitor.1 (.inl b)
  have hs : Paths.slot Cuts.colors (.inl b) = Paths.slot Cuts.colors (.inl a) := by
    change Cuts.armSlot b.k b.right b.sourceRight b.t b.within =
      Cuts.armSlot a.k a.right a.sourceRight a.t a.within
    simp only [hk,ht,hr',hb,ha]
  rw [hs] at he
  exact he

private theorem arm_present_aux (c : ℕ) (ht : 0 < T.count t) (hl : (src (pkg).tuple).2 ≠ none)
    (a : H.ranks.Arm m (pkg).height (H.blockIndex t)) (ha : a.k.val ≤ a.t+c) :
    Placement.enabled (pkg).context.1 (Paths.slot Cuts.colors (.inl a)) := by
  induction c generalizing t with
  | zero => exact H.meeting_enabled ht hl a (le_antisymm a.within ha)
  | succ c ih =>
    rcases a.within.eq_or_lt with he|hs
    · exact H.meeting_enabled ht hl a he
    obtain ⟨_,hw⟩ := H.witness t ht
    obtain ⟨v,hv,b,hb⟩ : ∃ v, 0 < T.count v ∧ ∃ b : Bool, v.port (Wire.side b) = t.port .source := by
      rcases H.accepted.2.incoming ht with rfl|h
      · apply False.elim
        apply Cuts.below_root a hs
        unfold Packet.height level
        rw [← hw.tuple]
        exact H.accepted.1.1.1
      exact h
    obtain ⟨_,hw'⟩ := H.witness v hv
    have hl' := ((Schedule.occupied (carries k) H.projected.2 (H.occupied v hv)
      (hw'.join_child hw b hb)).1 hl).1
    obtain ⟨hu,hx⟩ := H.index_parent hv ht b hb hl
    have he := ih hv hl' (a.up rfl hu hx hs) (by change a.k.val ≤ a.t+1+c; omega)
    have hsf : Cuts.beforeMeeting (Paths.slot Cuts.colors (.inl a)) := hs
    refine ((hw'.join_verifier hw b hb hl).arm.parent _ hsf).mpr ?_
    rw [Cuts.arm_up_slot a rfl hu hx hs]
    exact ⟨he,(H.index_bit ht hl).trans (Cuts.arm_up_bit a rfl hu hx hs)⟩

theorem arm_present (ht : 0 < T.count t) (hl : (src (pkg).tuple).2 ≠ none)
    (a : H.ranks.Arm m (pkg).height (H.blockIndex t)) :
    Placement.enabled (pkg).context.1 (Paths.slot Cuts.colors (.inl a)) :=
  H.arm_present_aux a.k.val ht hl a (Nat.le_add_left _ _)

end VerifierTree

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
