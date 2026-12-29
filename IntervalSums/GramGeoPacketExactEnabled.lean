/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactEnabled
public import IntervalSums.GramGeoPacketExactOffers

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Neighbor slots exist exactly when the adjacent rank block is occupied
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

theorem near_enabled (ht : 0 < T.count t) (hl : (src (pkg).tuple).2 ≠ none) (b : Bool)
    (hp : 0 < ((dist) (pkg).height b).val) (i : ℕ) (hi : i ∈ H.ranks.occupied (pkg).height)
    (hne : if b then H.blockIndex t + 1 = i else i + 1 = H.blockIndex t) :
    Placement.enabled (pkg).context.1 (Cuts.receiving ((dist) (pkg).height b) b) := by
  rw [H.forecast_lookup t ht hl] at hp ⊢
  let d := PatternRoles.lookup V.H m (pkg).height (Turns.memory _ (H.blockIndex t)) b
  have hm := (lookup_positive_record hp).neighbor_meet d.isLt
    (Nat.mul_div_cancel _ (Nat.two_pow_pos _)) hne
  have hc : H.blockIndex t ∈ H.ranks.occupied (pkg).height := H.ranks.index_mem _ _
  cases b
  · change i+1 = H.blockIndex t at hne
    rw [← hne] at hc
    let d := PatternRoles.lookup V.H m (pkg).height (Turns.memory _ (H.blockIndex t)) false
    have he : (i+1)/2^d.val = i/2^d.val ∧ ∀ s, s < d.val → (i+1)/2^s ≠ i/2^s := by
      exact (show ∀ x, x = H.blockIndex t → x/2^d.val = i/2^d.val ∧
        ∀ s, s < d.val → x/2^s ≠ i/2^s from fun _ e => e.symm ▸ hm) _ hne
    let a : H.ranks.Arm m (pkg).height (H.blockIndex t) :=
      ⟨_,i,d,0,true,false,hi,hc,rfl,Nat.zero_le _,fun s hs => (he.2 s hs).symm,
        he.1.symm,by simpa using hne⟩
    exact H.arm_present ht hl a
  · change H.blockIndex t + 1 = i at hne
    subst i
    let d := PatternRoles.lookup V.H m (pkg).height (Turns.memory _ (H.blockIndex t)) true
    let a : H.ranks.Arm m (pkg).height (H.blockIndex t) :=
      ⟨_,_,d,0,false,true,hc,hi,rfl,Nat.zero_le _,hm.2,hm.1,by simp⟩
    exact H.arm_present ht hl a

omit [NeZero (Scale.digits ε)] in
theorem offer_enabled (ht : 0 < T.count t) (hl : (src (pkg).tuple).2 ≠ none) (b : Bool)
    (hp : 0 < ((dist) (pkg).height b).val) (hc : (tab) 0 b true ≠ none) :
    Placement.enabled (pkg).context.1 (Cuts.receiving ((dist) (pkg).height b) b) := by
  obtain ⟨x,hw⟩ := H.witness t ht
  have hv : labelled P V (pkg).tuple x := ⟨hw.occurs,hl⟩
  obtain ⟨r,hr,hX⟩ := legal_selected P V m (pkg).tuple x hv
  let f := fun y => legalNode P V m (pkg).tuple y
  let j := Cuts.candidate (m := m) 0 true
  change Cuts.cells (Cuts.placement f coords hn) (pkg).context ((dist) (pkg).height b) j b ≠ none at hc
  rw [Cuts.cells_eq f coords hn r hr (pkg).context hw.actual_monitor.1] at hc
  split at hc
  · rename_i h
    obtain ⟨i,hi,he⟩ := h
    have hg : if b then r.x + 1 = i else i+1 = r.x := by
      simpa [j,Cuts.candidate,Cuts.indicates] using he
    have hm := distance_meet P V (pkg).tuple x hv r hX hk b hp i hg
    obtain ⟨p,hp⟩ := Cuts.start_path r ((dist) (pkg).height b) j b rfl i hi he
      (fun _ => ⟨fun s hs => (hm.2 s hs).symm,hm.1.symm⟩)
    have h₀ := Cuts.enabled f coords hn r hr (pkg).context hw.actual_monitor.1 p
    rw [hp.slot,Cuts.startSlot,if_pos (show j.2.1.val b = some true from rfl)] at h₀
    exact h₀
  · contradiction

end VerifierTree

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
