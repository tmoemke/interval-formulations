/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTrueFlow
public import IntervalSums.GramGeoPacketTrueEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Entry and exit agree when every edge uses the same witness
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "G₀" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z
local notation "systemAt" => Ports.system G₀ (envAt) (saved)

local notation "curveOf" => packetCurve (k := k) (m := m) (M := M) P V μ hμ weighted hn α (W := W)

namespace PacketWitness

variable {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {x : Legal (TurnRead.base P V k)} {t u : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}
    (ht : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe x t)
    (hu : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe x u)
    (b : Bool) (he : t.port (Wire.side b) = u.port .source)
    (hl : 0 < level P V t.2.2.2.2.tuple)
    (r : t.2.2.2.2.Roles) (hr : t.2.2.2.2.More r)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kidP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))

local notation "sched" => Packet.schedule (topP) weight
local notation "cpos" => Lengths.Chosen (Packet.resolution (topP) r) (Fin.val (Prod.fst (Subtype.val r)))
  (Fin.val (Prod.snd (Prod.snd (Subtype.val r))))

local notation "childR" => ht.childRole hu b he hl r hr

include ht hu he
variable (R : RankData n V.H)

set_option quotPrecheck false
local notation "F₀" => (topP).trueTariff weight x R
local notation "F₁" => (kidP).trueTariff weight x R
set_option quotPrecheck true

theorem truthful_side :
    (topP).sideAmount weight F₀ b = (kidP).receivedAmount weight F₁ := by
  by_cases hs : (src (kidP).tuple).2 ≠ none
  · obtain ⟨htop,hg,ha⟩ := port_inherited hk (carries k) ht.packet_occurs (Wire.side b)
      (ht.join_port hu b he) hs (by cases b <;> intro h <;> cases h)
    change level P V (topP).tuple = level P V (kidP).tuple + 1 at hg
    change Agrees (distances P V m (kidP).tuple) (distances P V m (topP).tuple)
      (level P V (kidP).tuple) at ha
    have hl : 0 < level P V (topP).tuple := by rw [hg]; exact Nat.succ_pos _
    unfold Packet.sideAmount Packet.receivedAmount
    simp only [and_iff_right hs,and_iff_right htop,and_iff_right hl]
    refine Eq.trans ?_ (Reserved.sum_successors ha hg ((kidP).amount weight F₁)).symm
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : (topP).More r
    · rw [if_pos hr,dif_pos hr]
      exact ht.truthful_amount hu b he hl r hr R htop
    · rw [if_neg hr,dif_neg hr]
  · have hl : ¬ 0 < level P V (topP).tuple := fun h => hs (ht.child_labeled hu b he h)
    simp [Packet.sideAmount,Packet.receivedAmount,hs,hl]

end PacketWitness
namespace VerifierTree
variable {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {T x y : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (H : VerifierTree weight hk probe T)
    (ω : Legal (TurnRead.base P V k))
    (hw : ∀ t, 0 < T.count t →
      PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe ω t)

include H hw

theorem truthful_side_total (hx : x ∈ T.subtrees) (b : Bool) :
    x.top.2.2.2.2.sideAmount weight (x.top.2.2.2.2.trueTariff weight ω H.ranks) b =
      ((paymentChild x.branches b).map (fun y => y.top.2.2.2.2.receivedAmount weight (y.top.2.2.2.2.trueTariff weight ω H.ranks))).getD 0 := by
  have ht := hw _ (Flow.Tree.count_top_of_mem_subtrees hx)
  cases hc : paymentChild x.branches b with
  | none => exact ht.amount_missing b _ (by rw [H.branch_port hx b,hc]; rfl)
  | some y =>
    have hu := hw _ (Flow.Tree.count_top_of_mem_subtrees (payment_mem hx hc))
    exact ht.truthful_side hu b (H.pay_edge hx hc) H.ranks

theorem truthful_children (hx : x ∈ T.subtrees) :
    x.top.2.2.2.2.sentAmount weight (x.top.2.2.2.2.trueTariff weight ω H.ranks) =
      x.childSum (fun y => y.top.2.2.2.2.receivedAmount weight (y.top.2.2.2.2.trueTariff weight ω H.ranks)) := by
  have ht := hw _ (Flow.Tree.count_top_of_mem_subtrees hx)
  rw [ht.amount_sides _,H.truthful_side_total ω hw hx false,H.truthful_side_total ω hw hx true]
  cases x <;> simp [Flow.Tree.childSum,Flow.Tree.branches,paymentChild]

theorem truthful_balance :
    T.total (fun t => t.2.2.2.2.entryAmount weight (t.2.2.2.2.trueTariff weight ω H.ranks)) =
      T.total (fun t => t.2.2.2.2.exitAmount weight (t.2.2.2.2.trueTariff weight ω H.ranks)) := by
  refine telescope_total T _ _ (fun t => t.2.2.2.2.receivedAmount weight (t.2.2.2.2.trueTariff weight ω H.ranks)) ?_ ?_
  · intro x hx
    rw [← H.truthful_children ω hw hx]
    exact x.top.2.2.2.2.amount_balance weight (x.top.2.2.2.2.trueTariff weight ω H.ranks)
  · have ht := hw _ T.count_top_pos
    have hr : level P V T.top.1 = V.H + 1 := H.accepted.1.1.1
    rw [ht.tuple] at hr
    exact T.top.2.2.2.2.received_top weight (T.top.2.2.2.2.trueTariff weight ω H.ranks) hr

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
