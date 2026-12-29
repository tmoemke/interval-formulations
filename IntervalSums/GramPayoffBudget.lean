/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketBudget
public import IntervalSums.GramPayoffBudgetDefs
public import IntervalSums.GramPayoffTerms

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sampling budget in a witnessed tree
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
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

namespace Packet
variable (a : Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W) (w : Z → ℝ)

def incoming : ℝ :=
  if (src a.tuple).2 ≠ none then
    Budget.incoming (distances P V m a.tuple) (level P V a.tuple) (a.total w)
  else 0

def outgoing (b : Bool) : ℝ :=
  if (src a.tuple).2 ≠ none then
    Budget.outgoing (distances P V m a.tuple) (level P V a.tuple) (fun r => a.sideTotal w r b)
  else 0

theorem outgoing_nonneg (b : Bool) : 0 ≤ a.outgoing w b := by
  unfold outgoing
  split
  · exact Budget.outgoing_pos _ _ _ (fun j => (a.schedule w).side_nonneg a.tuple j b)
  · exact le_rfl

theorem incoming_top (ht : level P V a.tuple = V.H + 1) : a.incoming w = 0 := by
  unfold incoming
  split
  · apply Budget.incoming_zero
    intro r _
    apply Finset.sum_eq_zero
    intro z _
    unfold PairAddress.entry
    apply if_neg
    intro h
    have hz : RankData.level P (a.schedule w).levels z ≤ V.H :=
      (a.schedule w).levels.height_le _
    have he : RankData.level P (a.schedule w).levels z = level P V a.tuple + r.val.1.val :=
      h.1.1
    omega
  · rfl

theorem local_balance (hs : ∀ r : a.Roles,
    a.total w r.val = a.sideTotal w r.val false + a.sideTotal w r.val true) :
    a.cost w + (a.outgoing w false + a.outgoing w true) ≤ a.budget w + a.incoming w := by
  by_cases hp : (src a.tuple).2 ≠ none
  · unfold cost budget outgoing incoming
    simp only [roleCost,startBudget,if_pos hp,and_iff_right hp]
    rw [← Budget.outgoing_add _ _ (a.total w) _ _ hs]
    exact Budget.balance (distances P V m a.tuple) (level P V a.tuple) (a.total w) (fun _ => PairAddress.total_nonneg _ _ _)
      (fun _ _ => rfl)
  · simp [cost,budget,roleCost,startBudget,outgoing,incoming,hp]

end Packet

variable {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {x y : Legal (TurnRead.base P V k)} {t u : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}

local notation "witness" => PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe
local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kidP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))

theorem PacketWitness.edge_budget (ht : witness x t) (hu : witness y u)
    (b : Bool) (he : t.port (Wire.side b) = u.port .source) :
    (kidP).incoming weight ≤ (topP).outgoing weight b := by
  by_cases hc : (src (kidP).tuple).2 ≠ none
  · obtain ⟨hp,hg,ha⟩ := port_inherited hk (carries k) ht.packet_occurs (Wire.side b)
      (ht.join_port hu b he) hc (by cases b <;> intro h <;> cases h)
    unfold Packet.incoming Packet.outgoing
    rw [if_pos hc,if_pos hp]
    refine Budget.transfer _ _ _ _ (fun j => ((topP).schedule weight).side_nonneg _ j b)
      ha hg ?_
    intro j
    obtain ⟨h₁,h₂⟩ := port_interval _ _ (ht.join_port hu b he) hc
    have hc' := (ht.join_certified hu b he hc j.val).1
    unfold Packet.sideTotal Packet.total Packet.schedule Schedule.sideTotal Schedule.total
    rw [h₁,h₂,hc']
  · rw [Packet.incoming,if_neg hc]
    exact (topP).outgoing_nonneg weight b

/-- All starts and shortenings in the accepted tree. No common shifted
word is required, even for the two endpoints of one edge. -/
theorem packet_budget [DecidableEq (fullTuple)] {z : Flow.Tree (fullTuple)}
    (hz : (systemAt).Accepted z)
    (hw : ∀ t, 0 < z.count t → ∃ x, witness x t) :
    z.total (fun t => t.2.2.2.2.cost weight) ≤ z.total (fun t => t.2.2.2.2.budget weight) := by
  have hr : level P V z.top.1 = V.H + 1 := hz.1.1.1
  obtain ⟨x,hx⟩ := hw _ z.count_top_pos
  rw [hx.tuple] at hr
  have hi := z.top.2.2.2.2.incoming_top weight hr
  refine le_trans (hz.2.charge_bound _ (fun t => t.2.2.2.2.budget weight)
    (fun t => t.2.2.2.2.incoming weight)
    (fun t => t.2.2.2.2.outgoing weight) (fun t => t.2.2.2.2.outgoing_nonneg weight)
    ?_ ?_) (add_le_of_nonpos_right hi.le)
  · intro t h
    obtain ⟨_,ht⟩ := hw t h
    exact t.2.2.2.2.local_balance weight ht.side_sum
  · intro t u ht hu b he
    obtain ⟨_,h₁⟩ := hw t ht
    obtain ⟨_,h₂⟩ := hw u hu
    exact h₁.edge_budget h₂ b he

variable (P V μ hμ weighted hn weight α hk probe)

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype W]
    (s : Legal (TurnRead.base P V k) → ℝ)
    {ρ : NodeState P V k × (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z) → ℝ}

variable (F₀ : (Ports.system (TurnRead.base P V k)
      (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z)
      (Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)).Feasible ρ
    (signedTuples (T := PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)
      s (fun ω => ((packetAssignment (k := k) (m := m) (M := M)
        P V μ hμ weighted hn weight α hk probe).edges.feasible ω).law)))

theorem packet_witness (i : F₀.law.Ω) (hi : 0 < F₀.law.weight i)
    (t : fullTuple) (ht : 0 < (F₀.law.draw i).count t) :
    ∃ x, witness x t := by
  apply packet_nonzero (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe s t
  have pos : 0 < F₀.law.avg (fun x => x.count t) :=
    (mul_pos hi ht).trans_le (Finset.single_le_sum
      (f := fun j => F₀.law.weight j * (F₀.law.draw j).count t)
      (fun j _ => mul_nonneg (F₀.law.nonneg j)
        ((F₀.law.draw j).total_nonneg (fun _ => ite_nonneg zero_le_one le_rfl))) (Finset.mem_univ i))
  rw [F₀.realizes.tuple_mass] at pos
  exact pos.ne'

theorem packet_budget_avg :
    (F₀).law.avg (Flow.Tree.total (fun t : fullTuple => t.2.2.2.2.cost weight)) ≤
      (F₀).law.avg (Flow.Tree.total (fun t : fullTuple => t.2.2.2.2.budget weight)) := by
  apply Law.avg_mono
  intro i hi
  exact packet_budget (weight := weight) (hk := hk) (probe := probe) ((F₀).supports i hi)
    (packet_witness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe s F₀ i hi)

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
