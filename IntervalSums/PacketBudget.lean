/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketBudgetRoles

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sampling budget in a witnessed tree

Only active depth-zero roles introduce new costs. For each pattern its
initializations and all subsequent shortenings across all bands fit in
a single allowance. Along an edge this is transferred by the certified
address weights, with no requirement that the local words coincide.
-/
namespace IntervalSums.Flow.System.Valid
open Upper.NamedKey.GridFit

theorem charge_bound {S T : Type} [DecidableEq T] {G : System S T} {s : S} {y : Tree T}
    (hy : G.Valid s y) (fee budget incoming : T → ℝ) (outgoing : T → Bool → ℝ)
    (pos : ∀ t b, 0 ≤ outgoing t b)
    (step : ∀ t, 0 < y.count t →
      fee t + (outgoing t false + outgoing t true) ≤ budget t + incoming t)
    (edge : ∀ t u, 0 < y.count t → 0 < y.count u → ∀ b,
      G.port t (Wire.side b) = G.port u .source → incoming u ≤ outgoing t b) :
    y.total fee ≤ y.total budget + incoming y.top := by
  induction hy with
  | leaf a h =>
    have H := step a (Tree.count_top_pos (.leaf a))
    exact (le_add_of_nonneg_right (add_nonneg (pos a false) (pos a true))).trans H
  | unary a e h ih =>
    rename_i _ x
    have inc : ∀ u, 0 < x.count u → 0 < (Tree.unary a x).count u :=
      fun _ hu => Tree.count_unary_pos.mpr (.inr hu)
    have ht : 0 < (Tree.unary a x).count a := Tree.count_top_pos _
    have E := edge a x.top ht (inc _ x.count_top_pos) false (by simp [Wire.side,port,e,h.top])
    have H := ih (fun u hu => step _ (inc u hu))
      (fun t u ht hu => edge _ _ (inc t ht) (inc u hu))
    rw [Tree.total,Tree.total,Tree.top]
    linarith only [step a ht,E,H,pos a true]
  | split a e h h' ih ih' =>
    rename_i _ _ x z
    have left : ∀ u, 0 < x.count u → 0 < (Tree.split a x z).count u :=
      fun _ hu => Tree.count_split_pos.mpr (.inr (.inl hu))
    have right : ∀ u, 0 < z.count u → 0 < (Tree.split a x z).count u :=
      fun _ hu => Tree.count_split_pos.mpr (.inr (.inr hu))
    have ht : 0 < (Tree.split a x z).count a := Tree.count_top_pos _
    have E := edge a x.top ht (left _ x.count_top_pos) false (by simp [Wire.side,port,e,h.top])
    have E' := edge a z.top ht (right _ z.count_top_pos) true (by simp [Wire.side,port,e,h'.top])
    have H := ih (fun u hu => step _ (left u hu))
      (fun t u ht hu => edge _ _ (left t ht) (left u hu))
    have H' := ih' (fun u hu => step _ (right u hu))
      (fun t u ht hu => edge _ _ (right t ht) (right u hu))
    rw [Tree.total,Tree.total,Tree.top]
    linarith only [step a ht,E,E',H,H']

end IntervalSums.Flow.System.Valid

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W
local notation "G₀" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "systemAt" => Ports.system G₀ (envAt) (saved)

namespace Packet
variable (a : Packet P V hε hε' μ hμ weighted hn α raw W) (w : Z → ℝ)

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

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {x y : Samples P V} {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}

local notation "witness" => PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe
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

attribute [local instance] Program.Plan.states Program.Plan.tuples Program.Plan.eqS Program.Plan.eqT

variable (P V hε hε' μ hμ weighted hn weight α hk raw probe)
    [Fintype A] [Fintype S] [Fintype W]
    (x₀ : Word n A) (score : PacketTuple P V hε hε' μ hμ weighted hn α raw W → ℝ)
    (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ) (s : AcceptedWord P → ℝ)
    (ht : ∑ ω, s ω = 1)
    (hp : Signed.Positive s (Program.records P
      ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.layout
        (pick P V k hε hε')) a g))

local notation "lifted" => saveProbe P V hε hε' μ hμ weighted hn α raw probe
local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw (lifted) x₀ score
local notation "F₀" => Signed.sampler P _ (Program.Plan.sample P _ a g (planAt))
  (Program.Plan.separated (planAt)) s ht hp

theorem packet_budget_avg :
    (F₀).law.avg (Flow.Tree.total (fun t : fullTuple => t.2.2.2.2.cost weight)) ≤
      (F₀).law.avg (Flow.Tree.total (fun t : fullTuple => t.2.2.2.2.budget weight)) := by
  apply Law.avg_mono
  intro i hi
  letI : DecidableEq (fullTuple) := (planAt).eqT
  exact packet_budget (weight := weight) (hk := hk) (probe := probe) ((F₀).supports i hi)
    (packet_witness P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score a g s ht hp i hi)

end
end IntervalSums.TurnRead.Physical
