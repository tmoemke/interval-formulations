/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPartition
public import IntervalSums.JoinedVerification

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verifier data across a witnessed packet edge

The two witnesses need only agree on the incident state. In particular
the words and shifts need not agree. The packet locations then determine
the inherited requests and their restrictions in both route directions.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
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

local notation "placeAt" => fun v : Choice P V k => placement P V hε hε' v μ hμ weighted hn m
local notation "watchAt" => watch P V hε hε' μ hμ weighted hn α
local notation "location" => PacketKey P V hε hε' μ hμ weighted hn α raw

variable (a d : PacketKey P V hε hε' μ hμ weighted hn α raw)

set_option quotPrecheck false
local notation "pa" => placeAt a.1
local notation "pd" => placeAt d.1
local notation "wa" => (a.2.2.1,a.2.1)
local notation "wd" => (d.2.2.1,d.2.1)
local notation "Da" => watchAt a.1 wa
local notation "Dd" => watchAt d.1 wd
local notation "za" => (show (Da).Transcript from a.2.2.2)
local notation "zd" => (show (Dd).Transcript from d.2.2.2)
set_option quotPrecheck true

structure VerifierEdge : Prop where
  down : Cuts.DownPresence pd wd pa wa
  arm : Cuts.ArmPresence (childBit P V d.1) pd wd pa wa
  down_read : ∀ s (hen : Placement.enabled d.2.2.1 s), Cuts.inherited s →
    (Da).readAt Dd (Cuts.downParentSlot s) ⟨s,hen⟩ za = some (zd ⟨s,hen⟩)
  arm_read : ∀ s (hen : Placement.enabled d.2.2.1 s), Cuts.beforeMeeting s →
    (Dd).forecastAt s s.2.1 zd = (Da).forecastAt (Cuts.upSlot s) s.2.1 za ∧
    (Da).readAt Dd (Cuts.upSlot s) ⟨s,hen⟩ za = some (zd ⟨s,hen⟩)

namespace VerifierEdge
variable {a d} (h : VerifierEdge a d)
include h

omit [Fintype Z] in
theorem down_step {s : Fin 16 × Route m} (hs : Cuts.continues s)
    (hen : Placement.enabled a.2.2.1 s) :
    ∃ he : Placement.enabled d.2.2.1 (Cuts.downChildSlot s),
      Cuts.pathCells pd wd (Cuts.downChildSlot s) = Cuts.pathCells pa wa s ∧
      (Da).readAt Dd s ⟨Cuts.downChildSlot s,he⟩ za =
        some (zd ⟨Cuts.downChildSlot s,he⟩) := by
  have he := (h.down.child s hs).mpr hen
  obtain ⟨hi,hf,hp⟩ := Cuts.continues_child hs
  have hc := h.down.cells _ hi
  have hr := h.down_read _ he hi
  rw [if_pos hf,hp] at hc
  rw [hp] at hr
  exact ⟨he,hc,hr⟩

omit [Fintype Z] in
theorem arm_step {s : Fin 16 × Route m} (hs : Cuts.beforeMeeting s)
    (hen : Placement.enabled d.2.2.1 s) :
    Placement.enabled a.2.2.1 (Cuts.upSlot s) ∧
    Cuts.pathCells pd wd s = Cuts.pathCells pa wa (Cuts.upSlot s) ∧
    (Dd).forecastAt s s.2.1 zd = (Da).forecastAt (Cuts.upSlot s) s.2.1 za ∧
    (Da).readAt Dd (Cuts.upSlot s) ⟨s,hen⟩ za = some (zd ⟨s,hen⟩) := by
  obtain ⟨hp,hb⟩ := (h.arm.parent _ hs).mp hen
  exact ⟨hp,(h.arm.cells s hs).trans (if_pos hb),h.arm_read _ hen hs⟩

end VerifierEdge

namespace PacketWitness
variable
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {x y : Samples P V} {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
    (ht : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe x t)
    (hu : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe y u)
    (b : Bool) (he : t.port (Wire.side b) = u.port .source)

local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)
local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kidP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))

include ht hu he

theorem join_verifier (hl : (src (kidP).tuple).2 ≠ none) :
    VerifierEdge (topP).location (kidP).location := by
  let p := topP
  let c := kidP
  have h₁ : p.location = ⟨p.tuple,c.seed,(cat).pick x p.tuple c.seed⟩ := by
    unfold Packet.location
    rw [show p.key = (cat).pick x p.tuple p.seed from ht.key,
      show p.seed = c.seed from ht.join_seed hu b he]
  have h₂ : c.location = ⟨c.tuple,c.seed,(cat).pick y c.tuple c.seed⟩ := by
    unfold Packet.location
    rw [show c.key = (cat).pick y c.tuple c.seed from hu.key]
  rw [h₁,h₂]
  have hc := ht.join_child hu b he
  have hn' := ht.join_token hu b he
  refine ⟨down_joined_presence P V hε hε' μ hμ weighted hn α raw c.seed
      ht.occurs hu.occurs hc hl hn',
    arm_joined_presence P V hε hε' μ hμ weighted hn α raw c.seed
      ht.occurs hu.occurs hc hl hn' hk,?_,?_⟩
  · intro s hen hs
    exact (down_joined P V hε hε' μ hμ weighted hn α raw c.seed
      ht.occurs hu.occurs hc hl hn' s hen hs).2.2
  · intro s hen hs
    exact (arm_joined P V hε hε' μ hμ weighted hn α raw c.seed
      ht.occurs hu.occurs hc hl hn' s hen hk hs).2.2

theorem verifier_of_level (hl : 0 < level P V (topP).tuple) :
    VerifierEdge (topP).location (kidP).location :=
  ht.join_verifier hu b he (ht.child_labeled hu b he hl)

end PacketWitness
end
end IntervalSums.TurnRead.Physical
