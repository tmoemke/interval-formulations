/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ListPlanFixed
public import IntervalSums.SavedDraw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The selector law in the installed plan

Retain the complete location of a packet and both outgoing tags.
Only the incoming list and the private part of the packet are hidden.
The factorization holds at zero mass as well.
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

open Flow.System
variable [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)
local notation "trees" => pick P V k hε hε'
local notation "edgeOf" => listEdge P V hε hε' μ hμ weighted hn weight α

variable (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))
local notation "plant" => installed P V hε hε' μ hμ weighted hn α raw

variable {D : Type}
local notation "cat" => Installation.catalogue (plant)
local notation "edgeNormal" => listEdge_normal P V hε hε' μ hμ weighted hn weight α
local notation "shape" => format P V m k
local notation "grammarAt" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z D)


open Flow Signed
local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw D
local notation "location" => PacketKey P V hε hε' μ hμ weighted hn α raw
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)
local notation "savedProbe" => saveProbe P V hε hε' μ hμ weighted hn α raw probe
local notation "readAt" => readSelector P V hε hε' μ hμ weighted hn α raw
local notation "drawer" => packetDraw P V hε hε' μ hμ weighted hn α raw
local notation "sideAt" => sideLaw P V hε hε' μ hμ weighted hn weight
local notation "routes" => listRouting P V hε hε' μ hμ weighted hn weight α hk

def packetKeep (t : savedTuple) : (location) × (envAt) × (envAt) :=
  (t.2.2.2.2.location,t.2.2.1,t.2.2.2.1)

local notation "keepAt" => packetKeep P V hε hε' μ hμ weighted hn α raw (D := D)

abbrev packetSelector (c : location)
    (r : Reserved (distances P V m c.1) (level P V c.1)) (t : savedTuple) :=
  readAt c.1 (c.2.2.1,c.2.1) c.2.2.2 r t.2.2.2.2

abbrev selectorLaw (c : location)
    (r : Reserved (distances P V m c.1) (level P V c.1)) :=
  (drawer c).selectors (sideAt c.1 (c.2.2.1,c.2.1)) r

local notation "selectAt" => packetSelector P V hε hε' μ hμ weighted hn α raw (D := D)
local notation "selectorAt" => selectorLaw P V hε hε' μ hμ weighted hn weight α raw
local notation "runs" => listRun P V hε hε' μ hμ weighted hn weight α hk raw savedProbe

set_option maxHeartbeats 600000 in
theorem packet_local (c : location) (r : Reserved (distances P V m c.1) (level P V c.1))
    (tags : (envAt) × (envAt)) (v : Choice P V k) (vp : Picked P V k hε hε' v)
    (b : PhysicalSeeds m M) (j : (cat).Key v b) :
    ((cat).annotated trees grammarAt runs v b j).choices.Fixed keepAt (c,tags)
      (selectAt c r) (selectorAt c r) := by
  let w : Key n m M := (j.1,b)
  let d := routes v w raw j.2 vp
  let τ := (cat).portNote trees grammarAt v b j
  unfold CatalogueData.annotated listRun runAt
  rw [dif_pos vp]
  by_cases e : (⟨v,b,j⟩ : location) = c
  · subst c
    let out := fun y => ((⟨v,b,j⟩ : location),
      (τ .left,d.emit (fun _ => none) y false),(τ .right,d.emit (fun _ => none) y true))
    refine d.sample_hit (fun _ => none) (sideAt v w)
      (valueLaw P V hε hε' μ hμ weighted hn weight v w)
      (sideLaw_normal P V hε hε' μ hμ weighted hn weight v w vp)
      (valueLaw_normal P V hε hε' μ hμ weighted hn weight v w)
      (fun a i _ => (plant).other trees v w j.2 a i)
      (savedProbe v w j.2) τ keepAt (⟨v,b,j⟩,tags) r (selectAt ⟨v,b,j⟩ r) ?_ out ?_
    · exact fun y u a => saveProbe_selector P V hε hε' μ hμ weighted hn α raw
        v w j.2 probe r y u a
    · exact fun _ _ _ => rfl
  · refine d.sample_miss (fun _ => none) (sideAt v w)
      (valueLaw P V hε hε' μ hμ weighted hn weight v w)
      (sideLaw_normal P V hε hε' μ hμ weighted hn weight v w vp)
      (valueLaw_normal P V hε hε' μ hμ weighted hn weight v w)
      (fun a i _ => (plant).other trees v w j.2 a i)
      (savedProbe v w j.2) τ keepAt (c,tags) ?_ (selectAt c r) (selectorAt c r)
    intro y u a h
    exact e (congrArg Prod.fst h)

variable [Fintype A] [Fintype S] [Fintype D] (x₀ : Word n A)
    (score : Ports.Tuple (Choice P V k) (CatalogueData.Note m M (Samples P V) × Sheet m Z)
      (Packet P V hε hε' μ hμ weighted hn α raw D) → ℝ)

local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw savedProbe x₀ score
local notation "layoutAt" => CatalogueData.layout (cat) trees
local notation "jointAt" => Program.Plan.jointLaw P layoutAt (planAt)

theorem packet_fixed (c : location) (r : Reserved (distances P V m c.1) (level P V c.1))
    (tags : (envAt) × (envAt)) :
    FixedLaw jointAt keepAt (c,tags) (selectAt c r) (selectorAt c r) :=
  listPlan_fixed P V hε hε' μ hμ weighted hn weight α hk raw savedProbe x₀ score
    keepAt (c,tags) (selectAt c r) (selectorAt c r)
    (packet_local P V hε hε' μ hμ weighted hn weight α hk raw probe c r tags)

end
end IntervalSums.TurnRead.Physical
