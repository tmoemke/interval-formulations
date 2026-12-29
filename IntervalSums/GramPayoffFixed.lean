/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPayoffListPlanFixed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The selector law in the installed plan
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed Signed.Gram Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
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

open Flow.System
variable [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)

local notation "plant" => installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α

variable {D : Type}
local notation "cat" => Installation.catalogue (plant)
local notation "grammarAt" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z D)

open Flow Signed
local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α D
local notation "location" => PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)
local notation "savedProbe" => saveProbe (k := k) (m := m) (M := M) P V μ hμ weighted hn α probe
local notation "readAt" => readSelector (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "drawer" => packetDraw (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "sideAt" => sideLaw P V μ hμ weighted hn weight
local notation "routes" => listRouting P V μ hμ weighted hn weight α hk

def packetKeep (t : savedTuple) : (location) × (envAt) × (envAt) :=
  (t.2.2.2.2.location,t.2.2.1,t.2.2.2.1)

local notation "keepAt" => packetKeep (k := k) (m := m) (M := M) P V μ hμ weighted hn α (D := D)

abbrev packetSelector (c : location)
    (r : Reserved (distances P V m c.1) (level P V c.1)) (t : savedTuple) :=
  readAt c.1 (c.2.2.1,c.2.1) c.2.2.2 r t.2.2.2.2

abbrev selectorLaw (c : location)
    (r : Reserved (distances P V m c.1) (level P V c.1)) :=
  (drawer c).selectors (sideAt c.1 (c.2.2.1,c.2.1)) r

local notation "selectAt" => packetSelector (k := k) (m := m) (M := M) P V μ hμ weighted hn α (D := D)
local notation "selectorAt" => selectorLaw (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α
local notation "runs" => listRun (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk savedProbe

variable [Fintype (Legal (TurnRead.base P V k))]

theorem packet_local (c : location) (r : Reserved (distances P V m c.1) (level P V c.1))
    (tags : (envAt) × (envAt)) (v : Choice P V k) (vp : Picked P V k v)
    (b : PhysicalSeeds m M) (j : (cat).Key v b) :
    ((cat).annotated trees grammarAt runs v b j).choices.Fixed keepAt (c,tags)
      (selectAt c r) (selectorAt c r) := by
  let w : Key n m M := (j.1,b)
  let d := routes v w j.2 vp
  let τ := (cat).portNote trees grammarAt v b j
  unfold CatalogueData.annotated listRun runAt
  rw [dif_pos vp]
  by_cases e : (⟨v,b,j⟩ : location) = c
  · subst c
    let out := fun y => ((⟨v,b,j⟩ : location),
      (τ .left,d.emit (fun _ => none) y false),(τ .right,d.emit (fun _ => none) y true))
    refine d.sample_hit (fun _ => none) (sideAt v w)
      (valueLaw P V μ hμ weighted hn weight v w)
      (sideLaw_normal P V μ hμ weighted hn weight v w vp)
      (valueLaw_normal P V μ hμ weighted hn weight v w)
      (fun a i _ => (plant).other trees v w j.2 a i)
      (savedProbe v w j.2) τ keepAt (⟨v,b,j⟩,tags) r (selectAt ⟨v,b,j⟩ r) ?_ out ?_
    · exact fun y u a => saveProbe_selector (k := k) (m := m) (M := M) P V μ hμ weighted hn α
        v w j.2 probe r y u a
    · exact fun _ _ _ => rfl
  · refine d.sample_miss (fun _ => none) (sideAt v w)
      (valueLaw P V μ hμ weighted hn weight v w)
      (sideLaw_normal P V μ hμ weighted hn weight v w vp)
      (valueLaw_normal P V μ hμ weighted hn weight v w)
      (fun a i _ => (plant).other trees v w j.2 a i)
      (savedProbe v w j.2) τ keepAt (c,tags) ?_ (selectAt c r) (selectorAt c r)
    intro y u a h
    exact e (congrArg Prod.fst h)

variable [Fintype (Choice P V k)] [Fintype S] [Fintype D]

local notation "planAt" => (packetAssignment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe)
local notation "jointAt" => (fun ω => ((planAt).edges.feasible ω).law)

theorem packet_fixed (c : location) (r : Reserved (distances P V m c.1) (level P V c.1))
    (tags : (envAt) × (envAt)) :
    FixedLaw jointAt keepAt (c,tags) (selectAt c r) (selectorAt c r) :=
  listPlan_fixed (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk savedProbe
    keepAt (c,tags) (selectAt c r) (selectorAt c r)
    (packet_local (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe c r tags)

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
