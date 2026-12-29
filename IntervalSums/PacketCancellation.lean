/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RoleAverages
public import IntervalSums.PacketTerms

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Copying on the whole sampled tree

Only the two child states and the location are retained while applying the
copy identity. Each payment can depend on both outgoing subtrees.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
attribute [local instance] Frame.finite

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
local notation "keepAt" => packetKeep P V hε hε' μ hμ weighted hn α raw (D := D)

local notation "selectAt" => packetSelector P V hε hε' μ hμ weighted hn α raw (D := D)
local notation "selectorAt" => selectorLaw P V hε hε' μ hμ weighted hn weight α raw
variable [Fintype A] [Fintype S] [Fintype D] (x₀ : Word n A)
    (score : Ports.Tuple (Choice P V k) (CatalogueData.Note m M (Samples P V) × Sheet m Z)
      (Packet P V hε hε' μ hμ weighted hn α raw D) → ℝ)

local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw savedProbe x₀ score
local notation "layoutAt" => CatalogueData.layout (cat) trees
local notation "jointAt" => Program.Plan.jointLaw P layoutAt (planAt)

local notation "groupAt" => (location) × (envAt) × (envAt)
local notation "systemAt" => Ports.system grammarAt (envAt) (saved)
set_option quotPrecheck false
local notation "keyAt" => fun t : savedTuple => t.2.2.2.2.location
local notation "rolesAt" => fun c : location => Reserved (distances P V m c.1) (level P V c.1)
local notation "labelsAt" => fun b : groupAt => Reserved (distances P V m b.1.1) (level P V b.1.1)
set_option quotPrecheck true
local notation "schedAt" => localSchedule P V hε hε' μ hμ weighted hn weight

variable {ρ : NodeState P V k × (CatalogueData.Note m M (Samples P V) × Sheet m Z) → ℝ}
    (p : AcceptedWord P → ℝ)

local notation "table" => signedTuples (T := savedTuple) p jointAt


abbrev childPlaces (c : location) (r : rolesAt c) :=
  Place (q (distances P V m c.1) (level P V c.1) r.val) r.val.1.val r.val.2.2.val

local notation "placesAt" => childPlaces P V hε hε' μ hμ weighted hn α raw

/-- Child slot scores may inspect both entire subtrees and both output labels. -/
abbrev Payments :=
  ∀ c : location, (envAt) × (envAt) → ∀ r : rolesAt c,
    Branch (Flow.Tree savedTuple) → placesAt c r → ℝ

local notation "paymentsAt" => Payments P V hε hε' μ hμ weighted hn α raw (D := D)
local notation "gapAt" => copyGap P V hε hε' μ hμ weighted hn weight α raw (D := D)

def copyAt (pay : paymentsAt) (b : groupAt) (r : labelsAt b)
    (d : Branch (Flow.Tree savedTuple)) (t : savedTuple) : ℝ :=
  let v := b.1.1
  let W := (schedAt v (b.1.2.2.1,b.1.2.1)).total (src v) r.val
  if (src v).2 ≠ none ∧ 0 < level P V v ∧
    r.val.1.val < common (distances P V m v) (level P V v) r.val then
    gapAt b.1 r W (pay b.1 b.2 r d) t
  else 0

local notation "costAt" => copyAt P V hε hε' μ hμ weighted hn weight α raw (D := D)

def copying (pay : paymentsAt) (x : Flow.Tree savedTuple) :=
  ∑ r, costAt pay (keepAt x.top) r x.branches x.top

local notation "copiesAt" => copying P V hε hε' μ hμ weighted hn weight α raw (D := D)

set_option maxHeartbeats 600000 in
theorem packet_cancellation (h : (systemAt).Feasible ρ table) (pay : paymentsAt) :
    h.law.avg (Flow.Tree.accumulate (copiesAt pay)) = 0 := by
  let states := fun b : groupAt => Ports.attach b.2.1 b.2.2 ((grammarAt).kids b.1.1)
  have he (t : savedTuple) (ha : 0 < table t) :
      (systemAt).kids t = states (keepAt t) := by
    obtain ⟨_,hw⟩ := packet_nonzero P V hε hε' μ hμ weighted hn weight α hk raw probe
      x₀ score p t ha.ne'
    change Ports.attach t.2.2.1 t.2.2.2.1 ((grammarAt).kids t.1) = _
    rw [hw.tuple]
    rfl
  refine h.roles_cancel keepAt states he labelsAt (costAt pay) ?_
  rintro ⟨c,tags⟩ hb r d
  unfold copyAt
  dsimp only
  split_ifs with hc
  · exact packet_copy_zero P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score c
      r tags p h hb hc.2.2 _ _
  · simp [Law.avg]

end
end IntervalSums.TurnRead.Physical
