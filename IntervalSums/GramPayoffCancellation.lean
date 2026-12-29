/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RoleAverages
public import IntervalSums.GramPayoffTerms

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Copying on the whole sampled tree
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed Signed.Gram Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false
attribute [local instance] Frame.finite

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)

open Flow.System
variable [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)

variable {D : Type}
local notation "grammarAt" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z D)

open Flow Signed
local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α D
local notation "location" => PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)
local notation "keepAt" => packetKeep (k := k) (m := m) (M := M) P V μ hμ weighted hn α (D := D)

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype D]

local notation "planAt" => (packetAssignment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe)
local notation "jointAt" => (fun ω => ((planAt).edges.feasible ω).law)

local notation "groupAt" => (location) × (envAt) × (envAt)
local notation "systemAt" => Ports.system grammarAt (envAt) (saved)
local notation "rolesAt" => fun c : location => Reserved (distances P V m c.1) (level P V c.1)
local notation "labelsAt" => fun b : groupAt => Reserved (distances P V m b.1.1) (level P V b.1.1)
local notation "schedAt" => localSchedule P V μ hμ weighted hn weight

variable {ρ : NodeState P V k × (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z) → ℝ}
    (p : Legal (TurnRead.base P V k) → ℝ)

local notation "table" => signedTuples (T := savedTuple) p jointAt

abbrev childPlaces (c : location) (r : rolesAt c) :=
  Place (q (distances P V m c.1) (level P V c.1) r.val) r.val.1.val r.val.2.2.val

local notation "placesAt" => childPlaces (k := k) (m := m) (M := M) P V μ hμ weighted hn α

/-- Child slot scores may inspect both entire subtrees and both output labels. -/
abbrev Payments :=
  ∀ c : location, (envAt) × (envAt) → ∀ r : rolesAt c,
    Branch (Flow.Tree savedTuple) → placesAt c r → ℝ

local notation "paymentsAt" => Payments (k := k) (m := m) (M := M) P V μ hμ weighted hn α (D := D)
local notation "gapAt" => copyGap (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α (D := D)

def copyAt (pay : paymentsAt) (b : groupAt) (r : labelsAt b)
    (d : Branch (Flow.Tree savedTuple)) (t : savedTuple) : ℝ :=
  let v := b.1.1
  let W := (schedAt v (b.1.2.2.1,b.1.2.1)).total (src v) r.val
  if (src v).2 ≠ none ∧ 0 < level P V v ∧
    r.val.1.val < common (distances P V m v) (level P V v) r.val then
    gapAt b.1 r W (pay b.1 b.2 r d) t
  else 0

local notation "costAt" => copyAt (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α (D := D)

def copying (pay : paymentsAt) (x : Flow.Tree savedTuple) :=
  ∑ r, costAt pay (keepAt x.top) r x.branches x.top

local notation "copiesAt" => copying (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α (D := D)

theorem packet_cancellation (h : (systemAt).Feasible ρ table) (pay : paymentsAt) :
    h.law.avg (Flow.Tree.accumulate (copiesAt pay)) = 0 := by
  let states := fun b : groupAt => Ports.attach b.2.1 b.2.2 ((grammarAt).kids b.1.1)
  have he (t : savedTuple) (ha : 0 < table t) :
      (systemAt).kids t = states (keepAt t) := by
    obtain ⟨_,hw⟩ := packet_nonzero (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe p t ha.ne'
    change Ports.attach t.2.2.1 t.2.2.2.1 ((grammarAt).kids t.1) = _
    rw [hw.tuple]
    rfl
  refine h.roles_cancel keepAt states he labelsAt (costAt pay) ?_
  rintro ⟨c,tags⟩ hb r d
  unfold copyAt
  dsimp only
  split_ifs with hc
  · exact packet_copy_zero (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe c
      r tags p h hb hc.2.2 _ _
  · simp [Law.avg]

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
