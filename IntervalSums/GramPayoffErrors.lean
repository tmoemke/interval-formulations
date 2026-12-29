/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RoleAverages
public import IntervalSums.GramPayoffLabelsBand
public import IntervalSums.GramPayoffBudgetDefs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Band estimates on a whole sampled tree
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

variable {D : Type}
local notation "grammarAt" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z D)

open Flow Signed
local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α D
local notation "location" => PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype D]

local notation "planAt" => (packetAssignment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe)
local notation "jointAt" => (fun ω => ((planAt).edges.feasible ω).law)

local notation "systemAt" => Ports.system grammarAt (envAt) (saved)
local notation "keyAt" => fun t : savedTuple => t.2.2.2.2.location
local notation "rolesAt" => fun c : location => Reserved (distances P V m c.1) (level P V c.1)

variable {ρ : NodeState P V k × (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z) → ℝ}
    (p : Legal (TurnRead.base P V k) → ℝ)

local notation "table" => signedTuples (T := savedTuple) p jointAt

attribute [local instance] Frame.finite

abbrev CurveAt (c : location) (r : rolesAt c) :=
  Target.Curve n (q (distances P V m c.1) (level P V c.1) r.val / 2^r.val.1.val)

local notation "curveAt" => CurveAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α

abbrev Curves :=
  ∀ c : location, ∀ r : rolesAt c, Flow.Tree savedTuple → curveAt c r

local notation "curvesAt" => Curves (k := k) (m := m) (M := M) P V μ hμ weighted hn α (D := D)
local notation "sourceAt" => packetStart (k := k) (m := m) (M := M) P V μ hμ weighted hn α (W := D)

variable (c : PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
    (r : Reserved (distances P V m c.1) (level P V c.1))

local notation "res" => q (distances P V m c.1) (level P V c.1) r.val
local notation "sched" => localSchedule P V μ hμ weighted hn weight c.1 (c.2.2.1,c.2.1)
local notation "depthAt" => r.val.1.val
local notation "bandAt" => r.val.2.2.val

local notation "recordLaw" => initialAddress (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α c r

local notation "arrayAt" => fun x : Flow.Tree savedTuple => sourceAt c r x.top


local notation "rangeAt" => res / 2^depthAt
local notation "curve" => Target.Curve n rangeAt
local notation "groupMass" => (sched).total (src c.1) r.val
local notation "dist" => continued (T := savedTuple) p jointAt keyAt c

local notation "pay" => bandScore (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α c r
local notation "initial" => Lengths.initialGap res depthAt bandAt groupMass recordLaw pay arrayAt
local notation "shorter" => Lengths.shortenGap res depthAt bandAt groupMass pay arrayAt
local notation "fee" => Lengths.charge res depthAt bandAt groupMass

local notation "more" => depthAt < common (distances P V m c.1) (level P V c.1) r.val

def bandGap (choose : Flow.Tree savedTuple → curve) (x : Flow.Tree savedTuple) :=
  if (src c.1).2 ≠ none then
    (if depthAt = 0 then initial choose x else 0) +
      (if 0 < level P V c.1 ∧ more then shorter choose x else 0)
  else 0

def bandCost :=
  if (src c.1).2 ≠ none then
    (if depthAt = 0 then fee else 0) + (if more then fee else 0)
  else 0

local notation "gapAt" => bandGap (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α (D := D)
local notation "costAt" => bandCost (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α

theorem packet_band (h : (systemAt).Feasible ρ table)
    (choose : Flow.Tree savedTuple → curve) :
    |(dist h).avg (gapAt c r choose)| ≤ costAt c r := by
  have hnz := band_weight_nonneg (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α c r
  have hc : 0 ≤ fee := by unfold Lengths.charge; positivity
  unfold bandGap bandCost
  by_cases hl : (src c.1).2 ≠ none
  · simp only [if_pos hl,Law.avg_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases hr : depthAt = 0
      · simp only [if_pos hr]
        rcases hnz.eq_or_lt with hz | hp
        · simp only [Lengths.initialGap,← hz,zero_mul,Law.avg,mul_zero,
            Finset.sum_const_zero,abs_zero]
          rwa [← hz] at hc
        · have hv : (sched).live (src c.1) r.val :=
            ((sched).live_iff _ _).mpr ⟨r.property,hl,hp⟩
          exact (Law.abs_avg_le _ _).trans
            (packet_initial_band (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe c r p h hv hr choose)
      · simp only [if_neg hr,Law.avg,mul_zero,Finset.sum_const_zero,abs_zero,le_refl]
    · by_cases hr : more
      · rw [if_pos hr]
        by_cases hs : 0 < level P V c.1
        · simp only [if_pos (And.intro hs hr)]
          exact (Law.abs_avg_le _ _).trans
            (packet_shorten_band (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe c r p h hr choose)
        · simpa [hs,Law.avg] using hc
      · simp [hr,Law.avg]
  · simp [hl,Law.avg]

def samplingError (C : curvesAt) (x : Flow.Tree savedTuple) :=
  let b := x.top.2.2.2.2.location
  ∑ j : rolesAt b, gapAt b j (C b j) x

local notation "errAt" => samplingError (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α (D := D)

theorem packet_errors (h : (systemAt).Feasible ρ table) (C : curvesAt) :
    |h.law.avg (Flow.Tree.accumulate (errAt C))| ≤
      h.law.avg (Flow.Tree.total (fun t : savedTuple => t.2.2.2.2.cost weight)) := by
  refine h.roles_bound keyAt rolesAt (fun b j => gapAt b j (C b j)) costAt ?_
  intro b _ j
  exact packet_band (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe p b j h (C b j)
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
