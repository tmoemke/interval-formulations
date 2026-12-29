/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RoleAverages
public import IntervalSums.PacketLabelsBand
public import IntervalSums.PacketBudgetDefs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Band estimates on a whole sampled tree

At a fixed location each argument pattern and depth uses its own
monotone continuation. Add these errors before taking the absolute
value and charge the packet once for each applicable estimate.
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

variable (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))
local notation "plant" => installed P V hε hε' μ hμ weighted hn α raw

variable {D : Type}
local notation "cat" => Installation.catalogue (plant)
local notation "grammarAt" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z D)

open Flow Signed
local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw D
local notation "location" => PacketKey P V hε hε' μ hμ weighted hn α raw
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)
local notation "savedProbe" => saveProbe P V hε hε' μ hμ weighted hn α raw probe

variable [Fintype A] [Fintype S] [Fintype D] (x₀ : Word n A)
    (score : Ports.Tuple (Choice P V k) (CatalogueData.Note m M (Samples P V) × Sheet m Z)
      (Packet P V hε hε' μ hμ weighted hn α raw D) → ℝ)

local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw savedProbe x₀ score
local notation "layoutAt" => CatalogueData.layout (cat) trees
local notation "jointAt" => Program.Plan.jointLaw P layoutAt (planAt)

local notation "systemAt" => Ports.system grammarAt (envAt) (saved)
set_option quotPrecheck false
local notation "keyAt" => fun t : savedTuple => t.2.2.2.2.location
local notation "rolesAt" => fun c : location => Reserved (distances P V m c.1) (level P V c.1)
set_option quotPrecheck true
local notation "schedAt" => localSchedule P V hε hε' μ hμ weighted hn weight

variable {ρ : NodeState P V k × (CatalogueData.Note m M (Samples P V) × Sheet m Z) → ℝ}
    (p : AcceptedWord P → ℝ)

local notation "table" => signedTuples (T := savedTuple) p jointAt

attribute [local instance] Frame.finite

abbrev CurveAt (c : location) (r : rolesAt c) :=
  Target.Curve n (q (distances P V m c.1) (level P V c.1) r.val / 2^r.val.1.val)

local notation "curveAt" => CurveAt P V hε hε' μ hμ weighted hn α raw

abbrev Curves :=
  ∀ c : location, ∀ r : rolesAt c, Flow.Tree savedTuple → curveAt c r

local notation "curvesAt" => Curves P V hε hε' μ hμ weighted hn α raw (D := D)
local notation "sourceAt" => packetStart P V hε hε' μ hμ weighted hn α raw (W := D)

variable (c : PacketKey P V hε hε' μ hμ weighted hn α raw)
    (r : Reserved (distances P V m c.1) (level P V c.1))

set_option quotPrecheck false
local notation "res" => q (distances P V m c.1) (level P V c.1) r.val
local notation "sched" => localSchedule P V hε hε' μ hμ weighted hn weight c.1 (c.2.2.1,c.2.1)
local notation "depthAt" => r.val.1.val
local notation "bandAt" => r.val.2.2.val

local notation "recordLaw" => initialAddress P V hε hε' μ hμ weighted hn weight α raw c r

local notation "arrayAt" => fun x : Flow.Tree savedTuple => sourceAt c r x.top

set_option quotPrecheck true

set_option quotPrecheck false
local notation "rangeAt" => res / 2^depthAt
local notation "curve" => Target.Curve n rangeAt
local notation "groupMass" => (sched).total (src c.1) r.val
local notation "dist" => continued (T := savedTuple) p jointAt keyAt c
set_option quotPrecheck true

local notation "pay" => bandScore P V hε hε' μ hμ weighted hn weight α raw c r
local notation "initial" => Lengths.initialGap res depthAt bandAt groupMass recordLaw pay arrayAt
local notation "shorter" => Lengths.shortenGap res depthAt bandAt groupMass pay arrayAt
local notation "fee" => Lengths.charge res depthAt bandAt groupMass

set_option quotPrecheck false
local notation "more" => depthAt < common (distances P V m c.1) (level P V c.1) r.val
set_option quotPrecheck true

def bandGap (choose : Flow.Tree savedTuple → curve) (x : Flow.Tree savedTuple) :=
  if (src c.1).2 ≠ none then
    (if depthAt = 0 then initial choose x else 0) +
      (if 0 < level P V c.1 ∧ more then shorter choose x else 0)
  else 0

def bandCost :=
  if (src c.1).2 ≠ none then
    (if depthAt = 0 then fee else 0) + (if more then fee else 0)
  else 0

local notation "gapAt" => bandGap P V hε hε' μ hμ weighted hn weight α raw (D := D)
local notation "costAt" => bandCost P V hε hε' μ hμ weighted hn weight α raw

theorem packet_band (h : (systemAt).Feasible ρ table)
    (choose : Flow.Tree savedTuple → curve) :
    |(dist h).avg (gapAt c r choose)| ≤ costAt c r := by
  have hnz := band_weight_nonneg P V hε hε' μ hμ weighted hn weight α raw c r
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
            (packet_initial_band P V hε hε' μ hμ weighted hn weight α hk raw probe
              x₀ score c r p h hv hr choose)
      · simp only [if_neg hr,Law.avg,mul_zero,Finset.sum_const_zero,abs_zero,le_refl]
    · by_cases hr : more
      · rw [if_pos hr]
        by_cases hs : 0 < level P V c.1
        · simp only [if_pos (And.intro hs hr)]
          exact (Law.abs_avg_le _ _).trans
            (packet_shorten_band P V hε hε' μ hμ weighted hn weight α hk raw probe
              x₀ score c r p h hr choose)
        · simpa [hs,Law.avg] using hc
      · simp [hr,Law.avg]
  · simp [hl,Law.avg]

def samplingError (C : curvesAt) (x : Flow.Tree savedTuple) :=
  let b := x.top.2.2.2.2.location
  ∑ j : rolesAt b, gapAt b j (C b j) x

local notation "errAt" => samplingError P V hε hε' μ hμ weighted hn weight α raw (D := D)

set_option maxHeartbeats 600000 in
theorem packet_errors (h : (systemAt).Feasible ρ table) (C : curvesAt) :
    |h.law.avg (Flow.Tree.accumulate (errAt C))| ≤
      h.law.avg (Flow.Tree.total (fun t : savedTuple => t.2.2.2.2.cost weight)) := by
  refine h.roles_bound keyAt rolesAt (fun b j => gapAt b j (C b j)) costAt ?_
  intro b _ j
  exact packet_band P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score p b j h (C b j)
end
end IntervalSums.TurnRead.Physical
