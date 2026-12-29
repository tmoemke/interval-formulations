/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketLabels
public import IntervalSums.PacketShorten

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Band estimates in the installed experiment

The complete local key fixes the offset of the target labels, the
two source choices, and the total address weight. Only the monotone
continuation is selected after observing the grafted tree.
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
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z D)

open Flow Signed
local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw D
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)
local notation "savedProbe" => saveProbe P V hε hε' μ hμ weighted hn α raw probe
local notation "sourceAt" => packetStart P V hε hε' μ hμ weighted hn α raw (W := D)

variable [Fintype A] [Fintype S] [Fintype D] (x₀ : Word n A)
    (score : Ports.Tuple (Choice P V k) (CatalogueData.Note m M (Samples P V) × Sheet m Z)
      (Packet P V hε hε' μ hμ weighted hn α raw D) → ℝ)

local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw savedProbe x₀ score
local notation "layoutAt" => CatalogueData.layout (cat) trees
local notation "jointAt" => Program.Plan.jointLaw P layoutAt (planAt)

variable (c : PacketKey P V hε hε' μ hμ weighted hn α raw)
    (r : Reserved (distances P V m c.1) (level P V c.1))

set_option quotPrecheck false
local notation "keyAt" => fun t : savedTuple => t.2.2.2.2.location
local notation "res" => q (distances P V m c.1) (level P V c.1) r.val
local notation "sched" => localSchedule P V hε hε' μ hμ weighted hn weight c.1 (c.2.2.1,c.2.1)
local notation "depthAt" => r.val.1.val
local notation "bandAt" => r.val.2.2.val
local notation "recordAt" => Draw.PairMarked (Option Z) res bandAt

local notation "recordLaw" => initialAddress P V hε hε' μ hμ weighted hn weight α raw c r

local notation "arrayAt" => fun x : Flow.Tree savedTuple => sourceAt c r x.top

set_option quotPrecheck true

variable {U : Type} [Fintype U] [DecidableEq U]
    {H : Flow.System U (Ports.Tuple (Choice P V k)
      (CatalogueData.Note m M (Samples P V) × Sheet m Z)
      (Packet P V hε hε' μ hμ weighted hn α raw D))} {ρ : U → ℝ}
    (p : AcceptedWord P → ℝ)

local notation "table" => signedTuples p jointAt


set_option quotPrecheck false
local notation "rangeAt" => res / 2^depthAt
local notation "curve" => Target.Curve n rangeAt
local notation "turns" => (src c.1).2.getD (Turns.memory k 0)
local notation "groupMass" => (sched).total (src c.1) r.val
local notation "dist" => continued (T := savedTuple) p jointAt keyAt c
set_option quotPrecheck true

def bandScore : curve → recordAt → ℝ :=
  Target.eval P (Scale.levels P V) weight r.val.2.1 (Target.offset res depthAt turns)

local notation "pay" => bandScore P V hε hε' μ hμ weighted hn weight α raw c r
local notation "initial" => Lengths.initialGap res depthAt bandAt groupMass recordLaw pay arrayAt
local notation "shorter" => Lengths.shortenGap res depthAt bandAt groupMass pay arrayAt
local notation "fee" => Lengths.charge res depthAt bandAt groupMass

omit [Fintype A] [Fintype S] [Fintype Z] in
theorem bandScore_bound (g : curve) (x : recordAt) :
    |pay g x| ≤ 2 * (2:ℝ)^bandAt / res := Target.eval_bound _ _ _ _ _ g x

omit [Fintype A] [Fintype S] [Fintype Z] in
theorem bandScore_eq (g g' : curve) (x : recordAt)
    (he : Target.readLabel P g x = Target.readLabel P g' x) : pay g x = pay g' x :=
  Target.eval_eq P (Scale.levels P V) weight _ _ g g' x he

omit [Fintype A] [Fintype S] [Fintype Z] in
theorem curve_exists : Nonempty curve :=
  ⟨Target.constant n (Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2)
    r.property.1) (Nat.two_pow_pos _))⟩

omit [Fintype A] [Fintype S] in
theorem band_weight_nonneg : 0 ≤ groupMass :=
  ((sched).group (src c.1) r.val).total_nonneg _ _

local notation "ampBound" => bandScore_bound P V hε hε' μ hμ weighted hn weight α raw c r
local notation "payEq" => bandScore_eq P V hε hε' μ hμ weighted hn weight α raw c r
local notation "positive" => band_weight_nonneg P V hε hε' μ hμ weighted hn weight α raw c r
local notation "existsAt" => curve_exists P V hε hε' μ hμ weighted hn α raw c r

theorem packet_initial_band (h : H.Feasible ρ table)
    (live : (sched).live (src c.1) r.val) (hr : depthAt = 0)
    (choose : Flow.Tree savedTuple → curve) :
    (dist h).avg (fun x => |initial choose x|) ≤ fee := by
  letI : Nonempty curve := existsAt
  exact packet_initial_charge P V hε hε' μ hμ weighted hn weight α hk raw
    probe x₀ score c r p h live hr pay ampBound (Target.pos P) (Target.readLabel P)
    (Target.readLabel_mono P) payEq positive choose

theorem packet_shorten_band (h : H.Feasible ρ table)
    (hr : depthAt < common (distances P V m c.1) (level P V c.1) r.val)
    (choose : Flow.Tree savedTuple → curve) :
    (dist h).avg (fun x => |shorter choose x|) ≤ fee := by
  letI : Nonempty curve := existsAt
  exact packet_shorten_charge P V hε hε' μ hμ weighted hn weight α hk raw
    probe x₀ score c r p h hr pay ampBound (Target.pos P) (Target.readLabel P)
    (Target.readLabel_mono P) payEq positive choose

end
end IntervalSums.TurnRead.Physical
