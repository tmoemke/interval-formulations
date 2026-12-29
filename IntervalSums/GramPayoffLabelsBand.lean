/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketLabels
public import IntervalSums.GramPayoffShorten

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Band estimates in the installed experiment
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
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z D)

open Flow Signed
local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α D
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)
local notation "sourceAt" => packetStart (k := k) (m := m) (M := M) P V μ hμ weighted hn α (W := D)

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype D]

local notation "planAt" => (packetAssignment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe)
local notation "jointAt" => (fun ω => ((planAt).edges.feasible ω).law)

variable (c : PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
    (r : Reserved (distances P V m c.1) (level P V c.1))

local notation "keyAt" => fun t : savedTuple => t.2.2.2.2.location
local notation "res" => q (distances P V m c.1) (level P V c.1) r.val
local notation "sched" => localSchedule P V μ hμ weighted hn weight c.1 (c.2.2.1,c.2.1)
local notation "depthAt" => r.val.1.val
local notation "bandAt" => r.val.2.2.val
local notation "recordAt" => Draw.PairMarked (Option Z) res bandAt

local notation "recordLaw" => initialAddress (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α c r

local notation "arrayAt" => fun x : Flow.Tree savedTuple => sourceAt c r x.top


variable {U : Type} [Fintype U] [DecidableEq U]
    {H : Flow.System U (Ports.Tuple (Choice P V k)
      (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z)
      (Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α D))} {ρ : U → ℝ}
    (p : Legal (TurnRead.base P V k) → ℝ)

local notation "table" => signedTuples (T := savedTuple) p jointAt

local notation "rangeAt" => res / 2^depthAt
local notation "curve" => Target.Curve n rangeAt
local notation "turns" => (src c.1).2.getD (Turns.memory k 0)
local notation "groupMass" => (sched).total (src c.1) r.val
local notation "dist" => continued (T := savedTuple) p jointAt keyAt c

def bandScore : curve → recordAt → ℝ :=
  Target.eval P (Scale.levels P V) weight r.val.2.1 (Target.offset res depthAt turns)

local notation "pay" => bandScore (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α c r
local notation "initial" => Lengths.initialGap res depthAt bandAt groupMass recordLaw pay arrayAt
local notation "shorter" => Lengths.shortenGap res depthAt bandAt groupMass pay arrayAt
local notation "fee" => Lengths.charge res depthAt bandAt groupMass

omit [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype Z] in
theorem bandScore_bound (g : curve) (x : recordAt) :
    |pay g x| ≤ 2 * (2:ℝ)^bandAt / res := Target.eval_bound _ _ _ _ _ g x

omit [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype Z] in
theorem bandScore_eq (g g' : curve) (x : recordAt)
    (he : Target.readLabel P g x = Target.readLabel P g' x) : pay g x = pay g' x :=
  Target.eval_eq P (Scale.levels P V) weight _ _ g g' x he

omit [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype Z] in
theorem curve_exists : Nonempty curve :=
  ⟨Target.constant n (Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2)
    r.property.1) (Nat.two_pow_pos _))⟩

omit [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] in
theorem band_weight_nonneg : 0 ≤ groupMass :=
  ((sched).group (src c.1) r.val).total_nonneg _ _

local notation "ampBound" => bandScore_bound (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α c r
local notation "payEq" => bandScore_eq (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α c r
local notation "positive" => band_weight_nonneg (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α c r
local notation "existsAt" => curve_exists (k := k) (m := m) (M := M) P V μ hμ weighted hn α c r

theorem packet_initial_band (h : H.Feasible ρ table)
    (live : (sched).live (src c.1) r.val) (hr : depthAt = 0)
    (choose : Flow.Tree savedTuple → curve) :
    (dist h).avg (fun x => |initial choose x|) ≤ fee := by
  letI : Nonempty curve := existsAt
  exact packet_initial_charge (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk
    probe c r p h live hr pay ampBound (Target.pos P) (Target.readLabel P)
    (Target.readLabel_mono P) payEq positive choose

theorem packet_shorten_band (h : H.Feasible ρ table)
    (hr : depthAt < common (distances P V m c.1) (level P V c.1) r.val)
    (choose : Flow.Tree savedTuple → curve) :
    (dist h).avg (fun x => |shorter choose x|) ≤ fee := by
  letI : Nonempty curve := existsAt
  exact packet_shorten_charge (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk
    probe c r p h hr pay ampBound (Target.pos P) (Target.readLabel P)
    (Target.readLabel_mono P) payEq positive choose

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
