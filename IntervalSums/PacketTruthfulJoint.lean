/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedObjective
public import IntervalSums.PacketTrueScore
public import IntervalSums.PacketEstimateAt

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The score on a single accepted word, averaged over shifts
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Comparison.Pivot.Band Anchor.Subdivision.Witness
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "trees" => pick P V k hε hε'
local notation "G₀" => TurnRead.base P V k
local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)

local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W)

local notation "lifted" => saveProbe P V hε hε' μ hμ weighted hn α raw probe
local notation "runs" => listRun P V hε hε' μ hμ weighted hn weight α hk raw (lifted)
local notation "views" => listRun_view P V hε hε' μ hμ weighted hn weight α hk raw (lifted)
local notation "realAt" => listRun_realize P V hε hε' μ hμ weighted hn weight α hk raw (lifted)
local notation "route" => listRouting P V hε hε' μ hμ weighted hn weight α hk
local notation "witness" => PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe

attribute [local instance] Program.Plan.states Program.Plan.tuples Program.Plan.eqS Program.Plan.eqT

variable [Fintype A] [Fintype S] [Fintype W]
    (x₀ : Word n A)

local notation "planAt" => estimatePlan P V hε hε' μ hμ weighted hn weight α hk raw probe x₀
local notation "layoutAt" => CatalogueData.layout (cat) trees

theorem truthful_joint (x : AcceptedWord P) :
    ((planAt).jointLaw P layoutAt x).avg (Tree.total (planAt).score) =
      Direct.proxyMean m M P V μ hμ weighted weight α x := by
  let score : fullTuple → ℝ := packetScore (W := W) (raw := raw) (P := P) (V := V)
    (hε := hε) (hε' := hε') (μ := μ) (hμ := hμ) (weighted := weighted) (hn := hn) (α := α) weight
  rw [Program.Plan.jointLaw,Law.mix_avg]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (Signed.ShiftRows.weights V.H x i * ·)
    (true_score_avg P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score (x,i))

end
end IntervalSums.TurnRead.Physical
