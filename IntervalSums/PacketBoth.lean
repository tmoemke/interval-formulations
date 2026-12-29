/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CorollaryEstimate
public import IntervalSums.PacketSignedFirst
public import IntervalSums.PacketTruthfulJoint
public import IntervalSums.PacketAugmentedApprox

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Both supporting inequalities for the same packet plan

The first estimate uses signed tests of raw observations. The
second rounds a signed representation with the original sampler.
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

variable (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ)
    [Nonempty I] {ν : I → ℝ} {p : Mixed.Exponent}

local notation "planAt" => estimatePlan P V hε hε' μ hμ weighted hn weight α hk raw probe x₀
local notation "layoutAt" => CatalogueData.layout (cat) trees
local notation "Y₀" => Direct.projection m M P V μ hμ weighted
local notation "dataAt" => Direct.supplement m M P V μ hμ weighted
set_option quotPrecheck false
local notation "err" => ε / 2 * Mixed.dual (fun z => (P.addr z).index) ν p weight
set_option quotPrecheck true

theorem packet_both
    (ha : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|)
    (hμ' : ∀ i, 0 < ν i) (hs : ∑ i, ν i = 1) (hM : 0 < M)
    (hcase : AnchorCase (heights P V μ hμ weighted) ν p m M)
    (hm : 96192 ≤ (2:ℝ)^m * ε) :
    (planAt).AugmentedEstimate P layoutAt a g Y₀ dataAt weight (err) (err) := by
  refine ⟨?_,packet_estimate_second_distinct_at P V hε hε' μ hμ weighted hn weight α hk raw
    probe x₀ a g hμ' hs hM hcase hm ha⟩
  intro s ht _ hp
  simp_rw [truthful_joint P V hε hε' μ hμ weighted hn weight α hk raw probe x₀]
  exact Direct.signed_first m M P V μ hμ weighted s ht hp weight α ha hμ' hs hm

end
end IntervalSums.TurnRead.Physical
