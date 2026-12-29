/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformTree
public import IntervalSums.PacketTrueScore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Truthful score for a fixed choice of the endpoint seed

The internal comparison seeds still have the uniform distribution
when the endpoint seed is held fixed.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (s : Direct.Site.CoverSeed n m) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))

local notation "saved" => Packet P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "trees" => pick P V k hε hε'
local notation "G₀" => TurnRead.base P V k
local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α raw)

local notation "fullTuple" => PacketTuple P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α raw W

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α v w raw z W)

local notation "lifted" => saveProbe P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α raw probe
local notation "runs" => listRun P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn weight α hk raw (lifted)
local notation "views" => listRun_view P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn weight α hk raw (lifted)
local notation "realAt" => listRun_realize P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn weight α hk raw (lifted)
local notation "route" => listRouting P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn weight α hk
local notation "witness" => PacketWitness P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn weight α hk raw probe

attribute [local instance] Program.Plan.states Program.Plan.tuples Program.Plan.eqS Program.Plan.eqT

variable [Fintype A] [Fintype S] [Fintype W]
    (x₀ : Word n A) (score : PacketTuple P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α raw W → ℝ)

local notation "planAt" => listPlan P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn weight α hk raw (lifted) x₀ score
local notation "edgeOf" => listEdge P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn weight α
local notation "edgeNormal" => listEdge_normal P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn weight α
local notation "shape" => format P V m k
local notation "location" => PacketKey P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α raw


private theorem count_transfer {U : Type} {a b : DecidableEq U} {T : Flow.Tree U} {t : U}
    (h : 0 < @Flow.Tree.count U a T t) : 0 < @Flow.Tree.count U b T t := by
  cases Subsingleton.elim a b
  exact h

theorem coded_score_avg (ω : Samples P V) :
    ((planAt).law ω).avg (Tree.total (packetScore weight)) =
      (Law.uniform (PhysicalSeeds m M)).avg (fun b =>
        ∑ z, weight z * Direct.codedValue P V μ hμ α s (shifted P V ω) b z) := by
  let L := (planAt).law ω
  let f := fun T : Flow.Tree fullTuple => T.total (fixedScore weight)
  have he : L.avg (Tree.total (packetScore weight)) =
      L.avg f + L.avg (Tree.total (exitScore weight)) := by
    rw [← Law.avg_add]
    exact Law.avg_congr _ fun _ _ => Tree.total_add _ _ _
  rw [he,true_exit_avg P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn weight α hk raw probe x₀ score,
    ← Law.avg_add,← truthful_seed P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn weight α hk raw probe x₀ score]
  refine Law.avg_congr _ fun i hi => ?_
  have H := truthful_verifier P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn weight α hk raw probe x₀ score ω i hi
  have hw := truthful_witness P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn weight α hk raw probe x₀ score ω i hi
  rw [H.true_total ω (fun t h => hw t (count_transfer h))]
  exact H.value_eq.trans (H.sampled_coded.trans (by rw [H.truthful_ranks ω (fun t h => hw t (count_transfer h))]))

end
end IntervalSums.TurnRead.Physical

