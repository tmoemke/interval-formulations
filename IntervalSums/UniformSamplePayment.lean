/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketScoreBound
public import IntervalSums.UniformSampleTree
public import IntervalSums.UniformSampleFee
public import IntervalSums.PacketChargeSplit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sampled coded score against the true physical raw value

Combine the costs of mask changes and mark comparisons with the
shift bound. All three are measured on the same sampled packet law.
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
    (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ) (seed : Direct.Site.CoverSeed n m)
    (hk : m + Full.cap m ≤ k)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))

local notation "saved" => Packet P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α seed)) hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "trees" => pick P V k hε hε'
local notation "G₀" => TurnRead.base P V k
local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α seed)) hn α raw)

local notation "fullTuple" => PacketTuple P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α seed)) hn α raw W

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α seed)) hn α v w raw z W)

local notation "lifted" => saveProbe P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α seed)) hn α raw probe
local notation "runs" => listRun P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α seed)) hn weight α hk raw (lifted)
local notation "views" => listRun_view P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α seed)) hn weight α hk raw (lifted)
local notation "realAt" => listRun_realize P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α seed)) hn weight α hk raw (lifted)
local notation "route" => listRouting P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α seed)) hn weight α hk
local notation "witness" => PacketWitness P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α seed)) hn weight α hk raw probe

attribute [local instance] Program.Plan.states Program.Plan.tuples Program.Plan.eqS Program.Plan.eqT

variable [Fintype A] [Fintype S] [Fintype W]
    (x₀ : Word n A) (score : PacketTuple P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α seed)) hn α raw W → ℝ)
    (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ) (s : AcceptedWord P → ℝ)
    (ht : ∑ ω, s ω = 1)
    (hp : Signed.Positive s (Program.records P
      ((installed P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α seed)) hn α raw).catalogue.layout
        (pick P V k hε hε')) a g))

local notation "planAt" => listPlan P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α seed)) hn weight α hk raw (lifted) x₀ score
local notation "edgeOf" => listEdge P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α seed)) hn weight α
local notation "edgeNormal" => listEdge_normal P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α seed)) hn weight α
local notation "shape" => format P V m k
local notation "F₀" => Signed.sampler P _ (Program.Plan.sample P _ a g (planAt))
  (Program.Plan.separated (planAt)) s ht hp



open Direct Finset


local notation "D₀" => heights P V μ hμ false
local notation "mode" => EndpointMode.coded (Site.rule D₀ α seed)

set_option maxHeartbeats 420000

theorem Direct.sampled_physical_abs
    (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|)
    (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m)
    (hl : (F₀).law.avg (fun T => ∑ G : Site n V.H m, if G.Realized (physicalRanks T)
      then G.codedLoss D₀ α seed M else 0) ≤ 480 / (2:ℝ)^m * Grid.total α)
    (hb : (F₀).law.avg (fun T => markCharges P V μ hμ α seed (physicalRanks T)
      T.top.2.2.2.2.seed weight) ≤ 2064 / (2:ℝ)^m * Grid.total α) :
    (F₀).law.avg (fun T => |sampledValue weight T - physicalValue weight T|) ≤
      2562 / (2:ℝ)^m * IntervalSums.mass weight := by
  have hf := physical_fee P V hε hε' μ hμ mode hn weight α hk raw probe x₀ score a g s ht hp
  have hh := add_le_add (add_le_add hf hl) hb
  rw [mass_total P weight α hα] at hh
  refine le_trans ?_ (hh.trans_eq (by unfold IntervalSums.mass; ring))
  rw [← Law.avg_add,← Law.avg_add]
  refine (F₀).law.avg_mono fun i hi => ?_
  have hw := packet_derivation P V hε hε' μ hμ mode hn weight α hk raw probe
    x₀ score a g s ht hp i hi
  exact hw.sampled_physical hα hu hm

theorem Direct.sampled_physical_bound
    (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|)
    (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m)
    (hl : (F₀).law.avg (fun T => ∑ G : Site n V.H m, if G.Realized (physicalRanks T)
      then G.codedLoss D₀ α seed M else 0) ≤ 480 / (2:ℝ)^m * Grid.total α)
    (hb : (F₀).law.avg (fun T => markCharges P V μ hμ α seed (physicalRanks T)
      T.top.2.2.2.2.seed weight) ≤ 2064 / (2:ℝ)^m * Grid.total α) :
    |(F₀).law.avg (sampledValue weight) - (F₀).law.avg (physicalValue weight)| ≤
      2562 / (2:ℝ)^m * IntervalSums.mass weight := by
  rw [← Law.avg_sub]
  exact ((F₀).law.abs_avg_le _).trans
    (sampled_physical_abs P V hε hε' μ hμ hn weight α seed hk raw probe
      x₀ score a g s ht hp hα hu hm hl hb)

theorem Direct.score_physical_bound
    (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|)
    (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m)
    (hl : (F₀).law.avg (fun T => ∑ G : Site n V.H m, if G.Realized (physicalRanks T)
      then G.codedLoss D₀ α seed M else 0) ≤ 480 / (2:ℝ)^m * Grid.total α)
    (hb : (F₀).law.avg (fun T => markCharges P V μ hμ α seed (physicalRanks T)
      T.top.2.2.2.2.seed weight) ≤ 2064 / (2:ℝ)^m * Grid.total α) :
    |(F₀).law.avg (Tree.total (packetScore weight)) - (F₀).law.avg (physicalValue weight)| ≤
      5154 / (2:ℝ)^m * IntervalSums.mass weight := by
  have he := sampled_physical_bound P V hε hε' μ hμ hn weight α seed hk raw probe
    x₀ score a g s ht hp hα hu hm hl hb
  have hc := packet_score_bound P V hε hε' μ hμ mode hn weight α hk raw probe
    x₀ score a g s ht hp
  exact (abs_sub_le ..).trans ((add_le_add hc he).trans_eq (by ring))

end
end IntervalSums.TurnRead.Physical
