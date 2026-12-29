/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformMarkMean
public import IntervalSums.UniformSitePairs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sampled internal mark errors at the chosen endpoint seed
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
local notation "D₁" => heights P V μ hμ mode
local notation "totalAt" => retainedTotal P V hε hε' μ hμ mode hn α raw (W := W)

theorem sampled_mark_bound (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|)
    (hm : 0 < m)
    (hb : (F₀).law.avg (fun T => ∑ G : Site n V.H m, G.codedBudget (physicalRanks T) D₀ α seed M)
      ≤ 516 / (2:ℝ)^m * Grid.total α) :
    (F₀).law.avg (fun T => markCharges P V μ hμ α seed (physicalRanks T) T.top.2.2.2.2.seed weight) ≤
      2064 / (2:ℝ)^m * Grid.total α := by
  have hc := retained_bound P V hε hε' μ hμ mode hn weight α hk raw probe
    x₀ score a g s ht hp
  refine le_trans ?_ (hc.trans ?_)
  · refine (F₀).law.avg_mono fun j hj => ?_
    have H := packet_derivation P V hε hε' μ hμ mode hn weight α hk raw probe
      x₀ score a g s ht hp j hj
    rw [H.physicalRanks_eq]
    exact (markCharges_le P V μ hμ α seed H.ranks _ weight hα).trans_eq
      (H.site_pairs hm (riskCost D₁ α))
  · refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ hb) (by norm_num : (0:ℝ) ≤ 4))
      (le_of_eq (by ring))
    refine le_of_eq (Law.avg_congr _ fun j hj => ?_)
    have H := packet_derivation P V hε hε' μ hμ mode hn weight α hk raw probe
      x₀ score a g s ht hp j hj
    rw [H.physicalRanks_eq]
    simp_rw [fun G => site_budget P V μ hμ α seed G H.ranks ((F₀).law.draw j).top.2.2.2.2.seed]
    exact (H.site_pairs hm (massCost D₁ α)).symm

end
end IntervalSums.TurnRead.Physical
