/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformSiteMean
public import IntervalSums.UniformSiteCharges

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Expected costs of coded endpoints in the packet sampler
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Direct Signed Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ) (seed : Site.CoverSeed n m)
    (hk : m + Full.cap m ≤ k)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ (EndpointMode.coded (Site.rule (heights P V μ hμ false) α seed)) hn α v w raw z W)

local notation "lifted" => saveProbe P V hε hε' μ hμ (EndpointMode.coded (Site.rule (heights P V μ hμ false) α seed)) hn α raw probe

attribute [local instance] Program.Plan.states Program.Plan.tuples Program.Plan.eqS Program.Plan.eqT

variable [Fintype A] [Fintype S] [Fintype W]
    (x₀ : Word n A) (score : PacketTuple P V hε hε' μ hμ (EndpointMode.coded (Site.rule (heights P V μ hμ false) α seed)) hn α raw W → ℝ)
    (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ) (s : AcceptedWord P → ℝ)
    (ht : ∑ ω, s ω = 1)
    (hp : Signed.Positive s (Program.records P
      ((installed P V hε hε' μ hμ (EndpointMode.coded (Site.rule (heights P V μ hμ false) α seed)) hn α raw).catalogue.layout
        (pick P V k hε hε')) a g))

local notation "planAt" => listPlan P V hε hε' μ hμ (EndpointMode.coded (Site.rule (heights P V μ hμ false) α seed)) hn weight α hk raw (lifted) x₀ score
local notation "F₀" => Signed.sampler P _ (Program.Plan.sample P _ a g (planAt))
  (Program.Plan.separated (planAt)) s ht hp

local notation "D₀" => heights P V μ hμ false
local notation "mode" => EndpointMode.coded (Site.rule D₀ α seed)
local notation "p₀" => spread (ShiftRows.weights (Ω := AcceptedWord P) V.H) s

set_option maxHeartbeats 600000 in
theorem packet_coded_budget
    (hb : eval p₀ (fun ω => ∑ G : Site n V.H m, G.codedBudget (shifted P V ω) D₀ α seed M) ≤
      516 / (2:ℝ)^m * Grid.total α) :
    (F₀).law.avg (fun T => ∑ G : Site n V.H m,
      G.codedBudget (physicalRanks T) D₀ α seed M) ≤
      516 / (2:ℝ)^m * Grid.total α := by
  have he := packet_site_fees P V hε hε' μ hμ mode hn weight α hk raw probe x₀ score
    a g s ht hp (budgetFee D₀ α)
  simp_rw [tally_budget P V μ hμ α seed M] at he
  exact he.trans_le hb

set_option maxHeartbeats 600000 in
theorem packet_coded_loss
    (hb : eval p₀ (fun ω => ∑ G : Site n V.H m, if G.Realized (shifted P V ω)
      then G.codedLoss D₀ α seed M else 0) ≤ 480 / (2:ℝ)^m * Grid.total α) :
    (F₀).law.avg (fun T => ∑ G : Site n V.H m, if G.Realized (physicalRanks T)
      then G.codedLoss D₀ α seed M else 0) ≤ 480 / (2:ℝ)^m * Grid.total α := by
  have he := packet_site_fees P V hε hε' μ hμ mode hn weight α hk raw probe x₀ score
    a g s ht hp (mismatchFee D₀ α)
  simp_rw [tally_loss P V μ hμ α seed M] at he
  exact he.trans_le hb

set_option maxHeartbeats 600000 in
theorem packet_selection_bound
    (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m)
    (ha : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|)
    (hb : eval p₀ (fun ω => ∑ G : Site n V.H m, if G.Realized (shifted P V ω)
      then G.codedLoss D₀ α seed M else 0) ≤ 480 / (2:ℝ)^m * Grid.total α) :
    (F₀).law.avg (fun T => ∑ z, |weight z| *
      selectionLoss P V μ hμ α seed M (physicalRanks T) z) ≤
      480 / (2:ℝ)^m * Grid.total α := by
  have he := packet_site_fees P V hε hε' μ hμ mode hn weight α hk raw probe x₀ score
    a g s ht hp (mismatchFee D₀ α)
  refine le_trans ?_ (he.trans_le ?_)
  · exact (F₀).law.avg_mono fun i _ =>
      selection_charged P V μ hμ α seed M _ weight hn hu hm ha
  simp_rw [tally_loss P V μ hμ α seed M]
  exact hb

end
end IntervalSums.TurnRead.Physical
