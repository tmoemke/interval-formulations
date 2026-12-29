/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformPlan
public import IntervalSums.UniformMarkBound
public import IntervalSums.UniformSamplePayment
public import IntervalSums.UniformRankSample
public import IntervalSums.UniformSiteBound
public import IntervalSums.PacketEstimateAt

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The decoded word estimate with a common endpoint seed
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
    (x₀ : Word n A)

local notation "planAt" => codedPlan P V hε hε' μ hμ hn weight α seed hk raw probe x₀
local notation "layoutAt" => CatalogueData.layout (cat) trees


open Direct Signed

local notation "D₀" => heights P V μ hμ false
local notation "mode" => EndpointMode.coded (Site.rule D₀ α seed)
local notation "ranksAt" => shifted P V
local notation "w₀" => ShiftRows.weights (Ω := AcceptedWord P) V.H

variable (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ)
    (s : AcceptedWord P → ℝ)
    [Nonempty I] {p : Mixed.Exponent}

local notation "p₀" => spread w₀ s

set_option maxHeartbeats 850000 in
theorem coded_second (ht : ∑ ω, s ω = 1) (hp : Positive s (Program.records P layoutAt a g))
    (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|)
    (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) (he : 96192 ≤ (2:ℝ)^m * ε)
    (hl : eval p₀ (fun ω => ∑ G : Site n V.H m, if G.Realized (ranksAt ω)
      then G.codedLoss D₀ α seed M else 0) ≤ 480 / (2:ℝ)^m * Grid.total α)
    (hb : eval p₀ (fun ω => ∑ G : Site n V.H m, G.codedBudget (ranksAt ω) D₀ α seed M) ≤
      516 / (2:ℝ)^m * Grid.total α) :
    let K := (Signed.sampler P _ ((planAt).sample P layoutAt a g)
      (planAt).separated s ht hp).law
    K.avg (Flow.Tree.total (planAt).score) ≤
      K.avg (fun x => ∑ z, weight z * P.value ((planAt).decode x) z) +
        ε / 2 * Mixed.dual (fun z => (P.addr z).index) μ p weight := by
  intro K
  let score : fullTuple → ℝ := packetScore (W := W) (raw := raw) (P := P) (V := V)
    (hε := hε) (hε' := hε') (μ := μ) (hμ := hμ) (weighted := mode) (hn := hn) (α := α) weight
  have hc := packet_coded_budget P V hε hε' μ hμ hn weight α seed hk raw probe
    x₀ score a g s ht hp hb
  have hd := packet_coded_loss P V hε hε' μ hμ hn weight α seed hk raw probe
    x₀ score a g s ht hp hl
  have hpay := sampled_mark_bound P V hε hε' μ hμ hn weight α seed hk raw probe
    x₀ score a g s ht hp hα hm hc
  have h₁ := score_physical_bound P V hε hε' μ hμ hn weight α seed hk raw probe
    x₀ score a g s ht hp hα hu hm hd hpay
  have h₂ := physical_sharp (p := p) P V hε hε' μ hμ mode hn weight α hk raw probe
    x₀ score a g s ht hp hμ' hs hu
  have hw := Mixed.mass_le_dual (fun z => (P.addr z).index) weight hμ' hs p
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have h₄ := (abs_sub_le ..).trans (add_le_add h₃ h₂)
  rw [← add_mul] at h₄
  have hle : 5154 / (2:ℝ)^m + (3 * ε / 8 + 36 / (2:ℝ)^m) ≤ ε / 2 := by
    refine le_trans ?_ (packet_precision m he)
    rw [show 5154 / (2:ℝ)^m + (3 * ε / 8 + 36 / (2:ℝ)^m) =
      3 * ε / 8 + 5190 / (2:ℝ)^m by ring]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  exact sub_le_iff_le_add'.mp (le_of_abs_le (h₄.trans (mul_le_mul_of_nonneg_right hle
    (Mixed.dual_nonneg (fun z => (P.addr z).index) hμ' p weight))))

end
end IntervalSums.TurnRead.Physical
