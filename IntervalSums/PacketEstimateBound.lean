/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRawScore
public import IntervalSums.PacketAmbiguitySample

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The complete numerical error in sampling the additive score

The three comparisons use the same physical layout, signed plan
and sampled law. The local score costs 2754 units per resolution,
the raw subdivision 3090 and the exact reconstruction 6180.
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
    (x₀ : Word n A) (score : PacketTuple P V hε hε' μ hμ weighted hn α raw W → ℝ)
    (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ) (s : AcceptedWord P → ℝ)
    (ht : ∑ ω, s ω = 1)
    (hp : Signed.Positive s (Program.records P
      ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.layout
        (pick P V k hε hε')) a g))

local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw (lifted) x₀ score
local notation "edgeOf" => listEdge P V hε hε' μ hμ weighted hn weight α
local notation "edgeNormal" => listEdge_normal P V hε hε' μ hμ weighted hn weight α
local notation "shape" => format P V m k
local notation "F₀" => Signed.sampler P _ (Program.Plan.sample P _ a g (planAt))
  (Program.Plan.separated (planAt)) s ht hp


local notation "location" => PacketKey P V hε hε' μ hμ weighted hn α raw


open Finset

local notation "projection" => Ports.erase (TurnRead.base P V k) (envAt) (saved)

variable [Nonempty I] {p : Mixed.Exponent}

set_option maxHeartbeats 650000 in
theorem packet_estimate_bound
    (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|)
    (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (hM : 0 < M)
    (hcase : (weighted = true ∧ Anchor.AtMost M p) ∨
      (weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M)) :
    |(F₀).law.avg (Tree.total (packetScore weight)) -
      (F₀).law.avg (fun T => ∑ z, weight z * P.value (Program.word projection x₀ T) z)| ≤
      (3 * ε / 8 + 12024 / (2:ℝ)^m) * Mixed.dual (fun z => (P.addr z).index) μ p weight := by
  have hc := packet_score_raw_bound P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp hα
  have hb := packet_ambiguity_bound P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp hμ' hs hM hcase
  have he := packet_exact_bound P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp hμ' hs hM hcase
  have hm := Mixed.mass_le_dual (fun z => (P.addr z).index) weight hμ' hs p
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [abs_sub_comm] at he
  refine (abs_sub_le _ ((F₀).law.avg (rawValue weight)) _).trans ?_
  have hi := (abs_sub_le _ ((F₀).law.avg (exactScore weight)) _).trans (add_le_add hb he)
  exact (add_le_add hc' hi).trans_eq (by ring)

end
end IntervalSums.TurnRead.Physical
