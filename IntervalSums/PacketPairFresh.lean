/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPairSelect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparison estimate for the actual sampled source occurrences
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
    (weighted : EndpointMode) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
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


variable (h : ℕ) (dir : Option Bool) (d : Fin (Full.cap m))
    (i : Fin (perfect (m-d.val/2)).size)
    (F : MarkData M d → PhysicalSeeds m M → ℝ)

local notation "samplesAt" => sampledMark P V hε hε' μ hμ weighted hn α raw (W := W) h
  (Cuts.sourceColor dir) d i (keptDistance P V h dir d)
local notation "fresh" => Law.uniform (PhysicalSeeds m M)
local notation "coords" => heights P V μ hμ weighted
set_option quotPrecheck false in
local notation "pairsAt" => Law.selectedNodes (F₀).law (sampledPair h dir d)

theorem packet_pair_mark :
    (pairsAt).avg (fun z => F (z.mark coords h d i) z.seed) =
    (F₀).law.avg (samplesAt F) := by
  rw [Law.selectedNodes_avg]
  refine Law.avg_congr _ fun j hj => ?_
  have H := packet_derivation P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp j hj
  exact H.sampled_pair_mark h dir d i F

theorem packet_pair_fresh (hh : h ≤ V.H+1) : PairSample.Fresh coords h d pairsAt := by
  intro l f
  have he := packet_pair_mark P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp h dir d l
  exact (he f).trans ((packet_mark_kept P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp h dir d l f hh).trans (he (fun z _ => (fresh).avg (f z))).symm)

theorem packet_pair_charge (hh : h ≤ V.H+1) :
    (pairsAt).avg (PairSample.loss coords h d dir α) ≤
      2 * (pairsAt).avg (PairSample.budget coords h d dir α) :=
  PairSample.charge _ _ _ _ _ _ (packet_pair_fresh P V hε hε' μ hμ weighted hn weight α
    hk raw probe x₀ score a g s ht hp h dir d hh)


def scaledLoss (T : Flow.Tree fullTuple) :=
  T.total fun t => (sampledPair h dir d T t).elim 0 (fun x =>
    (2:ℝ)⁻¹ ^ (m-d.val/2) * x.loss coords h d dir α)

local notation "scaledAt" => scaledLoss P V hε hε' μ hμ weighted hn α raw (W := W)

theorem packet_scaled (hh : h ≤ V.H+1) :
    (F₀).law.avg (scaledAt h dir d) ≤
      2 * (F₀).law.avg (Tree.total (fun t : fullTuple => t.2.2.2.2.policyCost h dir d)) := by
  let c := (2:ℝ)⁻¹ ^ (m-d.val/2)
  have hc := packet_pair_charge P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp h dir d hh
  have he := mul_le_mul_of_nonneg_left hc (by unfold c; positivity : 0 ≤ c)
  rw [mul_left_comm c 2,← Law.avg_scale,← Law.avg_scale,Law.selectedNodes_avg,
    Law.selectedNodes_avg] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine Law.avg_mono _ fun j hj => ?_
  have H := packet_derivation P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp j hj
  exact H.pair_policy_total h dir d

end
end IntervalSums.TurnRead.Physical
