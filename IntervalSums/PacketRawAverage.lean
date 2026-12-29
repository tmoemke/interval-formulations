/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRawWeighted
public import IntervalSums.PacketCharge
public import IntervalSums.PacketAmbiguityValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparison error of the sampled proxy score

We split the error into a single coarsening charge and the measured
comparison losses. Both are averaged in the actual packet sampler,
with the absolute value taken separately on each derivation.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : Bool} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}

namespace VerifierTree

variable (H : VerifierTree weight hk probe T)

include H

theorem proxy_raw_loss (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|) :
    |sampledValue weight T - rawValue weight T| ≤
      (packetRanks T).penalty P (Scale.levels P V) weight m / 18 +
        2 * pairLoss P V hε hε' μ hμ weighted hn α raw T := by
  rw [H.rawValue_eq,H.packetRanks_eq,sampledValue,dif_pos H.projected]
  change |proxyValue weight T H.ranks - _| ≤ _
  rw [proxyValue,H.sum_targets (fun a z => weight z * a.proxyPayoff H.ranks z)]
  exact H.proxy_raw_weighted.trans (add_le_add le_rfl (H.rawCharge_le hα))

end VerifierTree
end
end IntervalSums.TurnRead.Physical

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

variable (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|)

include hα

set_option maxHeartbeats 600000 in
theorem packet_proxy_raw_abs :
    (F₀).law.avg (fun T => |sampledValue weight T - rawValue weight T|) ≤
      162 / (2:ℝ)^m * IntervalSums.mass weight := by
  let L := (F₀).law.map packetRanks
  let d := heights P V μ hμ weighted
  have hs : Certification.Shifts L m :=
    packet_rank_shifts P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score a g s ht hp
  have hc := Certification.penalty_avg d L P (F₀).normal hs weight
  rw [show L = (F₀).law.map packetRanks from rfl,Law.map_avg] at hc
  have he := packet_pair_bound P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp
  rw [mass_total P weight α hα] at he
  have hu := add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 1/2))
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  refine le_trans ?_ (hu.trans_eq (by unfold IntervalSums.mass; ring))
  rw [← Law.avg_scale,← Law.avg_scale,← Law.avg_add]
  refine (F₀).law.avg_mono fun i hi => ?_
  have hw := packet_derivation P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp i hi
  refine (hw.proxy_raw_loss hα).trans_eq ?_
  congr 1
  change _ / (18:ℝ) = 1/2 * ((packetRanks ((F₀).law.draw i)).penalty P
    (Scale.levels P V) weight m / 9)
  ring

theorem packet_proxy_raw_bound :
    |(F₀).law.avg (sampledValue weight) - (F₀).law.avg (rawValue weight)| ≤
      162 / (2:ℝ)^m * IntervalSums.mass weight := by
  rw [← Law.avg_sub]
  exact ((F₀).law.abs_avg_le _).trans
    (packet_proxy_raw_abs P V hε hε' μ hμ weighted hn weight α hk raw probe
      x₀ score a g s ht hp hα)

end
end IntervalSums.TurnRead.Physical
