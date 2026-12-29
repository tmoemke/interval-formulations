/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformRankShifts
public import IntervalSums.PacketSignedAddress

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The cost of the coarsest common resolution on a sampled tree

Only the projected law of the physical ranks is used. In particular
this estimate applies when packet endpoints use coded comparisons.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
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


theorem Direct.physical_penalty :
    (F₀).law.avg (fun T => (Direct.physicalRanks T).penalty P
      (Scale.levels P V) weight m / 9) ≤
      36 / (2:ℝ)^m * IntervalSums.mass weight := by
  let L := (F₀).law.map Direct.physicalRanks
  let d := heights P V μ hμ false
  have hs : Certification.Shifts L m :=
    Direct.physical_rank_shifts P V hε hε' μ hμ weighted hn weight α hk raw probe
      x₀ score a g s ht hp
  have hc := Certification.penalty_avg d L P (F₀).normal hs weight
  rw [show L = (F₀).law.map Direct.physicalRanks from rfl,Law.map_avg] at hc
  exact hc

theorem Direct.physical_fee :
    (F₀).law.avg (fun T => ∑ z, |weight z| *
      (Direct.fee P V (Direct.physicalRanks T) z m / 18)) ≤
      18 / (2:ℝ)^m * IntervalSums.mass weight := by
  have hc := Direct.physical_penalty P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp
  have hu := mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 1/2)
  refine le_trans ?_ (hu.trans_eq (by unfold IntervalSums.mass; ring))
  rw [← Law.avg_scale]
  apply le_of_eq
  apply congrArg ((F₀).law.avg)
  funext T
  simp only [Direct.fee,RankData.penalty,IntervalSums.budget,← mul_div_assoc,← Finset.sum_div]
  ring

end
end IntervalSums.TurnRead.Physical
