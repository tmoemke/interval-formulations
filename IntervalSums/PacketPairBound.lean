/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPairFresh
public import IntervalSums.PacketPolicyMean

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Total comparison error in the packet sampler

For the selected distance of each source and orientation, divide
the total weight of disagreements by the source resolution. The
sum is bounded in expectation using both anchors of every query.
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

local notation "scaledAt" => scaledLoss P V hε hε' μ hμ weighted hn α raw (W := W)

def pairLoss (T : Flow.Tree fullTuple) :=
  ∑ h : Fin (V.H+2), ∑ dir, ∑ d, scaledAt h.val dir d T

theorem packet_pair_bound :
    (F₀).law.avg (pairLoss P V hε hε' μ hμ weighted hn α raw) ≤
      72 / (2:ℝ)^m * Grid.total α := by
  have he := packet_policy_bound P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp
  have hu := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)
  refine le_trans ?_ (hu.trans_eq (by ring))
  unfold pairLoss
  rw [Law.avg_sum _ (fun h : Fin (V.H+2) => fun T => ∑ dir, ∑ d, scaledAt h.val dir d T),
    Finset.mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [Law.avg_sum _ (fun dir : Option Bool => fun T => ∑ d, scaledAt h.val dir d T),Finset.mul_sum]
  refine sum_le_sum fun dir _ => ?_
  rw [Law.avg_sum _ (scaledAt h.val dir),Finset.mul_sum]
  exact sum_le_sum fun d _ => packet_scaled P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp h.val dir d (Nat.le_of_lt_succ h.isLt)

end
end IntervalSums.TurnRead.Physical
