/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketEstimateAt
public import IntervalSums.PacketEstimateNormalize
public import IntervalSums.PacketEstimateHull

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The sampling half of the plan estimate

The policy uses the absolute address weights aggregated by query.
The layout remains independent of these weights. The bound holds
without any normalization of the objective or its dual norm.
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
    (weighted : Bool) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ)
    (hk : m + Full.cap m ≤ k)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))

def packetWeights : I → ℝ := Mixed.alpha (fun z => (P.addr z).index) weight

set_option quotPrecheck false
local notation "queryAt" => fun z => (P.addr z).index
local notation "α₀" => packetWeights P weight
local notation "installedAt" => installed P V hε hε' μ hμ weighted hn α₀ raw
local notation "layoutAt" => (installedAt).catalogue.layout (pick P V k hε hε')
set_option quotPrecheck true

variable (privateProbe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn (packetWeights P weight) v w raw z W)


attribute [local instance] Program.Plan.states Program.Plan.tuples Program.Plan.eqS Program.Plan.eqT

variable [Fintype A] [Fintype S] [Fintype W]
    (x₀ : Word n A) (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ)

def packetPlan : Program.Plan P layoutAt :=
  estimatePlan (W := W) P V hε hε' μ hμ weighted hn weight α₀ hk raw privateProbe x₀

local notation "planAt" => packetPlan P V hε hε' μ hμ weighted hn weight hk raw privateProbe x₀

variable [Nonempty I] {p : Mixed.Exponent}

variable (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (hM : 0 < M)
    (hcase : (weighted = true ∧ Anchor.AtMost M p) ∨
      (weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M))
    (hm : 96192 ≤ (2:ℝ)^m * ε)

include hμ' hs hM hcase hm

set_option maxHeartbeats 225000 in
theorem packet_estimate_second :
    ∀ (s : AcceptedWord P → ℝ) (ht : ∑ ω, s ω = 1)
      (hp : Signed.Positive s (Program.records P layoutAt a g)),
      let K := (Signed.sampler P _ ((planAt).sample P layoutAt a g)
        (planAt).separated s ht hp).law
      K.avg (Flow.Tree.total (planAt).score) ≤
        K.avg (fun x => ∑ z, weight z * P.value ((planAt).decode x) z) +
          ε / 2 * Mixed.dual (queryAt) μ p weight := by
  exact packet_estimate_second_at (W := W) P V hε hε' μ hμ weighted hn weight α₀ hk raw
    privateProbe x₀ a g hμ' hs hM hcase hm (by intro i; rw [packetWeights, Mixed.alpha,Finset.sum_filter])

theorem packet_estimate (Y : AcceptedWord P → Z → ℝ) (u : ℝ)
    (hf : Signed.Observable (Program.records P layoutAt a g) (fun ω =>
      ((planAt).jointLaw P layoutAt ω).avg (Flow.Tree.total (planAt).score) + u -
        ∑ z, weight z * Y ω z)) :
    (planAt).Estimate P layoutAt a g Y weight u (ε / 2 * Mixed.dual (queryAt) μ p weight) :=
  ⟨hf,packet_estimate_second P V hε hε' μ hμ weighted hn weight hk raw privateProbe x₀ a g
    hμ' hs hM hcase hm⟩

theorem packet_estimate_normalized (Y : AcceptedWord P → Z → ℝ) (u : ℝ)
    (hf : ∀ s : AcceptedWord P → ℝ, (∑ ω, s ω) = 1 →
      Signed.Positive s (Program.records P layoutAt a g) →
      0 ≤ Signed.eval s (fun ω =>
        ((planAt).jointLaw P layoutAt ω).avg (Flow.Tree.total (planAt).score) + u -
          ∑ z, weight z * Y ω z)) :
    (planAt).Estimate P layoutAt a g Y weight u (ε / 2 * Mixed.dual (queryAt) μ p weight) :=
  packet_estimate P V hε hε' μ hμ weighted hn weight hk raw privateProbe x₀ a g
    hμ' hs hM hcase hm Y u
    (((planAt).sample P layoutAt a g).observable_normalized (planAt).separated
      (Program.nonneg P layoutAt a g) _ hf)

end
end IntervalSums.TurnRead.Physical
