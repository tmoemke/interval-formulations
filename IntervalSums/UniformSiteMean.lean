/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformRanks
public import IntervalSums.UniformSiteTotals
public import IntervalSums.PacketTruthful
public import IntervalSums.PacketTruthfulRank

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transferring packet site fees to the signed average
-/
namespace IntervalSums.Upper.NamedKey.Program.Plan
open Classical Finset Flow Flow.System Signed Mixed
noncomputable section

attribute [local instance] Plan.states Plan.tuples Plan.eqS Plan.eqT

variable {n m P r e H : ℕ} {S A I D J : Type} [Fintype A]
    (X : Instance n A S I D)
    (B : Layout n m P r e (AcceptedWord X × Fin (2^H)) J)
    (a : AcceptedWord X → D → ℕ) (h : D → ℕ) (L : Plan X B)

theorem spread_sample (s : AcceptedWord X → ℝ) (ht : ∑ ω, s ω = 1)
    (hp : Positive s (records X B a h)) (f : L.T → ℝ)
    (v : AcceptedWord X × Fin (2^H) → ℝ)
    (hv : ∀ ω, (L.law ω).avg (Tree.total f) = v ω) :
    (sampler X _ (L.sample X B a h) L.separated s ht hp).law.avg (Tree.total f) =
      eval (spread (ShiftRows.weights H) s) v := by
  let k := sampler X _ (L.sample X B a h) L.separated s ht hp
  have he : k.law.avg (Tree.total f) =
      eval s (fun ω => (L.jointLaw X B ω).avg (Tree.total f)) :=
    (k.avg_total f).trans (signed_total s _ f)
  rw [he,spread_eval]
  simp only [jointLaw,Law.mix_avg,hv]
  rfl

end
end IntervalSums.Upper.NamedKey.Program.Plan

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Direct Signed Finset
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

local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W)

local notation "lifted" => saveProbe P V hε hε' μ hμ weighted hn α raw probe

attribute [local instance] Program.Plan.states Program.Plan.tuples Program.Plan.eqS Program.Plan.eqT

variable [Fintype A] [Fintype S] [Fintype W]
    (x₀ : Word n A) (score : PacketTuple P V hε hε' μ hμ weighted hn α raw W → ℝ)
    (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ) (s : AcceptedWord P → ℝ)
    (ht : ∑ ω, s ω = 1)
    (hp : Signed.Positive s (Program.records P
      ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.layout
        (pick P V k hε hε')) a g))

local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw (lifted) x₀ score
local notation "F₀" => Signed.sampler P _ (Program.Plan.sample P _ a g (planAt))
  (Program.Plan.separated (planAt)) s ht hp

local notation "coords" => heights P V μ hμ weighted
local notation "p₀" => spread (ShiftRows.weights (Ω := AcceptedWord P) V.H) s

private theorem count_change {U : Type} {a b : DecidableEq U} {T : Flow.Tree U} {t : U}
    (h : 0 < @Flow.Tree.count U a T t) : 0 < @Flow.Tree.count U b T t := by
  cases Subsingleton.elim a b
  exact h

theorem truthful_site_fees (F : Fee n m) (ω : Samples P V) :
    ((planAt).law ω).avg (Tree.total (Packet.siteFees F)) =
      Site.tally (shifted P V ω) coords M F := by
  let L := (planAt).law ω
  refine Eq.trans ?_ (L.avg_const ((planAt).normal ω) _)
  refine L.avg_congr fun i hi => ?_
  have H := truthful_verifier P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score ω i hi
  refine (H.siteFees_total F).trans ?_
  have hr := H.truthful_ranks ω (fun t hc => truthful_witness P V hε hε' μ hμ weighted
    hn weight α hk raw probe x₀ score ω i hi t (count_change hc))
  rw [hr]

set_option maxHeartbeats 650000 in
theorem packet_site_fees (F : Fee n m) :
    (F₀).law.avg (fun T => Site.tally (physicalRanks T) coords M F) =
      eval p₀ (fun ω => Site.tally (shifted P V ω) coords M F) := by
  have he := Program.Plan.spread_sample P _ a g (planAt) s ht hp
    (Packet.siteFees F) (fun ω => Site.tally (shifted P V ω) coords M F)
    (truthful_site_fees P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score F)
  refine Eq.trans ?_ he
  refine (F₀).law.avg_congr fun i hi => ?_
  have H := packet_derivation P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp i hi
  exact (congrArg (fun R => Site.tally R coords M F) H.physicalRanks_eq).trans
    (H.siteFees_total F).symm

end
end IntervalSums.TurnRead.Physical
