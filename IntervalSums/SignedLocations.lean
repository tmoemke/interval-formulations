/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketMass

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Seed averaging for the signed sampler

The identity holds for any local test of the ordinary tuple and
the common seed, after summing over occurrences. It requires no
factorization for the reconstructed word.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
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

theorem signed_locations (f : location → ℝ) :
    (F₀).law.avg (Tree.total (fun t : fullTuple => f t.2.2.2.2.location)) =
      ∑ w, s w * ∑ i, Signed.ShiftRows.weights V.H w i *
        ∑ v, (Law.uniform (PhysicalSeeds m M)).avg (fun b =>
          if 0 < (trees (w,i)).count v then f ⟨v,b,(cat).pick (w,i) v b⟩ else 0) := by
  let test := fun t : fullTuple => f t.2.2.2.2.location
  refine ((F₀).avg_total test).trans ?_
  rw [signed_total]
  simp only [Program.Plan.jointLaw,Law.mix_avg,test,
    location_total P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score]

theorem uniform_seed (f : Choice P V k → PhysicalSeeds m M → ℝ) :
    (F₀).law.avg (Tree.total (fun t : fullTuple => f t.2.2.2.2.tuple t.2.2.2.2.seed)) =
      (F₀).law.avg (Tree.total (fun t : fullTuple =>
        (Law.uniform (PhysicalSeeds m M)).avg (f t.2.2.2.2.tuple))) := by
  have eq := signed_locations P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score a g s ht hp
  refine (eq (fun c => f c.1 c.2.1)).trans (Eq.trans ?_
    (eq (fun c => (Law.uniform (PhysicalSeeds m M)).avg (f c.1))).symm)
  refine Finset.sum_congr rfl fun w _ => congrArg (s w * ·) ?_
  refine Finset.sum_congr rfl fun i _ =>
    congrArg (Signed.ShiftRows.weights V.H w i * ·) ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : 0 < (trees (w,i)).count v
  · simp only [if_pos hv]
    exact (Law.avg_const _ (Law.uniform_normal _) _).symm
  · simp only [if_neg hv]

end
end IntervalSums.TurnRead.Physical
