/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPopulation
public import IntervalSums.PacketIncidenceMean
public import IntervalSums.PacketReplacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Error between the additive score and the proxy corrections

The right side now uses just the address weights and the accuracy
parameter. Each proxy difference uses the actual target bucket of
the sampled tree and the predicted labels of the two arguments.
-/
namespace IntervalSums.Flow.Tree

theorem accumulate_eq_total {A : Type} (x : Tree A) (f : Tree A → ℝ) (g : A → ℝ)
    (he : ∀ t ∈ x.subtrees, f t = g t.top) : x.accumulate f = x.total g := by
  induction x with
  | leaf a => exact he _ List.mem_cons_self
  | unary a x ih =>
    rw [accumulate,he _ List.mem_cons_self,top,total]
    exact congrArg (g a + ·) (ih (fun t ht => he t (List.mem_cons_of_mem _ ht)))
  | split a x y ih ih' =>
    rw [accumulate,he _ List.mem_cons_self,top,total]
    exact congrArg (g a + ·) (congrArg₂ (· + ·)
      (ih fun t ht => he t (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl ht))))
      (ih' fun t ht => he t (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr ht)))))

end IntervalSums.Flow.Tree

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W
local notation "G₀" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "systemAt" => Ports.system G₀ (envAt) (saved)


local notation "curveOf" => packetCurve P V hε hε' μ hμ weighted hn α raw (W := W)

variable (w : Z → ℝ)
    (T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W))

def proxyDifference (R : RankData n V.H) :=
  T.total fun t => ∑ z, if t.2.2.2.2.targets z then
    w z * t.2.2.2.2.proxyCorrection R z else 0

def sampledDifference :=
  if h : (G₀).Accepted (T.map Prod.fst) then
    proxyDifference w T (Scale.decoded (Decorated.decode h).choose_spec.2.1)
  else 0

variable {T} {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

theorem VerifierTree.entry_eq (H : VerifierTree weight hk probe T) :
    T.accumulate (startScore weight) = sampledDifference weight T := by
  rw [sampledDifference,dif_pos H.projected]
  exact Flow.Tree.accumulate_eq_total T _ _ (fun _ hx => H.startScore_target hx)

end
end IntervalSums.TurnRead.Physical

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


set_option maxHeartbeats 550000 in
theorem packet_proxy_bound :
    |(F₀).law.avg (Tree.total (exitScore weight)) -
        (F₀).law.avg (sampledDifference weight)| ≤
      2592 / (2:ℝ)^m * IntervalSums.mass weight := by
  have he : (F₀).law.avg (Tree.accumulate (startScore weight)) =
      (F₀).law.avg (sampledDifference weight) := by
    refine Law.avg_congr _ fun i hi => ?_
    exact (packet_derivation P V hε hε' μ hμ weighted hn weight α hk raw probe
      x₀ score a g s ht hp i hi).entry_eq
  rw [← he]
  exact (packet_replacement P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp).trans
    (packet_budget_bound P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score a g s ht hp)

end
end IntervalSums.TurnRead.Physical
