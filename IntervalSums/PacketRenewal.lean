/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketErrors
public import IntervalSums.PacketBudget
public import IntervalSums.PacketCancellation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Error of the three list operations under the signed sampler

The same law controls all starts and shortenings and cancels all
copying errors. The continuation at every occurrence can depend on
the enlarged subtree and the cost is paid once per target pattern.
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


local notation "curvesAt" => Curves P V hε hε' μ hμ weighted hn α raw (D := W)
local notation "paymentsAt" => Payments P V hε hε' μ hμ weighted hn α raw (D := W)
local notation "errAt" => samplingError P V hε hε' μ hμ weighted hn weight α raw (D := W)
local notation "copiesAt" => copying P V hε hε' μ hμ weighted hn weight α raw (D := W)

/-- A plan packages its finite types with their own instances. Reopening
these types with the ambient instances preserves the same tree law. -/
theorem law_instances {U T Ω : Type} [Fintype Ω] (G : System U T)
    (p : Ω → ℝ) (L : Ω → Law (Flow.Tree T)) (Q : Law (Flow.Tree T) → Prop)
    [du : DecidableEq U] [fu : Fintype U] [ft : Fintype T] [dt : DecidableEq T]
    (H : ∀ ρ (h : G.Feasible ρ (signedTuples p L)), Q h.law)
    (du' : DecidableEq U) (fu' : Fintype U) (ft' : Fintype T) (dt' : DecidableEq T)
    {ρ : U → ℝ} (h : @System.Feasible U T G du' ft' fu' ρ (@signedTuples T Ω _ p L dt')) :
    Q (@System.Feasible.law U T G du' fu' ft' _ _ h) := by
  cases Subsingleton.elim du du'
  cases Subsingleton.elim fu fu'
  cases Subsingleton.elim ft ft'
  cases Subsingleton.elim dt dt'
  exact H ρ h


set_option maxHeartbeats 600000 in
theorem packet_renewal (C : curvesAt) (pay : paymentsAt) :
    |(F₀).law.avg (Tree.accumulate (fun x => errAt C x + copiesAt pay x))| ≤
      (F₀).law.avg (Tree.total (fun t : fullTuple => t.2.2.2.2.budget weight)) := by
  refine le_trans ?_
    (packet_budget_avg P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score a g s ht hp)
  let Q := fun l : Law (Flow.Tree fullTuple) =>
    |l.avg (Tree.accumulate (fun x => errAt C x + copiesAt pay x))| ≤
      l.avg (Tree.total (fun t => t.2.2.2.2.cost weight))
  refine law_instances (Ports.system G₀ (envAt) (saved)) s
    (Program.Plan.jointLaw P ((cat).layout trees) (planAt)) Q ?_
    (planAt).eqS (planAt).states (planAt).tuples (planAt).eqT (F₀)
  intro ρ h
  have hc := packet_cancellation P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score s h pay
  have he := packet_errors P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score s h C
  unfold Q
  rw [Tree.accumulate_add,Law.avg_add,hc,add_zero]
  exact he

end
end IntervalSums.TurnRead.Physical
