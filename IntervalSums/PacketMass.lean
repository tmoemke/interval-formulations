/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSeed
public import IntervalSums.ProbeDeletion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Marginals of the saved packet locations

The ordinary tuple, seed, header and transcript precede the address
draws. Their mass can be read from the signed table by testing the
corresponding location at each truthful shifted word.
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

omit [Fintype A] [Fintype S] [Fintype W] in
theorem location_test (v : Choice P V k) (b : PhysicalSeeds m M)
    (j : (cat).Key v b) (ω : Samples P V) (f : location → ℝ) :
    ((cat).annotated trees G₀ runs v b j).choices.test ω (fun t => f t.2.2.2.2.location) =
    ((cat).atKey trees v b j).mass ω * f ⟨v,b,j⟩ := by
  by_cases vp : Picked P V k hε hε' v
  · unfold CatalogueData.annotated listRun runAt
    rw [dif_pos vp,Parallel.Routing.sample_test]
    let w : Key n m M := (j.1,b)
    let d := pairDraw P V hε hε' μ hμ weighted hn α v w raw j.2
    let l := sideLaw P V hε hε' μ hμ weighted hn weight v w
    let r := valueLaw P V hε hε' μ hμ weighted hn weight v w
    have hl := sideLaw_normal P V hε hε' μ hμ weighted hn weight v w vp
    have hr := valueLaw_normal P V hε hε' μ hμ weighted hn weight v w
    exact congrArg (((cat).atKey trees v b j).mass ω * ·)
      (Law.avg_const _ (Law.together_normal (d.draws l r) (d.draws_normal l r hl hr)) (f ⟨v,b,j⟩))
  · have hm : ((cat).atKey trees v b j).mass ω = 0 := by
      rw [CatalogueData.at_mass,if_neg (fun h => vp ⟨ω,h.1⟩)]
    have he : ((cat).annotated trees G₀ runs v b j).view.mass ω = 0 := by
      change (runs v b j).view.mass ω = 0
      rw [views,hm]
    rw [Layout.Experiment.absent _ ω he,hm,zero_mul]

theorem location_total (ω : Samples P V) (f : location → ℝ) :
    ((planAt).law ω).avg (Tree.total (fun t : fullTuple => f t.2.2.2.2.location)) =
      ∑ v, (Law.uniform (PhysicalSeeds m M)).avg (fun b =>
        if 0 < (trees ω).count v then f ⟨v,b,(cat).pick ω v b⟩ else 0) := by
  rw [listPlan_total P V hε hε' μ hμ weighted hn weight α hk raw lifted x₀ score]
  refine Finset.sum_congr rfl fun v _ => Law.avg_congr _ fun j _ => ?_
  rw [location_test P V hε hε' μ hμ weighted hn weight α hk raw probe v _ _ ω f,
    CatalogueData.at_mass]
  simp only [and_true,ite_mul,one_mul,zero_mul]

end
end IntervalSums.TurnRead.Physical
