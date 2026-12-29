/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketMarkFixed
public import IntervalSums.PacketMarkWeighted

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Uniform seed averaging at the actual sampled sources

The law can correlate the entire derivation with its seed. A single
requested mark, with the physical header, leaf and endpoint cells,
nevertheless has the same joint masses with an independent fresh seed.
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


variable (h : ℕ) (b : Fin 16) (d : Fin (Full.cap m)) (i : Fin (perfect (m-d.val/2)).size)
    (gate : Choice P V k → ℝ)
    (F : MarkData M d → PhysicalSeeds m M → ℝ)

def sampledMark (T : Flow.Tree fullTuple) :=
  if ha : (G₀).Accepted (T.map Prod.fst) then
    let R := Scale.decoded (Decorated.decode ha).choose_spec.2.1
    T.total fun t => gate t.2.2.2.2.tuple *
      (markStart h b d i R t.2.2.2.2.location).elim 0 (fun z => F z t.2.2.2.2.seed)
  else 0

local notation "samplesAt" => sampledMark P V hε hε' μ hμ weighted hn α raw (W := W) h b d i gate
local notation "fresh" => Law.uniform (PhysicalSeeds m M)

variable (hg : ∀ T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W),
    VerifierTree weight hk probe T →
      VerifierTree.StableTest h (rankTest (m-d.val/2) h i) (fun t => gate t.2.2.2.2.tuple) T)

include hg

theorem packet_mark_end (hh : h ≤ V.H+1) :
    (F₀).law.avg (samplesAt F) =
      (F₀).law.avg (Tree.total (fun t : fullTuple => gate t.2.2.2.2.tuple *
        (markEnd h b d i t.2.2.2.2.location).elim 0 (fun z => F z t.2.2.2.2.seed))) := by
  refine Law.avg_congr _ fun j hj => ?_
  have H := packet_derivation P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp j hj
  rw [sampledMark,dif_pos H.projected]
  exact H.weighted_mark_total h b d i F gate (hg _ H) hh

set_option maxHeartbeats 650000 in
theorem packet_mark_average (hh : h ≤ V.H+1) :
    (F₀).law.avg (samplesAt F) =
      (F₀).law.avg (samplesAt (fun z _ => (fresh).avg (F z))) := by
  have he := packet_mark_end P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp h b d i gate
  let read := fun c : location => (gate c.1,markEnd h b d i c)
  let f := fun (x : ℝ × Option (MarkData M d)) (u : PhysicalSeeds m M) =>
    x.1 * x.2.elim 0 (fun z => F z u)
  have heq := seed_average P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp read (fun ω v _ σ τ =>
      Prod.ext rfl (markEnd_fixed P V hε hε' μ hμ weighted hn α raw h b d i ω v σ τ)) f
  refine (he F hg hh).trans (heq.trans (Eq.trans ?_ (he _ hg hh).symm))
  refine congrArg (F₀).law.avg (congrArg Tree.total (funext fun t => ?_))
  unfold f read
  dsimp only [Packet.location]
  rw [Law.avg_scale]
  cases markEnd h b d i (⟨t.2.2.2.2.tuple,t.2.2.2.2.seed,t.2.2.2.2.key⟩ : location)
  · exact congrArg (_ * ·) (Law.avg_const _ (Law.uniform_normal _) 0)
  rfl

end
end IntervalSums.TurnRead.Physical
