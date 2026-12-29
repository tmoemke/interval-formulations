/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketAmbiguityTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Expected raw-to-exact score error on the packet law

The error at the two selected query anchors is controlled by the
shift inequalities on projected ranks. The same bound applies to
the absolute difference of the expected scores.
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


variable [Nonempty I] {p : Mixed.Exponent}

theorem packet_ambiguity_abs (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (hM : 0 < M)
    (hcase : (weighted = true ∧ Anchor.AtMost M p) ∨
      (weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M)) :
    (F₀).law.avg (fun T => |rawValue weight T - exactScore weight T|) ≤
      3090 / (2:ℝ)^m * Mixed.dual (fun z => (P.addr z).index) μ p weight := by
  let d := heights P V μ hμ weighted
  let L := (F₀).law.map packetRanks
  have hsh : Certification.Shifts L m :=
    packet_rank_shifts P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score a g s ht hp
  have he := Ambiguity.expenses_avg d L P hn hμ' hs (F₀).normal hsh hM (p := p)
    (hcase.imp (fun h => ⟨congrArg EndpointMode.ordinary h.1,h.2⟩)
      (fun h => ⟨congrArg EndpointMode.ordinary h.1,h.2⟩)) weight
  rw [show L = (F₀).law.map packetRanks from rfl,Law.map_avg] at he
  refine le_trans ?_ he
  refine (F₀).law.avg_mono fun i hi => ?_
  have hw := packet_derivation P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
    a g s ht hp i hi
  rw [hw.packetRanks_eq]
  exact hw.ambiguity_error weight

theorem packet_ambiguity_bound (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (hM : 0 < M)
    (hcase : (weighted = true ∧ Anchor.AtMost M p) ∨
      (weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M)) :
    |(F₀).law.avg (rawValue weight) - (F₀).law.avg (exactScore weight)| ≤
      3090 / (2:ℝ)^m * Mixed.dual (fun z => (P.addr z).index) μ p weight := by
  rw [← Law.avg_sub]
  exact ((F₀).law.abs_avg_le _).trans
    (packet_ambiguity_abs P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
      a g s ht hp hμ' hs hM hcase)

end
end IntervalSums.TurnRead.Physical
