/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CorollaryExact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sampling estimate for distinct-anchor coordinates

Coordinate weights and the weights for the mixed norm can differ
when all certified anchor and ambiguity tests are exact.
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

local notation "projection" => Ports.erase (TurnRead.base P V k) (envAt) (saved)

variable [Nonempty I] {p : Mixed.Exponent}


set_option maxHeartbeats 500000 in
omit [Nonempty I] in
theorem packet_exact_anchors
    (hx : ExactAnchors (heights P V μ hμ weighted) m M) :
    |(F₀).law.avg (rawValue weight) -
      (F₀).law.avg (fun T => ∑ z, weight z * P.value (Program.word projection x₀ T) z)| ≤
      (3 * ε / 8 + 54 / (2:ℝ)^m) * IntervalSums.mass weight := by
  let d := heights P V μ hμ weighted
  let L := (F₀).law.map packetRanks
  have hsh : Certification.Shifts L m :=
    packet_rank_shifts P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score a g s ht hp
  have he := Certification.penalty_avg d L P (F₀).normal hsh weight
  rw [show L = (F₀).law.map packetRanks from rfl,Law.map_avg] at he
  rw [← Law.avg_sub]
  refine ((F₀).law.abs_avg_le _).trans ?_
  let c := 3 * ε / 8 * IntervalSums.mass weight
  refine le_trans (b := (F₀).law.avg (fun T => c +
    (3/2) * ((packetRanks T).penalty P d.levels weight m / 9))) ?_ ?_
  · refine (F₀).law.avg_mono fun i hi => ?_
    have hw := packet_derivation P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
      a g s ht hp i hi
    have hu := hw.ambiguity_error weight
    have hv := hw.exact_error weight
    rw [ExactAnchors.ambiguity_zero d hx] at hu
    rw [ExactAnchors.lost_zero d hx P weight rfl,add_zero,← hw.exactScore_eq,abs_sub_comm] at hv
    rw [← hw.decodedWord_eq x₀,hw.packetRanks_eq]
    refine (abs_sub_le _ (exactScore weight ((F₀).law.draw i)) _).trans
      ((add_le_add hu hv).trans_eq ?_)
    unfold VerifierTree.preliminary c d heights
    dsimp only
    ring
  rw [Law.avg_add,Law.avg_const _ (F₀).normal,Law.avg_scale]
  exact (add_le_add (le_refl c) (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 3/2))).trans_eq (by unfold c; ring)

variable {ν : I → ℝ}

set_option maxHeartbeats 650000 in
theorem packet_estimate_bound_distinct
    (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|)
    (hν : ∀ i, 0 < ν i) (hs : ∑ i, ν i = 1) (hM : 0 < M)
    (hcase : AnchorCase (heights P V μ hμ weighted) ν p m M) :
    |(F₀).law.avg (Tree.total (packetScore weight)) -
      (F₀).law.avg (fun T => ∑ z, weight z * P.value (Program.word projection x₀ T) z)| ≤
      (3 * ε / 8 + 12024 / (2:ℝ)^m) * Mixed.dual (fun z => (P.addr z).index) ν p weight := by
  rcases hcase with ⟨rfl,hcase⟩|hx
  · exact packet_estimate_bound P V hε hε' μ hμ weighted hn weight α hk raw probe
      x₀ score a g s ht hp hα hν hs hM
        (hcase.imp (fun h => ⟨EndpointMode.ordinary.inj h.1,h.2⟩)
          (fun h => ⟨EndpointMode.ordinary.inj h.1,h.2⟩))
  have hc := packet_score_raw_bound P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp hα
  have he := packet_exact_anchors P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score a g s ht hp hx
  have hm := Mixed.mass_le_dual (fun z => (P.addr z).index) weight hν hs p
  refine (abs_sub_le _ ((F₀).law.avg (rawValue weight)) _).trans ((add_le_add hc he).trans ?_)
  rw [← add_mul]
  apply mul_le_mul _ hm (mass_nonneg _) (by positivity)
  rw [add_left_comm,← add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (by positivity))

end
end IntervalSums.TurnRead.Physical
