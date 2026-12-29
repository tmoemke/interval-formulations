/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformRankError
public import IntervalSums.UniformSampleFee

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From physical raw scores to the word on the sampled tree

The error consists of the preliminary rank distortion and the charge
for the actual projected shifts. The endpoint mode used to produce the
sample may depend on the objective.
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



local notation "projection" => Ports.erase (TurnRead.base P V k) (envAt) (saved)

namespace Direct

theorem physical_abs (hphys : (n:ℝ)/(2:ℝ)^m ≤ 2^M) :
    (F₀).law.avg (fun T => |physicalValue weight T -
      ∑ z, weight z * P.value (Program.word projection x₀ T) z|) ≤
      (3 * ε / 8 + 36 / (2:ℝ)^m) * IntervalSums.mass weight := by
  let c := 3 * ε / 8 * IntervalSums.mass weight
  let f := fun T : Flow.Tree fullTuple =>
    (physicalRanks T).penalty P (Scale.levels P V) weight m / 9
  have he : (F₀).law.avg (fun T => c + f T) ≤
      (3 * ε / 8 + 36 / (2:ℝ)^m) * IntervalSums.mass weight := by
    rw [Law.avg_add,Law.avg_const _ (F₀).normal,add_mul]
    exact add_le_add le_rfl (physical_penalty P V hε hε' μ hμ weighted hn weight α
      hk raw probe x₀ score a g s ht hp)
  refine le_trans ?_ he
  refine (F₀).law.avg_mono fun i hi => ?_
  have hw := packet_derivation P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
    a g s ht hp i hi
  unfold physicalValue f
  rw [← hw.decodedWord_eq x₀,hw.physicalRanks_eq,abs_sub_comm]
  exact (abs_sub_le _ (∑ z, weight z * hw.ranks.checked P (Scale.levels P V) z) _).trans
    (add_le_add (hw.checked_weighted weight)
      (physical_check_weighted P V μ hμ hw.ranks hn hphys weight))

variable [Nonempty I] {p : Mixed.Exponent}

theorem physical_sharp (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (hphys : (n:ℝ)/(2:ℝ)^m ≤ 2^M) :
    |(F₀).law.avg (physicalValue weight) -
      (F₀).law.avg (fun T => ∑ z, weight z * P.value (Program.word projection x₀ T) z)| ≤
      (3 * ε / 8 + 36 / (2:ℝ)^m) * Mixed.dual (fun z => (P.addr z).index) μ p weight := by
  rw [← Law.avg_sub]
  exact ((F₀).law.abs_avg_le _).trans
    ((physical_abs P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
      a g s ht hp hphys).trans (mul_le_mul_of_nonneg_left
        (Mixed.mass_le_dual _ _ hμ' hs p) (by positivity)))

theorem physical_bound (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (_hM : 0 < M) (hphys : (n:ℝ)/(2:ℝ)^m ≤ 2^M) :
    |(F₀).law.avg (physicalValue weight) -
      (F₀).law.avg (fun T => ∑ z, weight z * P.value (Program.word projection x₀ T) z)| ≤
      (3 * ε / 8 + 9270 / (2:ℝ)^m) * Mixed.dual (fun z => (P.addr z).index) μ p weight := by
  apply (physical_sharp P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
    a g s ht hp hμ' hs hphys (p := p)).trans
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    (Mixed.dual_nonneg _ hμ' _ _)

end Direct
end
end IntervalSums.TurnRead.Physical
