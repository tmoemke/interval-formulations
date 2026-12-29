/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketEstimateBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The sampling estimate at prescribed comparison weights -/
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
    (x₀ : Word n A)
def estimatePlan : Program.Plan P ((cat).layout trees) :=
  let score : fullTuple → ℝ := packetScore (W := W) (raw := raw) (P := P) (V := V)
    (hε := hε) (hε' := hε') (μ := μ) (hμ := hμ) (weighted := weighted) (hn := hn) (α := α) weight
  listPlan P V hε hε' μ hμ weighted hn weight α hk raw (lifted) x₀ score

variable (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ)
local notation "planAt" => estimatePlan P V hε hε' μ hμ weighted hn weight α hk raw probe x₀
local notation "layoutAt" => CatalogueData.layout (cat) trees
variable [Nonempty I] {p : Mixed.Exponent}

theorem packet_precision (m : ℕ) (hm : 96192 ≤ (2:ℝ)^m * ε) :
    3 * ε / 8 + 12024 / (2:ℝ)^m ≤ ε / 2 := by
  field_simp
  nlinarith

variable (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (hM : 0 < M)
    (hcase : (weighted = true ∧ Anchor.AtMost M p) ∨
      (weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M))
    (hm : 96192 ≤ (2:ℝ)^m * ε)

include hμ' hs hM hcase hm

set_option maxHeartbeats 300000 in
theorem packet_estimate_second_at (ha : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|) :
    ∀ (s : AcceptedWord P → ℝ) (ht : ∑ ω, s ω = 1)
      (hp : Signed.Positive s (Program.records P layoutAt a g)),
      let K := (Signed.sampler P _ ((planAt).sample P layoutAt a g)
        (planAt).separated s ht hp).law
      K.avg (Flow.Tree.total (planAt).score) ≤
        K.avg (fun x => ∑ z, weight z * P.value ((planAt).decode x) z) +
          ε / 2 * Mixed.dual (fun z => (P.addr z).index) μ p weight := by
  intro s ht hp K
  have he := packet_estimate_bound P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ (packetScore weight) a g s ht hp ha hμ' hs hM hcase
  have hb := he.trans (mul_le_mul_of_nonneg_right (packet_precision m hm)
    (Mixed.dual_nonneg (fun z => (P.addr z).index) hμ' p weight))
  exact sub_le_iff_le_add'.mp (le_of_abs_le hb)

end
end IntervalSums.TurnRead.Physical
