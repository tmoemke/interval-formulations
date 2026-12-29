/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPairFresh
public import IntervalSums.UniformRisk
public import IntervalSums.UniformRanks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Averaging physical pair losses over retained distances

Every term uses the same restricted set of distances for its charge
and its budget. The node selection restricts the law of the pair and
the mark freshness identity holds under exactly this law.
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



open Direct Finset

private theorem scale_charge {U : Type} (L : Law U) (f g : U → ℝ)
    (j : ℕ) (h : L.avg f ≤ 2 * L.avg g) :
    L.avg (fun x => 2 / (2:ℝ)^j * f x) ≤ 4 * L.avg (fun x => g x / (2:ℝ)^j) := by
  have he : (fun x => g x / (2:ℝ)^j) = fun x => ((2:ℝ)^j)⁻¹ * g x := by
    funext x
    rw [div_eq_mul_inv,mul_comm]
  rw [he,Law.avg_scale,Law.avg_scale]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / (2:ℝ)^j)).trans_eq (by ring)

local notation "coords" => heights P V μ hμ weighted

def retainedTotal (f : ℕ → Option Bool → Fin (Full.cap m) → PairSample m M → ℝ)
    (T : Flow.Tree fullTuple) :=
  ∑ h : Fin (V.H+1), ∑ dir, ∑ d : Fin (Full.cap m), if d.val/2 < m then
    T.total (fun t => (sampledPair h.val dir d T t).elim 0 (f h.val dir d)) else 0

def riskCost {H : ℕ} (D : Heights n I H) (α : I → ℝ) (h : ℕ) (dir : Option Bool)
    (d : Fin (Full.cap m)) (x : PairSample m M) :=
  2 / (2:ℝ)^(m-d.val/2) * x.loss D h d dir α

def massCost {H : ℕ} (D : Heights n I H) (α : I → ℝ) (h : ℕ) (dir : Option Bool)
    (d : Fin (Full.cap m)) (x : PairSample m M) :=
  x.budget D h d dir α / (2:ℝ)^(m-d.val/2)

private theorem add_bounds {U J : Type} [Fintype J] (L : Law U) (f g : J → U → ℝ)
    (he : ∀ j, L.avg (f j) ≤ 4 * L.avg (g j)) :
    L.avg (fun x => ∑ j, f j x) ≤ 4 * L.avg (fun x => ∑ j, g j x) := by
  rw [Law.avg_sum L f,Law.avg_sum L g,mul_sum]
  exact sum_le_sum fun j _ => he j

private theorem add_triple {U J K L : Type} [Fintype J] [Fintype K] [Fintype L]
    (p : Law U) (f g : J → K → L → U → ℝ)
    (he : ∀ j k l, p.avg (f j k l) ≤ 4 * p.avg (g j k l)) :
    p.avg (fun x => ∑ j, ∑ k, ∑ l, f j k l x) ≤ 4 * p.avg (fun x => ∑ j, ∑ k, ∑ l, g j k l x) :=
  add_bounds p (fun j x => ∑ k, ∑ l, f j k l x) (fun j x => ∑ k, ∑ l, g j k l x)
    (fun j => add_bounds p (fun k x => ∑ l, f j k l x) (fun k x => ∑ l, g j k l x)
      (fun k => add_bounds p (f j k) (g j k) (he j k)))

local notation "totalAt" => retainedTotal P V hε hε' μ hμ weighted hn α raw (W := W)

theorem retained_bound :
    (F₀).law.avg (totalAt (riskCost coords α)) ≤
      4 * (F₀).law.avg (totalAt (massCost coords α)) := by
  let row (f : ℕ → Option Bool → Fin (Full.cap m) → PairSample m M → ℝ)
      (h : Fin (V.H+1)) (dir : Option Bool) (d : Fin (Full.cap m)) (T : Flow.Tree fullTuple) :=
    if d.val/2 < m then T.total (fun t => (sampledPair h.val dir d T t).elim 0 (f h.val dir d)) else 0
  refine add_triple (F₀).law (row (riskCost coords α)) (row (massCost coords α)) ?_
  intro h dir d
  by_cases hd : d.val/2 < m
  · simp only [row,hd,if_true]
    have hc := packet_pair_charge P V hε hε' μ hμ weighted hn weight α hk raw probe
      x₀ score a g s ht hp h.val dir d (by omega)
    have he := scale_charge _ _ _ (m-d.val/2) hc
    rw [Law.selectedNodes_avg,Law.selectedNodes_avg] at he
    exact he
  simp [row,hd,Law.avg]

end
end IntervalSums.TurnRead.Physical
