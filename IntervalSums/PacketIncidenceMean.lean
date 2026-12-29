/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketIncidenceTree
public import IntervalSums.PacketRenewal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Expected sampling error from the shift inequalities

We can charge a target at the physical cut itself. Its two possible
directional records and its singleton cost at most 9 / 2^m in
expectation. The budget of 288 times this cost is therefore bounded
by 2592 / 2^m times the total absolute address weight.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem mean_incidence {T Z : Type} [Fintype Z] (L : Law T)
    (w : Z → ℝ) (r : Z → T → ℕ) {H m : ℕ} (h : Z → ℕ)
    (hn : L.Normal)
    (hs : ∀ z, ShiftInequalities L.weight (fun i => r z (L.draw i)) H (h z) (Full.cap m)) :
    L.avg (fun t => ∑ z, |w z| * (8 *
      Shift.penalty H (h z) (Full.cap m) (r z t) (2^m))) ≤
      2592 / (2:ℝ)^m * IntervalSums.mass w := by
  have hn' : ∑ i, L.weight i = 1 := by simpa [Law.Normal,Law.avg] using hn
  rw [Law.avg_weighted_sum L Finset.univ (fun z => |w z|)
    (fun z t => 8 * Shift.penalty H (h z) (Full.cap m) (r z t) (2^m)),
    IntervalSums.mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [mul_comm (2592 / (2:ℝ)^m)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hc := mean_penalty L.weight _ (q := (2:ℝ)^m) (by positivity) hn' (hs z)
  unfold Law.avg
  simp only [mul_left_comm _ (8:ℝ),← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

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

theorem packet_anchor (t : Fin (n+1)) {K h : ℕ} (hK : K ≤ k) (hh : h ≤ V.H+1) :
    ShiftInequalities (F₀).law.weight
      (fun i => rank ((((F₀).law.draw i) : Flow.Tree fullTuple).map Prod.fst) t) V.H h K :=
  ((cat).noted_anchor hε hε' runs views shape edgeOf edgeNormal realAt x₀ score
    a g s ht hp t hK hh).2

theorem packet_budget_bound :
    (F₀).law.avg (Flow.Tree.total (fun t : fullTuple => t.2.2.2.2.budget weight)) ≤
      2592 / (2:ℝ)^m * IntervalSums.mass weight := by
  let r := fun (z : Z) (x : Flow.Tree fullTuple) => rank (x.map Prod.fst) (P.addr z).cut
  let h := RankData.level P (Scale.levels P V)
  have hs (z : Z) :
      ShiftInequalities (F₀).law.weight (fun i => r z ((F₀).law.draw i)) V.H (h z) (Full.cap m) :=
    packet_anchor P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
      a g s ht hp (P.addr z).cut ((Nat.le_add_left _ _).trans hk)
        (Nat.le_succ_of_le ((Scale.levels P V).height_le _))
  refine le_trans ?_ (mean_incidence (F₀).law weight r h (F₀).normal hs)
  exact (F₀).law.avg_mono fun i hi =>
    (packet_derivation P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
      a g s ht hp i hi).budget_le

theorem packet_renewal_bound (C : curvesAt) (pay : paymentsAt) :
    |(F₀).law.avg (Flow.Tree.accumulate (fun x => errAt C x + copiesAt pay x))| ≤
      2592 / (2:ℝ)^m * IntervalSums.mass weight :=
  (packet_renewal P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
    a g s ht hp C pay).trans
    (packet_budget_bound P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
      a g s ht hp)

end
end IntervalSums.TurnRead.Physical
