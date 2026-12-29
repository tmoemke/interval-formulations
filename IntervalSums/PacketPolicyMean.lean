/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPolicySum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Expected budget of all retained source policies

The two query anchors are charged separately. Each contributes at most
eighteen times its absolute query weight divided by the nominal size.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

open Finset

private theorem mean_anchors {T I : Type} [Fintype I] (L : Law T)
    (α : I → ℝ) (r : I × Bool → T → ℕ) {H m : ℕ} (h : I → ℕ)
    (hn : L.Normal)
    (hs : ∀ j, ShiftInequalities L.weight (fun i => r j (L.draw i)) H (h j.1) (Full.cap m)) :
    L.avg (fun t => ∑ j, (|α j.1| / 18) *
      Shift.penalty H (h j.1) (Full.cap m) (r j t) (2^m)) ≤
      36 / (2:ℝ)^m * Grid.total α := by
  have hn' : ∑ i, L.weight i = 1 := by simpa [Law.Normal,Law.avg] using hn
  rw [Law.avg_weighted_sum L univ (fun j => |α j.1| / 18)
    (fun j t => Shift.penalty H (h j.1) (Full.cap m) (r j t) (2^m))]
  have hh (j : I × Bool) :
      L.avg (fun t => Shift.penalty H (h j.1) (Full.cap m) (r j t) (2^m)) ≤
        324 / (2:ℝ)^m :=
    mean_penalty L.weight _ (q := (2:ℝ)^m) (by positivity) hn' (hs j)
  refine le_trans (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hh j) (show 0 ≤ |α j.1| / 18 by positivity)) ?_
  rw [Fintype.sum_prod_type,Grid.total,mul_sum]
  refine sum_le_sum fun i _ => le_of_eq ?_
  rw [Fintype.sum_bool]
  ring

theorem avg_packets {J T : Type} [Fintype J] (L : Law (Flow.Tree T)) (f : J → T → ℝ) :
    (∑ j, L.avg (Flow.Tree.total (f j))) = L.avg (Flow.Tree.total (fun t => ∑ j, f j t)) := by
  rw [← L.avg_sum]
  refine L.avg_congr fun j _ => ?_
  simpa only [one_mul] using
    (Flow.Tree.weighted_total (L.draw j) (fun _ : J => 1) f).symm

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

theorem packet_policy_budget :
    (F₀).law.avg (Flow.Tree.total (fun t : fullTuple => t.2.2.2.2.policyBudget)) ≤
      36 / (2:ℝ)^m * Grid.total α := by
  let r := fun (j : I × Bool) (x : Flow.Tree fullTuple) => rank (x.map Prod.fst) (policyAnchor P j)
  let h := (Scale.levels P V).height
  have hs (j : I × Bool) :
      ShiftInequalities (F₀).law.weight (fun i => r j ((F₀).law.draw i)) V.H (h j.1) (Full.cap m) :=
    packet_anchor P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
      a g s ht hp (policyAnchor P j) ((Nat.le_add_left _ _).trans hk)
        (Nat.le_succ_of_le ((Scale.levels P V).height_le _))
  refine le_trans ?_ (mean_anchors (F₀).law α r h (F₀).normal hs)
  exact (F₀).law.avg_mono fun i hi =>
    (packet_derivation P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
      a g s ht hp i hi).policy_bound

theorem packet_policy_bound :
    (∑ h : Fin (V.H+2), ∑ dir, ∑ d, (F₀).law.avg (Flow.Tree.total (fun t : fullTuple =>
      t.2.2.2.2.policyCost h.val dir d))) ≤ 36 / (2:ℝ)^m * Grid.total α := by
  simp_rw [avg_packets]
  exact packet_policy_budget P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score a g s ht hp

end
end IntervalSums.TurnRead.Physical
