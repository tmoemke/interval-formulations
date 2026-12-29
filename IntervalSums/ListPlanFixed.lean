/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.InstalledPlan
public import IntervalSums.ProbeDeletion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Lifting a retained test through the installed plan

Only the experiments at occupied tuples matter. The factorization
survives the average over the seed and the shift before normalizing
any signed mass.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)

open Flow.System
variable [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)
local notation "trees" => pick P V k hε hε'
local notation "edgeOf" => listEdge P V hε hε' μ hμ weighted hn weight α

variable (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))
local notation "plant" => installed P V hε hε' μ hμ weighted hn α raw

variable {D : Type}
local notation "cat" => Installation.catalogue (plant)
local notation "edgeNormal" => listEdge_normal P V hε hε' μ hμ weighted hn weight α
local notation "shape" => format P V m k
local notation "grammarAt" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "fullTuple" => Ports.Tuple (Choice P V k) (envAt) D

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z D)


local notation "runs" => listRun P V hε hε' μ hμ weighted hn weight α hk raw probe


variable [Fintype A] [Fintype S] [Fintype D]
    (x₀ : Word n A) (score : Ports.Tuple (Choice P V k)
      (CatalogueData.Note m M (Samples P V) × Sheet m Z) D → ℝ)


local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score


open Signed Flow

theorem listPlan_fixed {C Y : Type} [DecidableEq Y] (key : fullTuple → Y)
    (a : Y) (sel : fullTuple → C) (law : Law C)
    (h : ∀ v, Picked P V k hε hε' v → ∀ b j,
      ((cat).annotated trees grammarAt runs v b j).choices.Fixed key a sel law) :
    FixedLaw ((planAt).jointLaw P ((cat).layout trees)) key a sel law := by
  intro ω f
  simp only [localTotal,Program.Plan.jointLaw,Law.mix_avg,
    listPlan_total P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  apply congrArg (ShiftRows.weights V.H ω i * ·)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_comm _ (law.avg f),← Law.avg_scale]
  apply Law.avg_congr
  intro j _
  let b := (Law.uniform (PhysicalSeeds m M)).draw j
  let c := (cat).pick (ω,i) v b
  by_cases hv : 0 < (trees (ω,i)).count v
  · exact h v ⟨(ω,i),hv⟩ b c (ω,i) f
  have hz : ((cat).annotated trees grammarAt runs v b c).view.mass (ω,i) = 0 := by
    change (runs v b c).view.mass (ω,i) = _
    rw [listRun_view,CatalogueData.at_mass,if_neg (fun h => hv h.1)]
  have he := ((cat).annotated trees grammarAt runs v b c).absent (ω,i) hz
  exact (he _).trans ((mul_zero _).symm.trans (congrArg (law.avg f * ·) (he _).symm))

end
end IntervalSums.TurnRead.Physical
