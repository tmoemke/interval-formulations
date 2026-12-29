/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSupplement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From signed address errors to the objective

The shift average is part of the linear projection. The code used
to evaluate the supporting objective may depend on the objective.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z : Type} [Fintype I]



variable (m M : ℕ) (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool)

local notation "ranksAt" => shifted P V
local notation "w₀" => ShiftRows.weights (Ω := AcceptedWord P) V.H

local notation "D₀" => heights P V μ hμ weighted
local notation "extraAt" => Extra m M P V μ hμ weighted
local notation "dataAt" => supplement m M P V μ hμ weighted
local notation "readAt" => records m M P V μ hμ weighted ranksAt
local notation "siteAt" => siteRecords m M D₀ ranksAt
local notation "fresh" => Law.uniform (PhysicalSeeds m M)
local notation "scores" => rawPayoff P V μ hμ weighted m M
local notation "mask" => rankSelection P V μ hμ weighted m M

variable [Fintype A] [Fintype Z] (s : AcceptedWord P → ℝ) (ht : ∑ x, s x = 1)
    (hp : Positive s (supplement m M P V μ hμ weighted)) (w : Z → ℝ) (α : I → ℝ)

local notation "p₀" => spread w₀ s
local notation "pred" => rankValue P V μ hμ weighted α
local notation "cost" => charge P V μ hμ weighted α

def proxyMean (x : AcceptedWord P) :=
  average w₀ (fun ω => (fresh).avg (fun b => ∑ z, w z * pred (ranksAt ω) b z)) x

def errors (ω : Samples P V) :=
  ∑ z, w z * (scores (ranksAt ω) z (mask (ranksAt ω) z) -
    (fresh).avg (fun b => pred (ranksAt ω) b z))

def mistakes (ω : Samples P V) :=
  ∑ z, |w z| * (fresh).avg (fun u => ∑ b, cost (ranksAt ω) u z b)

local notation "Y₀" => projection m M P V μ hμ weighted
local notation "costAt" => mistakes m M P V μ hμ weighted w α
local notation "gapAt" => errors m M P V μ hμ weighted w α
local notation "meanAt" => proxyMean m M P V μ hμ weighted w α

omit [Fintype A] in
theorem average_errors (x : AcceptedWord P) :
    average w₀ gapAt x = (∑ z, w z * Y₀ x z) - meanAt x := by
  unfold errors proxyMean projection average
  have hw (R : RankData n V.H) := Law.avg_weighted_sum (fresh) univ w (fun z b => pred R b z)
  simp_rw [hw]
  simp only [mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_comm (s := (univ : Finset Z))]
  apply congrArg (· - _)
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

include ht hp in
theorem error_bound :
    eval p₀ gapAt ≤ 18 / (2:ℝ)^m * IntervalSums.mass w + eval p₀ costAt := by
  have he := signed_total P V μ hμ weighted α ranksAt p₀
    (address_positive m M P V μ hμ weighted s hp) w
  refine he.trans ?_
  simp only [mul_add,sum_add_distrib]
  have ha := signed_fee m M P V D₀ s ht (slack_positive m M P V μ hμ weighted s hp) w
  unfold Signed.eval
  simp only [mul_add,sum_add_distrib]
  exact add_le_add_left ha _

include ht in
theorem objective_slack {u : ℝ} (he : eval p₀ gapAt ≤ u) :
    0 ≤ eval s (fun x => meanAt x + u - ∑ z, w z * Y₀ x z) := by
  rw [spread_eval] at he
  change eval s (fun x => average w₀ gapAt x) ≤ u at he
  simp_rw [average_errors m M P V μ hμ weighted w α] at he
  simp only [Signed.eval,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,ht,one_mul] at he ⊢
  linarith

end
end IntervalSums.TurnRead.Physical.Direct
