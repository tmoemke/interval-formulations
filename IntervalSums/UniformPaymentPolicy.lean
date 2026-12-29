/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedSiteRecords

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed pivot estimates for an arbitrary fixed search policy

The raw site rows depend only on the common physical header. Both
ordinary and coded policies are permitted on the same recorded rows.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z Ω : Type} [Fintype I]
open Comparison Comparison.Pivot.Band Anchor.Subdivision.Witness

namespace Site
variable (G : Site n H m) (D : Heights n I H) (M : ℕ) (R : Ω → RankData n H)

variable [Fintype Ω] (p : Ω → ℝ) (Q : Policy) (F : ℝ → ℝ → ℝ)

local notation "fresh" => Law.uniform (PhysicalSeeds m M)
local notation "depth" => m-G.d.val/2

def scoreFor (ω : Ω) (s : PhysicalSeeds m M) :=
  let A := G.actual D M R ω s
  ∑ i, F ((A.W ()).positions i) (A.vector Q () i)

def localScoreFor (ω : G.Support R) (t : G.Stage M) :=
  let A := Origin.join (G.data D M R) t
  ∑ i, F ((A.W ω).positions i) (A.vector Q ω i)

omit [Fintype Ω] in
theorem scoreFor_eq (ω : G.Support R) (s : PhysicalSeeds m M) :
    G.scoreFor D M R Q F ω.val s = G.localScoreFor D M R Q F ω (s G.d) := by
  dsimp only [scoreFor]
  rw [← G.point D M R ω s]
  rfl

omit [Fintype Ω] in
theorem scoreFor_avg (ω : G.Support R) :
    (fresh).avg (G.scoreFor D M R Q F ω.val) =
      (Law.uniform (G.Stage M)).avg (G.localScoreFor D M R Q F ω) := by
  rw [← Sample.uniform_pi_marginal
    (fun d : Fin (Full.cap m) => Seed (U M d.val) (pos_U M d.val)) G.d]
  exact (fresh).avg_congr fun j _ => G.scoreFor_eq D M R Q F ω _

set_option maxHeartbeats 600000 in
theorem localScoreFor_bound (hp : Positive p (siteRecords m M D R))
    (hf : ∀ x y, F x y ≤ mismatch Q.α Q.u x y) :
    eval p (fun ω => if G.Realized (R ω) then (fresh).avg (G.scoreFor D M R Q F ω) else 0) ≤
      2 * (∑ ω : G.Support R, p ω.val) * Grid.total Q.α := by
  rw [G.restrict_eval R p]
  let C := G.data D M R
  let q := fun ω : G.Support R => p ω.val
  have he := Signed.Source.score_bound Q.α Q.u
    (fun ω => (C ω).W) (fun ω => (C ω).hz) q (le_refl 2) (G.positive D M R p hp)
    (digits M G.d.val) (marks M G.d.val) (fun _ _ => F) (fun _ _ => hf)
  refine le_trans (le_of_eq ?_) he
  exact congrArg (eval q) (funext fun ω => G.scoreFor_avg D M R Q F ω)

def paymentFor (ω : Ω) (s : PhysicalSeeds m M) :=
  if G.Realized (R ω) then 2 / (2:ℝ)^depth * G.scoreFor D M R Q F ω s else 0

theorem paymentFor_bound (hp : Positive p (siteRecords m M D R))
    (hf : ∀ x y, F x y ≤ mismatch Q.α Q.u x y) :
    eval p (fun ω => (fresh).avg (G.paymentFor D M R Q F ω)) ≤
      4 * eval p (fun ω => if G.Realized (R ω) then Grid.total Q.α / (2:ℝ)^depth else 0) := by
  let c := 2 / (2:ℝ)^depth
  let f := fun ω => if G.Realized (R ω) then (fresh).avg (G.scoreFor D M R Q F ω) else 0
  have he (ω : Ω) : (fresh).avg (G.paymentFor D M R Q F ω) = c * f ω := by
    by_cases h : G.Realized (R ω)
    · rw [show f ω = _ from if_pos h,← Law.avg_scale]
      exact (fresh).avg_congr fun _ _ => if_pos h
    simp only [paymentFor,if_neg h,f,Law.avg,mul_zero,sum_const_zero]
  have hs : eval p (fun ω => (fresh).avg (G.paymentFor D M R Q F ω)) = c * eval p f := by
    simp only [eval,he,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hs]
  refine (mul_le_mul_of_nonneg_left (G.localScoreFor_bound D M R p Q F hp hf)
    (show 0 ≤ c by unfold c; positivity)).trans_eq ?_
  rw [G.restrict_eval R p (fun _ => Grid.total Q.α / (2:ℝ)^depth)]
  simp only [eval,← sum_mul]
  unfold c
  ring

end Site
end
end IntervalSums.TurnRead.Physical.Direct

