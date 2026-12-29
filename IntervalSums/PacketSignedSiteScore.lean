/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedSiteRecords

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed, seed-averaged disagreement at a physical site

A test of one raw and one decoded position may charge any subset
of the eligible query incidences. The bound is applied to the
signed sum on the support of the given site.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z : Type} [Fintype I]
open Comparison Comparison.Pivot.Band Anchor.Subdivision.Witness

variable {Ω : Type}

namespace Site
variable (G : Site n H m) (D : Heights n I H) (M : ℕ) (R : Ω → RankData n H)

variable [Fintype Ω] (p : Ω → ℝ) (α : I → ℝ) (F : ℝ → ℝ → ℝ)

local notation "policyAt" => G.policy D M α
local notation "fresh" => Law.uniform (PhysicalSeeds m M)
local notation "depth" => m-G.d.val/2

def score (ω : Ω) (s : PhysicalSeeds m M) :=
  let A := G.actual D M R ω s
  ∑ i, F ((A.W ()).positions i) (A.vector policyAt () i)

def localScore (ω : G.Support R) (t : G.Stage M) :=
  let A := Origin.join (G.data D M R) t
  ∑ i, F ((A.W ω).positions i) (A.vector policyAt ω i)

omit [Fintype Ω] in
theorem score_eq (ω : G.Support R) (s : PhysicalSeeds m M) :
    G.score D M R α F ω.val s = G.localScore D M R α F ω (s G.d) := by
  dsimp only [score]
  rw [← G.point D M R ω s]
  rfl

omit [Fintype Ω] in
theorem score_avg (ω : G.Support R) :
    (fresh).avg (G.score D M R α F ω.val) =
      (Law.uniform (G.Stage M)).avg (G.localScore D M R α F ω) := by
  rw [← Sample.uniform_pi_marginal
    (fun d : Fin (Full.cap m) => Seed (U M d.val) (pos_U M d.val)) G.d]
  exact (fresh).avg_congr fun j _ => G.score_eq D M R α F ω _

set_option maxHeartbeats 600000 in
theorem local_bound (hp : Positive p (siteRecords m M D R))
    (hf : ∀ x y, F x y ≤ mismatch (policyAt).α (policyAt).u x y) :
    eval p (fun ω => if G.Realized (R ω) then (fresh).avg (G.score D M R α F ω) else 0) ≤
      2 * (∑ ω : G.Support R, p ω.val) * Grid.total (policyAt).α := by
  rw [G.restrict_eval R p]
  let C := G.data D M R
  let q := fun ω : G.Support R => p ω.val
  have he := Signed.Source.score_bound (policyAt).α (policyAt).u
    (fun ω => (C ω).W) (fun ω => (C ω).hz) q (le_refl 2) (G.positive D M R p hp)
    (digits M G.d.val) (marks M G.d.val) (fun _ _ => F) (fun _ _ => hf)
  refine le_trans (le_of_eq ?_) he
  exact congrArg (eval q) (funext fun ω => G.score_avg D M R α F ω)

def payment (ω : Ω) (s : PhysicalSeeds m M) :=
  if G.Realized (R ω) then 2 / (2:ℝ)^depth * G.score D M R α F ω s else 0

theorem payment_bound (hp : Positive p (siteRecords m M D R))
    (hf : ∀ x y, F x y ≤ mismatch (policyAt).α (policyAt).u x y) :
    eval p (fun ω => (fresh).avg (G.payment D M R α F ω)) ≤
      4 * eval p (fun ω => G.budget (R ω) D M α) := by
  let c := 2 / (2:ℝ)^depth
  let f := fun ω => if G.Realized (R ω) then (fresh).avg (G.score D M R α F ω) else 0
  have he (ω : Ω) : (fresh).avg (G.payment D M R α F ω) = c * f ω := by
    by_cases h : G.Realized (R ω)
    · rw [show f ω = _ from if_pos h,← Law.avg_scale]
      exact (fresh).avg_congr fun _ _ => if_pos h
    simp only [payment,if_neg h,f,Law.avg,mul_zero,sum_const_zero]
  have hs : eval p (fun ω => (fresh).avg (G.payment D M R α F ω)) = c * eval p f := by
    simp only [eval,he,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hs]
  refine (mul_le_mul_of_nonneg_left (G.local_bound D M R p α F hp hf)
    (show 0 ≤ c by unfold c; positivity)).trans_eq ?_
  unfold budget
  rw [G.restrict_eval R p (fun _ => Grid.total (policyAt).α / (2:ℝ)^depth)]
  simp only [eval,← sum_mul]
  unfold c
  ring

end Site
end
end IntervalSums.TurnRead.Physical.Direct
