/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedRecords
public import IntervalSums.JointTable

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Positivity of enlarged tuple entries under signed representations

On each truthful vector the chosen experiment has a joint label law.
In a signed representation the same linear combination of these laws
is a genuine nonnegative law as soon as the combined sparse entries are
nonnegative. The proof checks positivity after taking the combination,
using the two neighboring tests per slot. The conclusion applies to
every function of the full label vector.
-/
namespace IntervalSums.Signed
open Finset Classical Flow Labels Labels.Multi Labels.Multi.Joint
noncomputable section

variable {Ω C P I : Type} [Fintype Ω] (p : Ω → ℝ)
    {V : Space C} {R : Experiment P C} (M : Ω → C → ℝ)

theorem feasible (hp : Positive p M) (h : ∀ ω, Feasible V (M ω)) :
    Feasible V (table p M) :=
  ⟨hp,subspace p V M fun ω => (h ω).eqs⟩

theorem mean (R : Experiment P C) (K : Finset P) (f : (P → ℝ) → ℝ) :
    R.mean (table p M) K f = eval p (fun ω => R.mean (M ω) K f) := by
  simp only [Experiment.mean,table,eval,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

variable [Fintype I] {q : I → ℕ} (T : Thresholds R.ord q)
    (L : Ω → Law (Label q)) (W : Law (Label q))

theorem moments_signed (h : ∀ ω, R.Realizes (M ω) T (L ω))
    (hw : R.Realizes (table p M) T W) :
    moments W = table p (fun ω => moments (L ω)) := by
  funext a
  rw [hw.tails,mean]
  exact sum_congr rfl fun ω _ => congrArg (p ω * ·) ((h ω).tails a).symm

theorem labels_avg (hm : moments W = table p (fun ω => moments (L ω)))
    (f : Label q → ℝ) : W.avg f = eval p (fun ω => (L ω).avg f) := by
  have he (x : Label q) : atom (moments W) x = table p (fun ω => atom (moments (L ω))) x := by
    rw [hm]
    exact swap p (fun ω => moments (L ω)) (fun y => ∏ i, Labels.coeff (x i) (y i))
  rw [← inversion W]
  simp_rw [he]
  rw [swap]
  exact sum_congr rfl fun ω _ => congrArg (p ω * ·) (inversion (L ω) f)

theorem labels (hp : Positive p M) (h : ∀ ω, Feasible V (M ω))
    (r : Reads V R) (fit : Fits T R.allows)
    (hl : ∀ ω, R.Realizes (M ω) T (L ω)) :
    ∃ B, R.Realizes (table p M) T B ∧ ∀ f, B.avg f = eval p (fun ω => (L ω).avg f) := by
  obtain ⟨B,hB⟩ := r.labels (feasible p M hp h) T fit
  exact ⟨B,hB,labels_avg p L B (moments_signed p M T L B hl hB)⟩

theorem test_nonneg (hp : Positive p M) (h : ∀ ω, Feasible V (M ω))
    (r : Reads V R) (fit : Fits T R.allows)
    (hl : ∀ ω, R.Realizes (M ω) T (L ω))
    (f : Label q → ℝ) (hf : ∀ y, 0 ≤ f y) :
    0 ≤ eval p (fun ω => (L ω).avg f) := by
  obtain ⟨B,_,he⟩ := labels p M T L hp h r fit hl
  rw [← he]
  exact B.avg_nonneg fun _ _ => hf _

end
end IntervalSums.Signed
