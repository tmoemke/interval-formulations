/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Common

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The one-row formulation for fixed address weights

We keep the absolute error inside the sum over addresses. Thus one
inequality suffices even for simultaneous control of every choice of
signs with the specified absolute weights. The weights may vanish.
-/
namespace IntervalSums.Columns
open Finset Classical Optimization Lift
noncomputable section

variable {n : ℕ} {A S I D : Type} [Fintype I] [Fintype D]
    (P : Instance n A S I D) {ε : ℝ} (U : Scale.Reduction n (Scale.scales P) (ε/2))
    (m : ℕ) (w : D → ℝ)

def rounded (z : Column P U) :=
  (Geometry.layout P (Scale.levels P U) z.val.2 m).value P (Scale.levels P U) m w true

def oneRow : Lift (Column P U) Unit where
  row _ z := z.val.2.penalty P (Scale.levels P U) w m
  rhs _ := 324 / 2^m * mass w

def dist (w v u : D → ℝ) := ∑ d, |w d| * |v d - u d|

theorem dist_symm (v u : D → ℝ) : dist w v u = dist w u v :=
  sum_congr rfl fun d _ => by rw [abs_sub_comm]

theorem triangle (v u y : D → ℝ) : dist w v y ≤ dist w v u + dist w u y := by
  unfold dist
  rw [← sum_add_distrib]
  exact sum_le_sum fun d _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (abs_nonneg _)

theorem weighted_column (hu : Scale.Certified P U) (hn : 0 < n) (z : Column P U) :
    dist w (exactScores P U z) (rounded P U m w z) ≤
      (oneRow P U m w).row () z + (3 * ε / 16 + 57600 / 2^m) * mass w := by
  have ha : dist w (exactScores P U z) (score P U m z) ≤
      3 * ε / 16 * mass w + (oneRow P U m w).row () z := by
    unfold dist
    apply (sum_le_sum (s := univ) (fun d _ =>
      mul_le_mul_of_nonneg_left (pointwise P U hu m z d) (abs_nonneg (w d)))).trans
    simp only [mul_add, sum_add_distrib, ← sum_mul, mul_comm (3 * ε / 16)]
    exact le_rfl
  have hb : dist w (score P U m z) (rounded P U m w z) ≤ 57600 / 2^m * mass w :=
    Rounding.Layout.rounded_dist (Geometry.layout_correct P (Scale.levels P U) z.val.2 m) w hn
  exact (triangle w _ (score P U m z) _).trans ((add_le_add ha hb).trans_eq (by ring))

local instance rankFinite' (n H : ℕ) : Fintype (RankData n H) := rankFintype n H
variable [Fintype A]

theorem weighted_projection (hu : Scale.Certified P U) :
    (oneRow P U m w).proj (fun z => (marginal P U z,exactScores P U z)) = jointHull P := by
  apply (oneRow P U m w).exact_of_columns (features P) (label P U)
  intro x
  obtain ⟨G,hp,hb⟩ := hu.good_tree P U x.val w m
  let z : Column P U := ⟨(x.1, Scale.decoded hp), x.2, G, hp, rfl⟩
  exact (oneRow P U m w).of_column z (fun _ => hb) (features P ∘ label P U)

theorem weighted_mean (hu : Scale.Certified P U) (hn : 0 < n) (hm : (2:ℝ)^19 ≤ 2^m * ε)
    (p : Column P U → ℝ) (hp : (oneRow P U m w).Feasible p) :
    dist w (mean p (fun z => (marginal P U z, exactScores P U z))).2
      (mean p (fun z => (marginal P U z, rounded P U m w z))).2 ≤ ε * mass w := by
  let e := marginal P U
  let v := exactScores P U
  let u := rounded P U m w
  apply le_trans (b := ∑ z, p z * dist w (v z) (u z))
  · simp only [dist, mul_sum]
    rw [sum_comm (s := (univ : Finset (Column P U)))]
    refine sum_le_sum fun d _ => ?_
    apply (mul_le_mul_of_nonneg_left ((oneRow P U m w).mean_dist hp e v u d)
      (abs_nonneg (w d))).trans_eq
    rw [mul_sum]
    exact sum_congr rfl fun z _ => mul_left_comm _ _ _
  · apply (sum_le_sum (s := univ) (fun z _ =>
      mul_le_mul_of_nonneg_left (weighted_column P U m w hu hn z) (hp.nonneg z))).trans
    simp only [mul_add, sum_add_distrib, ← sum_mul, hp.total, one_mul]
    apply (add_le_add (hp.bound ()) le_rfl).trans
    change 324 / 2^m * mass w + _ ≤ _
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (error_budget hm) (mass_nonneg w))

def weightedPolytope :=
  (oneRow P U m w).proj (fun z => (marginal P U z, rounded P U m w z))

def near {E : Type} (w : D → ℝ) (ε : ℝ) (P Q : Set (E × (D → ℝ))) : Prop :=
  ∀ a z, (a,z) ∈ P → ∃ z', (a,z') ∈ Q ∧ dist w z z' ≤ ε * mass w

/-- Section 4, for any absolute weights, with no normalization required. -/
theorem weighted (hu : Scale.Certified P U) (hn : 0 < n) (hm : (2:ℝ)^19 ≤ 2^m * ε) :
    near w ε (jointHull P) (weightedPolytope P U m w) ∧
    near w ε (weightedPolytope P U m w) (jointHull P) := by
  rw [← weighted_projection P U m w hu]
  constructor
  · exact (oneRow P U m w).partners (marginal P U) (exactScores P U) (rounded P U m w)
      (fun z z' => dist w z z' ≤ ε * mass w) (weighted_mean P U m w hu hn hm)
  · apply (oneRow P U m w).partners (marginal P U) (rounded P U m w) (exactScores P U)
      (fun z z' => dist w z z' ≤ ε * mass w)
    intro p hp
    rw [dist_symm]
    exact weighted_mean P U m w hu hn hm p hp

end
end IntervalSums.Columns
